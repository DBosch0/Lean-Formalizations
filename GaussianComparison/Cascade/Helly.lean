/-
Paper V, `lem:usc`: Helly's selection theorem for paths in `𝒬` (bounded sets of `𝒬` are sequentially compact in `L¹`).

`helly_QP`: a sequence of paths that are positive semi-definite and non-decreasing on `[0,1)`, with traces at most `T`,
has a subsequence that converges in `L¹(0,1)` to a path `B₀ ∈ 𝒬`. Every closed set that eventually contains all values of
the sequence on `[0,1)` contains the values of `B₀`.

Proof.
1. The values at the rationals `d ∈ [0,1)` lie in a compact box; a countable product of compact metric spaces is
   sequentially compact, so a subsequence converges at every rational, to `g(d)`.
2. `g` is non-decreasing in the Loewner order. For `w ∈ ℝ^k` let `R_w(s) = inf_{d > s} wᵀg(d)w`. It is non-decreasing
   and right-continuous, and `B₀(s)` is the matrix with these quadratic forms (polarization); it is the limit of `g(d_n)`
   along rationals `d_n ↓ s`.
3. At every `s ∈ (0,1)` where the finitely many `R_w` needed for polarization are continuous (all but countably many),
   squeezing between rationals gives `B_{φ(j)}(s) → B₀(s)`. Dominated convergence gives the `L¹` limit.
-/
import GaussianComparison.Cascade.PsiExt

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k : ℕ}

/-! ### Quadratic forms and polarization -/

/-- The quadratic form `wᵀAw`. -/
def qfm (A : KM k) (w : Fin k → ℝ) : ℝ := star w ⬝ᵥ (A *ᵥ w)

lemma qf_eq_sum (A : KM k) (w : Fin k → ℝ) : qfm A w = ∑ a, ∑ b, w a * A a b * w b := by
  simp only [qfm, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  simp only [mul_assoc]

lemma continuous_qf (w : Fin k → ℝ) : Continuous fun A : KM k => qfm A w := by
  simp only [qf_eq_sum]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_const.mul (continuous_id.matrix_elem a b)).mul continuous_const

lemma qf_sub (A B : KM k) (w : Fin k → ℝ) : qfm (A - B) w = qfm A w - qfm B w := by
  simp only [qfm, Matrix.sub_mulVec, dotProduct_sub]

/-- The unit vector `e_a`. -/
def ee (a : Fin k) : Fin k → ℝ := Pi.single a 1

/-- The symmetric matrix with quadratic form `F` (polarization on `e_a`, `e_a + e_b`). -/
def pol (F : (Fin k → ℝ) → ℝ) : KM k := Matrix.of fun a b =>
  if a = b then F (ee a) else (F (ee a + ee b) - F (ee a) - F (ee b)) / 2

lemma pol_qf {A : KM k} (hs : ∀ a b, A a b = A b a) : pol (qfm A) = A := by
  ext a b
  simp only [pol, Matrix.of_apply]
  split_ifs with h
  · subst h; exact quad_single A a
  · have := quad_two A h 1 1
    show (qfm A (Pi.single a 1 + Pi.single b 1) - qfm A (Pi.single a 1) - qfm A (Pi.single b 1)) / 2 = A a b
    unfold qfm
    rw [this, quad_single, quad_single, hs b a]; ring

lemma pol_symm (F : (Fin k → ℝ) → ℝ) (a b : Fin k) : pol F a b = pol F b a := by
  simp only [pol, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [add_comm (ee a)]; ring

lemma tendsto_pol {ι : Type*} {l : Filter ι} {F : ι → (Fin k → ℝ) → ℝ} {G : (Fin k → ℝ) → ℝ}
    (h1 : ∀ a, Tendsto (fun i => F i (ee a)) l (𝓝 (G (ee a))))
    (h2 : ∀ a b, Tendsto (fun i => F i (ee a + ee b)) l (𝓝 (G (ee a + ee b)))) :
    Tendsto (fun i => pol (F i)) l (𝓝 (pol G)) := by
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  simp only [pol, Matrix.of_apply]
  split_ifs
  · exact h1 a
  · exact (((h2 a b).sub (h1 a)).sub (h1 b)).div_const 2

lemma tendsto_entry {ι : Type*} {l : Filter ι} {A : ι → KM k} {A₀ : KM k} (h : Tendsto A l (𝓝 A₀)) (a b : Fin k) :
    Tendsto (fun i => A i a b) l (𝓝 (A₀ a b)) :=
  ((continuous_id.matrix_elem a b).tendsto A₀).comp h

/-- Limits of positive semi-definite matrices are positive semi-definite. -/
lemma psd_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → KM k} {A₀ : KM k} (h : Tendsto A l (𝓝 A₀))
    (hA : ∀ᶠ i in l, (A i).PosSemidef) : A₀.PosSemidef := by
  refine psd_of_quad (fun a b => tendsto_nhds_unique (tendsto_entry h a b) ((tendsto_entry h b a).congr' ?_))
    fun v => ?_
  · filter_upwards [hA] with i hi using psd_symm hi b a
  · have hq := ((continuous_qf v).tendsto A₀).comp h
    have : 0 ≤ qfm A₀ v := ge_of_tendsto hq (by
      filter_upwards [hA] with i hi using (hi.dotProduct_mulVec_nonneg v : 0 ≤ qfm (A i) v))
    rwa [qf_eq_sum] at this

lemma isClosed_psd : IsClosed {A : KM k | A.PosSemidef} :=
  isClosed_of_closure_subset fun A hA => by
    obtain ⟨x, hx, hxA⟩ := mem_closure_iff_seq_limit.1 hA
    exact psd_of_tendsto hxA (Eventually.of_forall hx)

/-- Entries of a positive semi-definite matrix are bounded by its trace. -/
lemma abs_entry_le_trK {A : KM k} (h : A.PosSemidef) (a b : Fin k) : |A a b| ≤ trK A := by
  have h1 := psd_abs_le h a b
  have hd : ∀ i, A i i ≤ trK A := fun i =>
    Finset.single_le_sum (f := fun i => A i i) (fun j _ => psd_diag_nonneg h j) (mem_univ i)
  linarith [hd a, hd b]

lemma qfm_smul_one (c : ℝ) (v : Fin k → ℝ) : qfm (c • (1 : KM k)) v = c * ∑ a, v a ^ 2 := by
  simp only [qfm, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- A symmetric matrix with entries bounded by `T` is `⪯ Tk·I`. -/
lemma le_smul_one_of_entry {A : KM k} (hs : ∀ a b, A a b = A b a) {T : ℝ} (hT : ∀ a b, |A a b| ≤ T) :
    ((T * k) • (1 : KM k) - A).PosSemidef := by
  refine psd_of_quad (fun a b => ?_) fun v => ?_
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hs a b]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [← qf_eq_sum, qf_sub, qfm_smul_one, qf_eq_sum]
    have h1 : ∑ a, ∑ b, v a * A a b * v b ≤ T * (∑ a, |v a|) ^ 2 := by
      rw [_root_.sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      calc v a * A a b * v b ≤ |v a * A a b * v b| := le_abs_self _
        _ = |v a| * |A a b| * |v b| := by rw [abs_mul, abs_mul]
        _ ≤ |v a| * T * |v b| := by gcongr; exact hT a b
        _ = T * (|v a| * |v b|) := by ring
    have h2 : (∑ a, |v a|) ^ 2 ≤ k * ∑ a, v a ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k))) (f := fun a => |v a|)
      simpa [sq_abs] using this
    by_cases hk : k = 0
    · subst hk; simp
    have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT ⟨0, Nat.pos_of_ne_zero hk⟩ ⟨0, Nat.pos_of_ne_zero hk⟩)
    have := mul_le_mul_of_nonneg_left h2 hT0
    nlinarith

/-! ### Step 1: a subsequence converging at the rationals -/

/-- The rationals in `[0,1)`. -/
abbrev DQ := {d : ℚ // 0 ≤ (d : ℝ) ∧ (d : ℝ) < 1}

/-- The real number of a rational in `[0,1)`. -/
abbrev DQ.r (d : DQ) : ℝ := ((d.1 : ℚ) : ℝ)

lemma DQ.mem (d : DQ) : d.r ∈ Set.Ico (0 : ℝ) 1 := d.2

lemma exists_DQ_btwn {s t : ℝ} (hst : s < t) (ht0 : 0 < t) (ht1 : t ≤ 1) : ∃ d : DQ, s < d.r ∧ d.r < t := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (max_lt hst ht0 : max s 0 < t)
  exact ⟨⟨q, (le_max_right _ _).trans h1.le, lt_of_lt_of_le h2 ht1⟩, (le_max_left _ _).trans_lt h1, h2⟩

/-- Matrices with entries in `[−T, T]`. -/
def KBox (T : ℝ) : Set (KM k) := {A | ∀ a b, A a b ∈ Set.Icc (-T) T}

lemma isCompact_KBox (T : ℝ) : IsCompact (KBox (k := k) T) := by
  have : KBox (k := k) T = Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k => Set.Icc (-T) T := by
    ext A
    exact ⟨fun h a _ b _ => h a b, fun h a b => h a (Set.mem_univ _) b (Set.mem_univ _)⟩
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

lemma WPath.entry_mem {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    q s ∈ KBox T := fun a b => abs_le.1 ((abs_entry_le_trK (hq.psd s hs) a b).trans (hq.tr s hs))

lemma rat_limits {T : ℝ} {B : ℕ → ℝ → KM k} (hB : ∀ j, WPath (B j) T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : DQ → KM k, ∀ d : DQ, Tendsto (fun j => B (φ j) d.r) atTop (𝓝 (g d)) := by
  set x : ℕ → DQ → KM k := fun j d => B j d.r
  have hx : ∀ j, x j ∈ Set.pi Set.univ fun _ : DQ => KBox (k := k) T := fun j d _ => (hB j).entry_mem d.mem
  obtain ⟨g, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ => isCompact_KBox T).tendsto_subseq hx
  exact ⟨φ, hφ, g, fun d => tendsto_pi_nhds.1 hlim d⟩

/-! ### Step 2: the right-continuous limit -/

/-- `R_w(s) = inf_{d > s} wᵀg(d)w`. -/
def Rw (g : DQ → KM k) (w : Fin k → ℝ) (s : ℝ) : ℝ := ⨅ d : {d : DQ // s < d.r}, qfm (g d.1) w

/-- The limit path. -/
def Blim (g : DQ → KM k) (s : ℝ) : KM k := pol fun w => Rw g w s

lemma exists_seq {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ∃ d : ℕ → DQ, (∀ n, s < (d n).r) ∧ Tendsto (fun n => (d n).r) atTop (𝓝 s) := by
  have : ∀ n : ℕ, ∃ d : DQ, s < d.r ∧ d.r < min 1 (s + 1 / ((n : ℝ) + 1)) := fun n => by
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_DQ_btwn (lt_min hs.2 (by linarith)) (lt_min one_pos (by linarith [hs.1])) (min_le_left _ _)
  choose d hd1 hd2 using this
  refine ⟨d, hd1, ?_⟩
  have hu : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
    have := (tendsto_const_nhds (x := s)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun n => (hd1 n).le)
    fun n => (hd2 n).le.trans (min_le_right _ _)

/-- The vectors used by polarization. -/
def polW (k : ℕ) : Set (Fin k → ℝ) := Set.range (fun a : Fin k => ee a) ∪ Set.range fun p : Fin k × Fin k => ee p.1 + ee p.2

lemma polW_countable : (polW k).Countable := (Set.countable_range _).union (Set.countable_range _)

/-- The bad set: discontinuities of the `R_w` used by polarization. -/
def badSet (g : DQ → KM k) : Set ℝ :=
  ⋃ w ∈ polW k, {x ∈ Set.Ico (0 : ℝ) 1 | ¬ContinuousWithinAt (Rw g w) (Set.Ico (0 : ℝ) 1) x}

lemma continuous_nF : Continuous fun A : KM k => nF A := by
  unfold nF frob
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
    (continuous_id.matrix_elem i a).mul (continuous_id.matrix_elem i a))

lemma nF_zero' : nF (0 : KM k) = 0 := by simp [nF, frob]

section Limit

variable {T : ℝ} {B : ℕ → ℝ → KM k} (hB : ∀ j, WPath (B j) T) {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : DQ → KM k}
  (hg : ∀ d : DQ, Tendsto (fun j => B (φ j) d.r) atTop (𝓝 (g d)))
include hB hφ hg

lemma g_closed {F : Set (KM k)} (hF : IsClosed F) (hev : ∀ᶠ j in atTop, ∀ s ∈ Set.Ico (0 : ℝ) 1, B j s ∈ F)
    (d : DQ) : g d ∈ F :=
  hF.mem_of_tendsto (hg d) ((hφ.tendsto_atTop.eventually hev).mono fun j hj => hj _ d.mem)

lemma g_psd (d : DQ) : (g d).PosSemidef :=
  g_closed hB hφ hg isClosed_psd (Eventually.of_forall fun j s hs => (hB j).psd s hs) d

lemma g_qf_mono (w : Fin k → ℝ) {d d' : DQ} (h : d.r ≤ d'.r) : qfm (g d) w ≤ qfm (g d') w := by
  have hm : (g d' - g d).PosSemidef :=
    psd_of_tendsto ((hg d').sub (hg d)) (Eventually.of_forall fun j => (hB _).mono _ d.mem _ d'.mem h)
  have := hm.dotProduct_mulVec_nonneg w
  have e := qf_sub (g d') (g d) w
  unfold qfm at e ⊢
  linarith

lemma g_qf_nonneg (w : Fin k → ℝ) (d : DQ) : 0 ≤ qfm (g d) w := (g_psd hB hφ hg d).dotProduct_mulVec_nonneg w

lemma Rw_bdd (w : Fin k → ℝ) (s : ℝ) : BddBelow (Set.range fun d : {d : DQ // s < d.r} => qfm (g d.1) w) :=
  ⟨0, Set.forall_mem_range.2 fun d => g_qf_nonneg hB hφ hg w d.1⟩

lemma Rw_ne {s : ℝ} (hs : s < 1) : Nonempty {d : DQ // s < d.r} := by
  obtain ⟨d, h1, -⟩ := exists_DQ_btwn hs one_pos le_rfl
  exact ⟨⟨d, h1⟩⟩

lemma Rw_le (w : Fin k → ℝ) {s : ℝ} {d : DQ} (h : s < d.r) : Rw g w s ≤ qfm (g d) w :=
  ciInf_le (Rw_bdd hB hφ hg w s) ⟨d, h⟩

lemma le_Rw (w : Fin k → ℝ) {s : ℝ} (hs : s < 1) {c : ℝ} (h : ∀ d : DQ, s < d.r → c ≤ qfm (g d) w) :
    c ≤ Rw g w s :=
  @le_ciInf _ _ _ (Rw_ne hB hφ hg hs) _ _ fun d => h d.1 d.2

lemma Rw_nonneg (w : Fin k → ℝ) {s : ℝ} (hs : s < 1) : 0 ≤ Rw g w s :=
  le_Rw hB hφ hg w hs fun d _ => g_qf_nonneg hB hφ hg w d

lemma Rw_mono (w : Fin k → ℝ) {s t : ℝ} (hst : s ≤ t) (ht : t < 1) : Rw g w s ≤ Rw g w t :=
  le_Rw hB hφ hg w ht fun d hd => Rw_le hB hφ hg w (lt_of_le_of_lt hst hd)

lemma exists_lt_Rw (w : Fin k → ℝ) {s : ℝ} (hs : s < 1) {a : ℝ} (ha : Rw g w s < a) :
    ∃ d : DQ, s < d.r ∧ qfm (g d) w < a := by
  haveI := Rw_ne hB hφ hg hs
  obtain ⟨d, hd⟩ := exists_lt_of_ciInf_lt ha
  exact ⟨d.1, d.2, hd⟩

/-- Along rationals `d_n ↓ s`, `wᵀg(d_n)w → R_w(s)`. -/
lemma tendsto_qf_g {s : ℝ} (hs : s < 1) {d : ℕ → DQ} (hd : ∀ n, s < (d n).r)
    (hlim : Tendsto (fun n => (d n).r) atTop (𝓝 s)) (w : Fin k → ℝ) :
    Tendsto (fun n => qfm (g (d n)) w) atTop (𝓝 (Rw g w s)) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (Rw_le hB hφ hg w (hd n)),
    fun a ha => ?_⟩
  obtain ⟨d₀, h1, h2⟩ := exists_lt_Rw hB hφ hg w hs ha
  filter_upwards [hlim.eventually (gt_mem_nhds h1)] with n hn
  exact lt_of_le_of_lt (g_qf_mono hB hφ hg w hn.le) h2

lemma g_symm (d : DQ) (a b : Fin k) : g d a b = g d b a := psd_symm (g_psd hB hφ hg d) a b

lemma tendsto_g_Blim {s : ℝ} (hs : s < 1) {d : ℕ → DQ} (hd : ∀ n, s < (d n).r)
    (hlim : Tendsto (fun n => (d n).r) atTop (𝓝 s)) : Tendsto (fun n => g (d n)) atTop (𝓝 (Blim g s)) := by
  have e : (fun n => g (d n)) = fun n => pol (qfm (g (d n))) := funext fun n => (pol_qf (g_symm hB hφ hg _)).symm
  rw [e]
  exact tendsto_pol (fun a => tendsto_qf_g hB hφ hg hs hd hlim _) fun a b => tendsto_qf_g hB hφ hg hs hd hlim _

lemma qf_Blim {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (w : Fin k → ℝ) : qfm (Blim g s) w = Rw g w s := by
  obtain ⟨d, hd, hlim⟩ := exists_seq hs
  exact tendsto_nhds_unique (((continuous_qf w).tendsto _).comp (tendsto_g_Blim hB hφ hg hs.2 hd hlim))
    (tendsto_qf_g hB hφ hg hs.2 hd hlim w)

lemma Blim_closed {F : Set (KM k)} (hF : IsClosed F) (hev : ∀ᶠ j in atTop, ∀ s ∈ Set.Ico (0 : ℝ) 1, B j s ∈ F)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) : Blim g s ∈ F := by
  obtain ⟨d, hd, hlim⟩ := exists_seq hs
  exact hF.mem_of_tendsto (tendsto_g_Blim hB hφ hg hs.2 hd hlim)
    (Eventually.of_forall fun n => g_closed hB hφ hg hF hev (d n))

lemma Rw_rcont (w : Fin k → ℝ) {s : ℝ} (hs : s < 1) :
    Tendsto (fun t => Rw g w t) (𝓝[≥] s) (𝓝 (Rw g w s)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [Ico_mem_nhdsGE hs] with t ht
    exact lt_of_lt_of_le ha (Rw_mono hB hφ hg w ht.1 ht.2)
  · obtain ⟨d, h1, h2⟩ := exists_lt_Rw hB hφ hg w hs ha
    filter_upwards [Ico_mem_nhdsGE h1] with t ht
    exact lt_of_le_of_lt (Rw_le hB hφ hg w ht.2) h2

lemma Blim_mem_QP : Blim g ∈ QP k := by
  have hpsd : ∀ s ∈ Set.Ico (0 : ℝ) 1, (Blim g s).PosSemidef := fun s hs =>
    Blim_closed hB hφ hg isClosed_psd (Eventually.of_forall fun j s hs => (hB j).psd s hs) hs
  refine ⟨hpsd, fun s hs t ht hst => ?_, fun s hs => ?_, T * k, fun s hs => ?_⟩
  · refine psd_of_quad (fun a b => ?_) fun v => ?_
    · simp only [Matrix.sub_apply, Blim, pol_symm _ a b]
    · rw [← qf_eq_sum, qf_sub, qf_Blim hB hφ hg ht, qf_Blim hB hφ hg hs]
      linarith [Rw_mono hB hφ hg v hst ht.2]
  · exact tendsto_pol (fun a => Rw_rcont hB hφ hg _ hs.2) fun a b => Rw_rcont hB hφ hg _ hs.2
  · have hF : IsClosed {A : KM k | ((T * k) • (1 : KM k) - A).PosSemidef} :=
      isClosed_psd.preimage (continuous_const.sub continuous_id)
    exact Blim_closed hB hφ hg hF (Eventually.of_forall fun j s hs => le_smul_one_of_entry
      (psd_symm ((hB j).psd s hs)) fun a b => (abs_entry_le_trK ((hB j).psd s hs) a b).trans ((hB j).tr s hs)) hs

lemma badSet_countable : (badSet g).Countable := by
  refine polW_countable.biUnion fun w _ => ?_
  exact MonotoneOn.countable_not_continuousWithinAt fun s hs t ht hst => Rw_mono hB hφ hg w hst ht.2

/-- Squeezing between rationals: convergence of the quadratic form at a continuity point. -/
lemma tendsto_qf_at {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (w : Fin k → ℝ)
    (hc : ContinuousWithinAt (Rw g w) (Set.Ico (0 : ℝ) 1) s) :
    Tendsto (fun j => qfm (B (φ j) s) w) atTop (𝓝 (Rw g w s)) := by
  have hsI : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hqd : ∀ d : DQ, Tendsto (fun j => qfm (B (φ j) d.r) w) atTop (𝓝 (qfm (g d) w)) := fun d =>
    ((continuous_qf w).tendsto _).comp (hg d)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hc' : ContinuousAt (Rw g w) s := hc.continuousAt (Ico_mem_nhds hs.1 hs.2)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc'.eventually (lt_mem_nhds ha))
    set t := s - min ε s / 2
    have hm : 0 < min ε s := lt_min hε hs.1
    have ht0 : 0 ≤ t := by have := min_le_right ε s; simp only [t]; linarith
    have hts : t < s := by simp only [t]; linarith
    have hta : a < Rw g w t := hball (by
      rw [Real.dist_eq, abs_lt]; constructor <;> simp only [t] <;> linarith [min_le_left ε s])
    obtain ⟨d, hd1, hd2⟩ := exists_DQ_btwn hts hs.1 hs.2.le
    have hfd : a < qfm (g d) w := lt_of_lt_of_le hta (Rw_le hB hφ hg w hd1)
    filter_upwards [(hqd d).eventually (lt_mem_nhds hfd)] with j hj
    exact lt_of_lt_of_le hj ((hB (φ j)).quad_mono w d.mem hsI hd2.le)
  · obtain ⟨d, hd1, hd2⟩ := exists_lt_Rw hB hφ hg w hs.2 ha
    filter_upwards [(hqd d).eventually (gt_mem_nhds hd2)] with j hj
    exact lt_of_le_of_lt ((hB (φ j)).quad_mono w hsI d.mem hd1.le) hj

lemma tendsto_at {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hbad : s ∉ badSet g) :
    Tendsto (fun j => B (φ j) s) atTop (𝓝 (Blim g s)) := by
  have hsI : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hc : ∀ w ∈ polW k, ContinuousWithinAt (Rw g w) (Set.Ico (0 : ℝ) 1) s := fun w hw => by
    by_contra h
    exact hbad (Set.mem_biUnion hw ⟨hsI, h⟩)
  have e : (fun j => B (φ j) s) = fun j => pol (qfm (B (φ j) s)) :=
    funext fun j => (pol_qf (psd_symm ((hB (φ j)).psd s hsI))).symm
  rw [e]
  exact tendsto_pol (fun a => tendsto_qf_at hB hφ hg hs _ (hc _ (Or.inl ⟨a, rfl⟩)))
    fun a b => tendsto_qf_at hB hφ hg hs _ (hc _ (Or.inr ⟨(a, b), rfl⟩))

lemma Blim_wpath : WPath (Blim g) T where
  psd s hs := (Blim_mem_QP hB hφ hg).1 s hs
  mono := (Blim_mem_QP hB hφ hg).2.1
  tr s hs := by
    have hF : IsClosed {A : KM k | trK A ≤ T} := by
      refine isClosed_le ?_ continuous_const
      unfold trK
      exact continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i
    exact Blim_closed hB hφ hg hF (Eventually.of_forall fun j s hs => (hB j).tr s hs) hs

lemma L1d_tendsto : Tendsto (fun j => L1d (B (φ j)) (Blim g)) atTop (𝓝 0) := by
  have hW := Blim_wpath hB hφ hg
  have h0 : (∫ s in (0 : ℝ)..1, (0 : ℝ)) = 0 := by simp
  rw [← h0]
  unfold L1d
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => k * (T + T)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun j => ((hB (φ j)).nF_intg hW).def'.aestronglyMeasurable
  · refine Eventually.of_forall fun j => ?_
    have : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
      simp [ae_iff]
    filter_upwards [this] with x hx1 hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hxI : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, lt_of_le_of_ne hx.2 hx1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (nF_nonneg' _)]
    refine (nF_sub_le_tr ((hB (φ j)).psd x hxI) (hW.psd x hxI)).trans ?_
    have := (hB (φ j)).tr x hxI
    have := hW.tr x hxI
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  · exact intervalIntegrable_const
  · have hc : ∀ᵐ x : ℝ ∂volume, x ∉ badSet g ∪ {1} :=
      ((badSet_countable hB hφ hg).union (Set.countable_singleton 1)).ae_notMem volume
    filter_upwards [hc] with x hx hxI
    rw [Set.uIoc_of_le zero_le_one] at hxI
    have hx1 : x ≠ 1 := fun h => hx (Or.inr h)
    have hxo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxI.1, lt_of_le_of_ne hxI.2 hx1⟩
    have := ((tendsto_at hB hφ hg hxo fun h => hx (Or.inl h)).sub_const (Blim g x))
    rw [sub_self] at this
    have := (continuous_nF.tendsto _).comp this
    simpa [Function.comp_def, nF_zero'] using this

end Limit

/-- **Helly's selection theorem for paths.** -/
theorem helly_QP {T : ℝ} {B : ℕ → ℝ → KM k} (hB : ∀ j, WPath (B j) T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B₀ : ℝ → KM k, B₀ ∈ QP k ∧ WPath B₀ T ∧
      Tendsto (fun j => L1d (B (φ j)) B₀) atTop (𝓝 0) ∧
      ∀ F : Set (KM k), IsClosed F → (∀ᶠ j in atTop, ∀ s ∈ Set.Ico (0 : ℝ) 1, B j s ∈ F) →
        ∀ s ∈ Set.Ico (0 : ℝ) 1, B₀ s ∈ F := by
  obtain ⟨φ, hφ, g, hg⟩ := rat_limits hB
  exact ⟨φ, hφ, Blim g, Blim_mem_QP hB hφ hg, Blim_wpath hB hφ hg, L1d_tendsto hB hφ hg,
    fun F hF hev s hs => Blim_closed hB hφ hg hF hev hs⟩

end GaussianComparison.Cascade
