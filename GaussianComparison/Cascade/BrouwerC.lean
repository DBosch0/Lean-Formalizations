/-
Paper V, `thm:upper_brouwer` (c): the upper bound `𝔽_n(λ) ≤ 𝒮_{n,r}(λ) + err` under `hyp:Cjoint`.

As in the paper: the inner path follows `ρ` (`B_l = ρ_l`, `B_r = Q_R`), the outer velocity is the regularised minimiser
`A^η(B; B_end)` of `A ↦ 𝖳[A, B_end] + ℬ(A, B) + η|A|²` over `𝒦_A`, and `B_end` is a fixed point of the map
`B_end ↦ B̄` (Brouwer, `GaussianComparison/Brouwer/Fixed.lean`). The levels `0, …, r` are coordinates of the finite-dimensional
space `Lev r k = Fin (r+1) → ℝ^{k×k}`; the minimiser is continuous because its graph is closed and `𝒦_A` is compact.
The closing step uses only that `ℬ(A, ·)` is linear (the paper's concavity of `m_η` is not needed).
-/
import GaussianComparison.Cascade.Euler
import GaussianComparison.Topology.BrouwerConvex

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### The levels `0, …, r` as a finite-dimensional space -/

/-- Tuples `(A_0, …, A_r)`. -/
abbrev Lev (r k : ℕ) := Fin (r + 1) → KM k

/-- Extension by zero beyond `r`. -/
def embL : Lev r k →ₗ[ℝ] (ℕ → KM k) where
  toFun b l := if h : l < r + 1 then b ⟨l, h⟩ else 0
  map_add' a b := funext fun l => by
    simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := funext fun l => by
    simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Restriction to the levels `0, …, r`. -/
def resL (B : ℕ → KM k) : Lev r k := fun i => B i

lemma embL_le (b : Lev r k) {l : ℕ} (hl : l ≤ r) : embL b l = b ⟨l, by omega⟩ := dif_pos (by omega)

lemma embL_res (B : ℕ → KM k) : embL (resL (r := r) B) = trunc r B := funext fun l => by
  by_cases h : l ≤ r
  · rw [embL_le _ h, trunc_le h]; rfl
  · rw [trunc_gt (by omega)]; exact dif_neg (by omega)

lemma resL_emb (b : Lev r k) : resL (embL b) = b := funext fun i => embL_le b (Nat.lt_succ_iff.1 i.isLt)

lemma continuous_embL : Continuous (embL (r := r) (k := k)) := continuous_pi fun l => by
  by_cases h : l < r + 1
  · have : (fun b : Lev r k => embL b l) = fun b => b ⟨l, h⟩ := funext fun b => dif_pos h
    rw [this]; exact continuous_apply _
  · have : (fun b : Lev r k => embL b l) = fun _ => 0 := funext fun b => dif_neg h
    rw [this]; exact continuous_const

lemma continuous_resL : Continuous (resL (r := r) (k := k)) := continuous_pi fun i => continuous_apply _

lemma trunc_KB {QR : KM k} {B : ℕ → KM k} (hB : B ∈ KB r QR) : trunc r B ∈ KB r QR :=
  ⟨monoT_trunc hB.1, by rw [trunc_le le_rfl]; exact hB.2⟩

lemma trunc_KA {QL : KM k} {A : ℕ → KM k} (hA : A ∈ KA r QL) : trunc r A ∈ KA r QL :=
  ⟨monoT_trunc hA.1, by rw [trunc_le le_rfl]; exact hA.2⟩

lemma convex_KA (QL : KM k) : Convex ℝ (KA r QL) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul ha).add (hy.1.smul hb), ?_⟩
  have e : QL - (a • x + b • y) r = a • (QL - x r) + b • (QL - y r) := by
    rw [show b = 1 - a by linarith]
    simp only [Pi.add_apply, Pi.smul_apply]
    module
  rw [e]
  exact (hx.2.smul ha).add (hy.2.smul hb)

lemma convex_KB (QR : KM k) : Convex ℝ (KB r QR) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul ha).add (hy.1.smul hb), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, hx.2, hy.2, ← add_smul, hab, one_smul]

/-- `𝒦_A` and `𝒦_B` on the levels `0, …, r`. -/
def KAf (r : ℕ) (QL : KM k) : Set (Lev r k) := embL ⁻¹' KA r QL
def KBf (r : ℕ) (QR : KM k) : Set (Lev r k) := embL ⁻¹' KB r QR

lemma isClosed_monoTset : IsClosed {A : ℕ → KM k | MonoT r A} := by
  have := isClosed_monoT (k := k) (r := r) (f := fun s : State k => s.2.1) fun l =>
    (continuous_apply l).comp (continuous_fst.comp continuous_snd)
  have h2 : {A : ℕ → KM k | MonoT r A} = (fun A : ℕ → KM k => ((0 : ℝ), A, (0 : ℕ → KM k))) ⁻¹'
      {s : State k | MonoT r s.2.1} := rfl
  rw [h2]
  exact this.preimage (by fun_prop)

lemma isClosed_KA (QL : KM k) : IsClosed (KA r QL) := by
  have : IsClosed {A : ℕ → KM k | (QL - A r).PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage (f := fun A : ℕ → KM k => QL - A r)
      (continuous_const.sub (continuous_apply r))
  exact isClosed_monoTset.inter this

lemma isClosed_KB (QR : KM k) : IsClosed (KB r QR) :=
  isClosed_monoTset.inter (isClosed_eq (continuous_apply r) continuous_const)

lemma trunc_embL (b : Lev r k) : trunc r (embL b) = embL b := by
  rw [← embL_res, resL_emb]

lemma embL_entry {Q : KM k} {b : Lev r k} (hb : (embL b) ∈ KA r Q) (i : Fin (r + 1)) (a c : Fin k) :
    |b i a c| ≤ trace Q := by
  have := KA_entry hb i a c
  rwa [trunc_le (Nat.lt_succ_iff.1 i.isLt), embL_le b (Nat.lt_succ_iff.1 i.isLt)] at this

lemma isCompact_embPre {s : Set (ℕ → KM k)} (hs : IsClosed s) {Q : KM k} (hQ : 0 ≤ trace Q)
    (hb : ∀ b : Lev r k, embL b ∈ s → ∀ i a c, |b i a c| ≤ trace Q) : IsCompact (embL ⁻¹' s : Set (Lev r k)) := by
  refine Metric.isCompact_of_isClosed_isBounded (hs.preimage continuous_embL) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨trace Q, fun b hb' => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (x := b) hQ).2 fun i => (Matrix.norm_le_iff (A := b i) hQ).2 fun a c => ?_
  rw [Real.norm_eq_abs]; exact hb b hb' i a c

lemma isCompact_KAf {QL : KM k} (hQL : QL.PosSemidef) : IsCompact (KAf r QL) :=
  isCompact_embPre (isClosed_KA QL) hQL.trace_nonneg fun b hb => embL_entry hb

lemma KB_sub_KA {QR : KM k} {B : ℕ → KM k} (hB : B ∈ KB r QR) : B ∈ KA r QR :=
  ⟨hB.1, by rw [hB.2, sub_self]; exact PosSemidef.zero⟩

lemma isCompact_KBf {QR : KM k} (hQR : QR.PosSemidef) : IsCompact (KBf r QR) :=
  isCompact_embPre (isClosed_KB QR) hQR.trace_nonneg fun b hb => embL_entry (KB_sub_KA hb)

lemma convex_KAf (QL : KM k) : Convex ℝ (KAf r QL) := (convex_KA QL).linear_preimage embL
lemma convex_KBf (QR : KM k) : Convex ℝ (KBf r QR) := (convex_KB QR).linear_preimage embL

lemma zero_KA {QL : KM k} (hQL : QL.PosSemidef) : (0 : ℕ → KM k) ∈ KA r QL := ⟨monoT_zero, by simpa using hQL⟩

lemma resL_KAf {QL : KM k} {A : ℕ → KM k} (hA : A ∈ KA r QL) : resL (r := r) A ∈ KAf r QL := by
  show embL (resL (r := r) A) ∈ KA r QL; rw [embL_res]; exact trunc_KA hA

lemma resL_KBf {QR : KM k} {B : ℕ → KM k} (hB : B ∈ KB r QR) : resL (r := r) B ∈ KBf r QR := by
  show embL (resL (r := r) B) ∈ KB r QR; rw [embL_res]; exact trunc_KB hB

/-! ### The regularised objective and its minimiser -/

section Obj

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

/-- `|A|² = Σ_l ‖A_l‖_F²`. -/
def qn (A : Lev r k) : ℝ := ∑ i, ∑ a, ∑ b, A i a b ^ 2

lemma qn_nonneg (A : Lev r k) : 0 ≤ qn A := by unfold qn; positivity

lemma continuous_qn : Continuous (qn (r := r) (k := k)) := by
  unfold qn
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  exact (((continuous_apply i).matrix_elem a b)).pow 2

lemma qn_le {QL : KM k} {A : ℕ → KM k} (hA : A ∈ KA r QL) :
    qn (resL (r := r) A) ≤ (r + 1) * (k * k) * trace QL ^ 2 := by
  have hb : ∀ i a b, resL (r := r) A i a b ^ 2 ≤ trace QL ^ 2 := fun i a b => by
    have := embL_entry (resL_KAf hA) i a b
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc qn (resL (r := r) A) ≤ ∑ _i : Fin (r + 1), ∑ _a : Fin k, ∑ _b : Fin k, trace QL ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun a _ => sum_le_sum fun b _ => hb i a b
    _ = (r + 1) * (k * k) * trace QL ^ 2 := by simp [Finset.sum_const]; ring

/-- The objective `𝖳[A, B_end] + ℬ(A, B) + η|A|²`, with `y = (B, B_end)`. -/
def obj (S : Sys n p k) (r : ℕ) (QR : KM k) (η : ℝ) (A : Lev r k) (y : Lev r k × Lev r k) : ℝ :=
  S.T r (embL A) (embL y.2) + Bfun S.lam r QR (embL A) (embL y.1) + η * qn A

lemma continuous_frob' {X : Type*} [TopologicalSpace X] {f g : X → KM k} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => frob (f x) (g x) := by
  unfold frob
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ =>
    (hf.matrix_elem i a).mul (hg.matrix_elem i a)

lemma continuous_Bfun (lam : ℝ) (QR : KM k) :
    Continuous fun x : Lev r k × Lev r k => Bfun lam r QR (embL x.1) (embL x.2) := by
  show Continuous fun x : Lev r k × Lev r k => lam / 2 * (frob (embL x.1 r) QR -
    dl r * ∑ l ∈ range (r + 1), frob (embL x.1 l) (embL x.2 l))
  have h1 : ∀ l, Continuous fun x : Lev r k × Lev r k => embL x.1 l := fun l =>
    (continuous_apply l).comp (continuous_embL.comp continuous_fst)
  have h2 : ∀ l, Continuous fun x : Lev r k × Lev r k => embL x.2 l := fun l =>
    (continuous_apply l).comp (continuous_embL.comp continuous_snd)
  have hs : Continuous fun x : Lev r k × Lev r k => ∑ l ∈ range (r + 1), frob (embL x.1 l) (embL x.2 l) :=
    continuous_finsetSum _ fun l _ => continuous_frob' (h1 l) (h2 l)
  exact continuous_const.mul ((continuous_frob' (h1 r) continuous_const).sub (continuous_const.mul hs))

lemma T_contOn (h : S.Good QL QR SR) :
    ContinuousOn (fun x : Lev r k × Lev r k => S.T r (embL x.1) (embL x.2)) (KAf r QL ×ˢ KBf r QR) := by
  intro x hx
  have hc : Continuous fun y : Lev r k × Lev r k => ((1 : ℝ), embL y.1, embL y.2) :=
    continuous_const.prodMk ((continuous_embL.comp continuous_fst).prodMk (continuous_embL.comp continuous_snd))
  have hs := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := KAf r QL ×ˢ KBf r QR) (a := x))
  have hm : ∀ᶠ y in 𝓝[KAf r QL ×ˢ KBf r QR] x, IsState r ((1 : ℝ), embL y.1, embL y.2) :=
    eventually_nhdsWithin_of_forall fun y hy => ⟨⟨zero_le_one, le_rfl⟩, hy.1.1, hy.2.1⟩
  have := (h.casc_tendsto hs hm ⟨⟨zero_le_one, le_rfl⟩, hx.1.1, hx.2.1⟩).const_mul (-(S.lam * n)⁻¹)
  exact this

lemma obj_contOn (h : S.Good QL QR SR) (η : ℝ) :
    ContinuousOn (fun z : Lev r k × (Lev r k × Lev r k) => obj S r QR η z.1 z.2)
      (KAf r QL ×ˢ (KBf r QR ×ˢ KBf r QR)) := by
  have h1 : ContinuousOn (fun z : Lev r k × (Lev r k × Lev r k) => S.T r (embL z.1) (embL z.2.2))
      (KAf r QL ×ˢ (KBf r QR ×ˢ KBf r QR)) :=
    ContinuousOn.comp (g := fun x : Lev r k × Lev r k => S.T r (embL x.1) (embL x.2))
      (f := fun z : Lev r k × (Lev r k × Lev r k) => (z.1, z.2.2)) (T_contOn h)
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn fun z hz => ⟨hz.1, hz.2.2⟩
  have h2 : Continuous fun z : Lev r k × (Lev r k × Lev r k) => Bfun S.lam r QR (embL z.1) (embL z.2.1) :=
    Continuous.comp (g := fun x : Lev r k × Lev r k => Bfun S.lam r QR (embL x.1) (embL x.2))
      (f := fun z : Lev r k × (Lev r k × Lev r k) => (z.1, z.2.1)) (continuous_Bfun (r := r) S.lam QR)
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h3 : Continuous fun z : Lev r k × (Lev r k × Lev r k) => η * qn z.1 :=
    continuous_const.mul (continuous_qn.comp continuous_fst)
  have := (h1.add h2.continuousOn).add h3.continuousOn
  unfold obj
  exact this

lemma obj_contOn_A (h : S.Good QL QR SR) (η : ℝ) {y : Lev r k × Lev r k} (hy : y ∈ KBf r QR ×ˢ KBf r QR) :
    ContinuousOn (fun A => obj S r QR η A y) (KAf r QL) :=
  ContinuousOn.comp (g := fun z : Lev r k × (Lev r k × Lev r k) => obj S r QR η z.1 z.2)
    (f := fun A : Lev r k => (A, y)) (obj_contOn h η) (continuous_id.prodMk continuous_const).continuousOn
    fun A hA => ⟨hA, hy⟩

lemma obj_min_exists (h : S.Good QL QR SR) (η : ℝ) {y : Lev r k × Lev r k} (hy : y ∈ KBf r QR ×ˢ KBf r QR) :
    ∃ A ∈ KAf r QL, IsMinOn (fun A => obj S r QR η A y) (KAf r QL) A :=
  (isCompact_KAf h.hQL).exists_isMinOn ⟨_, resL_KAf (zero_KA h.hQL)⟩ (obj_contOn_A h η hy)

lemma Bfun_mid (lam : ℝ) (QR : KM k) (x x' : Lev r k) (B : ℕ → KM k) :
    Bfun lam r QR (embL ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x')) B =
      1 / 2 * Bfun lam r QR (embL x) B + 1 / 2 * Bfun lam r QR (embL x') B := by
  simp only [map_add, map_smul]
  unfold Bfun
  simp only [Pi.add_apply, Pi.smul_apply, frob_add_left, frob_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma qn_mid (x x' : Lev r k) :
    qn ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x') =
      1 / 2 * qn x + 1 / 2 * qn x' - 1 / 4 * ∑ i, ∑ a, ∑ b, (x i a b - x' i a b) ^ 2 := by
  have e : ∀ i a b, (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x') i a b) ^ 2 =
      1 / 2 * x i a b ^ 2 + 1 / 2 * x' i a b ^ 2 - 1 / 4 * (x i a b - x' i a b) ^ 2 := fun i a b => by
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  simp only [qn, e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Strict convexity: the minimiser is unique. -/
lemma obj_min_unique (h : S.Good QL QR SR) (hC : ∀ B ∈ KB r QR, ConvexOn ℝ (KA r QL) fun A => S.T r A B)
    {η : ℝ} (hη : 0 < η) {y : Lev r k × Lev r k} (hy : y ∈ KBf r QR ×ˢ KBf r QR) {x x' : Lev r k}
    (hx : x ∈ KAf r QL) (hx' : x' ∈ KAf r QL) (hmx : IsMinOn (fun A => obj S r QR η A y) (KAf r QL) x)
    (hmx' : IsMinOn (fun A => obj S r QR η A y) (KAf r QL) x') : x = x' := by
  by_contra hne
  set m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x' with hmdef
  have hm : m ∈ KAf r QL := convex_KAf QL hx hx' (by norm_num) (by norm_num) (by norm_num)
  have hT : S.T r (embL m) (embL y.2) ≤ 1 / 2 * S.T r (embL x) (embL y.2) + 1 / 2 * S.T r (embL x') (embL y.2) := by
    have := ((hC _ hy.2).comp_linearMap embL).2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa only [Function.comp, smul_eq_mul] using this
  have hB := Bfun_mid S.lam QR x x' (embL y.1)
  have hq := qn_mid x x'
  have hD : 0 < ∑ i, ∑ a, ∑ b, (x i a b - x' i a b) ^ 2 := by
    obtain ⟨i, a, b, hab⟩ : ∃ i a b, x i a b ≠ x' i a b := by
      by_contra hc
      push Not at hc
      exact hne (funext fun i => Matrix.ext fun a b => hc i a b)
    have hpos : 0 < (x i a b - x' i a b) ^ 2 := by
      have := sub_ne_zero.2 hab; positivity
    calc (0 : ℝ) < (x i a b - x' i a b) ^ 2 := hpos
      _ ≤ ∑ b', (x i a b' - x' i a b') ^ 2 := single_le_sum (f := fun b' => (x i a b' - x' i a b') ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ b)
      _ ≤ ∑ a', ∑ b', (x i a' b' - x' i a' b') ^ 2 := single_le_sum
          (f := fun a' => ∑ b', (x i a' b' - x' i a' b') ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a)
      _ ≤ _ := single_le_sum (f := fun i' => ∑ a', ∑ b', (x i' a' b' - x' i' a' b') ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  have h1 : obj S r QR η x y ≤ obj S r QR η m y := hmx hm
  have h2 : obj S r QR η x' y ≤ obj S r QR η m y := hmx' hm
  unfold obj at h1 h2
  rw [hB, hq] at h1 h2
  have := mul_pos hη hD
  nlinarith

open Classical in
/-- The regularised minimiser `A^η(B; B_end)`. -/
def amin (S : Sys n p k) (r : ℕ) (QL QR : KM k) (η : ℝ) (y : Lev r k × Lev r k) : Lev r k :=
  if hy : ∃ A ∈ KAf r QL, IsMinOn (fun A => obj S r QR η A y) (KAf r QL) A then hy.choose else 0

lemma amin_spec (h : S.Good QL QR SR) (η : ℝ) {y : Lev r k × Lev r k} (hy : y ∈ KBf r QR ×ˢ KBf r QR) :
    amin S r QL QR η y ∈ KAf r QL ∧ IsMinOn (fun A => obj S r QR η A y) (KAf r QL) (amin S r QL QR η y) := by
  have hex := obj_min_exists h η hy
  unfold amin
  rw [dif_pos hex]
  exact hex.choose_spec

/-- The minimiser is continuous: its graph is closed and `𝒦_A` is compact. -/
lemma amin_contOn (h : S.Good QL QR SR) (hC : ∀ B ∈ KB r QR, ConvexOn ℝ (KA r QL) fun A => S.T r A B)
    {η : ℝ} (hη : 0 < η) : ContinuousOn (amin S r QL QR η) (KBf r QR ×ˢ KBf r QR) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : CompactSpace (KAf r QL) := isCompact_iff_compactSpace.1 (isCompact_KAf h.hQL)
  let g : (KBf r QR ×ˢ KBf r QR : Set (Lev r k × Lev r k)) → KAf r QL := fun y => ⟨_, (amin_spec h η y.2).1⟩
  have hgraph : Function.graph g = ⋂ A' ∈ KAf r QL,
      {q : (KBf r QR ×ˢ KBf r QR : Set (Lev r k × Lev r k)) × KAf r QL |
        obj S r QR η q.2.1 q.1.1 ≤ obj S r QR η A' q.1.1} := by
    refine Set.ext fun q => ?_
    show g q.1 = q.2 ↔ _
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro hq A' hA'
      rw [← hq]
      exact (amin_spec h η q.1.2).2 hA'
    · intro hq
      exact Subtype.ext (obj_min_unique h hC hη q.1.2 (amin_spec h η q.1.2).1 q.2.2 (amin_spec h η q.1.2).2
        fun A' hA' => hq A' hA')
  have hg : Continuous g := by
    refine continuous_of_isClosed_graph ?_
    rw [hgraph]
    refine isClosed_biInter fun A' hA' => isClosed_le ?_ ?_
    · exact ContinuousOn.comp_continuous (g := fun z : Lev r k × (Lev r k × Lev r k) => obj S r QR η z.1 z.2)
        (f := fun q : (KBf r QR ×ˢ KBf r QR : Set (Lev r k × Lev r k)) × KAf r QL => ((q.2 : Lev r k),
          (q.1 : Lev r k × Lev r k))) (obj_contOn h η) ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp continuous_fst)) fun q => ⟨q.2.2, q.1.2⟩
    · exact ContinuousOn.comp_continuous (g := fun z : Lev r k × (Lev r k × Lev r k) => obj S r QR η z.1 z.2)
        (f := fun q : (KBf r QR ×ˢ KBf r QR : Set (Lev r k × Lev r k)) × KAf r QL => (A',
          (q.1 : Lev r k × Lev r k))) (obj_contOn h η) (continuous_const.prodMk
        (continuous_subtypeVal.comp continuous_fst)) fun q => ⟨hA', q.1.2⟩
  exact continuous_subtypeVal.comp hg

end Obj

/-! ### The Euler scheme with a state-dependent outer velocity -/

section Core'

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} {VA VB : State k → ℕ → KM k} {N : ℕ} {MA MB ε : ℝ}

/-- `euler_core` without the assumption that one velocity is constant: `𝔽_n` is within `λε tr Q_R + (λ/2)X` of
`𝖳[Ā, B̄] + N⁻¹ Σ_j ℬ(A^{(j)}, B^{(j)})`. -/
theorem euler_core' (h : S.Good QL QR SR) (hr : 1 ≤ r) (hN : 0 < N) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hVA : VelOK r VA MA) (hVB : VelOK r VB MB) (hVBr : ∀ s, IsState r s → VB s r = QR) {X : ℝ}
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, dl r * ∑ l ∈ range (r + 1),
      |S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤ X) :
    |S.FF - (S.T r (∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j)
        (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j) +
      (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR (eVA VA VB (eps0 r ε) N j) (eVB VA VB (eps0 r ε) N j))| ≤
      S.lam * ε * trace QR + S.lam / 2 * X := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he := eps0_mono (k := k) (r := r) hε
  have hst : ∀ i ∈ range N, IsState r (eSt VA VB (eps0 r ε) N i) := fun i hi =>
    eSt_state hN hVA hVB he (Finset.mem_range.1 hi).le
  have hAm : MonoT r (∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j) :=
    monoT_sum _ fun j hj => (hVA.mono _ (hst j hj)).smul (inv_nonneg.2 hN'.le)
  have hBm : MonoT r (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j) :=
    monoT_sum _ fun j hj => (hVB.mono _ (hst j hj)).smul (inv_nonneg.2 hN'.le)
  have key := euler_sumrule h hr hN hVA hVB hVBr he
  have hb := lem_sumrule_b h hr hAm hBm he
  have hf := frob_eps0 (r := r) hε h.hQR
  set I := ∫ t in (0 : ℝ)..1, dl r * ∑ l ∈ range (r + 1),
    S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l
  have hI : |I| ≤ X := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := X)
      (f := fun t => dl r * ∑ l ∈ range (r + 1),
        S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l)
      fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dl_pos r)]
        exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (dl_pos r).le).trans
          (hX t ⟨ht.1.le, ht.2⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at this
    exact this
  rw [add_comm (eps0 r ε)] at key
  have hl := h.hlam
  rw [abs_le] at hI ⊢
  constructor <;> nlinarith [hb.1.1, hb.1.2, hb.2.1, hb.2.2, hI.1, hI.2]

end Core'

section FollowGen

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} {ε om : ℝ}

/-- Following `ρ` with `B`, for *any* admissible outer velocity field `VA`: one step size `N` works for all of them. -/
theorem follow_R_gen (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om) {κ : ℝ} (hκ : 0 < κ) :
    ∃ N, 0 < N ∧ ∀ VA : State k → ℕ → KM k, VelOK r VA (trace QL) →
      (∀ s, IsState r s → (QL - VA s r).PosSemidef) →
      |S.FF - (S.T r (∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA (fun s => Brho S r QR s) (eps0 r ε) N j)
          (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA (fun s => Brho S r QR s) (eps0 r ε) N j) +
        (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR (eVA VA (fun s => Brho S r QR s) (eps0 r ε) N j)
          (eVB VA (fun s => Brho S r QR s) (eps0 r ε) N j))| ≤ errB n p r QL QR S.lam ε om + κ := by
  have hQL := h.hQL
  have hQR := h.hQR
  have hl := h.hlam
  set VB : State k → ℕ → KM k := fun s => Brho S r QR s with hVBdef
  have hVB : VelOK r VB (trace QR) := ⟨fun s hs => (Brho_KB h hr hs).1, fun s hs l i j => by
    have := KB_entry (Brho_KB h hr hs) l i j
    by_cases hlr : l ≤ r
    · rwa [trunc_le hlr] at this
    · simp only [hVBdef, Brho, if_neg (show ¬ l < r by omega), if_neg (show l ≠ r by omega), Matrix.zero_apply,
        abs_zero]; exact hQR.trace_nonneg⟩
  have hVBr : ∀ s, IsState r s → VB s r = QR := fun s _ => Brho_r s
  set M := 2 + 2 * trace QL + 2 * trace QR
  set κ₀ := κ / (S.lam * (k * k) * trace QL + 1) with hκ₀def
  have hden : 0 < S.lam * (k * k) * trace QL + 1 := by
    have := hQL.trace_nonneg; positivity
  have hκ₀ : 0 < κ₀ := div_pos hκ hden
  have hu : ∀ l ≤ r, ∃ δ > 0, ∀ δ' ∈ Set.Ioc 0 δ, ∀ x ∈ boxS r M, ∀ y ∈ boxS r M, SClose δ' x y →
      ∀ i j, |S.rho r x l i j - S.rho r y l i j| ≤ κ₀ := fun l hl => by
    obtain ⟨δ, hδ, H⟩ := unif_cont_state (isCompact_boxS (k := k) (r := r) M)
      ((lem_cascade_iv h hr hl).1.mono fun x hx => hx.1) hκ₀
    exact ⟨δ, hδ, fun δ' hδ' x hx y hy hxy => H x hx y hy (hxy.mono hδ'.2)⟩
  obtain ⟨δ₀, hδ₀, hU⟩ := exists_pos_le_all r hu
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + trace QL + trace QR) / δ₀)
  have hN0 : 0 < N := by
    have : 0 < (1 + trace QL + trace QR) / δ₀ := by have := hQL.trace_nonneg; have := hQR.trace_nonneg; positivity
    exact_mod_cast this.trans hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNδ : (N : ℝ)⁻¹ * (1 + trace QL + trace QR) ≤ δ₀ := by
    rw [div_lt_iff₀ hδ₀] at hN
    rw [inv_mul_le_iff₀ hN']; linarith
  refine ⟨N, hN0, fun VA hVA hVAr => ?_⟩
  set X := trace QL * (√(om + thetaP n p r QR S.lam ε) + dl r * trace QR) + (k * k) * (2 * trace QL) * κ₀
  have hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, dl r * ∑ l ∈ range (r + 1),
      |S.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤ X := by
    intro t ht
    obtain ⟨hcl, hbs, hbj⟩ := euler_close hN0 hε hVA hVB hQL.trace_nonneg hQR.trace_nonneg ht
    set s := ePath VA VB (eps0 r ε) N t
    set sj := eSt VA VB (eps0 r ε) N ⌊t * N⌋₊
    have hs : IsState r s := hbs.1
    have hsj : IsState r sj := hbj.1
    have hSE := ePath_SEps hN0 hε hQL hVA hVB hVAr hVBr ht
    obtain ⟨o1, -, -, o4⟩ := lem_onesided h hr hs
    have hth := lem_skew_vanish_theta h hε hSE
    have hW' : S.W r s ≤ om + thetaP n p r QR S.lam ε := by linarith [hth.2, hW _ hSE]
    have hℓ := (lem_cascade_iii h hr hs).2.2
    have hAK : VA sj ∈ KA r QL := ⟨hVA.mono _ hsj, hVAr _ hsj⟩
    have h4 := o4 (VA sj) hAK (Brho S r QR s) (fun l hl => Brho_lt s hl) (Brho_r s)
    have hlev : ∀ l ∈ range (r + 1), |S.Rem r s (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤
        |S.Rem r s (VA sj) (Brho S r QR s) l| + (k * k) * (2 * trace QL) * κ₀ := fun l hl => by
      have hlr : l ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have e : S.Rem r s (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l =
          S.Rem r s (VA sj) (Brho S r QR s) l + frob (S.ell r s l - VA sj l) (Brho S r QR s l - Brho S r QR sj l) := by
        rw [o1 _ _ l hlr, o1 _ _ l hlr]
        show S.cl r s l + frob (S.ell r s l - VA sj l) (S.rho r s l - Brho S r QR sj l) = _
        simp only [frob_sub_right]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl (frob_entry_le (fun a b => ?_) fun a b => ?_))
      · rw [Matrix.sub_apply]
        have h1 := KA_entry hℓ l a b
        have h2 := KA_entry hAK l a b
        rw [trunc_le hlr] at h1 h2
        linarith [abs_sub (S.ell r s l a b) (VA sj l a b)]
      · rcases hlr.lt_or_eq with h1 | h1
        · rw [Brho_lt s h1, Brho_lt sj h1]; exact hU l hlr _ hbs _ hbj (hcl.mono hNδ) a b
        · subst h1; rw [Brho_r, Brho_r, sub_self, Matrix.zero_apply, abs_zero]; exact hκ₀.le
    calc dl r * ∑ l ∈ range (r + 1), |S.Rem r s (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l|
        ≤ dl r * ∑ l ∈ range (r + 1), (|S.Rem r s (VA sj) (Brho S r QR s) l| + (k * k) * (2 * trace QL) * κ₀) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlev) (dl_pos r).le
      _ = dl r * ∑ l ∈ range (r + 1), |S.Rem r s (VA sj) (Brho S r QR s) l| + (k * k) * (2 * trace QL) * κ₀ := by
          rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            dl_mul_succ, one_mul]
      _ ≤ X := add_le_add (h4.trans (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hW') le_rfl)
            hQL.trace_nonneg)) le_rfl
  have core := euler_core' h hr hN0 hε hVA hVB hVBr hX
  refine core.trans ?_
  have hk : S.lam / 2 * ((k * k) * (2 * trace QL) * κ₀) ≤ κ := by
    rw [hκ₀def]
    have : S.lam / 2 * ((k * k) * (2 * trace QL) * (κ / (S.lam * (k * k) * trace QL + 1))) =
        κ * (S.lam * (k * k) * trace QL / (S.lam * (k * k) * trace QL + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right hκ.le ((div_le_one hden).2 (by linarith))
  unfold errB
  nlinarith

end FollowGen

/-! ### The fixed point and the closing step -/

section Final

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} {ε om : ℝ}

/-- The outer velocity of the scheme, `A^η(ρ(s); B_end)`. -/
def VAE (S : Sys n p k) (r : ℕ) (QL QR : KM k) (η : ℝ) (E : Lev r k) : State k → ℕ → KM k :=
  fun s => embL (amin S r QL QR η (resL (Brho S r QR s), E))

lemma KB_const {QR : KM k} (hQR : QR.PosSemidef) : (fun _ => QR : ℕ → KM k) ∈ KB r QR :=
  ⟨⟨hQR, fun l _ => by simpa using Matrix.PosSemidef.zero⟩, rfl⟩

lemma Brho_contOn (h : S.Good QL QR SR) (hr : 1 ≤ r) :
    ContinuousOn (fun s : State k => Brho S r QR s) {s | IsState r s} := continuousOn_pi.2 fun l => by
  by_cases h1 : l < r
  · exact (lem_cascade_iv h hr h1.le).1.congr fun s _ => Brho_lt s h1
  · have : (fun s : State k => Brho S r QR s l) = fun _ => if l = r then QR else 0 :=
      funext fun s => by simp [Brho, h1]
    rw [this]; exact continuousOn_const

lemma Brho_ok (h : S.Good QL QR SR) (hr : 1 ≤ r) : VelOK r (fun s => Brho S r QR s) (trace QR) :=
  ⟨fun s hs => (Brho_KB h hr hs).1, fun s hs l i j => by
    have := KB_entry (Brho_KB h hr hs) l i j
    by_cases hlr : l ≤ r
    · rwa [trunc_le hlr] at this
    · simp only [Brho, if_neg (show ¬ l < r by omega), if_neg (show l ≠ r by omega), Matrix.zero_apply,
        abs_zero]; exact h.hQR.trace_nonneg⟩

lemma resL_Brho (h : S.Good QL QR SR) (hr : 1 ≤ r) {s : State k} (hs : IsState r s) :
    resL (r := r) (Brho S r QR s) ∈ KBf r QR := resL_KBf (Brho_KB h hr hs)

lemma VAE_KA (h : S.Good QL QR SR) (hr : 1 ≤ r) (η : ℝ) {E : Lev r k} (hE : E ∈ KBf r QR) {s : State k}
    (hs : IsState r s) : VAE S r QL QR η E s ∈ KA r QL :=
  (amin_spec h η ⟨resL_Brho h hr hs, hE⟩).1

lemma VAE_ok (h : S.Good QL QR SR) (hr : 1 ≤ r) (η : ℝ) {E : Lev r k} (hE : E ∈ KBf r QR) :
    VelOK r (VAE S r QL QR η E) (trace QL) :=
  ⟨fun s hs => (VAE_KA h hr η hE hs).1, fun s hs l i j => by
    have := KA_entry (VAE_KA h hr η hE hs) l i j
    rwa [show trunc r (VAE S r QL QR η E s) = VAE S r QL QR η E s from trunc_embL _] at this⟩

lemma node_contOn (h : S.Good QL QR SR) (hr : 1 ≤ r)
    (hC : ∀ B ∈ KB r QR, ConvexOn ℝ (KA r QL) fun A => S.T r A B) {η : ℝ} (hη : 0 < η)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) : ∀ j ≤ N,
    ContinuousOn (fun E => eNode (VAE S r QL QR η E) (fun s => Brho S r QR s) (eps0 r ε) N j) (KBf r QR) := by
  intro j
  induction j with
  | zero => intro _; exact continuousOn_const
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    have hst : ∀ E ∈ KBf r QR, IsState r (eSt (VAE S r QL QR η E) (fun s => Brho S r QR s) (eps0 r ε) N j) :=
      fun E hE => eSt_state hN (VAE_ok h hr η hE) (Brho_ok h hr) (eps0_mono hε) (by omega)
    have hstc : ContinuousOn (fun E => eSt (VAE S r QL QR η E) (fun s => Brho S r QR s) (eps0 r ε) N j)
        (KBf r QR) := continuousOn_const.prodMk ihj
    have hB : ContinuousOn (fun E => Brho S r QR (eSt (VAE S r QL QR η E) (fun s => Brho S r QR s) (eps0 r ε) N j))
        (KBf r QR) := (Brho_contOn h hr).comp hstc hst
    have hA : ContinuousOn (fun E => VAE S r QL QR η E
        (eSt (VAE S r QL QR η E) (fun s => Brho S r QR s) (eps0 r ε) N j)) (KBf r QR) :=
      continuous_embL.comp_continuousOn (ContinuousOn.comp (g := amin S r QL QR η)
        (f := fun E => (resL (r := r) (Brho S r QR (eSt (VAE S r QL QR η E) (fun s => Brho S r QR s) (eps0 r ε) N j)), E))
        (amin_contOn h hC hη) (((continuous_resL (r := r)).comp_continuousOn hB).prodMk continuousOn_id)
        fun E hE => ⟨resL_Brho h hr (hst E hE), hE⟩)
    have hfin := (ihj.fst.add (hA.const_smul ((N : ℝ)⁻¹))).prodMk (ihj.snd.add (hB.const_smul ((N : ℝ)⁻¹)))
    exact hfin

/-- The map `B_end ↦ B̄`, on the levels `0, …, r`. -/
def PhiE (S : Sys n p k) (r : ℕ) (QL QR : KM k) (η ε : ℝ) (N : ℕ) (E : Lev r k) : Lev r k :=
  resL (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB (VAE S r QL QR η E) (fun s => Brho S r QR s) (eps0 r ε) N j)

lemma Bbar_KB (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N)
    {VA : State k → ℕ → KM k} {MA : ℝ} (hVA : VelOK r VA MA) :
    ∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA (fun s => Brho S r QR s) (eps0 r ε) N j ∈ KB r QR := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he := eps0_mono (k := k) (r := r) hε
  have hVB := Brho_ok h hr
  refine ⟨monoT_sum _ fun j hj => (hVB.mono _ (eSt_state hN hVA hVB he (Finset.mem_range.1 hj).le)).smul
      (inv_nonneg.2 hN'.le), ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_congr rfl fun j hj => by
      rw [show eVB VA (fun s => Brho S r QR s) (eps0 r ε) N j r = QR from Brho_r _],
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN'.ne', one_smul]

lemma PhiE_contOn (h : S.Good QL QR SR) (hr : 1 ≤ r)
    (hC : ∀ B ∈ KB r QR, ConvexOn ℝ (KA r QL) fun A => S.T r A B) {η : ℝ} (hη : 0 < η)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) : ContinuousOn (PhiE S r QL QR η ε N) (KBf r QR) := by
  have hB : ∀ j ∈ range N, ContinuousOn (fun E => (N : ℝ)⁻¹ •
      Brho S r QR (eSt (VAE S r QL QR η E) (fun s => Brho S r QR s) (eps0 r ε) N j)) (KBf r QR) := fun j hj => by
    have ihj := node_contOn h hr hC hη hε hN j (Finset.mem_range.1 hj).le
    exact ((Brho_contOn h hr).comp (continuousOn_const.prodMk ihj) fun E hE =>
      eSt_state hN (VAE_ok h hr η hE) (Brho_ok h hr) (eps0_mono hε) (Finset.mem_range.1 hj).le).const_smul
        ((N : ℝ)⁻¹)
  exact continuous_resL.comp_continuousOn (continuousOn_finsetSum _ hB)

lemma PhiE_maps (h : S.Good QL QR SR) (hr : 1 ≤ r) (η : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) :
    Set.MapsTo (PhiE S r QL QR η ε N) (KBf r QR) (KBf r QR) := fun E hE =>
  resL_KBf (Bbar_KB h hr hε hN (VAE_ok h hr η hE))

/-- **`thm:upper_brouwer` (c)**, with `hyp:Cjoint` written out. -/
theorem upper_brouwer_c (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om)
    (hC : ∀ B ∈ KB r QR, ConvexOn ℝ (KA r QL) fun A => S.T r A B) :
    S.FF ≤ S.Snr r QL QR + errB n p r QL QR S.lam ε om := by
  obtain ⟨C, hCb⟩ := h.P_bdd (r := r)
  have hQL := h.hQL
  set Cq := ((r : ℝ) + 1) * (k * k) * trace QL ^ 2 with hCqdef
  have hCq : 0 ≤ Cq := by positivity
  have hbdd : BddAbove ((fun B => sInf ((fun A => S.P r QR A B) '' KA r QL)) '' KB r QR) :=
    ⟨C, by
      rintro _ ⟨B, hB, rfl⟩
      exact (csInf_le (s := (fun A => S.P r QR A B) '' KA r QL) ⟨-C, by rintro _ ⟨A, hA, rfl⟩; exact neg_le_of_abs_le (hCb A hA B hB)⟩
        ⟨0, zero_KA hQL, rfl⟩).trans (le_of_abs_le (hCb 0 (zero_KA hQL) B hB))⟩
  have key : ∀ η > 0, ∀ κ > 0, S.FF ≤ S.Snr r QL QR + errB n p r QL QR S.lam ε om + (η * Cq + κ) := by
    intro η hη κ hκ
    obtain ⟨N, hN, hfol⟩ := follow_R_gen h hr hε hW hκ
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨E, hE, hfix⟩ := GaussianComparison.Brouwer.brouwer_convex (isCompact_KBf h.hQR) (convex_KBf QR)
      ⟨_, resL_KBf (KB_const (r := r) h.hQR)⟩ (PhiE_contOn h hr hC hη hε hN) (PhiE_maps h hr η hε hN)
    set VA := VAE S r QL QR η E with hVAdef
    set VB : State k → ℕ → KM k := fun s => Brho S r QR s with hVBdef
    have hVA := VAE_ok h hr η hE
    have core := hfol VA hVA (fun s hs => (VAE_KA h hr η hE hs).2)
    set Bb := ∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j with hBbdef
    set Ab := ∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j with hAbdef
    have hBb : Bb ∈ KB r QR := Bbar_KB h hr hε hN hVA
    have hEB : embL E = trunc r Bb := by
      rw [← embL_res]
      exact congrArg embL hfix.symm
    have hTE : ∀ A, S.T r A Bb = S.T r A (embL E) := fun A => by
      rw [hEB]; exact S.F_congr (r := r) (fun l _ => rfl) (fun l hl => (trunc_le hl).symm)
    have hst : ∀ j ∈ range N, IsState r (eSt VA VB (eps0 r ε) N j) := fun j hj =>
      eSt_state hN hVA (Brho_ok h hr) (eps0_mono hε) (Finset.mem_range.1 hj).le
    have hAj : ∀ j ∈ range N, eVA VA VB (eps0 r ε) N j ∈ KA r QL := fun j hj => VAE_KA h hr η hE (hst j hj)
    have hJ : S.T r Ab (embL E) ≤ (N : ℝ)⁻¹ * ∑ j ∈ range N, S.T r (eVA VA VB (eps0 r ε) N j) (embL E) := by
      have := (hC _ hE).map_sum_le (t := range N) (w := fun _ => (N : ℝ)⁻¹)
        (p := fun j => eVA VA VB (eps0 r ε) N j) (fun _ _ => inv_nonneg.2 hN'.le)
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN'.ne']) hAj
      rw [Finset.mul_sum]
      simpa only [smul_eq_mul] using this
    have hstep : ∀ A' ∈ KA r QL, ∀ j ∈ range N,
        S.T r (eVA VA VB (eps0 r ε) N j) (embL E) + Bfun S.lam r QR (eVA VA VB (eps0 r ε) N j)
          (eVB VA VB (eps0 r ε) N j) ≤
        S.T r A' (embL E) + Bfun S.lam r QR A' (eVB VA VB (eps0 r ε) N j) + η * Cq := by
      intro A' hA' j hj
      have hy : ((resL (r := r) (Brho S r QR (eSt VA VB (eps0 r ε) N j)), E) : Lev r k × Lev r k) ∈
          KBf r QR ×ˢ KBf r QR := ⟨resL_Brho h hr (hst j hj), hE⟩
      have hmin : obj S r QR η (amin S r QL QR η (resL (Brho S r QR (eSt VA VB (eps0 r ε) N j)), E))
            (resL (Brho S r QR (eSt VA VB (eps0 r ε) N j)), E) ≤
          obj S r QR η (resL A') (resL (Brho S r QR (eSt VA VB (eps0 r ε) N j)), E) :=
        (amin_spec h η hy).2 (resL_KAf hA')
      unfold obj at hmin
      simp only [embL_res] at hmin
      have hT' : S.T r (trunc r A') (embL E) = S.T r A' (embL E) :=
        S.F_congr (r := r) (fun l hl => trunc_le hl) (fun _ _ => rfl)
      have hB1 := Bfun_congr (r := r) S.lam QR
        (A := embL (amin S r QL QR η (resL (Brho S r QR (eSt VA VB (eps0 r ε) N j)), E)))
        (A' := embL (amin S r QL QR η (resL (Brho S r QR (eSt VA VB (eps0 r ε) N j)), E)))
        (B := trunc r (Brho S r QR (eSt VA VB (eps0 r ε) N j))) (B' := Brho S r QR (eSt VA VB (eps0 r ε) N j))
        (fun _ _ => rfl) (fun l hl => trunc_le hl)
      have hB2 := Bfun_congr (r := r) S.lam QR (A := trunc r A') (A' := A')
        (B := trunc r (Brho S r QR (eSt VA VB (eps0 r ε) N j))) (B' := Brho S r QR (eSt VA VB (eps0 r ε) N j))
        (fun l hl => trunc_le hl) (fun l hl => trunc_le hl)
      have hq := mul_le_mul_of_nonneg_left (qn_le (r := r) hA') hη.le
      rw [← hCqdef] at hq
      have hq0 := mul_nonneg hη.le (qn_nonneg (amin S r QL QR η (resL (Brho S r QR (eSt VA VB (eps0 r ε) N j)), E)))
      show S.T r (embL (amin S r QL QR η (resL (Brho S r QR (eSt VA VB (eps0 r ε) N j)), E))) (embL E) +
          Bfun S.lam r QR (embL (amin S r QL QR η (resL (Brho S r QR (eSt VA VB (eps0 r ε) N j)), E)))
            (Brho S r QR (eSt VA VB (eps0 r ε) N j)) ≤ _
      have e2 : eVB VA VB (eps0 r ε) N j = Brho S r QR (eSt VA VB (eps0 r ε) N j) := rfl
      rw [e2, ← hB1]
      rw [hT', hB2] at hmin
      linarith
    have hfinal : ∀ A' ∈ KA r QL, S.FF - (η * Cq + κ) - errB n p r QL QR S.lam ε om ≤ S.P r QR A' Bb := by
      intro A' hA'
      have hsum := Finset.sum_le_sum fun j hj => hstep A' hA' j hj
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
      have hBs := Bfun_sum_right (r := r) hN S.lam QR A' (fun j => eVB VA VB (eps0 r ε) N j)
      have hcore := (abs_le.1 core).2
      rw [hTE] at hcore
      have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN'.le)
      have h2 : (N : ℝ)⁻¹ * ((N : ℝ) * S.T r A' (embL E) + ∑ j ∈ range N, Bfun S.lam r QR A'
          (eVB VA VB (eps0 r ε) N j) + (N : ℝ) * (η * Cq)) = S.T r A' (embL E) +
          (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR A' (eVB VA VB (eps0 r ε) N j) + η * Cq := by
        field_simp
      rw [h2, mul_add] at h1
      unfold Sys.P
      rw [hTE A', hBs]
      linarith
    have hle : S.FF - (η * Cq + κ) - errB n p r QL QR S.lam ε om ≤ sInf ((fun A => S.P r QR A Bb) '' KA r QL) :=
      le_csInf ⟨_, ⟨0, zero_KA hQL, rfl⟩⟩ (by rintro _ ⟨A', hA', rfl⟩; exact hfinal A' hA')
    have := le_csSup hbdd ⟨Bb, hBb, rfl⟩
    unfold Sys.Snr
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hc1 : 0 < δ / 2 / (Cq + 1) := by positivity
  have h1 := key _ hc1 (δ / 2) (by positivity)
  have h2 : δ / 2 / (Cq + 1) * Cq ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith

end Final

end GaussianComparison.Cascade
