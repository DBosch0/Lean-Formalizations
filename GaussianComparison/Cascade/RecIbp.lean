/-
Paper V: integration by parts along a cascade in the recursive form (tools for `sec:interp`; no claim of the paper).

`IbpDir μ g v` says that `∫ g f dμ = ∫ ∂_v f dμ`; for a standard Gaussian vector, `g` is a coordinate and `v` the
corresponding basis vector (`ibpDir_gauss`). The density of the pair (branch, `s`) is `exp(H − δ Σ_{i=0}^r X_i)`
(`lgW_sub`, summation by parts), and `X_i` has derivative `Ẽ[⟨∂H⟩ | 𝒢_i]` in a mark of depth `j ≤ i`. Hence, for a bounded
observable `u` and a mark of depth `j`,

  `Ẽ[g(ω_j)⟨u⟩] = Ẽ⟨∂u + u ∂H⟩ − δ Σ_{i=j}^r E⟨u(x¹) ∂H(x²)⟩_i`      (`ibp_tlt`),

and the same holds given `𝒢_a`, `a < j` (`ibp_dcond`). No truncation of the tree is needed. Everything here is proved.
-/
import GaussianComparison.Cascade.RecDer
import GaussianComparison.Limit.HierRec

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {M S : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] {r : ℕ} {P : ℕ → Measure M}

lemma hasDerivAt_recentre {f : ℝ → ℝ} {f' s : ℝ} (h : HasDerivAt f f' 0) : HasDerivAt (fun s' => f (s' - s)) f' s := by
  have h3 : HasDerivAt (fun s' : ℝ => s' - s) 1 s := (hasDerivAt_id s).sub_const s
  have h1 : HasDerivAt f f' (s - s) := by rw [sub_self]; exact h
  have := HasDerivAt.comp (h₂ := f) (h := fun s' : ℝ => s' - s) s h1 h3
  simpa only [mul_one, Function.comp_def] using this

/-- Gaussian integration by parts in the direction `v`, for the linear functional `g`. -/
structure IbpDir (μ : Measure M) (g : M → ℝ) (v : M) : Prop where
  cont : Continuous g
  le : ∀ z, |g z| ≤ ‖z‖
  ibp : ∀ f f' : M → ℝ, (∀ z, HasDerivAt (fun s : ℝ => f (z + s • v)) (f' z) 0) →
    Integrable (fun z => g z * f z) μ → Integrable f' μ → Integrable f μ → ∫ z, g z * f z ∂μ = ∫ z, f' z ∂μ

/-- Coordinates of a standard Gaussian vector. -/
lemma ibpDir_gauss {E : Type*} [Fintype E] [DecidableEq E] (e : E) :
    IbpDir (gaussV (E := E) 1) (fun z => z e) (Pi.single e (1 : ℝ)) where
  cont := continuous_apply e
  le z := norm_le_pi_norm z e
  ibp f f' hd h1 h2 h3 := by
    refine GaussianComparison.Limit.pi_update_ibp e (fun x s => ?_) h1 h2 h3
    have h := hd (Function.update x e s)
    have h' : HasDerivAt (fun s' : ℝ => f (Function.update x e s + (s' - s) • Pi.single e (1 : ℝ)))
        (f' (Function.update x e s)) s := by
      set x' := Function.update x e s
      exact hasDerivAt_recentre (f := fun s' : ℝ => f (x' + s' • Pi.single e (1 : ℝ))) h
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s' => ?_)
    dsimp only
    congr 1; funext i
    by_cases hi : i = e
    · subst hi; simp
    · simp [hi]

/-- The branch with the mark of depth `j` moved by `s v`. -/
def sh (j : Fin (r + 1)) (v : M) (s : ℝ) (ω : Branch M r) : Branch M r := Function.update ω j (ω j + s • v)

lemma sh_zero (j : Fin (r + 1)) (v : M) (ω : Branch M r) : sh j v 0 ω = ω := by simp [sh]

lemma sh_sh (j : Fin (r + 1)) (v : M) (s s' : ℝ) (ω : Branch M r) : sh j v s (sh j v s' ω) = sh j v (s' + s) ω := by
  simp [sh, add_smul, add_assoc]

lemma sum_sh_sub (j : Fin (r + 1)) (v : M) (s : ℝ) (ω : Branch M r) :
    ∑ i, ‖sh j v s ω i - ω i‖ = |s| * ‖v‖ := by
  rw [Finset.sum_eq_single j]
  · simp [sh, norm_smul]
  · intro i _ hi; simp [sh, hi]
  · simp

lemma sum_sh_le (j : Fin (r + 1)) (v : M) (s : ℝ) (ω : Branch M r) :
    ∑ i, ‖sh j v s ω i‖ ≤ ∑ i, ‖ω i‖ + |s| * ‖v‖ := by
  rw [← sum_sh_sub j v s ω, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    have := norm_add_le (ω i) (sh j v s ω i - ω i)
    rwa [add_sub_cancel] at this

lemma measurable_sh (j : Fin (r + 1)) (v : M) (s : ℝ) : Measurable (sh (r := r) j v s) := by
  have h : Continuous (sh (r := r) j v s) := continuous_id.update j ((continuous_apply j).add continuous_const)
  exact h.measurable

/-- `u'` is the derivative of `u` when the mark of depth `j` moves in the direction `v`. -/
def DirD (j : Fin (r + 1)) (v : M) (u u' : Branch M r × S → ℝ) : Prop :=
  ∀ ω x, HasDerivAt (fun s => u (sh j v s ω, x)) (u' (ω, x)) 0

lemma DirD.at {j : Fin (r + 1)} {v : M} {u u' : Branch M r × S → ℝ} (h : DirD j v u u') (ω : Branch M r) (x : S) (s : ℝ) :
    HasDerivAt (fun s => u (sh j v s ω, x)) (u' (sh j v s ω, x)) s := by
  have h2 := hasDerivAt_recentre (s := s) (h (sh j v s ω) x)
  simpa [sh_sh] using h2

/-! ### Integration by parts in one mark -/

lemma sum_update_le (ω : Branch M r) (j : Fin (r + 1)) (z : M) :
    ∑ i, ‖Function.update ω j z i‖ ≤ ∑ i, ‖ω i‖ + ‖z‖ := by
  rw [← Finset.sum_erase_add _ _ (mem_univ j), Function.update_self]
  refine add_le_add ?_ le_rfl
  calc ∑ i ∈ univ.erase j, ‖Function.update ω j z i‖ = ∑ i ∈ univ.erase j, ‖ω i‖ :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => norm_nonneg _

/-- Functions of the marks of exponential growth. -/
structure EG (C c : ℝ) (Φ : Branch M r → ℝ) : Prop where
  meas : Measurable Φ
  hC : 0 ≤ C
  hc : 0 ≤ c
  bd : ∀ ω, |Φ ω| ≤ C * exp (c * ∑ i, ‖ω i‖)

lemma EG.integrable {C c : ℝ} {Φ : Branch M r → ℝ} (h : EG C c Φ) (hP : ExpMom P) : Integrable Φ (brLaw P r) :=
  ((integrable_exp_sum hP c).const_mul C).mono' h.meas.aestronglyMeasurable (Eventually.of_forall h.bd)

lemma EG.integrable_update {C c : ℝ} {Φ : Branch M r → ℝ} (h : EG C c Φ) (hP : ExpMom P) (ω : Branch M r)
    (j : Fin (r + 1)) : Integrable (fun z => Φ (Function.update ω j z)) (P j) := by
  refine ((hP.exp j c).const_mul (C * exp (c * ∑ i, ‖ω i‖))).mono' (h.meas.comp (measurable_update ω)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  refine (h.bd _).trans ?_
  rw [mul_assoc, ← exp_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_update_le ω j z) h.hc)) h.hC

lemma EG.mul_coord {C c : ℝ} {Φ : Branch M r → ℝ} (h : EG C c Φ) {g : M → ℝ} (hg : Continuous g) (hle : ∀ z, |g z| ≤ ‖z‖)
    (j : Fin (r + 1)) : EG C (1 + c) fun ω => g (ω j) * Φ ω where
  meas := (hg.measurable.comp (measurable_pi_apply j)).mul h.meas
  hC := h.hC
  hc := by linarith [h.hc]
  bd ω := by
    have h1 : |g (ω j)| ≤ exp (∑ i, ‖ω i‖) := by
      have := Finset.single_le_sum (f := fun i => ‖ω i‖) (fun _ _ => norm_nonneg _) (mem_univ j)
      linarith [hle (ω j), add_one_le_exp (∑ i, ‖ω i‖)]
    rw [abs_mul]
    refine (mul_le_mul h1 (h.bd ω) (abs_nonneg _) (exp_pos _).le).trans (le_of_eq ?_)
    rw [add_mul 1 c, exp_add, one_mul]; ring

/-- Integration by parts in the mark of depth `j`. -/
theorem coord_ibp (hP : ExpMom P) (j : Fin (r + 1)) {g : M → ℝ} {v : M} (hv : IbpDir (P j) g v) {Φ Φ' : Branch M r → ℝ}
    {C c C' c' : ℝ} (hΦ : EG C c Φ) (hΦ' : EG C' c' Φ') (hd : ∀ ω, HasDerivAt (fun s => Φ (sh j v s ω)) (Φ' ω) 0) :
    ∫ ω, g (ω j) * Φ ω ∂brLaw P r = ∫ ω, Φ' ω ∂brLaw P r := by
  have h1 := hΦ.mul_coord hv.cont hv.le j
  rw [integral_coord hP j h1.meas (h1.integrable hP), integral_coord hP j hΦ'.meas (hΦ'.integrable hP)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have i1 := h1.integrable_update hP ω j
  simp only [Function.update_self] at i1 ⊢
  refine hv.ibp (fun z => Φ (Function.update ω j z)) (fun z => Φ' (Function.update ω j z)) (fun z => ?_) i1
    (hΦ'.integrable_update hP ω j) (hΦ.integrable_update hP ω j)
  simpa [sh] using hd (Function.update ω j z)

/-! ### The recursion and the weights along a shifted mark -/

lemma xrec_shift (L : Branch M r → ℝ) (j : Fin (r + 1)) (v : M) (s : ℝ) :
    ∀ m, m ≤ r - j → ∀ ω, Xrec P (fun ω => L (sh j v s ω)) m ω = Xrec P L m (sh j v s ω)
  | 0, _, ω => rfl
  | m + 1, hm, ω => by
      have ih := xrec_shift L j v s m (by omega)
      have hne : (⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ : Fin (r + 1)) ≠ j := fun h => by
        have := congrArg Fin.val h; simp only at this; omega
      simp only [Xrec, ih]
      have e : ∀ z, sh j v s (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z) =
          Function.update (sh j v s ω) ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z := fun z => by
        simp only [sh, Function.update_of_ne hne.symm]
        exact Function.update_comm hne _ _ _
      simp only [e]

/-- Summation by parts: `log(W_{a+1}⋯W_r) − X_r = −δ Σ_{i=a+1}^r X_i − ζ_{a+1} X_a`. -/
lemma lgW_sub (L : Branch M r → ℝ) {a : ℕ} (ha : a ≤ r) (ω : Branch M r) :
    lgW P L (Ioc a r) ω - L ω = -(dl r) * ∑ i ∈ Ioc a r, Xrec P L (r - i) ω - zt r (a + 1) * Xrec P L (r - a) ω := by
  have hz : ∀ i, zt r (i + 1) = zt r i + dl r := fun i => by simp only [zt]; push_cast; ring
  have h1 : zt r (r + 1) = 1 := by simp only [zt, dl]; push_cast; field_simp
  have key : ∀ m, a ≤ m → m ≤ r → lgW P L (Ioc a m) ω - zt r (m + 1) * Xrec P L (r - m) ω =
      -(dl r) * ∑ i ∈ Ioc a m, Xrec P L (r - i) ω - zt r (a + 1) * Xrec P L (r - a) ω := fun m ham => by
    induction m, ham using Nat.le_induction with
    | base => intro _; simp [lgW]
    | succ m ham ih =>
      intro hm
      have h := ih (by omega)
      have e : r - (m + 1) + 1 = r - m := by omega
      have hins : Ioc a (m + 1) = insert (m + 1) (Ioc a m) := by
        ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hni : m + 1 ∉ Ioc a m := by simp
      simp only [lgW, hins, Finset.sum_insert hni, e] at h ⊢
      rw [hz (m + 1), add_mul, mul_add]
      linarith
  have := key r ha le_rfl
  rw [h1, one_mul, Nat.sub_self] at this
  exact this

section Ibp

variable {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) (j : Fin (r + 1)) (v : M)
  {H' : Branch M r × S → ℝ} (hH' : DirD j v (fun x => H x.1 x.2) H')
include h hP hπ₀ hH'

/-- `X_l` along a shifted mark of depth `j ≤ l`. -/
lemma hasDerivAt_xrec_shift {l : ℕ} (hjl : (j : ℕ) ≤ l) (hl : l ≤ r) (ω : Branch M r) :
    HasDerivAt (fun s => Xrec P (lfE π₀ H) (r - l) (sh j v s ω)) (dcond P (lfE π₀ H) l (av π₀ H H') ω) 0 := by
  have h0 : (fun ω x => H (sh j v 0 ω) x) = H := by funext ω x; rw [sh_zero]
  have hOK : ∀ᶠ s : ℝ in 𝓝 0, HOK (fun ω x => H (sh j v s ω) x) K (C₀ + K * ‖v‖) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
    have hs' : |s| ≤ 1 := by simpa using (Metric.mem_ball.1 hs).le
    refine ⟨h.hK, h.meas.comp (((measurable_sh j v s).comp measurable_fst).prodMk measurable_snd), fun x ω ω' => ?_,
      fun x => ?_⟩
    · refine (h.lip x (sh j v s ω) (sh j v s ω')).trans ?_
      have : ∑ i, ‖sh j v s ω i - sh j v s ω' i‖ = ∑ i, ‖ω i - ω' i‖ := Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = j
        · subst hi; simp [sh]
        · simp [sh, hi]
      rw [this]
    · refine (h.abs_le _ x).trans ?_
      have h1 := sum_sh_le j v s (0 : Branch M r)
      simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero, zero_add] at h1
      have h2 : |s| * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) hs'
      have := mul_le_mul_of_nonneg_left (h1.trans h2) h.hK
      linarith
  have key := hasDerivAt_xrec (H := fun s ω x => H (sh j v s ω) x) (H' := H') (s₀ := 0) hπ₀ hP hOK
    (C := K * ‖v‖) (c := 0) (mul_nonneg h.hK (norm_nonneg _)) le_rfl
    (Eventually.of_forall fun s ω x => by
      rw [sh_zero, zero_mul, exp_zero, mul_one, sub_zero]
      have := (h.lip x).abs_sub_le (sh j v s ω) ω
      rw [sum_sh_sub] at this
      linarith) (fun ω x => hH' ω x) hl ω
  rw [h0] at key
  refine key.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (xrec_shift (P := P) (lfE π₀ H) j v s (r - l) (by omega) ω).symm

omit h hP hπ₀ hH' in
/-- `X_l` does not see a mark of depth `j > l`. -/
lemma xrec_sh_of_lt (L : Branch M r → ℝ) {l : ℕ} (hjl : l < (j : ℕ)) (s : ℝ) (ω : Branch M r) :
    Xrec P L (r - l) (sh j v s ω) = Xrec P L (r - l) ω := by
  have := j.2
  refine xrec_congr _ (by omega) fun i hi => Function.update_of_ne ?_ _ _
  intro hij; rw [hij] at hi; omega

/-- `log(W_{a+1}⋯W_r) − X_r` along a shifted mark of depth `j > a`. -/
lemma hasDerivAt_lgW_sub {a : ℕ} (haj : a < (j : ℕ)) (ω : Branch M r) :
    HasDerivAt (fun s => lgW P (lfE π₀ H) (Ioc a r) (sh j v s ω) - lfE π₀ H (sh j v s ω))
      (-(dl r) * ∑ i ∈ Icc (j : ℕ) r, dcond P (lfE π₀ H) i (av π₀ H H') ω) 0 := by
  have hj := j.2
  have hsplit : Ioc a r = Ioo a (j : ℕ) ∪ Icc (j : ℕ) r := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_Ioo, Finset.mem_Icc]; omega
  have hdis : Disjoint (Ioo a (j : ℕ)) (Icc (j : ℕ) r) := Finset.disjoint_left.2 fun i h1 h2 => by
    have := Finset.mem_Ioo.1 h1; have := Finset.mem_Icc.1 h2; omega
  have e : (fun s => lgW P (lfE π₀ H) (Ioc a r) (sh j v s ω) - lfE π₀ H (sh j v s ω)) = fun s =>
      -(dl r) * (∑ i ∈ Ioo a (j : ℕ), Xrec P (lfE π₀ H) (r - i) ω +
        ∑ i ∈ Icc (j : ℕ) r, Xrec P (lfE π₀ H) (r - i) (sh j v s ω)) - zt r (a + 1) * Xrec P (lfE π₀ H) (r - a) ω := by
    funext s
    rw [lgW_sub _ (by omega), hsplit, Finset.sum_union hdis, xrec_sh_of_lt j v _ haj,
      Finset.sum_congr rfl fun i hi => xrec_sh_of_lt j v (lfE π₀ H) (Finset.mem_Ioo.1 hi).2 s ω]
  rw [e]
  have h1 : HasDerivAt (fun s => ∑ i ∈ Icc (j : ℕ) r, Xrec P (lfE π₀ H) (r - i) (sh j v s ω))
      (∑ i ∈ Icc (j : ℕ) r, dcond P (lfE π₀ H) i (av π₀ H H') ω) 0 :=
    HasDerivAt.fun_sum fun i hi => hasDerivAt_xrec_shift h hP hπ₀ j v hH' (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 ω
  exact ((h1.const_add _).const_mul _).sub_const _

/-- `log(W_1⋯W_r) − X_r` along a shifted mark of any depth. -/
lemma hasDerivAt_lgW_sub_root (ω : Branch M r) :
    HasDerivAt (fun s => lgW P (lfE π₀ H) (Icc 1 r) (sh j v s ω) - lfE π₀ H (sh j v s ω))
      (-(dl r) * ∑ i ∈ Icc (j : ℕ) r, dcond P (lfE π₀ H) i (av π₀ H H') ω) 0 := by
  have hI : Icc 1 r = Ioc 0 r := by ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hI]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · have e : (fun s => lgW P (lfE π₀ H) (Ioc 0 r) (sh j v s ω) - lfE π₀ H (sh j v s ω)) = fun s =>
        -(dl r) * ∑ i ∈ Icc (j : ℕ) r, Xrec P (lfE π₀ H) (r - i) (sh j v s ω) := by
      funext s
      have hins : Icc (j : ℕ) r = insert 0 (Ioc 0 r) := by
        ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_insert]; omega
      rw [lgW_sub _ (Nat.zero_le r), hins, Finset.sum_insert (by simp)]
      simp only [zt]; push_cast; ring
    rw [e]
    have h1 : HasDerivAt (fun s => ∑ i ∈ Icc (j : ℕ) r, Xrec P (lfE π₀ H) (r - i) (sh j v s ω))
        (∑ i ∈ Icc (j : ℕ) r, dcond P (lfE π₀ H) i (av π₀ H H') ω) 0 :=
      HasDerivAt.fun_sum fun i hi =>
        hasDerivAt_xrec_shift h hP hπ₀ j v hH' (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 ω
    exact h1.const_mul _
  · exact hasDerivAt_lgW_sub h hP hπ₀ j v hH' hj ω

variable {u u' : Branch M r × S → ℝ} {C C' D : ℝ} (hu : OB C u) (hu' : OB C' u') (hD : OB D H') (hud : DirD j v u u')
include hu hu' hD hud

/-- The unnormalised Gibbs average along a shifted mark. -/
lemma hasDerivAt_leaf_shift (ω : Branch M r) :
    HasDerivAt (fun s => ∫ x, exp (H (sh j v s ω) x) * u (sh j v s ω, x) ∂π₀)
      (∫ x, exp (H ω x) * (u' (ω, x) + u (ω, x) * H' (ω, x)) ∂π₀) 0 := by
  set B := C₀ + K * (∑ i, ‖ω i‖ + ‖v‖)
  have hb : ∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ x, exp (H (sh j v s ω) x) ≤ exp B := fun s hs x => by
    have hs' : |s| ≤ 1 := by simpa using (Metric.mem_ball.1 hs).le
    refine exp_le_exp.2 ((le_abs_self _).trans ((h.abs_le _ x).trans ?_))
    have h2 : |s| * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) hs'
    have := mul_le_mul_of_nonneg_left ((sum_sh_le j v s ω).trans (add_le_add le_rfl h2)) h.hK
    linarith
  have hm : ∀ s, Measurable fun x => H (sh j v s ω) x := fun s => h.meas.comp measurable_prodMk_left
  have hum : ∀ s, Measurable fun x => u (sh j v s ω, x) := fun s => hu.1.comp measurable_prodMk_left
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := π₀) (𝕜 := ℝ)
    (F := fun s x => exp (H (sh j v s ω) x) * u (sh j v s ω, x))
    (F' := fun s x => exp (H (sh j v s ω) x) * (u' (sh j v s ω, x) + u (sh j v s ω, x) * H' (sh j v s ω, x)))
    (x₀ := 0) (bound := fun _ => exp B * (C' + C * D)) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun s => ((hm s).exp.mul (hum s)).aestronglyMeasurable)
    ((integrable_const (exp B * C)).mono' ((hm 0).exp.mul (hum 0)).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (hb 0 (Metric.mem_ball_self one_pos) x) (hu.2 _) (abs_nonneg _) (exp_pos _).le))
    ((hm 0).exp.mul ((hu'.1.comp measurable_prodMk_left).add ((hum 0).mul
      (hD.1.comp measurable_prodMk_left)))).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (hb s hs x) ((hu'.add (hu.mul hD)).2 _) (abs_nonneg _) (exp_pos _).le)
    (integrable_const _)
    (Eventually.of_forall fun x s hs => by
      have h1 := ((hH'.at ω x s).exp).mul (hud.at ω x s)
      refine h1.congr_deriv ?_
      ring)
  simpa only [sh_zero] using key.2

/-- The observable whose tilted average is `Ẽ[g(ω_j)⟨u⟩]`. -/
def ibpR (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (j : Fin (r + 1)) (H' u u' : Branch M r × S → ℝ)
    (ω : Branch M r) : ℝ :=
  av π₀ H (fun x => u' x + u x * H' x) ω -
    dl r * ∑ i ∈ Icc (j : ℕ) r, av π₀ H u ω * dcond P (lfE π₀ H) i (av π₀ H H') ω

omit hu hu' hD hud hH' in
lemma exp_mul_av (I : Finset ℕ) {f : Branch M r × S → ℝ} (ω : Branch M r) :
    exp (lgW P (lfE π₀ H) I ω) * av π₀ H f ω =
      exp (lgW P (lfE π₀ H) I ω - lfE π₀ H ω) * ∫ x, exp (H ω x) * f (ω, x) ∂π₀ := by
  rw [h.av_eq hπ₀, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2; ring

/-- `∏_{i ∈ I} W_i ⟨u⟩` along a shifted mark. -/
lemma hasDerivAt_weight {I : Finset ℕ} (ω : Branch M r)
    (hw : HasDerivAt (fun s => lgW P (lfE π₀ H) I (sh j v s ω) - lfE π₀ H (sh j v s ω))
      (-(dl r) * ∑ i ∈ Icc (j : ℕ) r, dcond P (lfE π₀ H) i (av π₀ H H') ω) 0) :
    HasDerivAt (fun s => exp (lgW P (lfE π₀ H) I (sh j v s ω)) * av π₀ H u (sh j v s ω))
      (exp (lgW P (lfE π₀ H) I ω) * ibpR P π₀ H j H' u u' ω) 0 := by
  have h1 := hw.exp
  have h2 := hasDerivAt_leaf_shift h hP hπ₀ j v hH' hu hu' hD hud ω
  have h3 := h1.mul h2
  simp only [sh_zero] at h3
  have e : (fun s => exp (lgW P (lfE π₀ H) I (sh j v s ω)) * av π₀ H u (sh j v s ω)) = fun s =>
      exp (lgW P (lfE π₀ H) I (sh j v s ω) - lfE π₀ H (sh j v s ω)) *
        ∫ x, exp (H (sh j v s ω) x) * u (sh j v s ω, x) ∂π₀ := funext fun s => exp_mul_av h hP hπ₀ _ _
  rw [e]
  refine h3.congr_deriv ?_
  have e1 := exp_mul_av h hP hπ₀ I (f := u) ω
  have e2 := exp_mul_av h hP hπ₀ I (f := fun x => u' x + u x * H' x) ω
  rw [ibpR, mul_sub, e2, ← Finset.mul_sum]
  have : exp (lgW P (lfE π₀ H) I ω) * (dl r * (av π₀ H u ω *
      ∑ i ∈ Icc (j : ℕ) r, dcond P (lfE π₀ H) i (av π₀ H H') ω)) =
      (exp (lgW P (lfE π₀ H) I ω) * av π₀ H u ω) *
        (dl r * ∑ i ∈ Icc (j : ℕ) r, dcond P (lfE π₀ H) i (av π₀ H H') ω) := by ring
  rw [this, e1]; ring

omit hud hH' in
/-- `ibpR` is bounded and measurable. -/
lemma ibpR_OB : ∃ E, OB E (ibpR P π₀ H j H' u u') := by
  have h1 := (hu'.add (hu.mul hD)).av h hπ₀
  have h2 := hu.av h hπ₀
  have h3 : ∀ i ∈ Icc (j : ℕ) r, OB (C * D) fun ω => av π₀ H u ω * dcond P (lfE π₀ H) i (av π₀ H H') ω := fun i hi =>
    h2.mul (h.condB_OB hP hπ₀ (Finset.mem_Icc.1 hi).2 hD)
  have h4 := ((OB.sum _ h3).const_mul (dl r)).const_mul (-1)
  have h5 := h1.add h4
  have e : ibpR P π₀ H j H' u u' = fun ω => av π₀ H (fun x => u' x + u x * H' x) ω +
      -1 * (dl r * ∑ i ∈ Icc (j : ℕ) r, av π₀ H u ω * dcond P (lfE π₀ H) i (av π₀ H H') ω) := by
    funext ω; simp only [ibpR]; ring
  exact ⟨_, by rw [e]; exact h5⟩

omit hH' hud hu hu' hD h hπ₀ hP in
/-- Exponential growth of `e^{G} φ`, `G` Lipschitz and `φ` bounded. -/
lemma EG.of_lip {G φ : Branch M r → ℝ} {K E : ℝ} (hK : 0 ≤ K) (hG : LipB K G) (hφ : OB E φ) :
    EG (exp |G 0| * E) K fun ω => exp (G ω) * φ ω where
  meas := (Real.continuous_exp.comp hG.continuous).measurable.mul hφ.1
  hC := mul_nonneg (exp_pos _).le (hφ.nonneg 0)
  hc := hK
  bd ω := by
    rw [abs_mul, abs_of_pos (exp_pos _), mul_right_comm, ← exp_add]
    exact mul_le_mul (exp_le_exp.2 ((le_abs_self _).trans (hG.abs_le ω))) (hφ.2 ω) (abs_nonneg _) (exp_pos _).le

variable {g : M → ℝ} (hv : IbpDir (P j) g v)
include hv

omit hP hπ₀ h hH' hu hu' hD hud hv in
lemma spl_sh {a : ℕ} (haj : a < (j : ℕ)) (ω ω' : Branch M r) (s : ℝ) :
    spl ω (sh j v s ω') a = sh j v s (spl ω ω' a) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [spl, sh, Nat.not_le.2 haj]
  · by_cases hia : (i : ℕ) ≤ a <;> simp [spl, sh, hi, hia]

/-- **Integration by parts given `𝒢_a`**, in a mark of depth `j > a`. -/
theorem ibp_dcond {a : ℕ} (haj : a < (j : ℕ)) (ω : Branch M r) :
    dcond P (lfE π₀ H) a (fun ω => g (ω j) * av π₀ H u ω) ω = dcond P (lfE π₀ H) a (ibpR P π₀ H j H' u u') ω := by
  obtain ⟨E, hE⟩ := ibpR_OB h hP hπ₀ j hu hu' hD
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have hG := (lgW_lip h.hK hP hL (Ioc_sub a r)).spl (KW_nonneg h.hK) ω a
  have hm := measurable_spl_left ω a
  have b1 : OB C fun ω' => av π₀ H u (spl ω ω' a) := ⟨(hu.av h hπ₀).1.comp hm, fun ω' => (hu.av h hπ₀).2 _⟩
  have b2 : OB E fun ω' => ibpR P π₀ H j H' u u' (spl ω ω' a) := ⟨hE.1.comp hm, fun ω' => hE.2 _⟩
  have key := coord_ibp hP j hv (EG.of_lip (KW_nonneg h.hK) hG b1) (EG.of_lip (KW_nonneg h.hK) hG b2) fun ω' => by
    simp only [spl_sh j v haj]
    exact hasDerivAt_weight h hP hπ₀ j v hH' hu hu' hD hud (spl ω ω' a) (hasDerivAt_lgW_sub h hP hπ₀ j v hH' haj _)
  simp only [dcond, prod_Wt]
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  have : spl ω ω' a j = ω' j := by simp [spl, Nat.not_le.2 haj]
  dsimp only
  rw [this]; ring

/-- **Integration by parts** in a mark of depth `j`: `Ẽ[g(ω_j)⟨u⟩] = Ẽ⟨∂u + u∂H⟩ − δ Σ_{i=j}^r E⟨u(x¹)∂H(x²)⟩_i`. -/
theorem ibp_tlt : tlt P (lfE π₀ H) (fun ω => g (ω j) * av π₀ H u ω) =
    tlt P (lfE π₀ H) (av π₀ H fun x => u' x + u x * H' x) -
      dl r * ∑ i ∈ Icc (j : ℕ) r, lev P π₀ H i fun x y => u x * H' y := by
  obtain ⟨E, hE⟩ := ibpR_OB h hP hπ₀ j hu hu' hD
  have hG := lgW_lip h.hK hP (h.lfE_lip (π₀ := π₀) hπ₀) (I := Icc 1 r) subset_rfl
  have key := coord_ibp hP j hv (EG.of_lip (KW_nonneg h.hK) hG (hu.av h hπ₀)) (EG.of_lip (KW_nonneg h.hK) hG hE)
    fun ω => hasDerivAt_weight h hP hπ₀ j v hH' hu hu' hD hud ω (hasDerivAt_lgW_sub_root h hP hπ₀ j v hH' ω)
  have e1 : tlt P (lfE π₀ H) (fun ω => g (ω j) * av π₀ H u ω) = tlt P (lfE π₀ H) (ibpR P π₀ H j H' u u') := by
    rw [tlt_exp, tlt_exp, ← key]
    exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; ring)
  have h1 := (hu'.add (hu.mul hD)).av h hπ₀
  have h3 : ∀ i ∈ Icc (j : ℕ) r, OB (C * D) fun ω => av π₀ H u ω * condB P π₀ H i H' ω := fun i hi =>
    (hu.av h hπ₀).mul (h.condB_OB hP hπ₀ (Finset.mem_Icc.1 hi).2 hD)
  have e2 : ibpR P π₀ H j H' u u' = fun ω => av π₀ H (fun x => u' x + u x * H' x) ω +
      (-(dl r)) * ∑ i ∈ Icc (j : ℕ) r, av π₀ H u ω * condB P π₀ H i H' ω := by
    funext ω; simp only [ibpR, condB_eq]; ring
  rw [e1, e2, h.tlt_add hP hπ₀ h1 ((OB.sum _ h3).const_mul _), tlt_const_mul, h.tlt_sum hP hπ₀ _ h3,
    Finset.sum_congr rfl fun i hi => h.tlt_mul_condB hP hπ₀ (Finset.mem_Icc.1 hi).2 hu hD]
  ring

end Ibp

end GaussianComparison.Cascade
