/-
Paper V: the cascade recursion `eq:ruelle` for Lipschitz leaves (tools for `sec:setting`; no claim of the paper).

The marks live in a normed space `M` and their laws have all exponential moments (`ExpMom`), as for Gaussian marks.
If the leaf value is `K`-Lipschitz in the marks for the distance `Σ_l ‖ω_l − ω'_l‖` (`LipB K`), then

* every level `Xrec P leaf m` is `K`-Lipschitz (`LipB.xrec`) and depends on the marks up to depth `r − m` only
  (`xrec_congr`);
* all exponentials in the recursion are integrable (`LipB.integrable_exp_update`, `LipB.integrable`), so `RecFin` holds
  (`recFin_of_lip`);
* the recursion maps a sum of independent terms to a sum (`xrec_add`).

Everything here is proved.
-/
import GaussianComparison.Cascade.Ruelle

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianComparison.Cascade

variable {M S : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace S] {r : ℕ}

/-- The laws of the marks are probabilities with all exponential moments. -/
structure ExpMom (P : ℕ → Measure M) : Prop where
  prob : ∀ l, IsProbabilityMeasure (P l)
  exp : ∀ l (c : ℝ), Integrable (fun z => Real.exp (c * ‖z‖)) (P l)

/-- `X` is `K`-Lipschitz in the marks, for `Σ_l ‖ω_l − ω'_l‖`. -/
def LipB (K : ℝ) (X : Branch M r → ℝ) : Prop := ∀ ω ω', X ω ≤ X ω' + K * ∑ i, ‖ω i - ω' i‖

lemma LipB.abs_sub_le {K : ℝ} {X : Branch M r → ℝ} (h : LipB K X) (ω ω' : Branch M r) :
    |X ω - X ω'| ≤ K * ∑ i, ‖ω i - ω' i‖ := by
  have h1 := h ω ω'
  have h2 := h ω' ω
  have : ∑ i, ‖ω' i - ω i‖ = ∑ i, ‖ω i - ω' i‖ := Finset.sum_congr rfl fun i _ => norm_sub_rev _ _
  rw [this] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma LipB.continuous {K : ℝ} {X : Branch M r → ℝ} (h : LipB K X) : Continuous X := by
  rw [continuous_iff_continuousAt]
  intro ω₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun ω : Branch M r => K * ∑ i, ‖ω i - ω₀ i‖ := by fun_prop
  have hc' : Tendsto (fun ω : Branch M r => K * ∑ i, ‖ω i - ω₀ i‖) (𝓝 ω₀) (𝓝 0) := by simpa using hc.tendsto ω₀
  exact squeeze_zero (fun _ => dist_nonneg) (fun ω => h.abs_sub_le ω ω₀) hc'

lemma LipB.neg {K : ℝ} {X : Branch M r → ℝ} (h : LipB K X) : LipB K fun ω => -X ω := by
  intro ω ω'
  have := (abs_le.1 (h.abs_sub_le ω ω')).1
  linarith

lemma sum_norm_update_sub (ω ω' : Branch M r) (i : Fin (r + 1)) (z : M) :
    ∑ j, ‖Function.update ω i z j - Function.update ω' i z j‖ ≤ ∑ j, ‖ω j - ω' j‖ := by
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma sum_norm_update_self (ω : Branch M r) (i : Fin (r + 1)) (z z' : M) :
    ∑ j, ‖Function.update ω i z j - Function.update ω i z' j‖ = ‖z - z'‖ := by
  rw [Finset.sum_eq_single i] <;> simp +contextual

variable {P : ℕ → Measure M}

/-- One coordinate at a time, a Lipschitz function has all exponential moments. -/
lemma LipB.integrable_exp_update {K : ℝ} (_hK : 0 ≤ K) {X : Branch M r → ℝ} (h : LipB K X) (hP : ExpMom P) (c : ℝ)
    (ω : Branch M r) (i : Fin (r + 1)) (l : ℕ) :
    Integrable (fun z => Real.exp (c * X (Function.update ω i z))) (P l) := by
  have hcont : Continuous fun z => X (Function.update ω i z) := h.continuous.comp (continuous_const.update i continuous_id)
  refine ((hP.exp l (|c| * K)).const_mul (Real.exp (|c| * |X (Function.update ω i 0)|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul hcont)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := h.abs_sub_le (Function.update ω i z) (Function.update ω i 0)
  rw [sum_norm_update_self, sub_zero] at h1
  have h2 : |X (Function.update ω i z)| ≤ |X (Function.update ω i 0)| + K * ‖z‖ := by
    have := abs_sub_abs_le_abs_sub (X (Function.update ω i z)) (X (Function.update ω i 0))
    linarith
  calc c * X (Function.update ω i z) ≤ |c| * |X (Function.update ω i z)| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |c| * (|X (Function.update ω i 0)| + K * ‖z‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    _ = _ := by ring

/-- One step of the recursion preserves the Lipschitz constant. -/
lemma LipB.step {K : ℝ} (hK : 0 ≤ K) {X : Branch M r → ℝ} (h : LipB K X) (hP : ExpMom P) {ζ : ℝ} (hζ : 0 < ζ)
    (i : Fin (r + 1)) (l : ℕ) :
    LipB K fun ω => ζ⁻¹ * log (∫ z, Real.exp (ζ * X (Function.update ω i z)) ∂P l) := by
  have := hP.prob l
  intro ω ω'
  have hi := h.integrable_exp_update hK hP ζ ω i l
  have hi' := h.integrable_exp_update hK hP ζ ω' i l
  have hle : ∫ z, Real.exp (ζ * X (Function.update ω i z)) ∂P l ≤
      Real.exp (ζ * (K * ∑ j, ‖ω j - ω' j‖)) * ∫ z, Real.exp (ζ * X (Function.update ω' i z)) ∂P l := by
    rw [← integral_const_mul]
    refine integral_mono hi (hi'.const_mul _) fun z => ?_
    dsimp only
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := h (Function.update ω i z) (Function.update ω' i z)
    have h2 := mul_le_mul_of_nonneg_left (sum_norm_update_sub ω ω' i z) hK
    have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 _)) hζ.le
    linarith
  have hpos := integral_exp_pos hi
  have hpos' := integral_exp_pos hi'
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_mul (Real.exp_ne_zero _) hpos'.ne', Real.log_exp] at hlog
  have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hζ.le)
  calc _ ≤ _ := this
    _ = _ := by field_simp; ring

lemma dl_pos (r : ℕ) : 0 < dl r := by unfold dl; positivity

lemma zt_pos {r l : ℕ} (hl : 0 < l) : 0 < zt r l := mul_pos (by exact_mod_cast hl) (dl_pos r)

/-- Every level of the recursion is Lipschitz, with the constant of the leaf. -/
lemma LipB.xrec {K : ℝ} (hK : 0 ≤ K) {X : Branch M r → ℝ} (h : LipB K X) (hP : ExpMom P) :
    ∀ m ≤ r, LipB K (Xrec P X m)
  | 0, _ => h
  | m + 1, hm => (LipB.xrec hK h hP m (by omega)).step hK hP (zt_pos (by omega)) _ _

/-- `X_{r−m}` depends on the marks up to depth `r − m` only. -/
lemma xrec_congr {X : Branch M r → ℝ} : ∀ m ≤ r, ∀ {ω ω' : Branch M r},
    (∀ i : Fin (r + 1), (i : ℕ) ≤ r - m → ω i = ω' i) → Xrec P X m ω = Xrec P X m ω'
  | 0, _, ω, ω', h => by
      have : ω = ω' := funext fun i => h i (by have := i.2; omega)
      rw [this]
  | m + 1, hm, ω, ω', h => by
      simp only [Xrec]
      have : ∀ z, Xrec P X m (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z) =
          Xrec P X m (Function.update ω' ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z) := by
        intro z
        refine xrec_congr m (by omega) fun i hi => ?_
        by_cases hj : i = ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
        · subst hj; simp
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          refine h i ?_
          have : (i : ℕ) ≠ r - m := fun e => hj (Fin.ext e)
          omega
      simp only [this]

lemma brLaw_prob (hP : ExpMom P) : IsProbabilityMeasure (brLaw P r) := by
  have := hP.prob
  unfold brLaw; infer_instance

/-- A function of one mark is integrable for the branch law if it is for the law of that mark. -/
lemma integrable_brLaw_eval (hP : ExpMom P) (i : Fin (r + 1)) {f : M → ℝ} (hf : Integrable f (P i)) :
    Integrable (fun ω : Branch M r => f (ω i)) (brLaw P r) := by
  have := hP.prob
  exact (measurePreserving_eval (fun l : Fin (r + 1) => P l) i).integrable_comp_of_integrable hf

lemma ExpMom.norm (hP : ExpMom P) (l : ℕ) : Integrable (fun z => ‖z‖) (P l) := by
  refine (hP.exp l 1).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [norm_norm, one_mul]
  linarith [Real.add_one_le_exp ‖z‖]

/-- The product of exponential moments over the branch. -/
lemma integrable_exp_sum (hP : ExpMom P) (c : ℝ) :
    Integrable (fun ω : Branch M r => Real.exp (c * ∑ i, ‖ω i‖)) (brLaw P r) := by
  have := hP.prob
  have := Integrable.fintype_prod (μ := fun l : Fin (r + 1) => P l) (f := fun _ z => Real.exp (c * ‖z‖))
    fun i => hP.exp i c
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp only [Finset.mul_sum, Real.exp_sum]

lemma LipB.abs_le {K : ℝ} {X : Branch M r → ℝ} (h : LipB K X) (ω : Branch M r) :
    |X ω| ≤ |X 0| + K * ∑ i, ‖ω i‖ := by
  have h1 := h.abs_sub_le ω 0
  simp only [Pi.zero_apply, sub_zero] at h1
  have := abs_sub_abs_le_abs_sub (X ω) (X 0)
  linarith

/-- A Lipschitz function of the branch has all exponential moments. -/
lemma LipB.integrable_exp {K : ℝ} {X : Branch M r → ℝ} (h : LipB K X) (hP : ExpMom P) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * |X ω|)) (brLaw P r) := by
  refine ((integrable_exp_sum hP (|c| * K)).const_mul (Real.exp (|c| * |X 0|))).mono'
    (by have := h.continuous; exact Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  calc c * |X ω| ≤ |c| * |X ω| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _)
    _ ≤ |c| * (|X 0| + K * ∑ i, ‖ω i‖) := mul_le_mul_of_nonneg_left (h.abs_le ω) (abs_nonneg c)
    _ = _ := by ring

lemma LipB.integrable {K : ℝ} {X : Branch M r → ℝ} (h : LipB K X) (hP : ExpMom P) :
    Integrable X (brLaw P r) := by
  refine (h.integrable_exp hP 1).mono' h.continuous.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, one_mul]
  linarith [Real.add_one_le_exp |X ω|]

/-- The leaf value `log ∫ e^{H(ω,s)} π(ds)` is Lipschitz if `H(·,s)` is, uniformly in `s`. -/
lemma lfE_lip {K : ℝ} {π₀ : Measure S} (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hint : ∀ ω, Integrable (fun s => Real.exp (H ω s)) π₀)
    (hH : ∀ᵐ s ∂π₀, LipB K fun ω => H ω s) : LipB K (lfE π₀ H) := by
  have : NeZero π₀ := ⟨hπ₀⟩
  intro ω ω'
  have hle : ∫ s, Real.exp (H ω s) ∂π₀ ≤ Real.exp (K * ∑ j, ‖ω j - ω' j‖) * ∫ s, Real.exp (H ω' s) ∂π₀ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint ω) ((hint ω').const_mul _) ?_
    filter_upwards [hH] with s hs
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by have := hs ω ω'; linarith)
  have hpos := integral_exp_pos (hint ω)
  have hpos' := integral_exp_pos (hint ω')
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_mul (Real.exp_ne_zero _) hpos'.ne', Real.log_exp] at hlog
  simp only [lfE]
  linarith

/-- The recursion is finite for a Lipschitz leaf. -/
lemma recFin_of_lip {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {π₀ : Measure S} (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ}
    (hint : ∀ ω, Integrable (fun s => Real.exp (H ω s)) π₀) (hH : ∀ᵐ s ∂π₀, LipB K fun ω => H ω s) :
    RecFin P π₀ H where
  leaf := Eventually.of_forall hint
  step m hm := Eventually.of_forall fun ω =>
    ((lfE_lip hπ₀ hint hH).xrec hK hP m hm.le).integrable_exp_update hK hP _ ω _ _
  root := ((lfE_lip hπ₀ hint hH).xrec hK hP r le_rfl).integrable hP

/-- `X` sees the marks through the projection `u` only. -/
def SeenBy (u : M → M) (X : Branch M r → ℝ) : Prop := ∀ ω : Branch M r, X (fun i => u (ω i)) = X ω

lemma comp_update (u : M → M) (ω : Branch M r) (i : Fin (r + 1)) (z : M) :
    (fun j => u (Function.update ω i z j)) = Function.update (fun j => u (ω j)) i (u z) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma SeenBy.update {u : M → M} (hu : ∀ z, u (u z) = u z) {X : Branch M r → ℝ} (h : SeenBy u X) (ω : Branch M r)
    (i : Fin (r + 1)) (z : M) : X (Function.update ω i (u z)) = X (Function.update ω i z) := by
  rw [← h (Function.update ω i (u z)), ← h (Function.update ω i z), comp_update, comp_update, hu]

lemma SeenBy.xrec {u : M → M} (hu : ∀ z, u (u z) = u z) {X : Branch M r → ℝ} (h : SeenBy u X) :
    ∀ m, SeenBy u (Xrec P X m)
  | 0 => h
  | m + 1 => fun ω => by
      have ih := SeenBy.xrec hu h m
      simp only [Xrec]
      have : ∀ i z, Xrec P X m (Function.update (fun j => u (ω j)) i z) = Xrec P X m (Function.update ω i z) := by
        intro i z
        rw [← ih.update hu _ i z, ← comp_update, ih]
      simp only [this]

/-- **Sums of independent terms.** If `X` and `Y` see independent parts `u(z)`, `v(z)` of the marks, the recursion of
`X + Y` is the sum of the recursions. -/
lemma xrec_add {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {X Y : Branch M r → ℝ} (hX : LipB K X) (hY : LipB K Y)
    {u v : M → M} (hu : ∀ z, u (u z) = u z) (hv : ∀ z, v (v z) = v z)
    (huv : ∀ l, ProbabilityTheory.IndepFun u v (P l)) (hXu : SeenBy u X) (hYv : SeenBy v Y) :
    ∀ m ≤ r, Xrec P (fun ω => X ω + Y ω) m = fun ω => Xrec P X m ω + Xrec P Y m ω
  | 0, _ => rfl
  | m + 1, hm => by
      funext ω
      have hXm := hX.xrec hK hP m (by omega)
      have hYm := hY.xrec hK hP m (by omega)
      have hζ : 0 < zt r (r - m) := zt_pos (by omega)
      simp only [Xrec, xrec_add hK hP hX hY hu hv huv hXu hYv m (by omega)]
      set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      set ζ := gridZ r (r - m)
      have hiX := hXm.integrable_exp_update hK hP ζ ω i (r - m)
      have hiY := hYm.integrable_exp_update hK hP ζ ω i (r - m)
      have hmX : Measurable fun z => Real.exp (ζ * Xrec P X m (Function.update ω i z)) :=
        (Real.continuous_exp.comp (continuous_const.mul
          (hXm.continuous.comp (continuous_const.update i continuous_id)))).measurable
      have hmY : Measurable fun z => Real.exp (ζ * Xrec P Y m (Function.update ω i z)) :=
        (Real.continuous_exp.comp (continuous_const.mul
          (hYm.continuous.comp (continuous_const.update i continuous_id)))).measurable
      have hind := (huv (r - m)).comp hmX hmY
      have eX : (fun z => Real.exp (ζ * Xrec P X m (Function.update ω i z))) ∘ u =
          fun z => Real.exp (ζ * Xrec P X m (Function.update ω i z)) := by
        funext z; simp only [Function.comp_apply, (hXu.xrec (P := P) hu m).update hu]
      have eY : (fun z => Real.exp (ζ * Xrec P Y m (Function.update ω i z))) ∘ v =
          fun z => Real.exp (ζ * Xrec P Y m (Function.update ω i z)) := by
        funext z; simp only [Function.comp_apply, (hYv.xrec (P := P) hv m).update hv]
      rw [eX, eY] at hind
      have hprod := hind.integral_fun_mul_eq_mul_integral hiX.aestronglyMeasurable hiY.aestronglyMeasurable
      have := hP.prob (r - m)
      simp only [mul_add, Real.exp_add]
      rw [hprod, Real.log_mul (integral_exp_pos hiX).ne' (integral_exp_pos hiY).ne', mul_add]

end GaussianComparison.Cascade
