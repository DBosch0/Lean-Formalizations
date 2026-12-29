/-
**`lem:logconc`** (Paper V, log-concavity in the proof of `thm:conc_k`).

Proof as in the paper.
* *Hölder* (`convexOn_log_integral_exp`): `x ↦ log ∫ exp g(x,e) dν(e)` is convex if every `g(·,e)` is convex and all the
  exponentials are integrable.
* *Finiteness.* The landscape is Lipschitz and the outer set is bounded, so every level `F_l` is Lipschitz in `(y, G, η)`
  for `‖Δy‖ + ‖ΔG‖ + Σ_l ‖Δη_l‖` (`frec_lip`). Hence all the exponentials in the recursion are integrable.
* *Leaf.* `(c/2)|·|² − λΦ ∘ 𝖫_R` is convex because `HessLe K Φ` and `|𝖫_R(G,η)|² ≤ ‖Q_R‖ (|G|² + Σ_l |η_l|²)`.
* *Recursion.* `F̂_{l−1}` is `ζ_l⁻¹ log E exp(ζ_l F̂_l − ζ_l c|η_l|²/2)` of an affine change of variables.
* *Conclusion.* `U_τ − δ Σ_l F̂_l` is `V_ref − δ Σ_l χ_l + λΦ(𝖫_τ) − tr(y_rᵀτ)`, a convex quadratic plus a convex function.
-/
import GaussianComparison.Cascade.HighT
import GaussianComparison.Cascade.PsiLip

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped NNReal MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### Hölder -/

section Holder

variable {D E : Type*} [AddCommGroup D] [Module ℝ D] [MeasurableSpace E] {ν : Measure E}

lemma integral_exp_comb_le {f g : E → ℝ} (hf : Integrable (fun e => exp (f e)) ν)
    (hg : Integrable (fun e => exp (g e)) ν) (hfm : AEStronglyMeasurable f ν) (hgm : AEStronglyMeasurable g ν)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∫ e, exp (a * f e + b * g e) ∂ν ≤ (∫ e, exp (f e) ∂ν) ^ a * (∫ e, exp (g e) ∂ν) ^ b := by
  have hH : (1 / a).HolderConjugate (1 / b) := Real.holderConjugate_one_div ha hb hab
  have ex : ∀ (c z : ℝ), 0 < c → exp (c * z) ^ (1 / c) = exp z := fun c z hc => by
    rw [← Real.exp_mul]; congr 1; field_simp
  have mem : ∀ (c : ℝ) (h : E → ℝ), 0 < c → AEStronglyMeasurable h ν → Integrable (fun e => exp (h e)) ν →
      MemLp (fun e => exp (c * h e)) (ENNReal.ofReal (1 / c)) ν := fun c h hc hm hi => by
    have hm' : AEStronglyMeasurable (fun e => exp (c * h e)) ν :=
      (Real.continuous_exp.comp_aestronglyMeasurable (hm.const_mul c))
    rw [← integrable_norm_rpow_iff hm' (by simp [hc]) ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_ofReal (by positivity)]
    refine hi.congr (Eventually.of_forall fun e => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact (ex c (h e) hc).symm
  have hol := integral_mul_le_Lp_mul_Lq_of_nonneg hH (Eventually.of_forall fun e => (exp_pos (a * f e)).le)
    (Eventually.of_forall fun e => (exp_pos (b * g e)).le) (mem a f ha hfm hf) (mem b g hb hgm hg)
  simp only [ex a _ ha, ex b _ hb, one_div_one_div, ← Real.exp_add] at hol
  exact hol

/-- **Hölder**: `x ↦ log ∫ exp g(x,e) dν(e)` is convex. -/
lemma convexOn_log_integral_exp [NeZero ν] {g : D → E → ℝ} (hc : ∀ᵐ e ∂ν, ConvexOn ℝ Set.univ fun x => g x e)
    (hi : ∀ x, Integrable (fun e => exp (g x e)) ν) (hm : ∀ x, AEStronglyMeasurable (g x) ν) :
    ConvexOn ℝ Set.univ fun x => log (∫ e, exp (g x e) ∂ν) := by
  have hpos : ∀ x, 0 < ∫ e, exp (g x e) ∂ν := fun x => integral_exp_pos (hi x)
  refine ⟨convex_univ, fun x _ x' _ a b ha hb hab => ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simp
  rcases hb.eq_or_lt with rfl | hb'
  · simp only [add_zero] at hab; subst hab; simp
  have h1 : ∫ e, exp (g (a • x + b • x') e) ∂ν ≤ ∫ e, exp (a * g x e + b * g x' e) ∂ν := by
    refine integral_mono_ae (hi _) ?_ ?_
    · have := integral_exp_comb_le (hi x) (hi x') (hm x) (hm x') ha' hb' hab
      -- integrability of the combination
      refine ((hi x).add (hi x')).mono' ?_ (Eventually.of_forall fun e => ?_)
      · exact Real.continuous_exp.comp_aestronglyMeasurable
          (((hm x).const_mul a).add ((hm x').const_mul b))
      · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        have := (convexOn_exp.2 (Set.mem_univ (g x e)) (Set.mem_univ (g x' e)) ha hb hab)
        simp only [smul_eq_mul] at this
        have h3 : a * exp (g x e) + b * exp (g x' e) ≤ exp (g x e) + exp (g x' e) := by
          nlinarith [exp_pos (g x e), exp_pos (g x' e)]
        simp only [Pi.add_apply]; linarith
    · filter_upwards [hc] with e he
      refine exp_le_exp.2 ?_
      have := he.2 (Set.mem_univ x) (Set.mem_univ x') ha hb hab
      simpa [smul_eq_mul] using this
  have h2 := integral_exp_comb_le (hi x) (hi x') (hm x) (hm x') ha' hb' hab
  have h3 := Real.log_le_log (hpos _) (h1.trans h2)
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x) _).ne' (Real.rpow_pos_of_pos (hpos x') _).ne',
    Real.log_rpow (hpos x), Real.log_rpow (hpos x')] at h3
  simpa [smul_eq_mul] using h3

end Holder

/-! ### The norm of `𝖫_R` -/

section NormL

variable {n p k r : ℕ}

lemma dot_mulVec_self {a b : ℕ} (U : Matrix (Fin a) (Fin b) ℝ) (w : Fin b → ℝ) :
    (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = w ⬝ᵥ ((Uᵀ * U) *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

lemma LL_apply (t : ℝ) (b : ℕ → KM k) (R : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k)
    (i : Fin n) (a : Fin k) :
    LL t b R G η i a = √((1 - t) / p) * ∑ j, G i j * R j a +
      ∑ l : Fin (r + 1), ∑ c, η l i c * msq (b l - prevM b l) c a := by
  simp only [LL, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply]

/-- Row by row: `λK |𝖫_R(G,η)_i|² ≤ c (|G_i|² + Σ_l |η_{l,i}|²)`. -/
lemma LL_row_le (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {QR : KM k} {b : ℕ → KM k} (hb : MonoT r b)
    (hbr : b r = t • QR) {R : Mat p k} (hR : OnShell (p : ℝ) QR R) {c κ : ℝ} (hκ : 0 ≤ κ) (hc0 : 0 ≤ c)
    (hc : (c • (1 : KM k) - κ • QR).PosSemidef) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k)
    (i : Fin n) :
    κ * ∑ a, LL t b R G η i a ^ 2 ≤ c * (∑ j, G i j ^ 2 + ∑ l : Fin (r + 1), ∑ a, η l i a ^ 2) := by
  set w : Fin k → ℝ := fun a => LL t b R G η i a
  set st := √((1 - t) / p)
  set M : Fin (r + 1) → KM k := fun l => msq (b l - prevM b l)
  set X : Fin p ⊕ (Fin (r + 1) × Fin k) → ℝ := Sum.elim (fun j => G i j) fun x => η x.1 i x.2
  set Y : Fin p ⊕ (Fin (r + 1) × Fin k) → ℝ := Sum.elim (fun j => st * (R *ᵥ w) j) fun x => (M x.1 *ᵥ w) x.2
  have hS : ∑ a, LL t b R G η i a ^ 2 = ∑ x, X x * Y x := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [X, Y, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct]
    have e1 : ∀ a, LL t b R G η i a ^ 2 = LL t b R G η i a * (st * ∑ j, G i j * R j a) +
        LL t b R G η i a * ∑ l : Fin (r + 1), ∑ c, η l i c * M l c a := fun a => by
      rw [← mul_add, ← LL_apply, pow_two]
    simp_rw [e1, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [w]; ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [w]; ring
  have hX : ∑ x, X x ^ 2 = ∑ j, G i j ^ 2 + ∑ l : Fin (r + 1), ∑ a, η l i a ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]; rfl
  have hY : ∑ x, Y x ^ 2 = w ⬝ᵥ (QR *ᵥ w) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Y, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ j, (st * (R *ᵥ w) j) ^ 2 = (1 - t) * (w ⬝ᵥ (QR *ᵥ w)) := by
      have : ∑ j, (st * (R *ᵥ w) j) ^ 2 = st ^ 2 * ((R *ᵥ w) ⬝ᵥ (R *ᵥ w)) := by
        rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, dot_mulVec_self, hR, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Real.sq_sqrt (div_nonneg (by linarith [ht.2]) (Nat.cast_nonneg _))]
      field_simp
    have h2 : ∑ l : Fin (r + 1), ∑ a, (M l *ᵥ w) a ^ 2 = t * (w ⬝ᵥ (QR *ᵥ w)) := by
      have : ∀ l : Fin (r + 1), ∑ a, (M l *ᵥ w) a ^ 2 = w ⬝ᵥ (incr b l *ᵥ w) := fun l => by
        have e := dot_mulVec_self (M l) w
        have hM : msq (b l - prevM b l) * msq (b l - prevM b l) = incr b l :=
          msq_mul_self (incr_psd hb (Nat.lt_succ_iff.1 l.2))
        simp only [M] at e
        rw [msq_transpose, hM] at e
        rw [← e, dotProduct]; exact Finset.sum_congr rfl fun a _ => pow_two _
      simp_rw [this]
      rw [← dotProduct_sum, ← Matrix.sum_mulVec,
        Fin.sum_univ_eq_sum_range (fun l => incr b l) (r + 1), sum_range_incr, hbr, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    rw [h1, h2]; ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ X Y
  rw [← hS, hX, hY] at hCS
  have hw : ∑ a, LL t b R G η i a ^ 2 = w ⬝ᵥ w := by
    rw [dotProduct]; exact Finset.sum_congr rfl fun a _ => pow_two _
  have hq : κ * (w ⬝ᵥ (QR *ᵥ w)) ≤ c * (w ⬝ᵥ w) := by
    have := hc.dotProduct_mulVec_nonneg w
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial] at this
    linarith
  set S := ∑ a, LL t b R G η i a ^ 2
  set V := ∑ j, G i j ^ 2 + ∑ l : Fin (r + 1), ∑ a, η l i a ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hw] at hq
  rcases (mul_nonneg hκ hS0).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hc0 (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hV0 : 0 ≤ V := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have : (κ * S) * (κ * S) ≤ (c * V) * (κ * S) := by
      calc (κ * S) * (κ * S) = κ ^ 2 * S ^ 2 := by ring
        _ ≤ κ ^ 2 * (V * (w ⬝ᵥ (QR *ᵥ w))) := mul_le_mul_of_nonneg_left hCS (sq_nonneg κ)
        _ = (κ * V) * (κ * (w ⬝ᵥ (QR *ᵥ w))) := by ring
        _ ≤ (κ * V) * (c * S) := mul_le_mul_of_nonneg_left hq (mul_nonneg hκ hV0)
        _ = (c * V) * (κ * S) := by ring
    exact le_of_mul_le_mul_right this h0

end NormL

/-! ### Quadratic forms -/

section Quad

variable {D : Type*} [AddCommGroup D] [Module ℝ D]

/-- `q` satisfies the identity of a quadratic form along segments. -/
def QuadId (q : D → ℝ) : Prop :=
  ∀ x y : D, ∀ a b : ℝ, a + b = 1 → q (a • x + b • y) = a * q x + b * q y - a * b * q (x - y)

lemma QuadId.convexOn {q : D → ℝ} (h : QuadId q) (h0 : ∀ x, 0 ≤ q x) : ConvexOn ℝ Set.univ q := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [h x y a b hab, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (h0 (x - y))]

lemma QuadId.add {q q' : D → ℝ} (h : QuadId q) (h' : QuadId q') : QuadId fun x => q x + q' x :=
  fun x y a b hab => by simp only; rw [h x y a b hab, h' x y a b hab]; ring

lemma QuadId.const_mul {q : D → ℝ} (h : QuadId q) (c : ℝ) : QuadId fun x => c * q x :=
  fun x y a b hab => by simp only; rw [h x y a b hab]; ring

lemma QuadId.sub {q q' : D → ℝ} (h : QuadId q) (h' : QuadId q') : QuadId fun x => q x - q' x :=
  fun x y a b hab => by simp only; rw [h x y a b hab, h' x y a b hab]; ring

lemma QuadId.sum {ι : Type*} (s : Finset ι) {q : ι → D → ℝ} (h : ∀ i ∈ s, QuadId (q i)) :
    QuadId fun x => ∑ i ∈ s, q i x := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x y a b hab; simp
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    intro x y a b hab
    simp only [Finset.sum_insert hi]
    exact this x y a b hab

lemma QuadId.comp {D' : Type*} [AddCommGroup D'] [Module ℝ D'] {q : D' → ℝ} (h : QuadId q) (L : D →ₗ[ℝ] D') :
    QuadId fun x => q (L x) := fun x y a b hab => by
  simp only [map_add, map_smul, map_sub]; exact h _ _ a b hab

lemma quadId_frob {a c : ℕ} : QuadId fun X : Matrix (Fin a) (Fin c) ℝ => frob X X := fun X Y s t hst => by
  obtain rfl : t = 1 - s := by linarith
  simp only [frob, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quadId_trace {a c : ℕ} (M : Matrix (Fin c) (Fin c) ℝ) :
    QuadId fun X : Matrix (Fin a) (Fin c) ℝ => trace (X * M * Xᵀ) := fun X Y s t hst => by
  obtain rfl : t = 1 - s := by linarith
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_sub, trace_smul, smul_eq_mul]
  ring

/-- An affine change of variables preserves convexity. -/
lemma convexOn_comp_affine {D' : Type*} [AddCommGroup D'] [Module ℝ D'] {f : D' → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {T : D → D'} (hT : ∀ x y : D, ∀ a b : ℝ, a + b = 1 → T (a • x + b • y) = a • T x + b • T y) :
    ConvexOn ℝ Set.univ fun x => f (T x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only
  rw [hT x y a b hab]
  exact hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma QuadId.ite {q : D → ℝ} (h : QuadId q) (P : Prop) [Decidable P] : QuadId fun x => if P then q x else 0 := by
  by_cases hP : P
  · simpa [hP] using h
  · intro x y a b hab; simp [hP]

/-- A function that is affine along segments is convex. -/
lemma convexOn_of_affine {f : D → ℝ} (hf : ∀ x y : D, ∀ a b : ℝ, a + b = 1 → f (a • x + b • y) = a * f x + b * f y) :
    ConvexOn ℝ Set.univ f :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab => by rw [hf x y a b hab, smul_eq_mul, smul_eq_mul]⟩

end Quad

/-! ### Lipschitz bounds for the recursion -/

section Lip

variable {X E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- `log ∫ exp h(x,·)` inherits a one-sided Lipschitz bound from the exponent. -/
lemma log_integral_exp_le [NeZero ν] {h : X → E → ℝ} (hi : ∀ x, Integrable (fun e => exp (h x e)) ν)
    {d : X → X → ℝ} {L : ℝ} {x x' : X} (hle : ∀ᵐ e ∂ν, h x e ≤ h x' e + L * d x x') :
    log (∫ e, exp (h x e) ∂ν) ≤ log (∫ e, exp (h x' e) ∂ν) + L * d x x' := by
  have h1 : ∫ e, exp (h x e) ∂ν ≤ exp (L * d x x') * ∫ e, exp (h x' e) ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hi x) ((hi x').const_mul _) ?_
    filter_upwards [hle] with e he
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have := Real.log_le_log (integral_exp_pos (hi x)) h1
  rwa [Real.log_mul (exp_pos _).ne' (integral_exp_pos (hi x')).ne', Real.log_exp, add_comm] at this

end Lip

section FrecLip

variable {n p k r : ℕ}

/-- The distance `‖Δy‖ + ‖ΔG‖ + Σ_l ‖Δη_l‖`. -/
def ddF (y : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) (y' : Mat p k)
    (G' : Matrix (Fin n) (Fin p) ℝ) (η' : Fin (r + 1) → Mat n k) : ℝ :=
  ‖y - y'‖ + ‖G - G'‖ + ∑ l, ‖η l - η' l‖

lemma ddF_nonneg (y : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) y' G' η' :
    0 ≤ ddF y G η y' G' η' := by
  unfold ddF; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => norm_nonneg (η l - η' l); positivity

/-- `F` is `L`-Lipschitz for `ddF`. -/
def LipF (L : ℝ) (F : Mat p k → Matrix (Fin n) (Fin p) ℝ → (Fin (r + 1) → Mat n k) → ℝ) : Prop :=
  ∀ y G η y' G' η', F y G η ≤ F y' G' η' + L * ddF y G η y' G' η'

lemma LipF.continuous {L : ℝ} {F : Mat p k → Matrix (Fin n) (Fin p) ℝ → (Fin (r + 1) → Mat n k) → ℝ}
    (h : LipF L F) : Continuous fun x : Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k) =>
      F x.1 x.2.1 x.2.2 := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun x : Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k) =>
      |L| * ddF x.1 x.2.1 x.2.2 x₀.1 x₀.2.1 x₀.2.2 := by unfold ddF; fun_prop
  have hc' := hc.tendsto x₀
  simp only [ddF, sub_self, norm_zero, Finset.sum_const_zero, add_zero, mul_zero] at hc'
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) hc'
  rw [Real.dist_eq, abs_le]
  have h1 := h x.1 x.2.1 x.2.2 x₀.1 x₀.2.1 x₀.2.2
  have h2 := h x₀.1 x₀.2.1 x₀.2.2 x.1 x.2.1 x.2.2
  have e : ddF x₀.1 x₀.2.1 x₀.2.2 x.1 x.2.1 x.2.2 = ddF x.1 x.2.1 x.2.2 x₀.1 x₀.2.1 x₀.2.2 := by
    simp only [ddF, norm_sub_rev]
  rw [e] at h2
  have hd := ddF_nonneg x.1 x.2.1 x.2.2 x₀.1 x₀.2.1 x₀.2.2
  have hL := le_abs_self L
  have hL' := neg_abs_le L
  have hdd : ddF x.1 x.2.1 x.2.2 x₀.1 x₀.2.1 x₀.2.2 =
      ‖x.1 - x₀.1‖ + ‖x.2.1 - x₀.2.1‖ + ∑ l, ‖x.2.2 l - x₀.2.2 l‖ := rfl
  rw [hdd] at h1 h2 hd
  constructor <;> nlinarith

/-- The exponent of the leaf. -/
def leafH (lam : ℝ) (Φ : Mat n k → ℝ) (t : ℝ) (b : ℕ → KM k) (y : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ)
    (η : Fin (r + 1) → Mat n k) (R : Mat p k) : ℝ :=
  -lam * Φ (LL t b R G η) + trace (yᵀ * R)

/-- The Lipschitz constant of the leaf. -/
def L0c (n p k r : ℕ) (lam CΦ CR t : ℝ) (b : ℕ → KM k) : ℝ :=
  lam * CΦ * (√((1 - t) / p) * p * CR + k * msqN r b) + k * p * CR

lemma L0c_nonneg {lam CΦ CR t : ℝ} (hl : 0 ≤ lam) (h1 : 0 ≤ CΦ) (h2 : 0 ≤ CR) (b : ℕ → KM k) :
    0 ≤ L0c n p k r lam CΦ CR t b := by
  have := msqN_nonneg (r := r) b; unfold L0c; positivity

lemma LL_sub_le (t : ℝ) (b : ℕ → KM k) (R : Mat p k) (G G' : Matrix (Fin n) (Fin p) ℝ)
    (η η' : Fin (r + 1) → Mat n k) :
    ‖LL t b R G η - LL t b R G' η'‖ ≤ √((1 - t) / p) * p * ‖R‖ * ‖G - G'‖ + k * msqN r b * ∑ l, ‖η l - η' l‖ := by
  have e : LL t b R G η - LL t b R G' η' = √((1 - t) / p) • ((G - G') * R) +
      ∑ l : Fin (r + 1), (η l - η' l) * msq (b l - prevM b l) := by
    simp only [LL, Matrix.sub_mul, smul_sub, Finset.sum_sub_distrib]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have := mat_norm_mul_le (G - G') R
    calc √((1 - t) / p) * ‖(G - G') * R‖ ≤ √((1 - t) / p) * (p * ‖G - G'‖ * ‖R‖) :=
          mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = _ := by ring
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 : ‖msq (b l - prevM b l)‖ ≤ msqN r b :=
      Finset.single_le_sum (f := fun l : Fin (r + 1) => ‖msq (b l - prevM b l)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ l)
    refine (mat_norm_mul_le _ _).trans ?_
    calc (k : ℝ) * ‖η l - η' l‖ * ‖msq (b l - prevM b l)‖ ≤ k * ‖η l - η' l‖ * msqN r b :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

lemma leafH_le {lam CΦ CR t : ℝ} (hl : 0 ≤ lam) (h1 : 0 ≤ CΦ) {Φ : Mat n k → ℝ}
    (hΦ : ∀ Y Y', |Φ Y - Φ Y'| ≤ CΦ * ‖Y - Y'‖) (b : ℕ → KM k) {R : Mat p k} (hR : ‖R‖ ≤ CR)
    (y : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) y' G' η' :
    leafH lam Φ t b y G η R ≤ leafH lam Φ t b y' G' η' R + L0c n p k r lam CΦ CR t b * ddF y G η y' G' η' := by
  have hCR : 0 ≤ CR := (norm_nonneg _).trans hR
  have hm := msqN_nonneg (r := r) b
  have hs := Real.sqrt_nonneg ((1 - t) / p)
  have hG := norm_nonneg (G - G')
  have hη := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => norm_nonneg (η l - η' l)
  have hy := norm_nonneg (y - y')
  have a1 : |Φ (LL t b R G η) - Φ (LL t b R G' η')| ≤
      CΦ * (√((1 - t) / p) * p * CR * ‖G - G'‖ + k * msqN r b * ∑ l, ‖η l - η' l‖) := by
    refine (hΦ _ _).trans (mul_le_mul_of_nonneg_left ((LL_sub_le t b R G G' η η').trans ?_) h1)
    gcongr
  have a2 : |trace (yᵀ * R) - trace (y'ᵀ * R)| ≤ k * p * CR * ‖y - y'‖ := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.transpose_sub]
    refine (abs_trace_mul_le _ _).trans ?_
    calc (k : ℝ) * p * ‖y - y'‖ * ‖R‖ ≤ k * p * ‖y - y'‖ * CR := by gcongr
      _ = _ := by ring
  have b1 := (abs_le.1 a1).1
  have b2 := (abs_le.1 a2).2
  have b3 := mul_le_mul_of_nonneg_left (neg_le_of_neg_le b1) hl
  simp only [leafH, L0c, ddF]
  have : lam * CΦ * (√((1 - t) / p) * p * CR * ‖G - G'‖ + k * msqN r b * ∑ l, ‖η l - η' l‖) ≤
      lam * CΦ * (√((1 - t) / p) * p * CR + k * msqN r b) * (‖y - y'‖ + ‖G - G'‖ + ∑ l, ‖η l - η' l‖) := by
    have hlc := mul_nonneg hl h1
    have : √((1 - t) / p) * p * CR * ‖G - G'‖ + k * msqN r b * ∑ l, ‖η l - η' l‖ ≤
        (√((1 - t) / p) * p * CR + k * msqN r b) * (‖y - y'‖ + ‖G - G'‖ + ∑ l, ‖η l - η' l‖) := by
      have : 0 ≤ √((1 - t) / p) * p * CR := by positivity
      nlinarith [mul_nonneg this hy, mul_nonneg this hη, mul_nonneg (by positivity : (0 : ℝ) ≤ k * msqN r b) hy,
        mul_nonneg (by positivity : (0 : ℝ) ≤ k * msqN r b) hG]
    nlinarith
  have : k * p * CR * ‖y - y'‖ ≤ k * p * CR * (‖y - y'‖ + ‖G - G'‖ + ∑ l, ‖η l - η' l‖) := by
    have : (0 : ℝ) ≤ k * p * CR := by positivity
    nlinarith
  linarith

end FrecLip

section FrecInt

variable {n p k r : ℕ}

/-- The level measure of `Frec`. -/
abbrev nuL (n p k : ℕ) : Measure ((Fin n × Fin k → ℝ) × (Fin p × Fin k → ℝ)) :=
  (gaussV (E := Fin n × Fin k) 1).prod (gaussV (E := Fin p × Fin k) 1)

lemma norm_Xof_le {a c : ℕ} (x : Fin a × Fin c → ℝ) : ‖Xof x‖ ≤ ‖x‖ :=
  (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => norm_le_pi_norm x (i, j)

lemma continuous_Xof {a c : ℕ} : Continuous fun x : Fin a × Fin c → ℝ => Xof x := by
  unfold Xof; exact continuous_pi fun i => continuous_pi fun j => continuous_apply _

lemma sum_norm_update_sub' (η η' : Fin (r + 1) → Mat n k) (j : Fin (r + 1)) (v : Mat n k) :
    ∑ l, ‖Function.update η j v l - Function.update η' j v l‖ ≤ ∑ l, ‖η l - η' l‖ := by
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hl : l = j
  · subst hl; simp
  · simp [hl]

lemma sum_norm_update_self' (η : Fin (r + 1) → Mat n k) (j : Fin (r + 1)) (v : Mat n k) :
    ∑ l, ‖Function.update η j v l - η l‖ = ‖v - η j‖ := by
  rw [Finset.sum_eq_single j] <;> simp +contextual

lemma LipF.continuous_level {L : ℝ}
    {F : Mat p k → Matrix (Fin n) (Fin p) ℝ → (Fin (r + 1) → Mat n k) → ℝ} (hL : LipF L F) (ζ : ℝ)
    (D : KM k) (j : Fin (r + 1)) (y : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) :
    Continuous fun e : (Fin n × Fin k → ℝ) × (Fin p × Fin k → ℝ) =>
      exp (ζ * F (y + Xof e.2 * msq D) G (Function.update η j (Xof e.1))) := by
  have hc := hL.continuous
  have : Continuous fun e : (Fin n × Fin k → ℝ) × (Fin p × Fin k → ℝ) =>
      ((y + Xof e.2 * msq D, G, Function.update η j (Xof e.1)) :
        Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k)) := by
    refine (continuous_const.add ((continuous_Xof.comp continuous_snd).matrix_mul continuous_const)).prodMk
      (continuous_const.prodMk (continuous_const.update j (continuous_Xof.comp continuous_fst)))
  exact Real.continuous_exp.comp (continuous_const.mul (hc.comp this))

/-- The exponentials of one level are integrable. -/
lemma LipF.integrable_level {L : ℝ} (hL0 : 0 ≤ L)
    {F : Mat p k → Matrix (Fin n) (Fin p) ℝ → (Fin (r + 1) → Mat n k) → ℝ} (hL : LipF L F) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (D : KM k) (j : Fin (r + 1)) (y : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) :
    Integrable (fun e : (Fin n × Fin k → ℝ) × (Fin p × Fin k → ℝ) =>
      exp (ζ * F (y + Xof e.2 * msq D) G (Function.update η j (Xof e.1)))) (nuL n p k) := by
  have hm := hL.continuous_level ζ D j y G η
  set c1 := ζ * L
  set c2 := ζ * L * (k * ‖msq D‖)
  have hb := (((expMom_gauss (E := Fin n × Fin k)).exp 0 c1).mul_prod
    ((expMom_gauss (E := Fin p × Fin k)).exp 0 c2)).const_mul (exp (ζ * F y G η + ζ * L * ‖η j‖))
  refine hb.mono' hm.aestronglyMeasurable (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have h1 := hL (y + Xof e.2 * msq D) G (Function.update η j (Xof e.1)) y G η
  have hd : ddF (y + Xof e.2 * msq D) G (Function.update η j (Xof e.1)) y G η ≤
      ‖e.1‖ + ‖η j‖ + k * ‖msq D‖ * ‖e.2‖ := by
    simp only [ddF, add_sub_cancel_left, sub_self, norm_zero, add_zero, sum_norm_update_self']
    have a1 := (mat_norm_mul_le (Xof e.2) (msq D)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_Xof_le e.2) (Nat.cast_nonneg _)) (norm_nonneg _))
    have a2 := (norm_sub_le (Xof e.1) (η j)).trans (add_le_add (norm_Xof_le e.1) le_rfl)
    nlinarith
  have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hL0))) hζ
  simp only [c1, c2]
  nlinarith

end FrecInt

section FrecMain

variable {n p k r : ℕ} {lam : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ} {QL QR : KM k} {SR : Set (Mat p k)}

lemma Sys.Good.phi_cont (hG : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) : Continuous Φ := by
  obtain ⟨R₀, hR₀⟩ := hG.outer.ne
  exact (hG.land.smooth R₀ hR₀).continuous

lemma Sys.Good.phi_lip (hG : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) :
    ∃ C, 0 ≤ C ∧ ∀ Y Y', |Φ Y - Φ Y'| ≤ C * ‖Y - Y'‖ := by
  obtain ⟨C, hC0, hC⟩ := hG.land.lip
  obtain ⟨R₀, hR₀⟩ := hG.outer.ne
  exact ⟨C, hC0, hC R₀ hR₀⟩

lemma continuous_leafH_R (hΦ : Continuous Φ) (t : ℝ) (b : ℕ → KM k) (y : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ)
    (η : Fin (r + 1) → Mat n k) : Continuous fun R => leafH lam Φ t b y G η R := by
  unfold leafH LL
  have h1 : Continuous fun R : Mat p k => G * R := continuous_const.matrix_mul continuous_id
  have h2 : Continuous fun R : Mat p k => yᵀ * R := continuous_const.matrix_mul continuous_id
  exact (continuous_const.mul (hΦ.comp (((continuous_const_smul _).comp h1).add continuous_const))).add
    h2.matrix_trace

/-- The recursion only uses a Lipschitz landscape. No derivative is required. -/
structure RecData (lam : ℝ) (π₀ : Measure (Mat p k)) (Φ : Mat n k → ℝ)
    (QR : KM k) (SR : Set (Mat p k)) : Prop where
  hp : 0 < p
  hlam : 0 < lam
  outer : Outer QR SR π₀
  phi_cont : Continuous Φ
  phi_lip : ∃ C, 0 ≤ C ∧ ∀ Y Y', |Φ Y - Φ Y'| ≤ C * ‖Y - Y'‖

lemma Sys.Good.recData (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) :
    RecData lam π₀ Φ QR SR := ⟨h.hp, h.hlam, h.outer, h.phi_cont, h.phi_lip⟩

lemma RecData.leaf_int (hG : RecData lam π₀ Φ QR SR) (t : ℝ) (b : ℕ → KM k) (y : Mat p k)
    (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) :
    Integrable (fun R => exp (leafH lam Φ t b y G η R)) π₀ := by
  have := hG.outer.fin
  have hc := continuous_leafH_R (lam := lam) hG.phi_cont t b y G η
  obtain ⟨C, hC⟩ := hG.outer.cpt.exists_bound_of_continuousOn hc.continuousOn
  refine (integrable_const (exp C)).mono' (Real.continuous_exp.comp hc).aestronglyMeasurable ?_
  filter_upwards [hG.outer.ae_mem] with R hR
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.2 ((le_abs_self _).trans (hC R hR))

lemma Sys.Good.leaf_int (hG : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (t : ℝ) (b : ℕ → KM k) (y : Mat p k)
    (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) :
    Integrable (fun R => exp (leafH lam Φ t b y G η R)) π₀ :=
  hG.recData.leaf_int t b y G η

lemma frec_zero (s : State k) (y : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) :
    Frec lam π₀ Φ s 0 y G η = log (∫ R, exp (leafH lam Φ s.1 s.2.2 y G η R) ∂π₀) := rfl

lemma frec_succ (s : State k) (m : ℕ) (y : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) :
    Frec lam π₀ Φ s (m + 1) y G η = (zt r (r - m))⁻¹ * log (∫ e, exp (zt r (r - m) *
      Frec lam π₀ Φ s m (y + Xof e.2 * msq (Dinc n p lam s.2.1 (r - m))) G
        (Function.update η ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ (Xof e.1))) ∂nuL n p k) := rfl

lemma zt_nonneg' (r l : ℕ) : 0 ≤ zt r l := by unfold zt dl; positivity

/-- Every level of the recursion is Lipschitz, with the constant of the leaf. -/
theorem RecData.frec_lip (hG : RecData lam π₀ Φ QR SR) (s : State k) :
    ∃ L, 0 ≤ L ∧ ∀ m, LipF L (Frec (r := r) lam π₀ Φ s m) := by
  obtain ⟨CR, hCR0, hCR⟩ := hG.outer.bdd
  obtain ⟨CΦ, hC0, hC⟩ := hG.phi_lip
  have hlam : 0 ≤ lam := hG.hlam.le
  have : NeZero π₀ := ⟨hG.outer.nz⟩
  refine ⟨L0c n p k r lam CΦ CR s.1 s.2.2, L0c_nonneg hlam hC0 hCR0 _, fun m => ?_⟩
  induction m with
  | zero =>
    intro y G η y' G' η'
    rw [frec_zero, frec_zero]
    have hi0 : ∀ x : Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k),
        Integrable (fun R => exp (leafH lam Φ s.1 s.2.2 x.1 x.2.1 x.2.2 R)) π₀ := fun x =>
      hG.leaf_int s.1 s.2.2 x.1 x.2.1 x.2.2
    have hae : ∀ᵐ R ∂π₀, leafH lam Φ s.1 s.2.2 y G η R ≤ leafH lam Φ s.1 s.2.2 y' G' η' R +
        L0c n p k r lam CΦ CR s.1 s.2.2 * ddF y G η y' G' η' := by
      filter_upwards [hG.outer.ae_mem] with R hR
      exact leafH_le hlam hC0 hC s.2.2 (hCR R hR) y G η y' G' η'
    exact log_integral_exp_le (ν := π₀)
      (h := fun (x : Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k)) R =>
        leafH lam Φ s.1 s.2.2 x.1 x.2.1 x.2.2 R) hi0 (x := (y, G, η)) (x' := (y', G', η'))
      (L := L0c n p k r lam CΦ CR s.1 s.2.2) (d := fun x x' => ddF x.1 x.2.1 x.2.2 x'.1 x'.2.1 x'.2.2) hae
  | succ m ih =>
    intro y G η y' G' η'
    rw [frec_succ, frec_succ]
    set ζ := zt r (r - m)
    have hζ : 0 ≤ ζ := zt_nonneg' _ _
    rcases hζ.eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [_root_.inv_zero, zero_mul, zero_add]
      exact mul_nonneg (L0c_nonneg hlam hC0 hCR0 _) (ddF_nonneg _ _ _ _ _ _)
    set D := Dinc n p lam s.2.1 (r - m)
    set j : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
    have hi : ∀ x : Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k),
        Integrable (fun e : (Fin n × Fin k → ℝ) × (Fin p × Fin k → ℝ) => exp (ζ * Frec lam π₀ Φ s m
          (x.1 + Xof e.2 * msq D) x.2.1 (Function.update x.2.2 j (Xof e.1)))) (nuL n p k) := fun x =>
      LipF.integrable_level (F := Frec lam π₀ Φ s m) (L0c_nonneg hlam hC0 hCR0 _) ih hζ D j x.1 x.2.1 x.2.2
    have hae : ∀ᵐ e ∂(nuL n p k), ζ * Frec lam π₀ Φ s m (y + Xof e.2 * msq D) G (Function.update η j (Xof e.1)) ≤
        ζ * Frec lam π₀ Φ s m (y' + Xof e.2 * msq D) G' (Function.update η' j (Xof e.1)) +
          ζ * L0c n p k r lam CΦ CR s.1 s.2.2 * ddF y G η y' G' η' := by
      refine Eventually.of_forall fun e => ?_
      have h1 := ih (y + Xof e.2 * msq D) G (Function.update η j (Xof e.1)) (y' + Xof e.2 * msq D) G'
        (Function.update η' j (Xof e.1))
      have h2 : ddF (y + Xof e.2 * msq D) G (Function.update η j (Xof e.1)) (y' + Xof e.2 * msq D) G'
          (Function.update η' j (Xof e.1)) ≤ ddF y G η y' G' η' := by
        simp only [ddF, add_sub_add_right_eq_sub]
        have := sum_norm_update_sub' η η' j (Xof e.1)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (L0c_nonneg hlam hC0 hCR0 s.2.2 (n := n) (p := p) (r := r)
        (t := s.1))
      have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h3)) hζ
      linarith
    have key := log_integral_exp_le (ν := nuL n p k)
      (h := fun (x : Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k))
        (e : (Fin n × Fin k → ℝ) × (Fin p × Fin k → ℝ)) =>
          ζ * Frec lam π₀ Φ s m (x.1 + Xof e.2 * msq D) x.2.1 (Function.update x.2.2 j (Xof e.1)))
      hi (x := (y, G, η)) (x' := (y', G', η')) (L := ζ * L0c n p k r lam CΦ CR s.1 s.2.2)
      (d := fun x x' => ddF x.1 x.2.1 x.2.2 x'.1 x'.2.1 x'.2.2) hae
    have := mul_le_mul_of_nonneg_left key (inv_nonneg.2 hζ)
    calc _ ≤ _ := this
      _ = _ := by field_simp

theorem Sys.Good.frec_lip (hG : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (s : State k) :
    ∃ L, 0 ≤ L ∧ ∀ m, LipF L (Frec (r := r) lam π₀ Φ s m) :=
  hG.recData.frec_lip s

end FrecMain

/-! ### Convexity of the leaf -/

section LeafConvex

variable {n p k r : ℕ}

/-- The variables `(y, G, η)`. -/
abbrev X3 (n p k r : ℕ) := Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k)

/-- `(y, G, η) ↦ 𝖫_R(G, η)` as a linear map. -/
def LLlin (t : ℝ) (b : ℕ → KM k) (R : Mat p k) : X3 n p k r →ₗ[ℝ] Mat n k where
  toFun x := LL t b R x.2.1 x.2.2
  map_add' x x' := by
    simp only [LL, Prod.snd_add, Prod.fst_add, Matrix.add_mul, smul_add, Pi.add_apply, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [LL, Prod.smul_snd, Prod.smul_fst, Matrix.smul_mul, Pi.smul_apply, RingHom.id_apply, smul_add,
      Finset.smul_sum]
    rw [smul_comm]

lemma LLlin_apply (t : ℝ) (b : ℕ → KM k) (R : Mat p k) (x : X3 n p k r) : LLlin t b R x = LL t b R x.2.1 x.2.2 := rfl

lemma LL_frob_le (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {QR : KM k} {b : ℕ → KM k} (hb : MonoT r b)
    (hbr : b r = t • QR) {R : Mat p k} (hR : OnShell (p : ℝ) QR R) {c κ : ℝ} (hκ : 0 ≤ κ) (hc0 : 0 ≤ c)
    (hc : (c • (1 : KM k) - κ • QR).PosSemidef) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) :
    κ * frob (LL t b R G η) (LL t b R G η) ≤ c * (frob G G + ∑ l, frob (η l) (η l)) := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => LL_row_le hp ht hb hbr hR hκ hc0 hc G η i
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at h
  have e1 : frob (LL t b R G η) (LL t b R G η) = ∑ i, ∑ a, LL t b R G η i a ^ 2 := by
    simp only [frob, pow_two]
  have e2 : frob G G + ∑ l, frob (η l) (η l) = ∑ i, ∑ j, G i j ^ 2 + ∑ i, ∑ l : Fin (r + 1), ∑ a, η l i a ^ 2 := by
    simp only [frob, pow_two]
    congr 1
    rw [Finset.sum_comm]
  rw [e1, e2]; exact h

lemma quadId_G : QuadId fun x : X3 n p k r => frob x.2.1 x.2.1 := fun x y a b hab => by
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub, Prod.fst_sub]
  exact quadId_frob _ _ a b hab

lemma quadId_eta (m : Fin (r + 1)) : QuadId fun x : X3 n p k r => frob (x.2.2 m) (x.2.2 m) := fun x y a b hab => by
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
  exact quadId_frob _ _ a b hab

lemma quadId_chiL (c : ℝ) (l : ℕ) : QuadId fun x : X3 n p k r => chiL c l x.2.1 x.2.2 := by
  unfold chiL
  exact (quadId_G.add (QuadId.sum Finset.univ fun m _ => (quadId_eta m).ite _)).const_mul _

lemma chiL_r (c : ℝ) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) :
    chiL c r G η = c / 2 * (frob G G + ∑ l, frob (η l) (η l)) := by
  unfold chiL
  congr 2
  exact Finset.sum_congr rfl fun m _ => if_pos (Nat.lt_succ_iff.1 m.2)

/-- **Leaf**: `−λΦ(𝖫_R) + tr(yᵀR) + χ_r` is convex in `(y, G, η)`. -/
lemma leaf_convex (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {QR : KM k} {b : ℕ → KM k} (hb : MonoT r b)
    (hbr : b r = t • QR) {R : Mat p k} (hR : OnShell (p : ℝ) QR R) {lam K c : ℝ} (hlam : 0 ≤ lam) (hK : 0 ≤ K)
    (hc0 : 0 ≤ c) (hc : (c • (1 : KM k) - (lam * K) • QR).PosSemidef) {Φ : Mat n k → ℝ} (hH : HessLe K Φ) :
    ConvexOn ℝ Set.univ fun x : X3 n p k r => leafH lam Φ t b x.1 x.2.1 x.2.2 R + chiL c r x.2.1 x.2.2 := by
  set q : X3 n p k r → ℝ := fun x => c / 2 * (frob x.2.1 x.2.1 + ∑ l, frob (x.2.2 l) (x.2.2 l)) -
    lam * K / 2 * frob (LLlin t b R x) (LLlin t b R x)
  have hq : QuadId q := by
    refine QuadId.sub ((quadId_G.add (QuadId.sum Finset.univ fun m _ => quadId_eta m)).const_mul _)
      ((quadId_frob.comp (LLlin t b R)).const_mul _)
  have hq0 : ∀ x, 0 ≤ q x := fun x => by
    have := LL_frob_le hp ht hb hbr hR (mul_nonneg hlam hK) hc0 hc x.2.1 x.2.2
    simp only [q, LLlin_apply]; linarith
  have h1 : ConvexOn ℝ Set.univ fun x : X3 n p k r => lam * (K / 2 * frob (LLlin t b R x) (LLlin t b R x) -
      Φ (LLlin t b R x)) := (hH.comp_linearMap (LLlin t b R)).smul hlam
  have h2 : ConvexOn ℝ Set.univ fun x : X3 n p k r => trace (x.1ᵀ * R) := by
    refine convexOn_of_affine fun x y a b' hab => ?_
    simp only [Prod.fst_add, Prod.smul_fst, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
      Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  have := (h1.add (hq.convexOn hq0)).add h2
  refine this.congr fun x _ => ?_
  simp only [q, leafH, chiL_r, LLlin_apply, Pi.add_apply, smul_eq_mul]
  ring

lemma chiL_update (c : ℝ) {l : ℕ} (j : Fin (r + 1)) (hj : (j : ℕ) = l + 1) (G : Matrix (Fin n) (Fin p) ℝ)
    (η : Fin (r + 1) → Mat n k) (v : Mat n k) :
    chiL c (l + 1) G (Function.update η j v) = chiL c l G η + c / 2 * frob v v := by
  unfold chiL
  have e : ∀ m : Fin (r + 1), (if (m : ℕ) ≤ l + 1 then frob (Function.update η j v m) (Function.update η j v m)
      else 0) = (if (m : ℕ) ≤ l then frob (η m) (η m) else 0) + (if m = j then frob v v else 0) := fun m => by
    by_cases hm : m = j
    · subst hm; simp [hj]
    · have : (m : ℕ) ≠ l + 1 := fun h => hm (Fin.ext (h.trans hj.symm))
      simp only [Function.update_of_ne hm, hm, if_false, add_zero]
      by_cases h1 : (m : ℕ) ≤ l
      · simp [h1, Nat.le_succ_of_le h1]
      · have h2 : ¬ (m : ℕ) ≤ l + 1 := by omega
        simp [h1, h2]
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

end LeafConvex

/-! ### Convexity along the recursion -/

section Rec

variable {n p k r : ℕ} {lam K c : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ} {QL QR : KM k}
  {SR : Set (Mat p k)} {s : State k}

lemma integral_exp_add_const {E : Type*} [MeasurableSpace E] (ν : Measure E) (h : E → ℝ) (C : ℝ) :
    ∫ e, exp (h e + C) ∂ν = exp C * ∫ e, exp (h e) ∂ν := by
  rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun e => by
    simp only; rw [exp_add, mul_comm])

lemma log_integral_exp_add_const {E : Type*} [MeasurableSpace E] {ν : Measure E} [NeZero ν] {h : E → ℝ}
    (hi : Integrable (fun e => exp (h e)) ν) (C : ℝ) :
    log (∫ e, exp (h e + C) ∂ν) = log (∫ e, exp (h e) ∂ν) + C := by
  rw [integral_exp_add_const, Real.log_mul (exp_pos _).ne' (integral_exp_pos hi).ne', Real.log_exp, add_comm]

theorem fhat_convex_lip (hG : RecData lam π₀ Φ QR SR) (hK : 0 ≤ K) (hH : HessLe K Φ) (hc0 : 0 ≤ c)
    (hc : (c • (1 : KM k) - (lam * K) • QR).PosSemidef) (hs : SEps r QL QR ε s) :
    ∀ m ≤ r, ConvexOn ℝ Set.univ fun x : X3 n p k r => Fhat lam π₀ Φ s c (r - m) x.1 x.2.1 x.2.2 := by
  have hlam : 0 ≤ lam := hG.hlam.le
  have : NeZero π₀ := ⟨hG.outer.nz⟩
  obtain ⟨L, hL0, hL⟩ := hG.frec_lip (r := r) s
  intro m hm
  induction m with
  | zero =>
    have e : ∀ x : X3 n p k r, Fhat lam π₀ Φ s c (r - 0) x.1 x.2.1 x.2.2 =
        log (∫ R, exp (leafH lam Φ s.1 s.2.2 x.1 x.2.1 x.2.2 R + chiL c r x.2.1 x.2.2) ∂π₀) := fun x => by
      rw [log_integral_exp_add_const (hG.leaf_int _ _ _ _ _)]
      simp only [Fhat, Nat.sub_zero, Nat.sub_self, frec_zero]
    refine (convexOn_log_integral_exp (ν := π₀)
      (g := fun (x : X3 n p k r) R => leafH lam Φ s.1 s.2.2 x.1 x.2.1 x.2.2 R + chiL c r x.2.1 x.2.2) ?_ ?_ ?_).congr
      fun x _ => (e x).symm
    · filter_upwards [hG.outer.ae_mem] with R hR
      exact leaf_convex hG.hp hs.t hs.b hs.br (hG.outer.shell R hR) hlam hK hc0 hc hH
    · intro x
      have := (hG.leaf_int s.1 s.2.2 x.1 x.2.1 x.2.2).const_mul (exp (chiL c r x.2.1 x.2.2))
      refine this.congr (Eventually.of_forall fun R => ?_)
      simp only; rw [exp_add, mul_comm]
    · intro x
      exact ((continuous_leafH_R (lam := lam) hG.phi_cont s.1 s.2.2 x.1 x.2.1 x.2.2).add
        continuous_const).aestronglyMeasurable
  | succ m ih =>
    have ih := ih (Nat.le_of_succ_le hm)
    set l := r - (m + 1)
    have hl1 : r - m = l + 1 := by omega
    have hrl : r - l = m + 1 := by omega
    set ζ := zt r (r - m)
    have hζ : 0 < ζ := by
      simp only [ζ, zt, dl]; rw [hl1]; positivity
    set D := Dinc n p lam s.2.1 (r - m)
    set j : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
    have hj : (j : ℕ) = l + 1 := hl1
    -- the exponent
    set g : X3 n p k r → (Fin n × Fin k → ℝ) × (Fin p × Fin k → ℝ) → ℝ := fun x e =>
      ζ * Fhat lam π₀ Φ s c (r - m) (x.1 + Xof e.2 * msq D) x.2.1 (Function.update x.2.2 j (Xof e.1)) -
        ζ * (c / 2 * frob (Xof e.1) (Xof e.1))
    have hg : ∀ x e, g x e = ζ * Frec lam π₀ Φ s m (x.1 + Xof e.2 * msq D) x.2.1 (Function.update x.2.2 j (Xof e.1)) +
        ζ * chiL c l x.2.1 x.2.2 := fun x e => by
      simp only [g, Fhat]
      rw [show r - (r - m) = m by omega, hl1, chiL_update c j hj]
      ring
    have hi : ∀ x : X3 n p k r, Integrable (fun e => exp (ζ * Frec lam π₀ Φ s m (x.1 + Xof e.2 * msq D) x.2.1
        (Function.update x.2.2 j (Xof e.1)))) (nuL n p k) := fun x =>
      LipF.integrable_level (F := Frec lam π₀ Φ s m) hL0 (hL m) hζ.le D j x.1 x.2.1 x.2.2
    have e : ∀ x : X3 n p k r, Fhat lam π₀ Φ s c l x.1 x.2.1 x.2.2 = ζ⁻¹ * log (∫ e, exp (g x e) ∂nuL n p k) := by
      intro x
      simp_rw [hg]
      rw [log_integral_exp_add_const (hi x)]
      simp only [Fhat]
      rw [hrl, frec_succ, mul_add, ← mul_assoc, inv_mul_cancel₀ hζ.ne', one_mul]
    have hconv : ConvexOn ℝ Set.univ fun x : X3 n p k r => log (∫ e, exp (g x e) ∂nuL n p k) := by
      refine convexOn_log_integral_exp (Eventually.of_forall fun e => ?_) (fun x => ?_) (fun x => ?_)
      · have h1 : ConvexOn ℝ Set.univ fun x : X3 n p k r =>
            Fhat lam π₀ Φ s c (r - m) (x.1 + Xof e.2 * msq D) x.2.1 (Function.update x.2.2 j (Xof e.1)) := by
          refine convexOn_comp_affine (T := fun x : X3 n p k r =>
            ((x.1 + Xof e.2 * msq D, x.2.1, Function.update x.2.2 j (Xof e.1)) : X3 n p k r)) ih fun x y a b hab => ?_
          ext1
          · simp only [Prod.fst_add, Prod.smul_fst, smul_add]
            rw [add_add_add_comm, ← add_smul, hab, one_smul]
          ext1
          · rfl
          · funext i
            by_cases hi : i = j
            · subst hi; simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Function.update_self]
              rw [← add_smul, hab, one_smul]
            · simp [Function.update_of_ne hi]
        exact (h1.smul hζ.le).sub (concaveOn_const _ convex_univ)
      · simp_rw [hg]
        have := (hi x).const_mul (exp (ζ * chiL c l x.2.1 x.2.2))
        refine this.congr (Eventually.of_forall fun e => ?_)
        simp only; rw [exp_add, mul_comm]
      · have hcont := (hL m).continuous_level ζ D j x.1 x.2.1 x.2.2
        have : g x = fun e => log (exp (ζ * Frec lam π₀ Φ s m (x.1 + Xof e.2 * msq D) x.2.1
            (Function.update x.2.2 j (Xof e.1)))) + ζ * chiL c l x.2.1 x.2.2 := by
          funext e; rw [hg, Real.log_exp]
        rw [this]
        exact ((Real.measurable_log.comp hcont.measurable).add_const _).aestronglyMeasurable
    refine (hconv.smul (inv_nonneg.2 hζ.le)).congr fun x _ => ?_
    simp only [smul_eq_mul]; exact (e x).symm

theorem fhat_convex (hG : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hK : 0 ≤ K) (hH : HessLe K Φ) (hc0 : 0 ≤ c)
    (hc : (c • (1 : KM k) - (lam * K) • QR).PosSemidef) (hs : SEps r QL QR ε s) :
    ∀ m ≤ r, ConvexOn ℝ Set.univ fun x : X3 n p k r => Fhat lam π₀ Φ s c (r - m) x.1 x.2.1 x.2.2 :=
  fhat_convex_lip hG.recData hK hH hc0 hc hs

end Rec

/-! ### The potential -/

section Pot

variable {n p k r : ℕ}

lemma QuadId.comp' {D D' : Type*} [AddCommGroup D] [Module ℝ D] [AddCommGroup D'] [Module ℝ D'] {q : D' → ℝ}
    (h : QuadId q) {T : D → D'} (hT1 : ∀ x y : D, ∀ a b : ℝ, a + b = 1 → T (a • x + b • y) = a • T x + b • T y)
    (hT2 : ∀ x y, T (x - y) = T x - T y) : QuadId fun x => q (T x) := fun x y a b hab => by
  simp only; rw [hT1 x y a b hab, hT2, h _ _ a b hab]

/-- The increment `y_l − y_{l−1}` of the outer field. -/
def dY (l : Fin (r + 1)) (x : Dis n p k r) : Mat p k :=
  x.2.2 l - if h : (l : ℕ) = 0 then 0 else x.2.2 ⟨l - 1, by omega⟩

lemma dY_comb (l : Fin (r + 1)) (x y : Dis n p k r) (a b : ℝ) (hab : a + b = 1) :
    dY l (a • x + b • y) = a • dY l x + b • dY l y := by
  unfold dY
  by_cases h : (l : ℕ) = 0
  · simp [h]
  · simp only [h, dite_false, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_sub]; abel

lemma dY_sub (l : Fin (r + 1)) (x y : Dis n p k r) : dY l (x - y) = dY l x - dY l y := by
  unfold dY
  by_cases h : (l : ℕ) = 0
  · simp [h]
  · simp only [h, dite_false, Prod.snd_sub, Pi.sub_apply]; abel

lemma vref_eq (lam : ℝ) (s : State k) (x : Dis n p k r) :
    Vref lam s x = 1 / 2 * frob x.1 x.1 + 1 / 2 * ∑ l, frob (x.2.1 l) (x.2.1 l) +
      1 / 2 * ∑ l : Fin (r + 1), trace (dY l x * (Dinc n p lam s.2.1 l)⁻¹ * (dY l x)ᵀ) := rfl

lemma frob_self_nonneg' {a c : ℕ} (A : Matrix (Fin a) (Fin c) ℝ) : 0 ≤ frob A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma trace_quad_nonneg {a c : ℕ} {M : Matrix (Fin c) (Fin c) ℝ} (hM : M.PosSemidef) (X : Matrix (Fin a) (Fin c) ℝ) :
    0 ≤ trace (X * M * Xᵀ) := by
  have := (hM.mul_mul_conjTranspose_same X).trace_nonneg
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

lemma dinc_psd {QL QR : KM k} {ε : ℝ} {s : State k} (hs : SEps r QL QR ε s) (hε : 0 < ε) (lam : ℝ)
    (l : Fin (r + 1)) : (Dinc n p lam s.2.1 l).PosSemidef := by
  unfold Dinc prevM
  refine PosSemidef.smul ?_ (by positivity)
  by_cases h : (l : ℕ) = 0
  · simp only [h, if_true, sub_zero]
    have h1 := hs.a0
    have h2 : (ε • (1 : KM k)).PosSemidef := PosSemidef.one.smul hε.le
    simpa using h1.add h2
  · simp only [h, if_false]
    obtain ⟨l', hl'⟩ : ∃ l', (l : ℕ) = l' + 1 := ⟨l - 1, by omega⟩
    have h1 := hs.ainc l' (by omega)
    have h2 : ((ε * dl r) • (1 : KM k)).PosSemidef := PosSemidef.one.smul (by unfold dl; positivity)
    have := h1.add h2
    rw [sub_add_cancel] at this
    rw [hl']; simpa using this

/-- `(G, η, y) ↦ (0, G, η)`. -/
def toX3 (x : Dis n p k r) : X3 n p k r := (0, x.1, x.2.1)

lemma toX3_comb (x y : Dis n p k r) (a b : ℝ) (hab : a + b = 1) : toX3 (a • x + b • y) = a • toX3 x + b • toX3 y := by
  simp [toX3]

lemma toX3_sub (x y : Dis n p k r) : toX3 (x - y) = toX3 x - toX3 y := by simp [toX3]

lemma chiL_le (c : ℝ) (hc0 : 0 ≤ c) (l : ℕ) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) :
    chiL c l G η ≤ c / 2 * (frob G G + ∑ m, frob (η m) (η m)) := by
  unfold chiL
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun m _ => ?_)) (by positivity)
  split_ifs
  · exact le_rfl
  · exact frob_self_nonneg' _

/-- **The potential**: `U_τ − δ Σ_l F̂_l` is convex. -/
theorem pot_convex {lam c : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ} {QL QR : KM k} {ε : ℝ} {s : State k}
    (hlam : 0 ≤ lam) (hΦ : ConvexOn ℝ Set.univ Φ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : SEps r QL QR ε s) (hε : 0 < ε)
    (τ : Mat p k) :
    ConvexOn ℝ Set.univ fun x : Dis n p k r => Upot lam π₀ Φ s τ x -
      dl r * ∑ l : Fin (r + 1), Fhat lam π₀ Φ s c l (x.2.2 l) x.1 x.2.1 := by
  set Q : Dis n p k r → ℝ := fun x => Vref lam s x - dl r * ∑ l : Fin (r + 1), chiL c l x.1 x.2.1
  have hQ : QuadId Q := by
    have h1 : QuadId fun x : Dis n p k r => Vref lam s x := by
      simp_rw [vref_eq]
      have hG : QuadId fun x : Dis n p k r => frob x.1 x.1 := fun x y a b hab => by
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub]; exact quadId_frob _ _ a b hab
      have hη : ∀ l : Fin (r + 1), QuadId fun x : Dis n p k r => frob (x.2.1 l) (x.2.1 l) := fun l x y a b hab => by
        simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub, Prod.fst_sub,
          Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
        exact quadId_frob _ _ a b hab
      have hy : ∀ l : Fin (r + 1), QuadId fun x : Dis n p k r =>
          trace (dY l x * (Dinc n p lam s.2.1 l)⁻¹ * (dY l x)ᵀ) := fun l =>
        (quadId_trace _).comp' (dY_comb l) (dY_sub l)
      exact ((hG.const_mul _).add ((QuadId.sum Finset.univ fun l _ => hη l).const_mul _)).add
        ((QuadId.sum Finset.univ fun l _ => hy l).const_mul _)
    have h2 : QuadId fun x : Dis n p k r => dl r * ∑ l : Fin (r + 1), chiL c l x.1 x.2.1 :=
      (QuadId.sum (Finset.univ : Finset (Fin (r + 1))) fun l _ => (quadId_chiL c (l : ℕ)).comp' toX3_comb toX3_sub).const_mul _
    exact h1.sub h2
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => by
    simp only [Q, vref_eq]
    have hy : 0 ≤ ∑ l : Fin (r + 1), trace (dY l x * (Dinc n p lam s.2.1 l)⁻¹ * (dY l x)ᵀ) :=
      Finset.sum_nonneg fun l _ => trace_quad_nonneg (dinc_psd hs hε lam l).inv _
    have hN : 0 ≤ frob x.1 x.1 + ∑ m, frob (x.2.1 m) (x.2.1 m) :=
      add_nonneg (frob_self_nonneg' _) (Finset.sum_nonneg fun _ _ => frob_self_nonneg' _)
    have hχ : dl r * ∑ l : Fin (r + 1), chiL c l x.1 x.2.1 ≤ c / 2 * (frob x.1 x.1 + ∑ m, frob (x.2.1 m) (x.2.1 m)) := by
      have := Finset.sum_le_sum fun (l : Fin (r + 1)) (_ : l ∈ Finset.univ) => chiL_le c hc0 l x.1 x.2.1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have hd : dl r * ((r + 1 : ℕ) : ℝ) = 1 := by unfold dl; push_cast; field_simp
      calc dl r * ∑ l : Fin (r + 1), chiL c l x.1 x.2.1 ≤ dl r * (((r + 1 : ℕ) : ℝ) *
            (c / 2 * (frob x.1 x.1 + ∑ m, frob (x.2.1 m) (x.2.1 m)))) :=
            mul_le_mul_of_nonneg_left this (by unfold dl; positivity)
        _ = _ := by rw [← mul_assoc, hd, one_mul]
    nlinarith
  have hphi : ConvexOn ℝ Set.univ fun x : Dis n p k r => lam * Φ (LL s.1 s.2.2 τ x.1 x.2.1) := by
    refine (convexOn_comp_affine hΦ (T := fun x : Dis n p k r => LLlin s.1 s.2.2 τ (toX3 x)) ?_).smul hlam
    intro x y a b hab
    rw [toX3_comb x y a b hab, map_add, map_smul, map_smul]
  have htr : ConvexOn ℝ Set.univ fun x : Dis n p k r => -trace ((x.2.2 (Fin.last r))ᵀ * τ) := by
    refine convexOn_of_affine fun x y a b hab => ?_
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
    ring
  refine (((hQ.convexOn hQ0).add hphi).add htr).congr fun x _ => ?_
  simp only [Q, Upot, Fhat, Finset.sum_add_distrib, Pi.add_apply]
  ring

end Pot

/-! ### `lem:logconc` -/

/-- **`lem:logconc`** (log-concavity): if `λK‖Q_R‖_op ≤ c ≤ 1`, then each `F̂_l` is jointly convex in `(y,G,η)`, and
`∇²U_τ ⪰ δ Σ_l ∇²F̂_l ⪰ 0` for `τ ∈ I_R` (in the form: `U_τ − δ Σ_l F̂_l` is convex). -/
theorem lem_logconc {n p k r : ℕ} {QL QR : KM k} {SR : Set (Mat p k)} {lam K ε c : ℝ} {π₀ : Measure (Mat p k)}
    {Φ : Mat n k → ℝ} (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hΦ : ConvexOn ℝ Set.univ Φ) (hK : 0 ≤ K) (hH : HessLe K Φ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : (c • (1 : KM k) - (lam * K) • QR).PosSemidef) {s : State k} (hs : SEps r QL QR ε s) :
    (∀ l ≤ r, ConvexOn ℝ Set.univ fun x : Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k) =>
      Fhat lam π₀ Φ s c l x.1 x.2.1 x.2.2) ∧
    ∀ τ ∈ SR, ConvexOn ℝ Set.univ fun x : Dis n p k r => Upot lam π₀ Φ s τ x -
      dl r * ∑ l : Fin (r + 1), Fhat lam π₀ Φ s c l (x.2.2 l) x.1 x.2.1 := by
  refine ⟨fun l hl => ?_, fun τ _ => pot_convex h.hlam.le hΦ hc0 hc1 hs hε.1 τ⟩
  have := fhat_convex h hK hH hc0 hc hs (r - l) (Nat.sub_le r l)
  rwa [Nat.sub_sub_self hl] at this

/-- **`lem:logconc` (a)**, with only the hypothesis it uses: if `K/2‖Y‖² − Φ` is convex (`HessLe K Φ`; no
convexity or differentiability of `Φ`) and `λK‖Q_R‖_op ≤ c`, each `F̂_l` is jointly convex. -/
theorem lem_logconc_a_lipschitz {n p k r : ℕ} {QL QR : KM k} {SR : Set (Mat p k)} {lam K ε c : ℝ} {π₀ : Measure (Mat p k)}
    {Φ : Mat n k → ℝ} (hp : 0 < p) (hlam : 0 < lam) (ho : Outer QR SR π₀)
    {L : ℝ≥0} (hΦ : LipschitzWith L Φ) (hK : 0 ≤ K) (hH : HessLe K Φ) (hc0 : 0 ≤ c)
    (hc : (c • (1 : KM k) - (lam * K) • QR).PosSemidef) {s : State k} (hs : SEps r QL QR ε s) :
    ∀ l ≤ r, ConvexOn ℝ Set.univ fun x : Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k) =>
      Fhat lam π₀ Φ s c l x.1 x.2.1 x.2.2 := fun l hl => by
  have h : RecData lam π₀ Φ QR SR :=
    ⟨hp, hlam, ho, hΦ.continuous, L, L.coe_nonneg, fun x y => by
      simpa only [Real.norm_eq_abs] using hΦ.norm_sub_le x y⟩
  have := fhat_convex_lip h hK hH hc0 hc hs (r - l) (Nat.sub_le r l)
  rwa [Nat.sub_sub_self hl] at this

theorem lem_logconc_a {n p k r : ℕ} {QL QR : KM k} {SR : Set (Mat p k)} {lam K ε c : ℝ} {π₀ : Measure (Mat p k)}
    {Φ : Mat n k → ℝ} (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hK : 0 ≤ K) (hH : HessLe K Φ) (hc0 : 0 ≤ c)
    (hc : (c • (1 : KM k) - (lam * K) • QR).PosSemidef) {s : State k} (hs : SEps r QL QR ε s) :
    ∀ l ≤ r, ConvexOn ℝ Set.univ fun x : Mat p k × Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k) =>
      Fhat lam π₀ Φ s c l x.1 x.2.1 x.2.2 := fun l hl => by
  have := fhat_convex h hK hH hc0 hc hs (r - l) (Nat.sub_le r l)
  rwa [Nat.sub_sub_self hl] at this

/-- **`lem:logconc` (b)**, with only the hypothesis it uses: if `Φ` is convex and `0 ≤ c ≤ 1`, then
`U_τ − δ Σ_l F̂_l` is convex (no bound on `D²Φ`). -/
theorem lem_logconc_b {n p k r : ℕ} {QL QR : KM k} {lam ε c : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ}
    (hlam : 0 ≤ lam) (hε : 0 < ε) (hΦ : ConvexOn ℝ Set.univ Φ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {s : State k}
    (hs : SEps r QL QR ε s) (τ : Mat p k) :
    ConvexOn ℝ Set.univ fun x : Dis n p k r => Upot lam π₀ Φ s τ x -
      dl r * ∑ l : Fin (r + 1), Fhat lam π₀ Φ s c l (x.2.2 l) x.1 x.2.1 :=
  pot_convex hlam hΦ hc0 hc1 hs hε τ

end GaussianComparison.Cascade
