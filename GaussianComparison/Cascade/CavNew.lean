/-
Paper V, `app:cavity`: the increment of the new column, and the average over the tree.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavCol
import GaussianComparison.Cascade.CavSync
import GaussianComparison.Cascade.FunctionalsB

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ} [hB : Fact B.OK]

/-- Two replicas. -/
lemma pi_two_av {C : Type} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] {G : Measure C} [IsProbabilityMeasure G] {F : C → C → ℝ} {A : ℝ}
    (hF : ∀ c c', |F c c'| ≤ A) : ∫ x : Fin 2 → C, F (x 0) (x 1) ∂Measure.pi (fun _ => G) = av2 G F := by
  have mp := (measurePreserving_finTwoArrow G)
  have h := mp_int mp (g := fun q : C × C => F q.1 q.2) (measurable_of_countable _).aestronglyMeasurable
  refine h.trans ?_
  have i : Integrable (fun q : C × C => F q.1 q.2) (G.prod G) :=
    (integrable_const A).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hF _ _)
  rw [integral_prod _ i]; rfl

/-- **The average of a function of the depth.** -/
lemma tree_avg (hr : 1 ≤ r) (F : ℕ → ℝ) : ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => F (meet c.1 c'.1)) ∂PO B T p = dl r * ∑ l ∈ range (r + 1), F l := by
  have h1 : ∀ l ≤ r, ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => if meet c.1 c'.1 = l then (1 : ℝ) else 0) ∂PO B T p = dl r := fun l hl => by
    rw [← meet_law (B := B) (T := T) (z := z) (s := s) (p := p) hr hl]
    unfold repE
    refine integral_congr_ae ?_
    filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
    exact (pi_two_av (F := fun c c' : Cf r p m => if meet c.1 c'.1 = l then (1 : ℝ) else 0) (A := 1) fun c c' => by split_ifs <;> simp).symm
  have e : ∀ c c' : Cf r p m, F (meet c.1 c'.1) = 1 * ∑ l ∈ range (r + 1), F l * if meet c.1 c'.1 = l then 1 else 0 := fun c c' => by
    rw [one_mul]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (meet_le _ _)))]
  have hA : ∀ l ∈ range (r + 1), |F l| ≤ ∑ l ∈ range (r + 1), |F l| := fun l hl => Finset.single_le_sum (f := fun l => |F l|) (fun _ _ => abs_nonneg _) hl
  simp only [e]
  have e2 : ∀ ω, av2 (Gs B r T z s p ω) (fun c c' => 1 * ∑ l ∈ range (r + 1), F l * if meet c.1 c'.1 = l then 1 else 0) =
      ∑ l ∈ range (r + 1), F l * av2 (Gs B r T z s p ω) (fun c c' => if meet c.1 c'.1 = l then (1 : ℝ) else 0) := fun ω => by
    have := av2_sum (G := Gs B r T z s p ω) (range (r + 1)) (F := fun l c c' => if l ∈ range (r + 1) then F l * if meet c.1 c'.1 = l then 1 else 0 else 0) (A := ∑ l ∈ range (r + 1), |F l|)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l c c' => by
        split_ifs with h h'
        · rw [mul_one]; exact hA l h
        · rw [mul_zero, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        · rw [abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _) 1
    have e3 : ∀ c c' : Cf r p m, ∑ l ∈ range (r + 1), (if l ∈ range (r + 1) then F l * if meet c.1 c'.1 = l then (1 : ℝ) else 0 else 0) = ∑ l ∈ range (r + 1), F l * if meet c.1 c'.1 = l then (1 : ℝ) else 0 :=
      fun c c' => Finset.sum_congr rfl fun l hl => by rw [if_pos hl]
    simp only [e3, one_mul] at this
    simp only [one_mul]
    rw [this]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [if_pos hl]
    unfold av2
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun c => by dsimp only; rw [← integral_const_mul])
  simp only [e2]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [integral_const_mul, h1 l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)), mul_comm]
  · intro l _
    refine Integrable.const_mul ?_ _
    refine (integrable_const (1 : ℝ)).mono' (meas_av2 (G := fun ω => Gs B r T z s p ω) meas_Gs (F := fun _ c c' => if meet c.1 c'.1 = l then (1 : ℝ) else 0) fun c c' => measurable_const).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    exact av2_abs zero_le_one fun c c' => by split_ifs <;> simp

/-! ### Bounds of the row averages -/

lemma RG_abs (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Fin p → Fin m) (a b : Fin k) : |RG B s x c c' a b| ≤ B.L ^ 2 * (s ^ 2 * x.1) := by
  unfold RG
  rw [Matrix.of_apply, abs_mul, abs_of_nonneg (sq_nonneg s)]
  have : |∑ i ∈ range x.1, B.G (B.y s x.2 c i) a * B.G (B.y s x.2 c' i) b| ≤ ∑ _i ∈ range x.1, B.L ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul, pow_two]; exact mul_le_mul (hB.out.hu.bG _ _) (hB.out.hu.bG _ _) (abs_nonneg _) hB.out.hu.L0)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have := mul_le_mul_of_nonneg_left this (sq_nonneg s); linarith

lemma RH_abs (x : ℕ × (ℕ × ℕ → ℝ)) (c : Fin p → Fin m) (a b : Fin k) : |RH B s x c a b| ≤ B.L * (s ^ 2 * x.1) := by
  unfold RH
  rw [Matrix.of_apply, abs_mul, abs_of_nonneg (sq_nonneg s)]
  have : |∑ i ∈ range x.1, B.Hs (B.y s x.2 c i) a b| ≤ ∑ _i ∈ range x.1, B.L :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hB.out.hu.bH _ _ _)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have := mul_le_mul_of_nonneg_left this (sq_nonneg s); linarith

lemma meas_rowsum {f : ℕ → (ℕ × ℕ → ℝ) → ℝ} (hf : ∀ i, Measurable (f i)) : Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => ∑ i ∈ range x.1, f i x.2 :=
  measurable_from_prod_countable_right fun n => Finset.measurable_fun_sum (range n) fun i _ => hf i

lemma meas_RG (c c' : Fin p → Fin m) (a b : Fin k) : Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => RG B s x c c' a b := by
  unfold RG; simp only [Matrix.of_apply]
  have h : ∀ (c : Fin p → Fin m) i a, Measurable fun g : ℕ × ℕ → ℝ => B.G (B.y s g c i) a := fun c i a =>
    (measurable_pi_apply a).comp (hB.out.hu.cG.measurable.comp (measurable_y B s c i))
  exact (meas_rowsum fun i => (h c i a).mul (h c' i b)).const_mul _

lemma meas_RH (c : Fin p → Fin m) (a b : Fin k) : Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => RH B s x c a b := by
  unfold RH; simp only [Matrix.of_apply]
  have h : ∀ i, Measurable fun g : ℕ × ℕ → ℝ => B.Hs (B.y s g c i) a b := fun i =>
    ((continuous_apply_apply a b).comp hB.out.hu.cH).measurable.comp (measurable_y B s c i)
  exact (meas_rowsum h).const_mul _

lemma meas_n1 {E : Type} [MeasurableSpace E] {M : E → KM k} (h : ∀ a b, Measurable fun x => M x a b) : Measurable fun x => n1 (M x) := by
  unfold n1; exact Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => (h a b).abs

/-- The bound of `eCI`. -/
def bCI (B : CavB k m) (s : ℝ) (n : ℕ) : ℝ := k ^ 2 * (B.L ^ 2 * (s ^ 2 * n) + B.α * B.L ^ 2) + k ^ 2 * (B.L * (s ^ 2 * n) + B.α * B.L)

section Bd

variable {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb')

include hR

lemma n1_RG (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Fin p → Fin m) {l : ℕ} (hl : l ≤ r) : |n1 (RG B s x c c' - B.α • ℓ l)| ≤ k ^ 2 * (B.L ^ 2 * (s ^ 2 * x.1) + B.α * B.L ^ 2) := by
  rw [abs_of_nonneg (n1_nonneg _)]
  refine n1_le fun a b => ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_sub _ _).trans (add_le_add (RG_abs x c c' a b) ?_)
  rw [abs_mul, abs_of_pos hB.out.hα]; exact mul_le_mul_of_nonneg_left (hR.bℓ l hl a b) hB.out.hα.le

lemma n1_RS (x : ℕ × (ℕ × ℕ → ℝ)) (c : Fin p → Fin m) : |n1 (RG B s x c c - B.α • Sb)| ≤ k ^ 2 * (B.L ^ 2 * (s ^ 2 * x.1) + B.α * B.L ^ 2) := by
  rw [abs_of_nonneg (n1_nonneg _)]
  refine n1_le fun a b => ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_sub _ _).trans (add_le_add (RG_abs x c c a b) ?_)
  rw [abs_mul, abs_of_pos hB.out.hα]; exact mul_le_mul_of_nonneg_left (hR.bS a b) hB.out.hα.le

lemma n1_RH (x : ℕ × (ℕ × ℕ → ℝ)) (c : Fin p → Fin m) : |n1 (RH B s x c - B.α • Hb')| ≤ k ^ 2 * (B.L * (s ^ 2 * x.1) + B.α * B.L) := by
  rw [abs_of_nonneg (n1_nonneg _)]
  refine n1_le fun a b => ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_sub _ _).trans (add_le_add (RH_abs x c a b) ?_)
  rw [abs_mul, abs_of_pos hB.out.hα]; exact mul_le_mul_of_nonneg_left (hR.bH a b) hB.out.hα.le

lemma eCI_int (hs : SOK s p) (hs1 : s ^ 2 ≤ 1) : Integrable (eCI B r T z s p ℓ Sb Hb') (PO B T p) := by
  obtain ⟨j1, -, -, -⟩ := pois_two (B := B) hs hs1
  have mp : MeasurePreserving (Prod.fst : OX k p T → ℕ × (ℕ × ℕ → ℝ)) (PO B T p) (B.Q p) := measurePreserving_fst
  have i1 : Integrable (fun x : ℕ × (ℕ × ℕ → ℝ) => 2 * (k ^ 2 * (B.L ^ 2 * (s ^ 2 * x.1) + B.α * B.L ^ 2)) + k ^ 2 * (B.L * (s ^ 2 * x.1) + B.α * B.L)) (B.Q p) :=
    (((((j1.const_mul _).const_mul _).add (integrable_const _)).const_mul _).const_mul _).add ((((j1.const_mul _).const_mul _).add (integrable_const _)).const_mul _)
  have i2 := (mp.integrable_comp i1.aestronglyMeasurable).2 i1
  have sm : ∀ (M : KM k) (c c' : Fin p → Fin m) a b, Measurable fun ω : OX k p T => (RG B s ω.1 c c' - M) a b := fun M c c' a b => by
    simp only [Matrix.sub_apply]; exact ((meas_RG c c' a b).comp measurable_fst).sub_const _
  have sh : ∀ (M : KM k) (c : Fin p → Fin m) a b, Measurable fun ω : OX k p T => (RH B s ω.1 c - M) a b := fun M c a b => by
    simp only [Matrix.sub_apply]; exact ((meas_RH c a b).comp measurable_fst).sub_const _
  have mE : Measurable (eCI B r T z s p ℓ Sb Hb') := by
    unfold eCI
    refine Measurable.add ?_ (Measurable.add ?_ ?_)
    · exact meas_av2 (G := fun ω => Gs B r T z s p ω) meas_Gs (F := fun ω c c' => n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1))) fun c c' => meas_n1 (sm _ _ _)
    · exact meas_avg (G := fun ω => Gs B r T z s p ω) meas_Gs (F := fun ω c => n1 (RG B s ω.1 c.2 c.2 - B.α • Sb)) fun c => meas_n1 (sm _ _ _)
    · exact meas_avg (G := fun ω => Gs B r T z s p ω) meas_Gs (F := fun ω c => n1 (RH B s ω.1 c.2 - B.α • Hb')) fun c => meas_n1 (sh _ _)
  have hα := hB.out.hα
  have hL := hB.out.hu.L0
  refine i2.mono' mE.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  unfold eCI
  have b1 : |av2 (Gs B r T z s p ω) (fun c c' => n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1)))| ≤ _ := av2_abs (by positivity) fun c c' => n1_RG hR ω.1 c.2 c'.2 (meet_le c.1 c'.1)
  have b2 : |∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • Sb) ∂Gs B r T z s p ω| ≤ _ := avg_le (by positivity) fun c => n1_RS hR ω.1 c.2
  have b3 : |∫ c, n1 (RH B s ω.1 c.2 - B.α • Hb') ∂Gs B r T z s p ω| ≤ _ := avg_le (by positivity) fun c => n1_RH hR ω.1 c.2
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le (∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • Sb) ∂Gs B r T z s p ω) (∫ c, n1 (RH B s ω.1 c.2 - B.α • Hb') ∂Gs B r T z s p ω)
  simp only [Function.comp]
  linarith

end Bd

lemma eTI_bd {νb : Fin m → ℝ} (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1) (c : Fin p → Fin m) : |(∑ x, |typ c x - νb x| : ℝ)| ≤ m := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  calc _ ≤ ∑ _x : Fin m, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        have := typ_mem c x; have := hν x; rw [abs_le]; constructor <;> linarith
    _ = _ := by simp

lemma eTI_int {νb : Fin m → ℝ} (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1) : Integrable (eTI B r T z s p νb) (PO B T p) := by
  refine (integrable_const (m : ℝ)).mono' (meas_avg (G := fun ω => Gs B r T z s p ω) meas_Gs (F := fun ω c => ∑ x, |typ c.2 x - νb x|) fun c => measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  exact avg_le (Nat.cast_nonneg m) fun c => eTI_bd hν c.2

/-! ### The distance of the new column from its limit -/

/-- The limit of the deterministic part. -/
def fN (B : CavB k m) (r : ℕ) (Hb' : KM k) (νb : Fin m → ℝ) (x : Fin m) : ℝ :=
  -(B.lam / 2) * (B.V x ⬝ᵥ ((B.α • Hb') *ᵥ B.V x)) + (-(B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * (B.V x ⬝ᵥ B.V x)) - Ux B νb x)

/-- The limit covariance. -/
def bN (B : CavB k m) (r : ℕ) (ℓ : ℕ → KM k) (l : ℕ) : KM k := (B.lam ^ 2 * B.α) • (ℓ l + (B.c * (1 + l * dl r)) • 1)

/-- The limit covariance on the diagonal. -/
def bdN (B : CavB k m) (r : ℕ) (Sb : KM k) : KM k := (B.lam ^ 2 * B.α) • (Sb + (B.c * (1 + r * dl r)) • 1)

lemma quad_n1 (M : KM k) (x : Fin m) : |B.V x ⬝ᵥ (M *ᵥ B.V x)| ≤ n1 M := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  unfold n1
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [abs_mul, abs_mul]
  have h1 := V_abs hB.out x a
  have h2 := V_abs hB.out x b
  calc _ ≤ 1 * (|M a b| * 1) := mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (by positivity) zero_le_one
    _ = _ := by ring

/-- `(p+1)^{−1/4}`. -/
def τp (p : ℕ) : ℝ := ((p : ℝ) + 1) ^ (-(1 / 4) : ℝ)

lemma θ_near (hp : 0 < p) (hz : Z3 z) {Hb' : KM k} {νb : Fin m → ℝ} (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1) (x : ℕ × (ℕ × ℕ → ℝ)) (q : Cf r p m × Fin m) :
    |θN B r z s x q - fN B r Hb' νb q.2| ≤ B.lam / 2 * n1 (RH B s x q.1.2 - B.α • Hb') + 6 * B.vk * ∑ a, |typ q.1.2 a - νb a| + (9 + B.vk * m) * τp p := by
  have h1 := XN_near (r := r) hB.out hp hz q.1.2 q.2
  have h2 := Ux_lip hB.out (typ_mem q.1.2) hν q.2
  have h3 := quad_n1 (B := B) (RH B s x q.1.2 - B.α • Hb') q.2
  have hl := hB.out.hlam
  have e : θN B r z s x q - fN B r Hb' νb q.2 = -(B.lam / 2) * (B.V q.2 ⬝ᵥ ((RH B s x q.1.2 - B.α • Hb') *ᵥ B.V q.2)) +
      ((XN B r z (q.1.2, q.2) - (-(B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * (B.V q.2 ⬝ᵥ B.V q.2)) - Ux B (typ q.1.2) q.2)) - (Ux B (typ q.1.2) q.2 - Ux B νb q.2)) := by
    unfold θN fN; rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h4 := abs_sub (XN B r z (q.1.2, q.2) - (-(B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * (B.V q.2 ⬝ᵥ B.V q.2)) - Ux B (typ q.1.2) q.2)) (Ux B (typ q.1.2) q.2 - Ux B νb q.2)
  have h5 : |-(B.lam / 2) * (B.V q.2 ⬝ᵥ ((RH B s x q.1.2 - B.α • Hb') *ᵥ B.V q.2))| ≤ B.lam / 2 * n1 (RH B s x q.1.2 - B.α • Hb') := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  unfold τp
  linarith

/-- The constant of `DD_new`. -/
def cD1 (B : CavB k m) : ℝ := B.lam ^ 2 + B.lam / 2 + 6 * B.vk

lemma DD_new (hp : 0 < p) (hz : Z3 z) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') {νb : Fin m → ℝ} (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1)
    {ω : OX k p T} (hω : IsProbabilityMeasure (Gs B r T z s p ω)) :
    DD (Gs B r T z s p ω) (muM B.μ) (θN B r z s ω.1) (φN B s ω.1) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb) ≤
      cD1 B * (eCI B r T z s p ℓ Sb Hb' ω + eTI B r T z s p νb ω) + (9 + B.vk * m) * τp p := by
  have hμ := muM_prob hB.out.hV
  have hl := hB.out.hlam
  have hα := hB.out.hα
  have hv := hB.out.hvk
  have hL := hB.out.hu.L0
  set G := Gs B r T z s p ω
  have e1 : av2 G (fun c c' => ∑ d, ∑ d', |lc (φN B s ω.1 c d) (φN B s ω.1 c' d') - bN B r ℓ (meet c.1 c'.1) d d'|) =
      B.lam ^ 2 * av2 G fun c c' => n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1)) := by
    unfold av2
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun c' => ?_)
    dsimp only
    unfold n1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [φN_dot hB.out, ← abs_of_nonneg (sq_nonneg B.lam), ← abs_mul, abs_of_nonneg (sq_nonneg B.lam)]
    congr 1
    simp only [bN, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]; ring
  have e2 : ∫ c, ∑ d, ∑ d', |lc (φN B s ω.1 c d) (φN B s ω.1 c d') - bdN B r Sb d d'| ∂G = B.lam ^ 2 * ∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • Sb) ∂G := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    dsimp only
    unfold n1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [φN_dot hB.out, meet_self', ← abs_of_nonneg (sq_nonneg B.lam), ← abs_mul, abs_of_nonneg (sq_nonneg B.lam)]
    congr 1
    simp only [bdN, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]; ring
  have b1 := av1_int (G := G) (A := k ^ 2 * (B.L * (s ^ 2 * ω.1.1) + B.α * B.L)) fun c : Cf r p m => n1_RH hR ω.1 c.2
  have b2 := av1_int (G := G) (A := m) fun c : Cf r p m => eTI_bd hν c.2
  have e3 : ∫ c, ∫ x, |θN B r z s ω.1 (c, x) - fN B r Hb' νb x| ∂muM B.μ ∂G ≤
      B.lam / 2 * ∫ c, n1 (RH B s ω.1 c.2 - B.α • Hb') ∂G + 6 * B.vk * ∫ c, ∑ a, |typ c.2 a - νb a| ∂G + (9 + B.vk * m) * τp p := by
    have j1 := ((b1.const_mul (B.lam / 2)).add (b2.const_mul (6 * B.vk))).add (integrable_const ((9 + B.vk * m) * τp p))
    have h1 : ∀ c, ∫ x, |θN B r z s ω.1 (c, x) - fN B r Hb' νb x| ∂muM B.μ ≤
        B.lam / 2 * n1 (RH B s ω.1 c.2 - B.α • Hb') + 6 * B.vk * ∑ a, |typ c.2 a - νb a| + (9 + B.vk * m) * τp p := fun c => by
      have hfin : ∀ f : Fin m → ℝ, Integrable f (muM B.μ) := fun f => Integrable.of_finite
      refine (integral_mono (hfin _) (hfin _) fun x => θ_near hp hz hν ω.1 (c, x)).trans (le_of_eq ?_)
      simp only [integral_const, probReal_univ, one_smul]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun c => integral_nonneg fun x => abs_nonneg _) j1 (Eventually.of_forall h1)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    have j2 : Integrable (fun c : Cf r p m => B.lam / 2 * n1 (RH B s ω.1 c.2 - B.α • Hb') + 6 * B.vk * ∑ a, |typ c.2 a - νb a|) G := (b1.const_mul _).add (b2.const_mul _)
    rw [integral_add j2 (integrable_const _)]
    rw [integral_add (b1.const_mul _) (b2.const_mul _), integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
  unfold DD
  rw [e1, e2]
  have p1 : 0 ≤ av2 G fun c c' => n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1)) := integral_nonneg fun c => integral_nonneg fun c' => n1_nonneg _
  have p2 : 0 ≤ ∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • Sb) ∂G := integral_nonneg fun c => n1_nonneg _
  have p3 : 0 ≤ ∫ c, n1 (RH B s ω.1 c.2 - B.α • Hb') ∂G := integral_nonneg fun c => n1_nonneg _
  have p4 : 0 ≤ ∫ c, ∑ a, |typ c.2 a - νb a| ∂G := integral_nonneg fun c => Finset.sum_nonneg fun _ _ => abs_nonneg _
  show _ ≤ cD1 B * ((av2 G (fun c c' => n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1))) +
    (∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • Sb) ∂G + ∫ c, n1 (RH B s ω.1 c.2 - B.α • Hb') ∂G)) + ∫ c, ∑ a, |typ c.2 a - νb a| ∂G) + (9 + B.vk * m) * τp p
  unfold cD1
  have l0 : 0 ≤ B.lam / 2 + 6 * B.vk := by positivity
  have l1 : 0 ≤ B.lam ^ 2 + 6 * B.vk := by positivity
  have l2 : 0 ≤ B.lam ^ 2 + B.lam / 2 := by positivity
  have := mul_nonneg l0 p1; have := mul_nonneg l0 p2; have := mul_nonneg l1 p3; have := mul_nonneg l2 p4
  linarith

/-! ### The increment of the new column -/

omit hB in
lemma abs_sub_dot (h h' v : Fin k → ℝ) : |(h' - h) ⬝ᵥ v| = |(h - h') ⬝ᵥ v| := by
  rw [← neg_sub h h', neg_dotProduct, abs_neg]

lemma vNOK (hB : B.OK) : VOK (vN B) (k : NNReal) 0 where
  lip x := LipschitzWith.of_dist_le_mul fun h h' => by
    rw [Real.dist_eq, dist_eq_norm]
    unfold vN
    rw [neg_sub_neg, ← sub_dotProduct, abs_sub_dot]
    unfold dotProduct
    calc _ ≤ ∑ _a : Fin k, ‖h - h'‖ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
          rw [abs_mul]
          calc _ ≤ ‖h - h'‖ * 1 := mul_le_mul (by simpa using norm_le_pi_norm (h - h') a) (V_abs hB x a) (abs_nonneg _) (norm_nonneg _)
            _ = _ := mul_one _)
      _ = _ := by simp
  v0 x := by unfold vN; simp

/-- `τ_p → 0`. -/
lemma τp_small (A : ℝ) {η : ℝ} (hη : 0 < η) : ∃ P₀ : ℕ, ∀ p ≥ P₀, A * τp p ≤ η := by
  have h1 : Tendsto (fun p : ℕ => A * τp p) atTop (𝓝 (A * 0)) := by
    refine Tendsto.const_mul A ?_
    have h2 : Tendsto (fun p : ℕ => ((p : ℝ) + 1)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h2
  rw [mul_zero] at h1
  exact (eventually_atTop.1 ((h1.eventually_lt_const hη).mono fun _ h => h.le))

lemma scale_facts (hs : s ^ 2 * ((p : ℝ) + 1) = 1) : SOK s p ∧ s ≠ 0 ∧ s ^ 2 ≤ 1 ∧ s ^ 2 = ((p : ℝ) + 1)⁻¹ := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 := sq_nonneg s
  have h2 : 0 ≤ s ^ 2 * p := mul_nonneg h1 hp
  exact ⟨by unfold SOK; linarith, h0, by linarith, eq_inv_of_mul_eq_one_left hs⟩

lemma limOK_new (hB' : B.OK) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') {νb : Fin m → ℝ} (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1) :
    LimOK r (max (B.lam / 2 * (k ^ 2 * (B.α * B.L)) + (B.lam ^ 2 * B.α + 3 * B.vk * m)) (B.lam ^ 2 * B.α * (B.L ^ 2 + 2))) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb) := by
  have hl := hB'.hlam
  have hα := hB'.hα
  have hc := hB'.hc
  have h3 : 0 ≤ B.lam ^ 2 * B.α := by positivity
  have hd := rdl r
  have hdl := (dl_pos r).le
  have hent : ∀ (M : KM k) {x : ℝ}, (∀ a b, |M a b| ≤ B.L ^ 2) → 0 ≤ x → x ≤ 2 → ∀ i j, |((B.lam ^ 2 * B.α) • (M + x • (1 : KM k))) i j| ≤ B.lam ^ 2 * B.α * (B.L ^ 2 + 2) := fun M x hM hx hx2 i j => by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg h3]
    refine mul_le_mul_of_nonneg_left ?_ h3
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add (hM i j) ?_)
    split_ifs
    · rw [mul_one, abs_of_nonneg hx]; exact hx2
    · simp
  have hcl : ∀ l ≤ r, 0 ≤ B.c * (1 + l * dl r) ∧ B.c * (1 + l * dl r) ≤ 2 := fun l hl => by
    have h1 : (l : ℝ) * dl r ≤ r * dl r := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hl) hdl
    have h2 : 0 ≤ (l : ℝ) * dl r := by positivity
    have := hc.1; have := hc.2
    constructor
    · positivity
    · nlinarith
  refine ⟨fun x => le_max_of_le_left ?_, ⟨?_, fun l hl' => ?_⟩, ?_, fun l hl i j => le_max_of_le_right (hent _ (hR.bℓ l hl) (hcl l hl).1 (hcl l hl).2 i j),
    fun i j => le_max_of_le_right (hent _ hR.bS (hcl r le_rfl).1 (hcl r le_rfl).2 i j)⟩
  · have h4 := quad_n1 (hB := ⟨hB'⟩) (B.α • Hb') x
    have h5 : n1 (B.α • Hb') ≤ k ^ 2 * (B.α * B.L) := n1_le fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left (hR.bH a b) hα.le
    have h6 := Ux_abs hB' hν x
    obtain ⟨h7, h8⟩ := cr_le (r := r) hB'
    obtain ⟨h9, h10⟩ := VV_le hB' x
    unfold fN
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans (add_le_add ?_ h6)))
    · rw [abs_mul, abs_neg, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
    · rw [abs_neg, show B.lam ^ 2 * B.α / 2 * (B.c * (1 + r * dl r)) * (B.V x ⬝ᵥ B.V x) = B.lam ^ 2 * B.α * (B.c * (1 + r * dl r)) / 2 * (B.V x ⬝ᵥ B.V x) by ring,
        abs_of_nonneg (mul_nonneg (by linarith) h9)]
      calc _ ≤ B.lam ^ 2 * B.α * (B.c * (1 + r * dl r)) / 2 * 1 := mul_le_mul_of_nonneg_left h10 (by linarith)
        _ ≤ _ := by linarith
  · unfold bN
    exact (hR.mono.1.add (Matrix.PosSemidef.one.smul (hcl 0 (Nat.zero_le r)).1)).smul h3
  · have e : bN B r ℓ (l + 1) - bN B r ℓ l = (B.lam ^ 2 * B.α) • ((ℓ (l + 1) - ℓ l) + (B.c * dl r) • 1) := by
      unfold bN; rw [← smul_sub]; congr 1; push_cast; module
    rw [e]
    exact ((hR.mono.2 l hl').add (Matrix.PosSemidef.one.smul (mul_nonneg hc.1.le hdl))).smul h3
  · have e : bdN B r Sb - bN B r ℓ r = (B.lam ^ 2 * B.α) • (Sb - ℓ r) := by
      unfold bN bdN; rw [← smul_sub]; congr 1; abel
    rw [e]; exact hR.psd.smul h3

lemma trueOK_new (hr : 1 ≤ r) (hp : 0 < p) (hz : Z3 z) (hs : SOK s p) (hs1 : s ^ 2 ≤ 1) :
    TrueOK (r := r) (I := CI k p T) (S := Fin p → Fin m) (X := Fin m) (Ω₀ := ℕ × (ℕ × ℕ → ℝ)) (J := (ℕ × Unit) ⊕ (List ℕ × Fin k)) (K := k) (k : NNReal) 0 (B.Q p) (fun ω => θN B r z s ω.1) (fun ω q => φN B s ω.1 q.1)
      (fun ω => CXN B + B.lam / 2 * k ^ 2 * B.L * (s ^ 2 * ω.1.1)) (fun ω => 2 * (B.lam ^ 2 * B.α) + B.lam ^ 2 * B.L ^ 2 * (s ^ 2 * ω.1.1))
      (cT B k (k : NNReal) 0 (CXN B) (B.lam / 2 * k ^ 2 * B.L) (2 * (B.lam ^ 2 * B.α)) (B.lam ^ 2 * B.L ^ 2)) := by
  have hl := hB.out.hlam
  have hα := hB.out.hα
  have hL := hB.out.hu.L0
  obtain ⟨c1, c2, -, -⟩ := cE_gen (B := B) (I := CI k p T) (K := k) hs hs1 (k : NNReal) 0 (a₀ := CXN B) (a₁ := B.lam / 2 * k ^ 2 * B.L) (b₀ := 2 * (B.lam ^ 2 * B.α))
    (b₁ := B.lam ^ 2 * B.L ^ 2) (by positivity) (by positivity)
  refine ⟨fun q => ?_, fun q a => ?_, fun ω q => ?_, fun ω q a => ?_, c1, c2⟩
  · have h1 : Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => θN B r z s x q := by
      unfold θN
      refine Measurable.add_const (Measurable.const_mul ?_ _) _
      simp only [dotProduct, mulVec]
      exact Finset.measurable_fun_sum _ fun a _ => (Finset.measurable_fun_sum _ fun b _ => (meas_RH _ a b).mul_const _).const_mul _
    exact h1.comp measurable_fst
  · have e : ∀ q' : OX k p T × (((ℕ × Unit) ⊕ (List ℕ × Fin k)) → ℝ), lc q'.2 (φN B s q'.1.1 q.1 a) =
        ∑ i ∈ range q'.1.1.1, -B.lam * s * B.G (B.y s q'.1.1.2 q.1.2 i) a * q'.2 (Sum.inl (i, ())) +
        lc (fun j => q'.2 (Sum.inr j)) (lift q.1.1 fun l => toF fun a' => -B.lam * √B.α * √(B.c * inc r l) * if a' = a then 1 else 0) := fun q' => by
      have : q'.2 = Sum.elim (fun j => q'.2 (Sum.inl j)) fun j => q'.2 (Sum.inr j) := by funext j; rcases j with j | j <;> rfl
      conv_lhs => rw [this]
      unfold φN
      rw [lc_sumF, lc_rwF]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [lc_single]; rfl
    simp only [e]
    refine Measurable.add ?_ ?_
    · have h2 : Measurable fun x : ℕ × (OX k p T × (((ℕ × Unit) ⊕ (List ℕ × Fin k)) → ℝ)) =>
          ∑ i ∈ range x.1, -B.lam * s * B.G (B.y s x.2.1.1.2 q.1.2 i) a * x.2.2 (Sum.inl (i, ())) :=
        measurable_from_prod_countable_right fun n => Finset.measurable_fun_sum (range n) fun i _ => by
          have h3 : Measurable fun g : ℕ × ℕ → ℝ => B.G (B.y s g q.1.2 i) a := (measurable_pi_apply a).comp (hB.out.hu.cG.measurable.comp (measurable_y B s _ i))
          have h4 : Measurable fun x : OX k p T × (((ℕ × Unit) ⊕ (List ℕ × Fin k)) → ℝ) => B.G (B.y s x.1.1.2 q.1.2 i) a := h3.comp (f := fun x : OX k p T × (((ℕ × Unit) ⊕ (List ℕ × Fin k)) → ℝ) => x.1.1.2) (by fun_prop)
          exact (h4.const_mul _).mul ((measurable_pi_apply _).comp measurable_snd)
      exact h2.comp (f := fun q' : OX k p T × (((ℕ × Unit) ⊕ (List ℕ × Fin k)) → ℝ) => (q'.1.1.1, q')) (by fun_prop)
    · exact (measurable_lc _).comp (f := fun q' : OX k p T × (((ℕ × Unit) ⊕ (List ℕ × Fin k)) → ℝ) => fun j => q'.2 (Sum.inr j)) (by fun_prop)
  · unfold θN
    refine (abs_add_le _ _).trans ?_
    have h1 := quad_n1 (B := B) (RH B s ω.1 q.1.2) q.2
    have h2 : n1 (RH B s ω.1 q.1.2) ≤ k ^ 2 * (B.L * (s ^ 2 * ω.1.1)) := n1_le fun a b => RH_abs _ _ a b
    have h3 := XN_abs (r := r) hB.out hp hz (q.1.2, q.2)
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ B.lam / 2 by positivity)
    linarith
  · rw [φN_dot hB.out, meet_self', if_pos rfl, mul_one]
    have h1 := (le_abs_self _).trans (RG_abs (B := B) (s := s) ω.1 q.1.2 q.1.2 a a)
    have h2 := (cr_le (r := r) hB.out).2
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg B.lam)
    linarith

lemma incOK_new (hp : 0 < p) (hz : Z3 z) (hs2 : SOK s p) (hs0 : s ≠ 0) (hs1 : s ^ 2 ≤ 1) :
    IncOK B.lam (s ^ 2) B.u B.G B.Hs B.L (B.Q p) (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) (fun _ => CXN B) (2 * (B.lam ^ 2 * B.α))
      (cI B (CXN B) (2 * (B.lam ^ 2 * B.α))) (cJ B * s ^ 2) := by
  have hα := hB.out.hα
  exact incOK_gen (B := B) (r := r) (p := p) (X := Fin m) (J₁ := Unit) (J₂ := List ℕ × Fin k) hs2 hs0 hs1 (D := DN B s) (fun q a => by
      rw [DN_dot]
      have := V_abs hB.out q.2 a
      have h3 : B.V q.2 a * B.V q.2 a ≤ 1 := by rw [← abs_mul_abs_self]; exact mul_le_one₀ this (abs_nonneg _) this
      calc _ ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = _ := mul_one _) (X₀ := fun _ => XN B r z) (fun _ => measurable_const) (CX := CXN B) (fun _ q => XN_abs hB.out hp hz q) (χ := χN B r p) (V₀ := 2 * (B.lam ^ 2 * B.α)) (fun q => by
      unfold χN
      rw [dot_lift_toF, meet_self']
      have h1 : ∀ l, ∑ i, -B.lam * √B.α * √(B.c * inc r l) * B.V q.2 i * (-B.lam * √B.α * √(B.c * inc r l) * B.V q.2 i) = B.lam ^ 2 * B.α * B.c * (B.V q.2 ⬝ᵥ B.V q.2) * inc r l := fun l => by
        have h2 : √B.α * √B.α = B.α := Real.mul_self_sqrt hα.le
        have h3 : √(B.c * inc r l) * √(B.c * inc r l) = B.c * inc r l := Real.mul_self_sqrt (mul_nonneg hB.out.hc.1.le (inc_nonneg r l))
        unfold dotProduct
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc _ = B.lam ^ 2 * (√B.α * √B.α) * (√(B.c * inc r l) * √(B.c * inc r l)) * (B.V q.2 i * B.V q.2 i) := by ring
          _ = _ := by rw [h2, h3]; ring
      simp only [h1]
      have h4 := sum_inc r (le_refl r)
      have h5 : ∀ l, (if l ≤ r then B.lam ^ 2 * B.α * B.c * (B.V q.2 ⬝ᵥ B.V q.2) * inc r l else 0) = B.lam ^ 2 * B.α * B.c * (B.V q.2 ⬝ᵥ B.V q.2) * (if l ≤ r then inc r l else 0) := fun l => by
        split_ifs <;> ring
      simp only [h5]
      rw [← Finset.mul_sum, h4]
      obtain ⟨h7, h8⟩ := cr_le (r := r) hB.out
      obtain ⟨h9, h10⟩ := VV_le hB.out q.2
      calc _ = B.lam ^ 2 * B.α * (B.c * (1 + r * dl r)) * (B.V q.2 ⬝ᵥ B.V q.2) := by ring
        _ ≤ B.lam ^ 2 * B.α * (B.c * (1 + r * dl r)) * 1 := mul_le_mul_of_nonneg_left h10 h7
        _ ≤ _ := by linarith)

lemma DD_new_int (hr : 1 ≤ r) (hp : 0 < p) (hz : Z3 z) (hs2 : SOK s p) (hs1 : s ^ 2 ≤ 1) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') {νb : Fin m → ℝ} (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1) {Dt : ℝ}
    (hD : ∫ ω, (eCI B r T z s p ℓ Sb Hb' ω + eTI B r T z s p νb ω) ∂PO B T p ≤ Dt) :
    ∫ ω : OX k p T, DD (GS (r := r) (muP p B.μ) (hBx B r z s ω.1) (B.wf r T z) ω.2) (muM B.μ) (θN B r z s ω.1) (φN B s ω.1) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb)
      ∂(B.Q p).prod (treeLaw (Pg (CI k p T))) ≤ cD1 B * Dt + (9 + B.vk * m) * τp p := by
  have hcD : 0 ≤ cD1 B := by have := hB.out.hlam; have := hB.out.hvk; unfold cD1; positivity
  have iE := (eCI_int (B := B) (T := T) (z := z) hR hs2 hs1).add (eTI_int (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) hν)
  refine (integral_mono_of_nonneg (g := fun ω => cD1 B * (eCI B r T z s p ℓ Sb Hb' ω + eTI B r T z s p νb ω) + (9 + B.vk * m) * τp p) (Eventually.of_forall fun ω => ?_)
    ((iE.const_mul _).add (integrable_const _)) ?_).trans ?_
  · unfold DD av2; positivity
  · filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
    exact DD_new hp hz hR hν hω
  · have i4 : Integrable (fun ω => cD1 B * (eCI B r T z s p ℓ Sb Hb' ω + eTI B r T z s p νb ω)) (PO B T p) := iE.const_mul _
    rw [integral_add i4 (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hD hcD) _

lemma arith_new {ε C K₀ cJ s2 τ D a b Dt : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hJ : 0 ≤ cJ) (h1 : s2 ≤ τ) (hτ : (2 * (256 * (C + 1) / ε) * cJ + K₀ * b) * τ ≤ ε / 4) :
    4 * (256 * (C + 1) / ε / 2 * (cJ * s2) + 8 * C / (256 * (C + 1) / ε)) + (ε / 2 + K₀ * (a * Dt + b * τ)) ≤ ε + K₀ * a * Dt := by
  set t₀ := 256 * (C + 1) / ε with ht0
  have ht : 0 < t₀ := by positivity
  have a1 : 32 * C / t₀ ≤ ε / 8 := by
    rw [div_le_iff₀ ht]
    have : ε / 8 * t₀ = 32 * (C + 1) := by simp only [t₀]; field_simp; ring
    rw [this]; linarith
  have a2 : 2 * t₀ * cJ * s2 ≤ 2 * t₀ * cJ * τ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) hJ)
  have a3 : 4 * (t₀ / 2 * (cJ * s2) + 8 * C / t₀) = 2 * t₀ * cJ * s2 + 32 * C / t₀ := by ring
  rw [a3]; linarith

set_option maxHeartbeats 1600000 in
/-- **The new column in the limit.** -/
theorem new_col (B : CavB k m) [hB : Fact B.OK] {Ψ₁ Ψ₂ : Fin m → ℝ} (h₁ : ∀ x, |Ψ₁ x| ≤ 1) (h₂ : ∀ x, |Ψ₂ x| ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ P₀ : ℕ,
    ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ} {s : ℝ} (hz : Z3 z) (hp : 0 < p) (hP : P₀ ≤ p) (hs : s ^ 2 * ((p : ℝ) + 1) = 1)
    {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') {νb : Fin m → ℝ} (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1) {Dt : ℝ}
    (hD : ∫ ω, (eCI B r T z s p ℓ Sb Hb' ω + eTI B r T z s p νb ω) ∂PO B T p ≤ Dt),
    Integrable (fun q => log (XX (GX r (muP p B.μ) (muM B.μ) (hBx B r z s) (B.wf r T z) q.1)
      (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) q))) ((PO B T p).prod (QY Unit (List ℕ × Fin k))) ∧
    |∫ q, log (XX (GX r (muP p B.μ) (muM B.μ) (hBx B r z s) (B.wf r T z) q.1)
      (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) q)) ∂(PO B T p).prod (QY Unit (List ℕ × Fin k)) -
        FV r (muM B.μ) (vN B) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb)| ≤ ε + K₀ * Dt ∧
    ∀ A : ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ, (∀ l c c', |A l c c'| ≤ 1) →
      |∫ q, RA (GX r (muP p B.μ) (muM B.μ) (hBx B r z s) (B.wf r T z) q.1)
          (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) q)
          (fun c c' => A (meet c.1.1 c'.1.1) c.1.2 c'.1.2 * (Ψ₁ c.2 * Ψ₂ c'.2)) ∂(PO B T p).prod (QY Unit (List ℕ × Fin k)) -
        ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => A (meet c.1 c'.1) c.2 c'.2 * FL r (muM B.μ) (vN B) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb) (fun x _ => Ψ₁ x) (fun x _ => Ψ₂ x) (meet c.1 c'.1)) ∂PO B T p| ≤ ε + K₀ * Dt := by
  have hμ := muM_prob hB.out.hV
  have hl := hB.out.hlam
  have hα := hB.out.hα
  have hv := hB.out.hvk
  have hL := hB.out.hu.L0
  obtain ⟨K₀, hK₀, key⟩ := inc_step (vNOK hB.out) h₁ h₂
    (cT B k (k : NNReal) 0 (CXN B) (B.lam / 2 * k ^ 2 * B.L) (2 * (B.lam ^ 2 * B.α)) (B.lam ^ 2 * B.L ^ 2))
    (max (B.lam / 2 * (k ^ 2 * (B.α * B.L)) + (B.lam ^ 2 * B.α + 3 * B.vk * m)) (B.lam ^ 2 * B.α * (B.L ^ 2 + 2))) (half_pos hε)
  set C := cI B (CXN B) (2 * (B.lam ^ 2 * B.α))
  have hC : 0 ≤ C := cI_nonneg _ _
  set t₀ := 256 * (C + 1) / ε
  have ht : 0 < t₀ := by positivity
  obtain ⟨P₀, hP₀⟩ := τp_small (2 * t₀ * cJ B + K₀ * (9 + B.vk * m)) (show 0 < ε / 4 by positivity)
  have hcD : 0 ≤ cD1 B := by unfold cD1; positivity
  refine ⟨K₀ * cD1 B, by positivity, P₀, ?_⟩
  intro t r hr T z p s hz hp hP hs ℓ Sb Hb' hR νb hν Dt hD
  obtain ⟨hs2, hs0, hs1, hsi⟩ := scale_facts hs
  have h := incOK_new (B := B) (r := r) (z := z) hp hz hs2 hs0 hs1
  have hDD := DD_new_int hr hp hz hs2 hs1 hR hν hD
  obtain ⟨-, -, j3, j4⟩ := cE_gen (B := B) (I := CI k p T) (K := k) hs2 hs1 (k : NNReal) 0 (a₀ := CXN B) (a₁ := B.lam / 2 * k ^ 2 * B.L) (b₀ := 2 * (B.lam ^ 2 * B.α))
    (b₁ := B.lam ^ 2 * B.L ^ 2) (by positivity) (by positivity)
  have hmc : ∀ (c c' : Cf r p m) (a a' : Fin k), Measurable fun ω : OX k p T => lc (φN B s ω.1 c a) (φN B s ω.1 c' a') := fun c c' a a' => by
    simp only [φN_dot hB.out]; exact (((meas_RG c.2 c'.2 a a').const_mul _).add_const _).comp measurable_fst
  have hTr := trueOK_new (B := B) (T := T) (z := z) hr hp hz hs2 hs1
  have hLim := limOK_new hB.out hR hν
  have hW : ∀ (q : ((ℕ × (ℕ × ℕ → ℝ)) × TX (CI k p T)) × YY Unit (List ℕ × Fin k)) (c : Cf r p m × Fin m), _ := Wa_new (B := B) (z := z) (s := s)
  have K1 := key hr (π₀ := muP p B.μ) (πX := muM B.μ) (h₀ := hBx B r z s) (fun c => meas_hBx hr c) (B.wf r T z) h (θ := fun ω => θN B r z s ω.1) (φ := fun ω => φN B s ω.1)
    (Θ := fun ω => CXN B + B.lam / 2 * k ^ 2 * B.L * (s ^ 2 * ω.1.1)) (V := fun ω => 2 * (B.lam ^ 2 * B.α) + B.lam ^ 2 * B.L ^ 2 * (s ^ 2 * ω.1.1)) hW hTr j3 j4 hmc hLim (Dt := cD1 B * Dt + (9 + B.vk * m) * τp p) hDD (t := t₀) ht
  obtain ⟨k1, k2, k3⟩ := K1
  have hτ := hP₀ p hP
  obtain ⟨-, -, -, τ0, τ1, -⟩ := pow34 hp
  have τ1' : s ^ 2 ≤ τp p := by rw [hsi]; exact τ1
  have τ0' : 0 ≤ τp p := τ0.le
  have err : 4 * (t₀ / 2 * (cJ B * s ^ 2) + 8 * C / t₀) + (ε / 2 + K₀ * (cD1 B * Dt + (9 + B.vk * m) * τp p)) ≤ ε + K₀ * cD1 B * Dt := arith_new (D := 0) (a := cD1 B) (Dt := Dt) hε hC (cJ_nonneg (B := B)) τ1' hτ
  have e0 : 0 ≤ t₀ / 2 * (cJ B * s ^ 2) + 8 * C / t₀ := by have := cJ_nonneg (B := B); positivity
  refine ⟨k1, k2.trans (le_trans (by linarith) err), fun A hA => ?_⟩
  exact (k3 A hA).trans err

end GaussianComparison.Cascade.Cav
