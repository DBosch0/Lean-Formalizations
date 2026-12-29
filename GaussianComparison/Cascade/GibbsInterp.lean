/-
Paper V, tools for `lem:functionals` (b) and the cavity lemmas: Gaussian interpolation of averages over `s` replicas of a
Gibbs measure on a finite set.

For weights `w ≥ 0` on a finite set `C`, `Av w s φ h` is the average of `φ(x¹,…,x^s)` over independent draws from the
probability `∝ w e^h`. For two Gaussian fields with coefficients `a, b : C → J → ℝ` in a finite family of standard
Gaussians, the interpolating exponent is
`Ht t ξ c = Σ_j ξ_j (cos t · a_cj + sin t · b_cj) − ½ Σ_j (cos t · a_cj + sin t · b_cj)²`.
The trigonometric path has bounded velocities, so there are no singularities at the ends.
-/
import GaussianComparison.Cascade.Types
import GaussianComparison.Limit.HierRec

open Finset Real MeasureTheory Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.GI

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

/-- `Σ_c w_c e^{h_c}`. -/
def Zw (w h : C → ℝ) : ℝ := ∑ c, w c * exp (h c)

/-- The Gibbs weights. -/
def pr (w h : C → ℝ) (c : C) : ℝ := w c * exp (h c) / Zw w h

/-- The average over `s` replicas. -/
def Av (w : C → ℝ) (s : ℕ) (φ : (Fin s → C) → ℝ) (h : C → ℝ) : ℝ := ∑ x, φ x * ∏ i, pr w h (x i)

section Basic

variable {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (hw0 : ∃ c, 0 < w c)
include hw hw0

lemma Zw_pos (h : C → ℝ) : 0 < Zw w h := by
  obtain ⟨c, hc⟩ := hw0
  exact Finset.sum_pos' (fun c _ => mul_nonneg (hw c) (exp_pos _).le) ⟨c, mem_univ c, mul_pos hc (exp_pos _)⟩

lemma pr_nonneg (h : C → ℝ) (c : C) : 0 ≤ pr w h c :=
  div_nonneg (mul_nonneg (hw c) (exp_pos _).le) (Zw_pos hw hw0 h).le

lemma pr_sum (h : C → ℝ) : ∑ c, pr w h c = 1 := by
  unfold pr; rw [← Finset.sum_div]; exact div_self (Zw_pos hw hw0 h).ne'

lemma prod_sum_one (h : C → ℝ) (s : ℕ) : ∑ x : Fin s → C, ∏ i, pr w h (x i) = 1 := by
  have := Finset.prod_univ_sum (fun _ : Fin s => (univ : Finset C)) fun _ c => pr w h c
  simp only [pr_sum hw hw0, Finset.prod_const_one, Fintype.piFinset_univ] at this
  exact this.symm

lemma abs_Av_le {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ} (hφ : ∀ x, |φ x| ≤ M) (h : C → ℝ) : |Av w s φ h| ≤ M := by
  unfold Av
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x, |φ x * ∏ i, pr w h (x i)| ≤ ∑ x : Fin s → C, M * ∏ i, pr w h (x i) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hp : 0 ≤ ∏ i, pr w h (x i) := Finset.prod_nonneg fun i _ => pr_nonneg hw hw0 h _
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_right (hφ x) hp
    _ = M := by rw [← Finset.mul_sum, prod_sum_one hw hw0, mul_one]

lemma Av_mono {s : ℕ} {φ ψ : (Fin s → C) → ℝ} (hφ : ∀ x, φ x ≤ ψ x) (h : C → ℝ) : Av w s φ h ≤ Av w s ψ h :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hφ x)
    (Finset.prod_nonneg fun i _ => pr_nonneg hw hw0 h _)

/-- The marginal of two distinct replicas. -/
lemma Av_two {s : ℕ} {a b : Fin s} (hab : a ≠ b) (F : C → C → ℝ) (h : C → ℝ) :
    Av w s (fun x => F (x a) (x b)) h = ∑ c, ∑ d, F c d * (pr w h c * pr w h d) := by
  have key : ∀ c d, ∑ x : Fin s → C, (if x a = c then (1 : ℝ) else 0) * (if x b = d then 1 else 0) *
      ∏ i, pr w h (x i) = pr w h c * pr w h d := fun c d => by
    set g : Fin s → C → ℝ := fun i y => (if i = a then (if y = c then 1 else 0) else 1) *
      (if i = b then (if y = d then 1 else 0) else 1) * pr w h y
    have h1 : ∀ x : Fin s → C, (if x a = c then (1 : ℝ) else 0) * (if x b = d then 1 else 0) * ∏ i, pr w h (x i) =
        ∏ i, g i (x i) := fun x => by
      simp only [g, Finset.prod_mul_distrib]
      congr 2
      · rw [Finset.prod_eq_single a]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      · rw [Finset.prod_eq_single b]
        · simp
        · intro i _ hi; simp [hi]
        · simp
    simp_rw [h1]
    have h2 := Finset.prod_univ_sum (fun _ : Fin s => (univ : Finset C)) g
    rw [Fintype.piFinset_univ] at h2
    rw [← h2, ← Finset.mul_prod_erase univ _ (mem_univ a),
      ← Finset.mul_prod_erase (univ.erase a) _ (Finset.mem_erase.2 ⟨hab.symm, mem_univ b⟩)]
    have h3 : ∏ i ∈ (univ.erase a).erase b, ∑ y, g i y = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hib : i ≠ b := (Finset.mem_erase.1 hi).1
      have hia : i ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      simp only [g, hia, hib, if_false, one_mul]
      exact pr_sum hw hw0 h
    rw [h3, mul_one]
    simp [g, hab, hab.symm]
  unfold Av
  calc ∑ x : Fin s → C, F (x a) (x b) * ∏ i, pr w h (x i)
      = ∑ x : Fin s → C, ∑ c, ∑ d, F c d * ((if x a = c then (1 : ℝ) else 0) * (if x b = d then 1 else 0) *
          ∏ i, pr w h (x i)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (x a) (fun c _ hc => by simp [hc.symm]) (by simp),
          Finset.sum_eq_single (x b) (fun d _ hd => by simp [hd.symm]) (by simp)]
        simp
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum, key]

lemma abs_Av_two_le {s : ℕ} {a b : Fin s} (hab : a ≠ b) {φ : (Fin s → C) → ℝ} {M : ℝ} (hφ : ∀ x, |φ x| ≤ M)
    (F : C → C → ℝ) (h : C → ℝ) :
    |Av w s (fun x => φ x * F (x a) (x b)) h| ≤ M * Av w 2 (fun x => |F (x 0) (x 1)|) h := by
  rw [Av_two hw hw0 (by decide : (0 : Fin 2) ≠ 1) (fun c d => |F c d|), ← Av_two hw hw0 hab (fun c d => |F c d|)]
  unfold Av
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hp : 0 ≤ ∏ i, pr w h (x i) := Finset.prod_nonneg fun i _ => pr_nonneg hw hw0 h _
  rw [abs_mul, abs_mul, abs_of_nonneg hp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hφ x) (abs_nonneg _)) hp

/-! ### Derivatives -/

/-- `Σ_x F(x) = Σ_y Σ_c F(y, c)` on `C^{s+1}`. -/
lemma sum_snoc {s : ℕ} (F : (Fin (s + 1) → C) → ℝ) :
    ∑ x, F x = ∑ y : Fin s → C, ∑ c, F (Fin.snoc (α := fun _ => C) y c) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (s + 1) => C))]
  rfl

/-- The replica derivative: `Σ_{i ≤ s} h'(x_i) − s h'(x_{s+1})`. -/
def rd {s : ℕ} (h' : C → ℝ) (x : Fin (s + 1) → C) : ℝ := ∑ i : Fin s, h' (x i.castSucc) - s * h' (x (Fin.last s))

lemma hasDerivAt_Zw {H : ℝ → C → ℝ} {h' : C → ℝ} {t : ℝ} (hH : ∀ c, HasDerivAt (fun t => H t c) (h' c) t) :
    HasDerivAt (fun t => Zw w (H t)) (Zw w (H t) * ∑ c, pr w (H t) c * h' c) t := by
  have h1 : HasDerivAt (fun t => Zw w (H t)) (∑ c, w c * (exp (H t c) * h' c)) t := by
    unfold Zw
    exact HasDerivAt.fun_sum fun c _ => ((hH c).exp.const_mul (w c))
  convert h1 using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := (Zw_pos hw hw0 (H t)).ne'
  unfold pr; field_simp

lemma hasDerivAt_log_Zw {H : ℝ → C → ℝ} {h' : C → ℝ} {t : ℝ} (hH : ∀ c, HasDerivAt (fun t => H t c) (h' c) t) :
    HasDerivAt (fun t => log (Zw w (H t))) (Av w 1 (fun x => h' (x 0)) (H t)) t := by
  have h1 := (hasDerivAt_Zw hw hw0 hH).log (Zw_pos hw hw0 (H t)).ne'
  convert h1 using 1
  rw [mul_div_cancel_left₀ _ (Zw_pos hw hw0 (H t)).ne']
  unfold Av
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) C).symm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_comm]

lemma hasDerivAt_pr {H : ℝ → C → ℝ} {h' : C → ℝ} {t : ℝ} (hH : ∀ c, HasDerivAt (fun t => H t c) (h' c) t) (c : C) :
    HasDerivAt (fun t => pr w (H t) c) (pr w (H t) c * (h' c - ∑ d, pr w (H t) d * h' d)) t := by
  have hZ := (Zw_pos hw hw0 (H t)).ne'
  have h1 := ((hH c).exp.const_mul (w c)).fun_div (hasDerivAt_Zw hw hw0 hH) hZ
  refine h1.congr_deriv ?_
  generalize ∑ d, pr w (H t) d * h' d = m
  unfold pr; field_simp

/-- The derivative of an average over `s` replicas is an average over `s + 1` replicas. -/
theorem hasDerivAt_Av {H : ℝ → C → ℝ} {h' : C → ℝ} {t : ℝ} (hH : ∀ c, HasDerivAt (fun t => H t c) (h' c) t) {s : ℕ}
    (φ : (Fin s → C) → ℝ) :
    HasDerivAt (fun t => Av w s φ (H t)) (Av w (s + 1) (fun x => φ (fun i => x i.castSucc) * rd h' x) (H t)) t := by
  set m := ∑ d, pr w (H t) d * h' d
  have h1 : HasDerivAt (fun t => Av w s φ (H t))
      (∑ x : Fin s → C, φ x * ((∏ i, pr w (H t) (x i)) * ∑ i, (h' (x i) - m))) t := by
    unfold Av
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.const_mul _ ?_
    have := HasDerivAt.fun_finsetProd (u := (univ : Finset (Fin s))) fun i _ => hasDerivAt_pr hw hw0 hH (x i)
    convert this using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), smul_eq_mul]; ring
  convert h1 using 1
  unfold Av
  rw [sum_snoc hw hw0]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, rd]
  have e : ∀ c, φ y * (∑ i, h' (y i) - s * h' c) * ((∏ i, pr w (H t) (y i)) * pr w (H t) c) =
      φ y * (∏ i, pr w (H t) (y i)) * ((∑ i, h' (y i)) * pr w (H t) c - s * (pr w (H t) c * h' c)) := fun c => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pr_sum hw hw0,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Extra replicas integrate out. -/
lemma Av_init {s : ℕ} (φ : (Fin s → C) → ℝ) (h : C → ℝ) :
    Av w (s + 1) (fun x => φ fun i => x i.castSucc) h = Av w s φ h := by
  unfold Av
  rw [sum_snoc hw hw0]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← Finset.mul_sum, ← Finset.mul_sum, pr_sum hw hw0, mul_one]

omit hw hw0 in
lemma Av_add {s : ℕ} (φ ψ : (Fin s → C) → ℝ) (h : C → ℝ) :
    Av w s (fun x => φ x + ψ x) h = Av w s φ h + Av w s ψ h := by
  simp only [Av, add_mul, Finset.sum_add_distrib]

omit hw hw0 in
lemma Av_sub {s : ℕ} (φ ψ : (Fin s → C) → ℝ) (h : C → ℝ) :
    Av w s (fun x => φ x - ψ x) h = Av w s φ h - Av w s ψ h := by
  simp only [Av, sub_mul, Finset.sum_sub_distrib]

omit hw hw0 in
lemma Av_smul {s : ℕ} (a : ℝ) (φ : (Fin s → C) → ℝ) (h : C → ℝ) :
    Av w s (fun x => a * φ x) h = a * Av w s φ h := by
  simp only [Av, mul_assoc, Finset.mul_sum]

omit hw hw0 in
lemma Av_sum {s : ℕ} {ι : Type*} (S : Finset ι) (φ : ι → (Fin s → C) → ℝ) (h : C → ℝ) :
    Av w s (fun x => ∑ j ∈ S, φ j x) h = ∑ j ∈ S, Av w s (φ j) h := by
  simp only [Av, Finset.sum_mul]; rw [Finset.sum_comm]

/-- The coefficients of `rd`: `1` for `i < s`, `−s` for `i = s`, and `0` beyond. -/
def al (s : ℕ) (i : ℕ) : ℝ := if i < s then 1 else if i = s then -(s : ℝ) else 0

omit hw hw0 in
lemma rd_eq {s : ℕ} (h' : C → ℝ) (x : Fin (s + 1) → C) : rd h' x = ∑ i : Fin (s + 1), al s i * h' (x i) := by
  rw [Fin.sum_univ_castSucc]; simp [rd, al]; ring

omit hw hw0 in
lemma rd_init {s : ℕ} (h' : C → ℝ) (x : Fin (s + 1 + 1) → C) :
    rd h' (fun i => x i.castSucc) = ∑ i : Fin (s + 1 + 1), al s i * h' (x i) := by
  rw [rd_eq, Fin.sum_univ_castSucc (n := s + 1)]; simp [al]

omit hw hw0 in
lemma sum_abs_al (s : ℕ) : ∑ i : Fin (s + 1), |al s i| = 2 * s := by
  rw [Fin.sum_univ_castSucc]; simp [al]; ring

omit hw hw0 in
lemma sum_abs_al' (s : ℕ) : ∑ i : Fin (s + 1 + 1), |al s i| = 2 * s := by
  rw [Fin.sum_univ_castSucc, ← sum_abs_al s]; simp [al]

end Basic

/-! ### The Gaussian interpolation -/

section Gauss

omit [DecidableEq J] in
lemma continuous_integral_of_bdd {G : ℝ → (J → ℝ) → ℝ} (hG : Continuous fun p : ℝ × (J → ℝ) => G p.1 p.2)
    {B : (J → ℝ) → ℝ} (hB : Integrable B (gaussV (E := J) 1)) (h : ∀ t ξ, ‖G t ξ‖ ≤ B ξ) :
    Continuous fun t => ∫ ξ, G t ξ ∂gaussV (E := J) 1 :=
  continuous_of_dominated (fun t => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun ξ => h t ξ) hB
    (Eventually.of_forall fun ξ => hG.comp (continuous_id.prodMk continuous_const))

lemma integral_sum_sub {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : J → X → ℝ) (g : X → ℝ)
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ) :
    ∫ x, (∑ j, f j x - g x) ∂μ = ∑ j, ∫ x, f j x ∂μ - ∫ x, g x ∂μ := by
  rw [integral_sub (integrable_finsetSum _ fun j _ => hf j) hg, integral_finsetSum _ fun j _ => hf j]

variable (a b : C → J → ℝ)

/-- The coefficients of the interpolating field. -/
def cf (t : ℝ) (c : C) (j : J) : ℝ := cos t * a c j + sin t * b c j

/-- Their derivatives in `t`. -/
def dcf (t : ℝ) (c : C) (j : J) : ℝ := -sin t * a c j + cos t * b c j

/-- The interpolating exponent. -/
def Ht (t : ℝ) (ξ : J → ℝ) (c : C) : ℝ := ∑ j, ξ j * cf a b t c j - 1 / 2 * ∑ j, cf a b t c j ^ 2

/-- Its derivative in `t`. -/
def dHt (t : ℝ) (ξ : J → ℝ) (c : C) : ℝ := ∑ j, ξ j * dcf a b t c j - ∑ j, dcf a b t c j * cf a b t c j

/-- `Σ_j (dcf)_{cj} (cf)_{c'j}`. -/
def Dt (t : ℝ) (c c' : C) : ℝ := ∑ j, dcf a b t c j * cf a b t c' j

lemma hasDerivAt_cf (t : ℝ) (c : C) (j : J) : HasDerivAt (fun t => cf a b t c j) (dcf a b t c j) t :=
  ((hasDerivAt_cos t).mul_const _).add ((hasDerivAt_sin t).mul_const _)

lemma hasDerivAt_Ht (t : ℝ) (ξ : J → ℝ) (c : C) : HasDerivAt (fun t => Ht a b t ξ c) (dHt a b t ξ c) t := by
  have h1 := HasDerivAt.fun_sum (u := (univ : Finset J)) fun j _ => (hasDerivAt_cf a b t c j).const_mul (ξ j)
  have h2 := (HasDerivAt.fun_sum (u := (univ : Finset J)) fun j _ => (hasDerivAt_cf a b t c j).pow 2).const_mul (1 / 2)
  refine (h1.sub h2).congr_deriv ?_
  unfold dHt; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-- The bound on the coefficients. -/
def Ac : ℝ := ∑ c, ∑ j, (|a c j| + |b c j|)

lemma Ac_nonneg : 0 ≤ Ac a b := by unfold Ac; positivity

lemma single_le_Ac (c : C) (j : J) : |a c j| + |b c j| ≤ Ac a b := by
  unfold Ac
  refine le_trans ?_ (Finset.single_le_sum (f := fun c => ∑ j, (|a c j| + |b c j|)) (fun _ _ => by positivity) (mem_univ c))
  exact Finset.single_le_sum (f := fun j => |a c j| + |b c j|) (fun _ _ => by positivity) (mem_univ j)

lemma abs_cf_le (t : ℝ) (c : C) (j : J) : |cf a b t c j| ≤ Ac a b := by
  refine le_trans ?_ (single_le_Ac a b c j)
  unfold cf
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one t)
  · exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one t)

lemma abs_dcf_le (t : ℝ) (c : C) (j : J) : |dcf a b t c j| ≤ Ac a b := by
  refine le_trans ?_ (single_le_Ac a b c j)
  unfold dcf
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · rw [abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one t)
  · exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one t)

/-- The bound on the velocity. -/
def Bd (ξ : J → ℝ) : ℝ := Ac a b * ∑ j, |ξ j| + Fintype.card J * Ac a b ^ 2

lemma abs_dHt_le (t : ℝ) (ξ : J → ℝ) (c : C) : |dHt a b t ξ c| ≤ Bd a b ξ := by
  unfold dHt Bd
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_dcf_le a b t c j) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |dcf a b t c j * cf a b t c j| ≤ ∑ _j : J, Ac a b ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, pow_two]
          exact mul_le_mul (abs_dcf_le a b t c j) (abs_cf_le a b t c j) (abs_nonneg _) (Ac_nonneg a b)
      _ = _ := by simp

lemma integrable_coord_abs (j : J) : Integrable (fun ξ : J → ℝ => |ξ j|) (gaussV (E := J) 1) := by
  have hmp : MeasurePreserving (fun ξ : J → ℝ => ξ j) (gaussV (E := J) 1) (ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : J => ProbabilityTheory.gaussianReal 0 1) j
  have h1 : Integrable (fun x : ℝ => |x|) (ProbabilityTheory.gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).abs
  exact hmp.integrable_comp_of_integrable h1

lemma integrable_Bd : Integrable (Bd a b) (gaussV (E := J) 1) :=
  ((integrable_finsetSum _ fun j _ => integrable_coord_abs j).const_mul (Ac a b)).add (integrable_const _)

variable {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (hw0 : ∃ c, 0 < w c)
include hw hw0

lemma continuous_Av {T : Type*} [TopologicalSpace T] {h : T → C → ℝ} (hh : ∀ c, Continuous fun t => h t c) {s : ℕ}
    {φ : T → (Fin s → C) → ℝ} (hφ : ∀ x, Continuous fun t => φ t x) : Continuous fun t => Av w s (φ t) (h t) := by
  unfold Av
  refine continuous_finsetSum _ fun x _ => (hφ x).mul (continuous_finsetProd _ fun i _ => ?_)
  unfold pr
  refine (continuous_const.mul (Real.continuous_exp.comp (hh _))).div ?_ fun t => (Zw_pos hw hw0 _).ne'
  unfold Zw
  exact continuous_finsetSum _ fun c _ => continuous_const.mul (Real.continuous_exp.comp (hh c))

omit hw hw0 in
lemma continuous_Ht : ∀ c, Continuous fun p : ℝ × (J → ℝ) => Ht a b p.1 p.2 c := fun c => by
  unfold Ht cf; fun_prop

omit hw hw0 in
lemma continuous_dHt : ∀ c, Continuous fun p : ℝ × (J → ℝ) => dHt a b p.1 p.2 c := fun c => by
  unfold dHt cf dcf; fun_prop

omit hw hw0 in
lemma Ht_update (t : ℝ) (ξ : J → ℝ) (j : J) (u : ℝ) (c : C) :
    HasDerivAt (fun u => Ht a b t (Function.update ξ j u) c) (cf a b t c j) u := by
  have e : (fun u => Ht a b t (Function.update ξ j u) c) = fun u => u * cf a b t c j +
      (∑ i ∈ univ.erase j, ξ i * cf a b t c i - 1 / 2 * ∑ j, cf a b t c j ^ 2) := by
    funext u
    unfold Ht
    rw [← Finset.add_sum_erase _ _ (mem_univ j), Function.update_self, add_sub_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e]
  exact (((hasDerivAt_id' u).mul_const (cf a b t c j)).add_const
    (∑ i ∈ univ.erase j, ξ i * cf a b t c i - 1 / 2 * ∑ j, cf a b t c j ^ 2)).congr_deriv (one_mul _)

omit hw hw0 in
lemma bdd_fin {s : ℕ} (φ : (Fin s → C) → ℝ) : ∃ M, 0 ≤ M ∧ ∀ x, |φ x| ≤ M :=
  ⟨∑ x, |φ x|, by positivity, fun x => Finset.single_le_sum (f := fun x => |φ x|) (fun _ _ => abs_nonneg _) (mem_univ x)⟩

lemma continuous_Av_ξ (t : ℝ) {s : ℕ} (φ : (Fin s → C) → ℝ) : Continuous fun ξ => Av w s φ (Ht a b t ξ) :=
  continuous_Av hw hw0 (fun c => (continuous_Ht a b c).comp (continuous_const.prodMk continuous_id)) fun _ =>
    continuous_const

lemma integrable_Av (t : ℝ) {s : ℕ} (φ : (Fin s → C) → ℝ) :
    Integrable (fun ξ => Av w s φ (Ht a b t ξ)) (gaussV (E := J) 1) := by
  obtain ⟨M, _, hM⟩ := bdd_fin φ
  exact (integrable_const M).mono' (continuous_Av_ξ a b hw hw0 t φ).aestronglyMeasurable
    (Eventually.of_forall fun ξ => abs_Av_le hw hw0 hM _)

lemma integrable_coord_Av (t : ℝ) (j : J) {s : ℕ} (φ : (Fin s → C) → ℝ) :
    Integrable (fun ξ => ξ j * Av w s φ (Ht a b t ξ)) (gaussV (E := J) 1) := by
  obtain ⟨M, hM0, hM⟩ := bdd_fin φ
  refine ((integrable_coord_abs j).mul_const M).mono'
    ((continuous_apply j).mul (continuous_Av_ξ a b hw hw0 t φ)).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (abs_Av_le hw hw0 hM _) (abs_nonneg _)

/-- Integration by parts in one coordinate. -/
lemma ibp_Av (t : ℝ) (j : J) {s : ℕ} (φ : (Fin s → C) → ℝ) :
    ∫ ξ, ξ j * Av w s φ (Ht a b t ξ) ∂gaussV (E := J) 1 =
      ∫ ξ, Av w (s + 1) (fun x => φ (fun i => x i.castSucc) * rd (fun c => cf a b t c j) x) (Ht a b t ξ)
        ∂gaussV (E := J) 1 :=
  pi_update_ibp j (fun x u => hasDerivAt_Av hw hw0 (fun c => Ht_update a b t x j u c) φ)
    (integrable_coord_Av a b hw hw0 t j φ) (integrable_Av a b hw hw0 t _) (integrable_Av a b hw hw0 t φ)

/-- The replica polynomial of the derivative: all pairs of distinct replicas. -/
def Er (t : ℝ) {s : ℕ} (x : Fin (s + 1 + 1) → C) : ℝ :=
  ∑ i : Fin (s + 1 + 1), ∑ i' : Fin (s + 1 + 1), if i = i' then 0 else al s i * al (s + 1) i' * Dt a b t (x i) (x i')

omit hw hw0 in
lemma Er_eq (t : ℝ) {s : ℕ} (x : Fin (s + 1 + 1) → C) :
    ∑ j, rd (fun c => dcf a b t c j) (fun i => x i.castSucc) * rd (fun c => cf a b t c j) x -
      rd (fun c => ∑ j, dcf a b t c j * cf a b t c j) (fun i => x i.castSucc) = Er a b t x := by
  have h1 : ∑ j, rd (fun c => dcf a b t c j) (fun i => x i.castSucc) * rd (fun c => cf a b t c j) x =
      ∑ i : Fin (s + 1 + 1), ∑ i' : Fin (s + 1 + 1), al s i * al (s + 1) i' * Dt a b t (x i) (x i') := by
    simp_rw [rd_init, rd_eq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Dt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, rd_init, Er, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : al s i * al (s + 1) i = al s i := by
    unfold al; split_ifs <;> first | omega | simp
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase univ (fun i' => if i = i' then _ else _) (mem_univ i)]
  simp only [if_true, zero_add, h2]
  rw [show al s i * Dt a b t (x i) (x i) = al s i * ∑ j, dcf a b t (x i) j * cf a b t (x i) j from rfl, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i' hi' => ?_
  rw [if_neg (Finset.ne_of_mem_erase hi').symm]

lemma abs_Av_Er_le (t : ℝ) {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ} (hφ : ∀ x, |φ x| ≤ M) (hM : 0 ≤ M) (h : C → ℝ) :
    |Av w (s + 1 + 1) (fun x => φ (fun i => x i.castSucc.castSucc) * Er a b t x) h| ≤
      4 * s * (s + 1) * M * Av w 2 (fun x => |Dt a b t (x 0) (x 1)|) h := by
  set D2 := Av w 2 (fun x => |Dt a b t (x 0) (x 1)|) h
  have hD2 : 0 ≤ D2 := Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => pr_nonneg hw hw0 h _)
  have e : (fun x : Fin (s + 1 + 1) → C => φ (fun i => x i.castSucc.castSucc) * Er a b t x) = fun x =>
      ∑ i : Fin (s + 1 + 1), ∑ i' : Fin (s + 1 + 1), (if i = i' then 0 else al s i * al (s + 1) i') *
        (φ (fun i => x i.castSucc.castSucc) * Dt a b t (x i) (x i')) := by
    funext x
    rw [Er, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    split_ifs <;> ring
  rw [e, Av_sum]
  calc |∑ i, _| ≤ ∑ i : Fin (s + 1 + 1), ∑ i' : Fin (s + 1 + 1), |al s i| * |al (s + 1) i'| * (M * D2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Av_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
        rw [Av_smul, abs_mul]
        split_ifs with hii
        · rw [abs_zero, zero_mul]; positivity
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_Av_two_le hw hw0 hii (fun x => hφ _) _ h) (by positivity)
    _ = _ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [← Finset.sum_mul, sum_abs_al', sum_abs_al (s + 1)]; push_cast; ring

/-- The integrand of the derivative before integration by parts. -/
def dA (φs : Σ s, (Fin s → C) → ℝ) (w : C → ℝ) (t : ℝ) (ξ : J → ℝ) : ℝ :=
  Av w (φs.1 + 1) (fun x => φs.2 (fun i => x i.castSucc) * rd (dHt a b t ξ) x) (Ht a b t ξ)

lemma abs_dA_le (t : ℝ) {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |φ x| ≤ M) (ξ : J → ℝ) :
    ‖dA a b ⟨s, φ⟩ w t ξ‖ ≤ M * (2 * s * Bd a b ξ) := by
  refine abs_Av_le hw hw0 (fun x => ?_) _
  rw [abs_mul]
  refine mul_le_mul (hM _) ?_ (abs_nonneg _) hM0
  rw [rd_eq, ← sum_abs_al, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_dHt_le a b t ξ _) (abs_nonneg _)

lemma continuous_dA {s : ℕ} (φ : (Fin s → C) → ℝ) : Continuous fun p : ℝ × (J → ℝ) => dA a b ⟨s, φ⟩ w p.1 p.2 := by
  refine continuous_Av (h := fun p : ℝ × (J → ℝ) => Ht a b p.1 p.2)
    (φ := fun p x => φ (fun i => x i.castSucc) * rd (dHt a b p.1 p.2) x) hw hw0 (continuous_Ht a b) fun x => ?_
  have := continuous_dHt a b
  have h1 : Continuous fun p : ℝ × (J → ℝ) => ∑ i : Fin s, dHt a b p.1 p.2 (x i.castSucc) :=
    continuous_finsetSum _ fun i _ => this _
  have h2 : Continuous fun p : ℝ × (J → ℝ) => (s : ℝ) * dHt a b p.1 p.2 (x (Fin.last s)) :=
    continuous_const.mul (this _)
  exact continuous_const.mul (h1.sub h2)

lemma hasDerivAt_EAv0 (t : ℝ) {s : ℕ} (φ : (Fin s → C) → ℝ) :
    HasDerivAt (fun t => ∫ ξ, Av w s φ (Ht a b t ξ) ∂gaussV (E := J) 1)
      (∫ ξ, dA a b ⟨s, φ⟩ w t ξ ∂gaussV (E := J) 1) t := by
  obtain ⟨M, hM0, hM⟩ := bdd_fin φ
  have hd : ∀ ξ, ∀ t, HasDerivAt (fun t => Av w s φ (Ht a b t ξ)) (dA a b ⟨s, φ⟩ w t ξ) t := fun ξ t =>
    hasDerivAt_Av hw hw0 (fun c => hasDerivAt_Ht a b t ξ c) φ
  have hBi : Integrable (fun ξ => M * (2 * s * Bd a b ξ)) (gaussV (E := J) 1) :=
    ((integrable_Bd a b).const_mul (2 * (s : ℝ))).const_mul M
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t ξ => Av w s φ (Ht a b t ξ))
    (F' := fun t ξ => dA a b ⟨s, φ⟩ w t ξ) (bound := fun ξ => M * (2 * s * Bd a b ξ)) Filter.univ_mem
    (Eventually.of_forall fun t => (continuous_Av_ξ a b hw hw0 t φ).aestronglyMeasurable)
    (integrable_Av a b hw hw0 t φ)
    (((continuous_dA a b hw hw0 φ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ t _ => abs_dA_le a b hw hw0 t hM0 hM ξ) hBi
    (Eventually.of_forall fun ξ t _ => hd ξ t)).2

omit hw hw0 in
lemma dA_split (t : ℝ) {s : ℕ} (φ : (Fin s → C) → ℝ) (ξ : J → ℝ) : dA a b ⟨s, φ⟩ w t ξ =
    ∑ j, ξ j * Av w (s + 1) (fun x => φ (fun i => x i.castSucc) * rd (fun c => dcf a b t c j) x) (Ht a b t ξ) -
      Av w (s + 1) (fun x => φ (fun i => x i.castSucc) * rd (fun c => ∑ j, dcf a b t c j * cf a b t c j) x)
        (Ht a b t ξ) := by
  simp_rw [← Av_smul]
  rw [← Av_sum, ← Av_sub]
  unfold dA
  congr 1; funext x
  have : rd (dHt a b t ξ) x = ∑ j, ξ j * rd (fun c => dcf a b t c j) x -
      rd (fun c => ∑ j, dcf a b t c j * cf a b t c j) x := by
    simp only [rd_eq, dHt, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [this, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma dA_join (t : ℝ) {s : ℕ} (φ : (Fin s → C) → ℝ) (h : C → ℝ) :
    ∑ j, Av w (s + 1 + 1) (fun x => φ (fun i => x i.castSucc.castSucc) * rd (fun c => dcf a b t c j) (fun i => x i.castSucc) *
        rd (fun c => cf a b t c j) x) h -
      Av w (s + 1) (fun x => φ (fun i => x i.castSucc) * rd (fun c => ∑ j, dcf a b t c j * cf a b t c j) x) h =
    Av w (s + 1 + 1) (fun x => φ (fun i => x i.castSucc.castSucc) * Er a b t x) h := by
  rw [← Av_init hw hw0 (fun x => φ (fun i => x i.castSucc) * rd (fun c => ∑ j, dcf a b t c j * cf a b t c j) x),
    ← Av_sum, ← Av_sub]
  congr 1; funext x
  rw [← Er_eq, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma integral_dA (t : ℝ) {s : ℕ} (φ : (Fin s → C) → ℝ) : ∫ ξ, dA a b ⟨s, φ⟩ w t ξ ∂gaussV (E := J) 1 =
    ∫ ξ, Av w (s + 1 + 1) (fun x => φ (fun i => x i.castSucc.castSucc) * Er a b t x) (Ht a b t ξ)
      ∂gaussV (E := J) 1 := by
  calc _ = ∫ ξ, (∑ j, ξ j * Av w (s + 1) (fun x => φ (fun i => x i.castSucc) * rd (fun c => dcf a b t c j) x) (Ht a b t ξ) -
      Av w (s + 1) (fun x => φ (fun i => x i.castSucc) * rd (fun c => ∑ j, dcf a b t c j * cf a b t c j) x)
        (Ht a b t ξ)) ∂gaussV (E := J) 1 := by simp_rw [dA_split]
    _ = ∑ j, ∫ ξ, Av w (s + 1 + 1) (fun x => φ (fun i => x i.castSucc.castSucc) *
          rd (fun c => dcf a b t c j) (fun i => x i.castSucc) * rd (fun c => cf a b t c j) x) (Ht a b t ξ)
            ∂gaussV (E := J) 1 -
        ∫ ξ, Av w (s + 1) (fun x => φ (fun i => x i.castSucc) * rd (fun c => ∑ j, dcf a b t c j * cf a b t c j) x)
          (Ht a b t ξ) ∂gaussV (E := J) 1 := by
        rw [integral_sum_sub (fun j ξ => ξ j * Av w (s + 1) (fun x => φ (fun i => x i.castSucc) *
          rd (fun c => dcf a b t c j) x) (Ht a b t ξ)) _ (fun j => integrable_coord_Av a b hw hw0 t j _)
          (integrable_Av a b hw hw0 t _)]
        congr 1
        exact Finset.sum_congr rfl fun j _ => ibp_Av a b hw hw0 t j _
    _ = _ := by
        rw [← integral_sum_sub (fun j ξ => Av w (s + 1 + 1) (fun x => φ (fun i => x i.castSucc.castSucc) *
          rd (fun c => dcf a b t c j) (fun i => x i.castSucc) * rd (fun c => cf a b t c j) x) (Ht a b t ξ)) _
          (fun j => integrable_Av a b hw hw0 t _) (integrable_Av a b hw hw0 t _)]
        exact integral_congr_ae (Eventually.of_forall fun ξ => dA_join a b hw hw0 t φ _)

lemma continuous_EdA {s : ℕ} (φ : (Fin s → C) → ℝ) :
    Continuous fun t => ∫ ξ, dA a b ⟨s, φ⟩ w t ξ ∂gaussV (E := J) 1 := by
  obtain ⟨M, hM0, hM⟩ := bdd_fin φ
  have hBi : Integrable (fun ξ => M * (2 * s * Bd a b ξ)) (gaussV (E := J) 1) :=
    ((integrable_Bd a b).const_mul (2 * (s : ℝ))).const_mul M
  exact continuous_integral_of_bdd (continuous_dA a b hw hw0 φ) hBi fun t ξ => abs_dA_le a b hw hw0 t hM0 hM ξ

/-- The bound on `Dt`. -/
def Dbd : ℝ := (Fintype.card J : ℝ) * Ac a b ^ 2

omit hw hw0 in
lemma abs_Dt_le (t : ℝ) (c c' : C) : |Dt a b t c c'| ≤ Dbd a b := by
  unfold Dt Dbd
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |dcf a b t c j * cf a b t c' j| ≤ ∑ _j : J, Ac a b ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, pow_two]
        exact mul_le_mul (abs_dcf_le a b t c j) (abs_cf_le a b t c' j) (abs_nonneg _) (Ac_nonneg a b)
    _ = _ := by simp

omit hw hw0 in
lemma continuous_Dt (c c' : C) : Continuous fun t => Dt a b t c c' := by unfold Dt cf dcf; fun_prop

lemma continuous_AvD : Continuous fun p : ℝ × (J → ℝ) =>
    Av w 2 (fun x => |Dt a b p.1 (x 0) (x 1)|) (Ht a b p.1 p.2) :=
  continuous_Av (h := fun p : ℝ × (J → ℝ) => Ht a b p.1 p.2)
    (φ := fun p x => |Dt a b p.1 (x 0) (x 1)|) hw hw0 (continuous_Ht a b) fun x =>
      ((continuous_Dt a b (x 0) (x 1)).comp continuous_fst).abs

lemma continuous_EAvD :
    Continuous fun t => ∫ ξ, Av w 2 (fun x => |Dt a b t (x 0) (x 1)|) (Ht a b t ξ) ∂gaussV (E := J) 1 :=
  continuous_integral_of_bdd (continuous_AvD a b hw hw0) (integrable_const (Dbd a b)) fun t ξ =>
    abs_Av_le hw hw0 (fun x => by rw [abs_abs]; exact abs_Dt_le a b t _ _) _

/-- **Interpolation bound**: for `|φ| ≤ M`, `|E⟨φ⟩_b − E⟨φ⟩_a| ≤ 4s(s+1)M ∫₀^{π/2} E⟨|D_t(x¹,x²)|⟩_t dt`. -/
theorem EAv_sub_le {s : ℕ} {φ : (Fin s → C) → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |φ x| ≤ M) :
    |∫ ξ, Av w s φ (Ht a b (π / 2) ξ) ∂gaussV (E := J) 1 - ∫ ξ, Av w s φ (Ht a b 0 ξ) ∂gaussV (E := J) 1| ≤
      4 * s * (s + 1) * M * ∫ t in (0 : ℝ)..(π / 2), ∫ ξ, Av w 2 (fun x => |Dt a b t (x 0) (x 1)|) (Ht a b t ξ)
        ∂gaussV (E := J) 1 := by
  have hc1 := continuous_EdA a b hw hw0 φ
  have hc2 := continuous_EAvD a b hw hw0
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_EAv0 a b hw hw0 t φ)
    (hc1.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  refine (intervalIntegral.abs_integral_le_integral_abs hpi).trans ?_
  refine intervalIntegral.integral_mono_on hpi (hc1.abs.intervalIntegrable _ _)
    ((hc2.const_mul _).intervalIntegrable _ _) fun t _ => ?_
  rw [integral_dA a b hw hw0, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_Av a b hw hw0 t _).abs
    ((integrable_Av a b hw hw0 t _).const_mul _) fun ξ => ?_)
  exact abs_Av_Er_le a b hw hw0 t hM hM0 _

end Gauss

end GaussianComparison.Cascade.GI
