import GaussianComparison.Static.BasinRegimes

/-! The conditional partition estimate on finite Gram shells. The conditional
laws may have zeros, and need not have disjoint supports. -/
open MeasureTheory Real Finset Matrix
noncomputable section
namespace GaussianComparison.Static.Basins
variable {Ω I S ι κ k : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype I] [DecidableEq I] [Fintype S] [Fintype ι] [Fintype κ] [Fintype k]

def pair (u v : S → ℝ) (F : S → S → ℝ) := ∑ s, ∑ t, u s * v t * F s t

private lemma pair_bound {u v : S → ℝ} {F : S → S → ℝ} {B : ℝ}
    (hu : ∀ s, 0 ≤ u s) (hv : ∀ s, 0 ≤ v s)
    (su : ∑ s, u s = 1) (sv : ∑ s, v s = 1) (h : ∀ s t, |F s t| ≤ B) :
    |pair u v F| ≤ B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s, ∑ t, u s * v t * B := by
      refine sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hu s) (hv t))]
      exact mul_le_mul_of_nonneg_left (h s t) (mul_nonneg (hu s) (hv t))
    _ = B := by simp [← Finset.sum_mul, ← Finset.mul_sum, sv, su]

private lemma split {u : S → ℝ} {q : I → ℝ} {v : I → S → ℝ}
    (mix : ∀ s, u s = ∑ i, q i * v i s) (F : S → S → ℝ) :
    pair u u F = (∑ i, q i ^ 2 * pair (v i) (v i) F) +
      cross q (fun i j => pair (v i) (v j) F) := by
  have e : pair u u F = ∑ i, ∑ j, q i * q j * pair (v i) (v j) F := by
    simp only [pair, mix, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    conv_lhs =>
      arg 2; ext s
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs =>
      arg 2; ext s
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    ring
  rw [e, cross, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have diag : q i ^ 2 * pair (v i) (v i) F =
      ∑ j, if i = j then q i ^ 2 * pair (v i) (v j) F else 0 := by simp
  rw [diag, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [sq]
  · simp [h]

def fourth (c : ℝ) (L : S → Matrix ι k ℝ) (s t : S) :=
  (frob (L s-L t) (L s-L t) / c)^2

def rotVar (c : ℝ) (L : S → Matrix ι k ℝ) (w : S → ℝ) :=
  let A := fun s => Arot c (wmean w L) (L s)
  trCov w A A

/-- Apply the bound directly to the two-replica bracket in the interpolation
identity. The mass ratio is stated in terms of basin energies b, with g a
nonnegative lower bound on their first spacing. -/
theorem shell_basin_gap {n p β m c βs A B D : ℝ} {QL QR : Matrix k k ℝ}
    (L : S → Matrix ι k ℝ) (R : S → Matrix κ k ℝ)
    (hL : ∀ s, OnShell n QL (L s)) (hR : ∀ s, OnShell p QR (R s))
    (hl : QLᵀ = QL) (hr : QRᵀ = QR)
    (hb : 0 < β) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hs : 0 < βs) (hB : 0 ≤ B)
    (hbound : ∀ s t, |bracket n p QL QR (L s) (L t) (R s) (R t)| ≤ B)
    (u : Ω → S → ℝ) (q b : Ω → I → ℝ) (v : Ω → I → S → ℝ) (g : Ω → ℝ)
    (mix : ∀ x s, u x s = ∑ i, q x i * v x i s)
    (hq : ∀ x i, 0 ≤ q x i) (sq : ∀ x, ∑ i, q x i = 1)
    (hv : ∀ x i s, 0 ≤ v x i s) (sv : ∀ x i, ∑ s, v x i s = 1)
    (ratio : ∀ x i j, q x i = q x j * exp (-(β*m*(b x i - b x j))))
    (win : ∀ x, ∃ j, ∀ i, i ≠ j → g x ≤ b x i - b x j)
    (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x)
    (hgap : ∀ z : ℝ, 0 < z → P.real {x | g x < z} ≤ D*z/√n)
    (lam : Ω → I → ℝ) (hlam : ∀ x i, 0 ≤ lam x i)
    (hcov : ∀ x i (M : Matrix ι k ℝ), ∑ s, v x i s * frob M (L s - wmean (v x i) L)^2 ≤
      lam x i * frob M M)
    (iu : Integrable (within q fun x i => pair (v x i) (v x i)
      (fun s t => fourth n L s t + fourth p R s t)) P)
    (iv : Integrable (within q fun x i => √(rotVar n L (v x i) * rotVar p R (v x i))) P)
    (it : Integrable (within q fun x i => lam x i * ∑ s, v x i s *
      frob (R s - wmean (v x i) R) (R s - wmean (v x i) R)) P)
    (iy : Integrable (within q fun x i => pair (v x i) (v x i)
      (fun s t => piSkew n p (L s) (L t) (R s) (R t))) P)
    (hu : (∫ x, within q (fun y i => pair (v y i) (v y i)
      (fun s t => fourth n L s t + fourth p R s t)) x ∂P) ≤ A/βs^2)
    (hV : (∫ x, within q (fun y i => √(rotVar n L (v y i) * rotVar p R (v y i))) x ∂P) ≤ c/(β*m))
    (hT : (∫ x, within q (fun y i => lam y i * ∑ s, v y i s *
      frob (R s - wmean (v y i) R) (R s - wmean (v y i) R)) x ∂P) ≤
        c^2*Fintype.card k*p/(βs*β*m)) :
    |β*n*m/2 * ∫ x, pair (u x) (u x)
      (fun s t => bracket n p QL QR (L s) (L t) (R s) (R t)) ∂P| ≤
      β*n*m*A/(16*βs^2) + (c*√(n/p) + c^2*Fintype.card k*(Fintype.card k+1)/(4*βs)) +
        Fintype.card I * B * D * √n := by
  let F := fun s t => bracket n p QL QR (L s) (L t) (R s) (R t)
  let Y := fun x i => pair (v x i) (v x i) (fun s t => piSkew n p (L s) (L t) (R s) (R t))
  let Z := fun x i => pair (v x i) (v x i) (fun s t => piSym n p QL QR (L s) (L t) (R s) (R t))
  have e (x) : pair (u x) (u x) F = within q Z x + within q Y x +
      cross (q x) (fun i j => pair (v x i) (v x j) F) := by
    rw [split (mix x)]
    congr 1
    simp only [within, Z, Y, pair, F, bracket_split n p hl hr, mul_add, sum_add_distrib]
  change |β*n*m/2 * ∫ x, pair (u x) (u x) F ∂P| ≤ _
  simp_rw [e]
  refine basin_regimes (G := fun x => β*m*g x) hb hm hn hp (by positivity) hs hB hq sq
    (by fun_prop) (fun x => mul_nonneg (by positivity) (h0 x)) ?_ ?_ ?_ ?_ ?_ iu iv it iy hu hV hT
  · intro z hz
    have h := hgap (z/(β*m)) (by positivity)
    simp_rw [show {x | β*m*g x < z} = {x | g x < z/(β*m)} from Set.ext fun x =>
      (lt_div_iff₀' (mul_pos hb hm)).symm]
    exact h.trans_eq (by field_simp)
  · intro x
    obtain ⟨j,hj⟩ := win x
    refine ⟨j, fun i hij => ?_⟩
    rw [ratio x i j]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (hj i hij) (by positivity)))) (hq x j)
  · exact fun x i j _ => pair_bound (hv x i) (hv x j) (sv x i) (sv x j) hbound
  · intro x i
    unfold Z pair
    simp only [Finset.sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_))
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hv x i s) (hv x i t)),
      abs_of_nonneg (piSym_nonneg hn hp (hL s) (hL t) (hR s) (hR t)), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((piSym_le hn hp (hL s) (hL t) (hR s) (hR t)).trans ?_)
      (mul_nonneg (hv x i s) (hv x i t))
    unfold fourth
    nlinarith only [sq_nonneg (frob (L s-L t) (L s-L t) / n - frob (R s-R t) (R s-R t) / p)]
  · intro x i
    simpa only [Y, pair, rotVar, mul_assoc] using
      skewdec_bound (R := R) (L := L) (sv x i) (hv x i) hn hp (hlam x i) (hcov x i)

end GaussianComparison.Static.Basins

