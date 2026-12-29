import GaussianComparison.Cascade.GibbsInterp

/-! The softmax curvature calculation in Proposition 5.3 of Boursier et al.
We work modulo constants without choosing a distinguished spin. The action of
the Hessian is B u = p (u − E u). The connection in direction a is the
pointwise product of the centred fields a and u. Its derivative has a
nonnegative contracted negative part, by symmetrising two independent draws. -/

open Finset
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw

variable {I J : Type*} [Fintype I] [Fintype J]

def mean (p u : I → ℝ) := ∑ i, p i * u i
def ctr (p u : I → ℝ) (i : I) := u i - mean p u
def B (p u : I → ℝ) (i : I) := p i * ctr p u i
def cov (p u v : I → ℝ) := ∑ i, B p u i * v i
def conn (p a u : I → ℝ) (i : I) := ctr p a i * ctr p u i

private lemma sum_B {p : I → ℝ} (hp : ∑ i, p i = 1) (u : I → ℝ) : ∑ i, B p u i = 0 := by
  simp only [B, ctr, mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul]
  exact sub_self _

theorem cov_center {p : I → ℝ} (hp : ∑ i, p i = 1) (u v : I → ℝ) :
    cov p u v = ∑ i, p i * ctr p u i * ctr p v i := by
  change _ = ∑ i, B p u i * (v i - mean p v)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_B hp, zero_mul, sub_zero, cov]

private lemma mean_conn {p : I → ℝ} (hp : ∑ i, p i = 1) (u v : I → ℝ) :
    mean p (conn p u v) = cov p u v := by
  rw [cov_center hp]
  simp [mean, conn, mul_assoc]

private lemma cov_symm {p : I → ℝ} (hp : ∑ i, p i = 1) (u v : I → ℝ) :
    cov p u v = cov p v u := by
  rw [cov_center hp, cov_center hp]
  exact sum_congr rfl fun i _ => by ring

section Derivatives
variable {p : ℝ → I → ℝ} {t : ℝ} {a : I → ℝ}
    (hp : ∑ i, p t i = 1) (hd : ∀ i, HasDerivAt (fun s => p s i) (B (p t) a i) t)

include hd in
private lemma ctr_deriv (u : I → ℝ) (i : I) :
    HasDerivAt (fun s => ctr (p s) u i) (-cov (p t) a u) t :=
  (HasDerivAt.fun_sum (u := univ) fun j _ => (hd j).mul_const (u j)).const_sub _

include hp hd in
theorem B_deriv (u : I → ℝ) (i : I) :
    HasDerivAt (fun s => B (p s) u i) (B (p t) (conn (p t) a u) i) t := by
  refine ((hd i).mul (ctr_deriv hd u i)).congr_deriv ?_
  change p t i * ctr (p t) a i * ctr (p t) u i + p t i * -cov (p t) a u =
    p t i * (conn (p t) a u i - mean (p t) (conn (p t) a u))
  rw [mean_conn hp, conn]
  ring

include hd in
theorem conn_deriv (b u : I → ℝ) (i : I) :
    HasDerivAt (fun s => conn (p s) b u i)
      (-(cov (p t) a b * ctr (p t) u i + cov (p t) a u * ctr (p t) b i)) t := by
  refine ((ctr_deriv hd b i).mul (ctr_deriv hd u i)).congr_deriv ?_
  ring
end Derivatives

theorem gibbs_deriv [DecidableEq I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : ∃ i, 0 < w i)
    {H : ℝ → I → ℝ} {a : I → ℝ} {t : ℝ} (hH : ∀ i, HasDerivAt (fun s => H s i) (a i) t) (i : I) :
    HasDerivAt (fun s => GI.pr w (H s) i) (B (GI.pr w (H t)) a i) t :=
  GI.hasDerivAt_pr hw hw0 hH i

/-- The two terms of (5.8) give half the squared symmetric part. -/
theorem curvature_nonneg {p : I → ℝ} (hp : ∑ i, p i = 1) (h0 : ∀ i, 0 ≤ p i)
    (a u : J → I → ℝ) :
    0 ≤ ∑ j, ∑ l, (cov p (a l) (a j) * cov p (u l) (u j) +
      cov p (a l) (u j) * cov p (u l) (a j)) := by
  let W (j : J) (x y : I) := ctr p (a j) x * ctr p (u j) y
  have pair (j l : J) :
      cov p (a l) (a j) * cov p (u l) (u j) + cov p (a l) (u j) * cov p (u l) (a j) =
        ∑ x, ∑ y, p x * p y * (W l x y * (W j x y + W j y x)) := by
    simp only [cov_center hp, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold W
    ring
  simp_rw [pair]
  let S (x y : I) := ∑ j, W j x y
  let F (x y : I) := p x * p y * (S x y * (S x y + S y x))
  have e : (∑ j, ∑ l, ∑ x, ∑ y, p x * p y * (W l x y * (W j x y + W j y x))) =
      ∑ x, ∑ y, F x y := by
    unfold F S
    simp only [sum_add_distrib, mul_add, mul_sum, sum_mul]
    have flip (f : J → J → I → I → ℝ) :
        (∑ j, ∑ l, ∑ x, ∑ y, f j l x y) = ∑ x, ∑ y, ∑ j, ∑ l, f j l x y := by
      have h := sum_comm (s := univ) (t := univ)
        (f := fun (jl : J × J) (xy : I × I) => f jl.1 jl.2 xy.1 xy.2)
      simpa only [Fintype.sum_prod_type] using h
    rw [flip, flip]
  rw [e]
  have h : 0 ≤ ∑ x, ∑ y, (F x y + F y x) := by
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    have H := mul_nonneg (mul_nonneg (h0 x) (h0 y)) (sq_nonneg (S x y + S y x))
    unfold F
    linarith only [H]
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun x y => F y x)] at h
  linarith

/-- Pointwise form of (5.3) for a Gibbs Hessian times a scalar density.
H is the Hessian of the negative log density and dominates the coordinate
projection onto s. The D terms are derivatives of the connection in the
opposite direction. -/
theorem curvature_bound [DecidableEq J] {p : I → ℝ} (hp : ∑ i, p i = 1) (h0 : ∀ i, 0 ≤ p i)
    (a u : J → I → ℝ) (s : Finset J) (H : J → J → ℝ)
    (hH : ∀ v : J → ℝ, ∑ j ∈ s, v j ^ 2 ≤ ∑ j, ∑ l, H j l * (v l * v j))
    (D : J → J → I → ℝ)
    (hD : ∀ j l i, D j l i =
      -(cov p (a l) (a j) * ctr p (u j) i + cov p (a l) (u j) * ctr p (a j) i)) :
    ∑ j ∈ s, cov p (u j) (u j) ≤
      ∑ j, ∑ l, (H j l * cov p (u l) (u j) - cov p (u l) (D j l)) := by
  have hproj : ∑ j ∈ s, cov p (u j) (u j) ≤ ∑ j, ∑ l, H j l * cov p (u l) (u j) := by
    have h := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hH fun j => ctr p (u j) i) (h0 i)
    simp only [mul_sum] at h
    rw [sum_comm, sum_comm (s := univ) (t := univ)] at h
    refine le_trans ?_ (le_trans h ?_)
    · simp only [cov_center hp, sq, mul_assoc, le_refl]
    · refine sum_le_sum fun j _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun l _ => ?_
      rw [cov_center hp, mul_sum]
      exact le_of_eq (sum_congr rfl fun i _ => by ring)
  have e (j l : J) : -cov p (u l) (D j l) =
      cov p (a l) (a j) * cov p (u l) (u j) + cov p (a l) (u j) * cov p (u l) (a j) := by
    conv_rhs =>
      arg 1; arg 2; rw [cov_center hp]
    conv_rhs =>
      arg 2; arg 2; rw [cov_center hp]
    change -(∑ i, B p (u l) i * D j l i) = _
    rw [← sum_neg_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hD, B]
    ring
  simp only [sub_eq_add_neg, e, sum_add_distrib]
  have h := curvature_nonneg hp h0 a u
  simp only [sum_add_distrib] at h
  linarith
end GaussianComparison.Cascade.FixedLaw

namespace GaussianComparison.Cascade.FixedLaw
open Finset Real
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {w : I → ℝ}
    {H H' : ℝ → I → ℝ} {t : ℝ}

/-- The log partition of an arbitrary finite spin and leaf space, before
averaging the Gaussian field or the random weights. -/
theorem log_partition_deriv (hw : ∀ i, 0 ≤ w i) (hw0 : ∃ i, 0 < w i)
    (h : ∀ i, HasDerivAt (fun s => H s i) (H' t i) t) :
    HasDerivAt (fun s => log (GI.Zw w (H s))) (mean (GI.pr w (H t)) (H' t)) t := by
  have hpos := (GI.Zw_pos hw hw0 (H t)).ne'
  have hd := (GI.hasDerivAt_Zw hw hw0 h).log hpos
  rwa [mul_div_cancel_left₀ _ hpos] at hd

/-- The Hessian is the Gibbs variance of the velocity plus the mean
acceleration. The latter still has to be integrated by parts. -/
theorem log_partition_second (hw : ∀ i, 0 ≤ w i) (hw0 : ∃ i, 0 < w i)
    (h : ∀ i, HasDerivAt (fun s => H s i) (H' t i) t) {a : I → ℝ}
    (ha : ∀ i, HasDerivAt (fun s => H' s i) (a i) t) :
    HasDerivAt (fun s => mean (GI.pr w (H s)) (H' s))
      (cov (GI.pr w (H t)) (H' t) (H' t) + mean (GI.pr w (H t)) a) t := by
  unfold cov mean
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (gibbs_deriv hw hw0 h i).mul (ha i)
end
end GaussianComparison.Cascade.FixedLaw
