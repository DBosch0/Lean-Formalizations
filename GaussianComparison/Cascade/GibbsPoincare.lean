import GaussianComparison.Cascade.GibbsWeight

/-! The weighted variance estimate for finite Gibbs laws with affine logits.
Only the coordinates in s need a unit lower bound on the curvature of the
negative log density. The test field has zero derivative off s. -/
open MeasureTheory Matrix Finset
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw.Gibbs
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J]
local notation "X" => J → ℝ
local notation "V" => I → ℝ
local notation "S" => C((X),ℝ)

private lemma energy (o : I) {p : V} (hp : ∑ i, p i = 1) (r : ℝ) (v : V) :
    pin o v ⬝ᵥ G o p r *ᵥ pin o v = r * cov p v v := by
  rw [G,smul_mulVec,dotProduct_smul,form,pin_cov hp]
  simp [pin]

set_option maxHeartbeats 1600000 in
theorem variance (o : I) (a : J → (V)) (s : Finset J)
    (p : (X) → (V)) (r : (X) → ℝ) (t : J → (X) → ℝ) (h : J → J → (X) → ℝ)
    (hp : ∀ x, ∑ i, p x i = 1) (pp : ∀ x i, 0 < p x i) (pr : ∀ x, 0 < r x)
    (cp : Continuous p) (cr : Continuous r) (ct : ∀ j, Continuous (t j))
    (ch : ∀ j k, Continuous (h j k)) (sym : ∀ j k x, h j k x = h k j x)
    (dp : ∀ j x z i, HasDerivAt (fun y => p (Function.update x j y) i)
      (B (p (Function.update x j z)) (a j) i) z)
    (dr : ∀ j x z, HasDerivAt (fun y => r (Function.update x j y))
      (r (Function.update x j z) * t j (Function.update x j z)) z)
    (dt : ∀ j k x z, HasDerivAt (fun y => t j (Function.update x k y))
      (-h j k (Function.update x k z)) z)
    (hh : ∀ x (v : J → ℝ), ∑ j ∈ s, v j ^ 2 ≤ ∑ j, ∑ k, h j k x * (v k * v j))
    (f : (X) → (V)) (df : J → (X) → (V))
    (cf : Continuous f) (cd : ∀ j, Continuous (df j))
    (hf : ∀ j x z, HasDerivAt (fun y => f (Function.update x j y))
      (df j (Function.update x j z)) z)
    (hz : ∀ j ∉ s, ∀ x, df j x = 0)
    (ir : Integrable r)
    (ig : ∀ i k, Integrable (fun x => G o (p x) (r x) i k))
    (ib : ∀ i, Integrable (fun x => (G o (p x) (r x) *ᵥ pin o (f x)) i))
    (iv : ∀ c : V, Integrable fun x => r x * cov (p x) (f x - c) (f x - c))
    (idv : ∀ j, Integrable fun x => r x * cov (p x) (df j x) (df j x)) :
    ∃ c : V, (∫ x, r x * cov (p x) (f x - c) (f x - c)) ≤
      ∑ j, ∫ x, r x * cov (p x) (df j x) (df j x) := by
  let g (i k : I) : S := ⟨fun x => G o (p x) (r x) i k, by
    simp only [G,W,Matrix.smul_apply,of_apply,smul_eq_mul]
    split_ifs <;> fun_prop⟩
  let l (j : J) (i k : I) : S := ⟨fun x => H o (p x) (a j) (r x) (t j x) i k, by
    simp only [H,W,W1,Matrix.add_apply,Matrix.smul_apply,of_apply,smul_eq_mul,B,ctr,mean]
    split_ifs <;> fun_prop⟩
  let m (k j : J) (i b : I) : S :=
    ⟨fun x => K o (p x) (a j) (a k) (r x) (t j x) (t k x) (h j k x) i b, by
    simp only [K,W,W1,W2,Matrix.add_apply,Matrix.smul_apply,of_apply,smul_eq_mul,B,conn,ctr,mean]
    split_ifs <;> fun_prop⟩
  have eg (x : X) : Box.mat g x = G o (p x) (r x) := rfl
  have el (j : J) (x : X) : Box.mat (l j) x = H o (p x) (a j) (r x) (t j x) := rfl
  have em (k j : J) (x : X) : Box.mat (m k j) x =
      K o (p x) (a j) (a k) (r x) (t j x) (t k x) (h j k x) := rfl
  have aux := Box.poincare_volume g l m
    (fun x => (positive o (hp x) (pp x)).smul (pr x))
    (fun j i b x z => G_deriv (p := fun y => p (Function.update x j y))
      (b := a j) o (dp j x z) (dr j x z) i b)
    (fun k j i b x z => H_deriv (p := fun y => p (Function.update x k y))
      (b := a k) o (a j) (hp _) (dp k x z) (dr k x z) (dt j k x z) i b)
    (fun x j => H_sym o (p x) (a j) (r x) (t j x))
    (by
      intro x k j u v
      simp only [em]
      rw [sym j k x, K_sym])
    s (by
      intro x u w hw
      simp only [eg,el,em] at hw ⊢
      apply curvature o (hp x) (fun i => (pp x i).le) (pr x) a
        (fun j => t j x) (fun j k => h j k x) s (hh x) u w hw
      intro k j
      simpa only [Function.update_eq_self] using
        K_action (p := fun y => p (Function.update x k y)) (b := a k)
          o (a j) (u j) (fun _ => hp _) (dp k x (x k)) (dr k x (x k)) (dt j k x (x k)))
    (fun x => pin o (f x)) (fun j x => pin o (df j x))
    (by unfold pin; fun_prop) (by intro j; unfold pin; fun_prop)
    (by
      intro j x z
      rw [hasDerivAt_pi]
      intro i
      exact ((hasDerivAt_pi.mp (hf j x z)) i).sub ((hasDerivAt_pi.mp (hf j x z)) o))
    (by intro j hj x; ext i; simp [pin,hz j hj x])
    ig ib (by simp_rw [eg,energy o (hp _)]; simpa using iv 0)
    (by intro j; simp_rw [eg,energy o (hp _)]; exact idv j)
  obtain ⟨c,hc⟩ := aux
  refine ⟨c,?_⟩
  have eq (x : X) : (pin o (f x) - c) ⬝ᵥ G o (p x) (r x) *ᵥ (pin o (f x) - c) =
      r x * cov (p x) (f x - c) (f x - c) + r x * (c o)^2 := by
    have e : pin o (pin o (f x) - c) = pin o (f x - c) := by
      ext i; simp [pin]; ring
    rw [G,smul_mulVec,dotProduct_smul,form,← pin_cov (hp x) o,e,pin_cov (hp x)]
    simp [pin]; ring
  simp_rw [eg,eq,energy o (hp _)] at hc
  rw [integral_add (iv c) (ir.mul_const _)] at hc
  exact le_trans (le_add_of_nonneg_right (integral_nonneg fun x =>
    mul_nonneg (pr x).le (sq_nonneg _))) hc
end GaussianComparison.Cascade.FixedLaw.Gibbs
