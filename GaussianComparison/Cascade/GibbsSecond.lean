import GaussianComparison.Cascade.GibbsPoincare
import GaussianComparison.Cascade.LeafCorrection
import GaussianComparison.Cascade.FixedLawLimit

/-! The finite tree second derivative test. A correction indexed by both
leaf and spin can be averaged over translations of the leaves. -/
open MeasureTheory Matrix Finset Filter Topology
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw.Gibbs
variable {L J : Type} [AddGroup L] [Fintype L] [DecidableEq L]
  [DecidableEq J] [Fintype J] {m : ℕ}
local notation "X" => J → ℝ
local notation "U" => L × Fin m → ℝ

def cost (r : (X) → ℝ) (p f : (X) → (U)) (c : U) :=
  ∫ x, r x * cov (p x) (f x + c) (f x + c)

/-- Given the Hessian identity and translation symmetry of the averaged
variance, the Gibbs estimate supplies a single correction for each spin. -/
theorem secondTest (P : ℝ → Field m → ℝ) (τ : ℝ) (b : Field m) (o : (L × Fin m)) (a : J → (U)) (s : Finset J)
    (p : (X) → (U)) (r : (X) → ℝ) (t : J → (X) → ℝ) (h : J → J → (X) → ℝ)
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
    (f : (X) → (U)) (df : J → (X) → (U))
    (cf : Continuous f) (cd : ∀ j, Continuous (df j))
    (hf : ∀ j x z, HasDerivAt (fun y => f (Function.update x j y))
      (df j (Function.update x j z)) z)
    (hz : ∀ j ∉ s, ∀ x, df j x = 0)
    (ir : Integrable r)
    (ig : ∀ i k, Integrable (fun x => G o (p x) (r x) i k))
    (ib : ∀ i, Integrable (fun x => (G o (p x) (r x) *ᵥ pin o (f x)) i))
    (iv : ∀ c : U, Integrable fun x => r x * cov (p x) (f x - c) (f x - c))
    (idv : ∀ j, Integrable fun x => r x * cov (p x) (df j x) (df j x))
    (hinv : ∀ c : U, ∀ g : L,
      cost r p f (fun x => c (g+x.1,x.2)) = cost r p f c)
    (hess : ∀ z : Field m, Tendsto (second P τ b z) (𝓝[>] 0)
      (𝓝 ((∑ j, ∫ x, r x * cov (p x) (df j x) (df j x)) -
        cost r p f (fun x => z x.2)))) :
    SecondTest P τ b := by
  obtain ⟨c,hc⟩ := variance o a s p r t h hp pp pr cp cr ct ch sym dp dr dt hh
    f df cf cd hf hz ir ig ib iv idv
  have hc' : cost r p f (-c) ≤ ∑ j, ∫ x, r x * cov (p x) (df j x) (df j x) := by
    simpa only [cost,sub_eq_add_neg] using hc
  have hi (d : U) : Integrable fun x => r x * cov (p x) (f x+d) (f x+d) := by
    simpa using iv (-d)
  have cv : ConvexOn ℝ Set.univ (cost r p f) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [cost,smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi x).const_mul _) ((hi y).const_mul _)]
    refine integral_mono (hi _) (((hi x).const_mul _).add ((hi y).const_mul _)) fun w => ?_
    have e := (variance_convex (p w) (f w) (hp w) (fun i => (pp w i).le)).2 hx hy ha hb hab
    simp only [smul_eq_mul] at e
    exact (mul_le_mul_of_nonneg_left e (pr w).le).trans_eq (by ring)
  obtain ⟨z,hz'⟩ := average_leaf _ cv (-c) (hinv _)
  exact ⟨z,_,sub_nonneg.mpr (hz'.trans hc'),hess z⟩

end GaussianComparison.Cascade.FixedLaw.Gibbs
