import GaussianComparison.Attention.ShortcutScaledStep

/-! Paper VII, Theorem 6.2. Stability at an external scale, independent of
the reference norm. This includes zero reference vectors. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem scaled_grad_modulus {X : Fin n → Example E} {u w y : E} (hx : ∀ i, validPair (X i))
    {C M R t r : ℝ} (hr₀ : 0 ≤ r) (hc : 0 ≤ C) (hm : 0 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : r ≤ R) (hw : ‖w-y‖ ≤ t^2*r)
    (hD : StackControl X u C) (hY : ∑ i, fieldSize (X i) u y ^ 6 ≤ n*(M*r^3)^2) :
    ‖∑ i, ((X i).grad u w-(X i).grad u y)‖ ≤
      2*n*modConst C M R*t*r*C := by
  let z := ∑ i, ((X i).grad u w-(X i).grad u y)
  have hk : 0 ≤ modConst C M R := sqrt_nonneg _
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  change ‖z‖*‖z‖ ≤ _
  rw [← sq,← real_inner_self_eq_norm_sq]
  have h := (hD (w-y)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw hc) 2) (Nat.cast_nonneg _))
  have hs := sum_modulus (fun _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _) hc hm ht ht'
    hr₀ hr h (show ∑ i, fieldSize (X i) u y ^ 6 ≤ n*(M*r^3)^2 from hY)
  have hu := cross_estimate (by positivity) (by positivity) hs (hD z)
  apply le_trans (b := ∑ i, ⟪(X i).grad u w-(X i).grad u y,z⟫_ℝ)
  · exact (sum_inner _ _ z).le
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (le_abs_self _).trans (pair_modulus (hx i) u w y z))).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans (by right; ring)


theorem scaled_modulus [NeZero n] {X : Fin n → Example E} {u w y : E} (hx : ∀ i, validPair (X i))
    {C M R t r : ℝ} (hr₀ : 0 ≤ r) (hc : 0 ≤ C) (hm : 0 ≤ M) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : r ≤ R) (hw : ‖w-y‖ ≤ t^2*r)
    (hD : StackControl X u C) (hY : ∑ i, fieldSize (X i) u y ^ 6 ≤ n*(M*r^3)^2) (ρ : ℝ) :
    ‖update X ρ u w-update X ρ u y‖ ≤ (|1-2*ρ|+4*modConst C M R*C)*t*r := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : update X ρ u w-update X ρ u y =
      (1-2*ρ) • (w-y) - (2*(n:ℝ)⁻¹) • (∑ i, ((X i).grad u w-(X i).grad u y)) := by
    rw [Finset.sum_sub_distrib]
    simp only [update,empGrad,Fintype.card_fin]
    module
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*(n:ℝ)⁻¹)]
  have h : t^2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht ht'
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_right h hr₀)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (scaled_grad_modulus hx hr₀ hc hm ht ht' hr hw hD hY) (by positivity))).trans
  right
  field_simp
  ring


theorem flat_test {X : Example E} (hx : validPair X) (u w z : E) :
    |⟪X.grad u w,z⟫_ℝ| ≤ 16*(fieldSize X u w * fieldSize X u z) := by
  have h := pair_modulus hx u w 0 z
  have he : fieldSize X u 0 = 0 := by simp [fieldSize,pairFieldsSq]
  have hp : 0 ≤ fieldSize X u w := sqrt_nonneg _
  have hs : √(64*fieldSize X u w ^ 2) = 8*fieldSize X u w := by
    rw [show 64*fieldSize X u w ^ 2 = (8*fieldSize X u w)^2 by ring,sqrt_sq (by positivity)]
  rw [Example.grad_zero,sub_zero,sub_zero,he,modSq] at h
  norm_num [hs] at h
  linarith

theorem gram_delta_test (v : E) (x : E × E) (u w z : E) {d ε : ℝ}
    (he : |gramWeight d x-1/2| ≤ ε/2) :
    |⟪(gaussianExample v d x).grad u w - (flatExample v x).grad u w,z⟫_ℝ| ≤
      (16*ε)*(fieldSize (gaussianExample v d x) u w * fieldSize (gaussianExample v d x) u z) := by
  rw [gram_grad,inner_sub_left,real_inner_smul_left,← sub_one_mul,abs_mul]
  have h : |2*gramWeight d x-1| ≤ ε := by
    rw [show 2*gramWeight d x-1 = 2*(gramWeight d x-1/2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  apply (mul_le_mul h (flat_test (flat_valid v x) u w z) (abs_nonneg _) ((abs_nonneg _).trans h)).trans
  rw [← mul_assoc,mul_comm ε]
  exact le_rfl

theorem gram_grad_sum {X : TrainingPairs E n} {v u : E} (w : E) {d ε C : ℝ}
    (he : 0 ≤ ε) (hc : 0 ≤ C) (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ ε/2)
    (hD : StackControl (sampleDesign v d X) u C) :
    ‖∑ i, ((sampleDesign v d X i).grad u w - (flatDesign v X i).grad u w)‖ ≤
      16*ε*n*(C*‖w‖)*C := by
  let z := ∑ i, ((sampleDesign v d X i).grad u w - (flatDesign v X i).grad u w)
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  change ‖z‖*‖z‖ ≤ _
  rw [← sq,← real_inner_self_eq_norm_sq]
  have hu := cross_estimate (by positivity) (by positivity) (hD w) (hD z)
  apply le_trans (b := ∑ i, ⟪(sampleDesign v d X i).grad u w - (flatDesign v X i).grad u w,z⟫_ℝ)
  · exact (sum_inner _ _ z).le
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (le_abs_self _).trans (gram_delta_test v (X i) u w z (hg i))).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 16*ε)).trans (by right; ring)


theorem perturbed_update [NeZero n] {X : TrainingPairs E n} {v u : E} (w : E)
    {d ε C p q : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ ε/2)
    (hD : StackControl (sampleDesign v d X) u C) :
    ‖update (sampleDesign v d X) p u w - update (flatDesign v X) q u w‖ ≤
      (2*|p-q|+32*ε*C^2)*‖w‖ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h : update (sampleDesign v d X) p u w - update (flatDesign v X) q u w =
      (2*(q-p)) • w - (2*(n:ℝ)⁻¹) • (∑ i,
        ((sampleDesign v d X i).grad u w - (flatDesign v X i).grad u w)) := by
    rw [Finset.sum_sub_distrib]
    simp only [update,empGrad,Fintype.card_fin]
    module
  rw [h]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_sub_comm q p,
    abs_of_pos (by positivity : 0 < 2*(n:ℝ)⁻¹),abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gram_grad_sum w he hc hg hD)
    (by positivity))).trans
  right
  field_simp
  ring

theorem sample_valid {v : E} {x : E × E} {d ε : ℝ}
    (he : ε ≤ 0.002) (hg : |gramWeight d x-1/2| ≤ ε/2) :
    validPair (gaussianExample v d x) := by
  refine ⟨?_,field v x.1,field v x.2,rfl,rfl⟩
  change 0 ≤ gramWeight d x ∧ gramWeight d x ≤ 0.501
  constructor <;> linarith [abs_le.mp hg]

def transferError (C M R K q δ : ℝ) :=
  (|1-2*q|+4*modConst C M R*C)*δ + (2*δ+32*δ*C^2)*K

theorem transfer_small (C M R K q : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 0.002 ∧ transferError C M R K q δ < ε := by
  have hc : Continuous (transferError C M R K q) := by unfold transferError; fun_prop
  have h : transferError C M R K q 0 < ε := by simpa [transferError] using he
  have h₁ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have h₂ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 0.002 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num))
  exact (h₁.and (h₂.and (hc.continuousWithinAt.eventually (gt_mem_nhds h)))).exists

theorem transfer_step [NeZero n] {X : TrainingPairs E n} {u v w y : E}
    {d C M R K p q δ r : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ M) (hd : 0 < δ) (hd' : δ ≤ 0.002)
    (hr : 0 < r) (hr' : r ≤ R) (hk : ‖y‖ ≤ K*r) (hp : |p-q| ≤ δ)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ δ/2)
    (hD : StackControl (sampleDesign v d X) u C)
    (hY : ∑ i, fieldSize (sampleDesign v d X i) u y ^ 6 ≤ n*(M*r^3)^2)
    (hw : ‖w-y‖ ≤ δ^2*r) :
    ‖update (sampleDesign v d X) p u w - update (flatDesign v X) q u y‖ ≤
      transferError C M R K p δ * r := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (update (sampleDesign v d X) p u y) _).trans
  have hv : ∀ i, validPair (sampleDesign v d X i) := fun i => sample_valid hd' (hg i)
  apply (add_le_add (scaled_modulus hv hr.le hc hm hd.le (by linarith) hr' hw hD hY p)
    (perturbed_update (p := p) (q := q) y hd.le hc hg hD)).trans
  conv_rhs => rw [transferError,add_mul]
  exact add_le_add le_rfl ((mul_le_mul
    (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) le_rfl) hk
      (norm_nonneg _) (by positivity)).trans (by right; ring))

end
end GaussianComparison.Attention.Shortcut
