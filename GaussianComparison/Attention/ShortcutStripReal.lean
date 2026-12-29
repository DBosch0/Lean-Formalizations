import GaussianComparison.Attention.ShortcutStripSum
import GaussianComparison.Attention.ShortcutEnvelope
namespace GaussianComparison.Attention.Shortcut
open Set MeasureTheory Real Finset
noncomputable section

def realMesh (g : ℝ → ℝ) :=
  (∑ j ∈ range 641, (1/64:ℝ)*g (meshNode j)) - (1/128:ℝ)*(g (-5)+g 5)

def MeshExtension (g : ℝ → ℝ) :=
  ∃ f : ℂ → ℂ, MeshControl f ∧ ∀ x : ℝ, f x = g x

theorem MeshExtension.error {g : ℝ → ℝ} (h : MeshExtension g) :
    |(∫ x in (-5:ℝ)..5, g x) - realMesh g| ≤ 5/10^10 := by
  obtain ⟨f,hf,he⟩ := h
  have ht := hf.quadrature
  rw [meshTrap,show f (-5) = ↑(g (-5)) by simpa using he (-5),
    show f 5 = ↑(g 5) by simpa using he 5] at ht
  simp_rw [he,intervalIntegral.integral_ofReal] at ht
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,realMesh]
  push_cast
  exact ht

theorem realMesh_stable {f g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, |x| ≤ 5 → |f x-g x| ≤ r) : |realMesh f-realMesh g| ≤ 11*r := by
  unfold realMesh
  rw [sub_sub_sub_comm,← sum_sub_distrib,← mul_sub,add_sub_add_comm]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/128)]
  have hh := (abs_add_le _ _).trans (add_le_add (h (-5) (by norm_num)) (h 5 (by norm_num)))
  have hi : ∀ j ∈ range 641,
      |1/64*f (meshNode j)-1/64*g (meshNode j)| ≤ 1/64*r := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/64)]
    apply mul_le_mul_of_nonneg_left (h _ _) (by norm_num)
    unfold meshNode
    have he : (j:ℝ) ≤ 640 := by exact_mod_cast (show j ≤ 640 by omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs := (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum hi)
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  push_cast at hs
  linarith

theorem realMesh_integral {f : ℝ → ℝ → ℝ} (h : ∀ y, Continuous fun x => f x y) :
    (∫ x in (-5:ℝ)..5, realMesh (f x)) =
      realMesh (fun y => ∫ x in (-5:ℝ)..5, f x y) := by
  have hi (j : ℕ) : IntervalIntegrable (fun x => 1/64*f x (meshNode j)) volume (-5) 5 :=
    (continuous_const.mul (h _)).intervalIntegrable _ _
  unfold realMesh
  rw [intervalIntegral.integral_sub (g := fun x => 1/128*(f x (-5)+f x 5))
      (by apply Continuous.intervalIntegrable; apply continuous_finsetSum; intro j _; exact continuous_const.mul (h _))
      ((continuous_const.mul ((h _).add (h _))).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun j x => 1/64*f x (meshNode j)) (fun j _ => hi j),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((h _).intervalIntegrable _ _) ((h _).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]

def meshWeighted (F : Fields → ℝ) (x y : ℝ) := density2 (1/4) (x,y)*F (x,y)

def meshMean (F : Fields → ℝ) :=
  realMesh (fun y => realMesh (fun x => meshWeighted F x y))

def MeshSlices (F : Fields → ℝ) :=
  ∀ b : ℝ, |b| ≤ 5 → MeshExtension (meshWeighted F b) ∧ MeshExtension (fun x => meshWeighted F x b)

theorem mesh_fubini {F : Fields → ℝ} (hf : Continuous F) :
    boxMean F = (∫ x in (-5:ℝ)..5, ∫ y in (-5:ℝ)..5, meshWeighted F x y) ∧
    IntervalIntegrable (fun x => ∫ y in (-5:ℝ)..5, meshWeighted F x y) volume (-5) 5 := by
  let I := Set.Icc (-5:ℝ) 5
  let g := fun p : Fields => meshWeighted F p.1 p.2
  have hg : Continuous g := by unfold g meshWeighted density2; fun_prop
  have h : IntegrableOn g (I ×ˢ I) (volume.prod volume) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hab : (-5:ℝ) ≤ 5 := by norm_num
  constructor
  · change (∫ p in I ×ˢ I, g p ∂volume) = _
    rw [Measure.volume_eq_prod, setIntegral_prod g h]
    simp only [g,I,intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    unfold IntegrableOn at h
    rw [← Measure.prod_restrict] at h
    have ht := h.integral_prod_left
    simp only [I,g,integral_Icc_eq_integral_Ioc] at ht
    simp only [intervalIntegral.integral_of_le hab]
    exact ht

attribute [local irreducible] meshMean
theorem MeshSlices.tensor {F : Fields → ℝ} (h : MeshSlices F) (hf : Continuous F) :
    |boxMean F - meshMean F| ≤ 11/10^9 := by
  obtain ⟨he,hi⟩ := mesh_fubini hf
  let p := fun x => realMesh (meshWeighted F x)
  have hc (y : ℝ) : Continuous (fun x => meshWeighted F x y) := by
    unfold meshWeighted density2
    fun_prop
  have hp : Continuous p := by
    unfold p realMesh
    exact (continuous_finsetSum _ (fun _ _ => continuous_const.mul (hc _))).sub
      (continuous_const.mul ((hc _).add (hc _)))
  have h₁ : |boxMean F-(∫ x in (-5:ℝ)..5, p x)| ≤ 10*(5/10^10) := by
    rw [he,← intervalIntegral.integral_sub hi (hp.intervalIntegrable _ _),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 5/10^10) ?_).trans (by norm_num)
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (-5:ℝ) ≤ 5)] at hx
    rw [Real.norm_eq_abs]
    exact (h x (abs_le.mpr ⟨hx.1.le,hx.2⟩)).1.error
  have h₂ : |(∫ x in (-5:ℝ)..5, p x)-meshMean F| ≤ 11*(5/10^10) := by
    unfold p meshMean
    rw [realMesh_integral hc]
    exact realMesh_stable (by norm_num) fun y hy => (h y hy).2.error
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))

theorem MeshSlices.total {F : Fields → ℝ} (h : MeshSlices F) (hf : RealEnvelope F)
    {c : ℝ} (hc : |c| ≤ 4) :
    |c*(∫ z, F z ∂axisLaw2)-c*meshMean F| < 5/10^8 := by
  have hh := hf.scaled_tail hc
  have ht : |c*boxMean F-c*meshMean F| ≤ 4*(11/10^9) := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul hc (h.tensor hf.1) (abs_nonneg _) (by norm_num)
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add hh.le ht).trans_lt (by norm_num))
end
end GaussianComparison.Attention.Shortcut
