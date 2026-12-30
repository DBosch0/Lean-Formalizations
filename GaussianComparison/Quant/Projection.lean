import GaussianComparison.Cascade.StiefelM
import GaussianComparison.Quant.Pivots

/-! Gaussian least squares with a fixed full rank design. -/
namespace GaussianComparison.Quant.Projection
open MeasureTheory ProbabilityTheory Matrix GaussianComparison.Gauss
open GaussianComparison.Cascade GaussianComparison.Limit GaussianComparison.Static
noncomputable section
variable {n k r : ℕ}

private theorem cols (O : Matrix (Fin n) (Fin n) ℝ) (ho : Oᵀ * O = 1)
    (f : Fin k → Fin n) (hf : Function.Injective f) :
    (O.submatrix id f)ᵀ * O.submatrix id f = 1 := by
  ext i j
  have h := congrFun (congrFun ho (f i)) (f j)
  simpa [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff] using h

theorem complement (U : Matrix (Fin n) (Fin k) ℝ) (hu : Uᵀ * U = 1) (hn : k+r = n) :
    ∃ V : Matrix (Fin n) (Fin r) ℝ, Vᵀ * V = 1 ∧ U * Uᵀ + V * Vᵀ = 1 := by
  subst n
  let f : Fin k → Fin (k+r) := Fin.castAdd r
  let g : Fin r → Fin (k+r) := Fin.natAdd k
  have hf : Function.Injective f := by intro i j he; unfold f at he; apply Fin.ext; simpa using congrArg Fin.val he
  have hg : Function.Injective g := by intro i j he; unfold g at he; apply Fin.ext; simpa using congrArg Fin.val he
  let E := (1 : Matrix (Fin (k+r)) (Fin (k+r)) ℝ).submatrix id f
  have he : Eᵀ * E = 1 := cols 1 (by simp) f hf
  obtain ⟨O,ho,heq⟩ := exists_orth_of_gram (he.trans hu.symm)
  have a : O.submatrix id f = U := by
    rw [← heq]
    ext i j
    simp [E,Matrix.mul_apply,Matrix.one_apply]
  refine ⟨O.submatrix id g, cols O ((mem_orthogonalGroup_iff' _ _).mp ho) g hg, ?_⟩
  rw [← a, ← (mem_orthogonalGroup_iff _ _).mp ho]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, submatrix_apply,
    id_eq, Fin.sum_univ_add,f,g]

theorem projected (U : Matrix (Fin n) (Fin k) ℝ) (hu : Uᵀ * U = 1) (hn : k+r = n) :
    IdentDistrib (fun z => Chi.stat (z - U *ᵥ (Uᵀ *ᵥ z))) Chi.stat (gaussPi n) (gaussPi r) := by
  obtain ⟨V,hv,he⟩ := complement U hu hn
  have mp := measurePreserving_lin Vᵀ (by rw [transpose_transpose, hv])
  have eq : (fun z => Chi.stat (z - U *ᵥ (Uᵀ *ᵥ z))) = Chi.stat ∘ (fun z => Vᵀ *ᵥ z) := by
    funext z
    have a : z - U *ᵥ (Uᵀ *ᵥ z) = V *ᵥ (Vᵀ *ᵥ z) := by
      rw [sub_eq_iff_eq_add',mulVec_mulVec,mulVec_mulVec,← add_mulVec,he,one_mulVec]
    rw [a,Function.comp_apply]
    let w := Vᵀ *ᵥ z
    change Chi.stat (V *ᵥ w) = Chi.stat w
    have dot {m : ℕ} (x : Fin m → ℝ) : Chi.stat x = x ⬝ᵥ x := by simp [Chi.stat,dotProduct,pow_two]
    rw [dot,dot,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hv,one_mulVec]
  rw [eq]
  have hm : Measurable (Chi.stat (m:=r)) := by unfold Chi.stat; fun_prop
  exact ⟨(hm.comp mp.measurable).aemeasurable,hm.aemeasurable,
    by rw [← Measure.map_map hm mp.measurable,mp.map_eq]⟩

abbrev Design (n k : ℕ) := Fin n × Fin k → ℝ
abbrev design (n k : ℕ) : Measure (Design n k) := gaussV 1

def beta (x : Design n k) (z : Fin n → ℝ) :=
  ((Xof x)ᵀ * Xof x)⁻¹ *ᵥ ((Xof x)ᵀ *ᵥ z)

def rss (x : Design n k) (z : Fin n → ℝ) := Chi.stat (z - Xof x *ᵥ beta x z)

theorem residual_eq (x : Design n k) (z : Fin n → ℝ) :
    rss x z = Chi.stat (z - stU x *ᵥ ((stU x)ᵀ *ᵥ z)) := by
  have hp : ((Xof x)ᵀ * Xof x).PosSemidef := posSemidef_conjTranspose_mul_self _
  simp only [rss,beta,stU,transpose_mul,msq_symm,mulVec_mulVec]
  rw [Matrix.mul_assoc (Xof x) (msq _), ← Matrix.mul_assoc (msq _) (msq _),
    msq_mul_self hp.inv]

theorem conditional (x : Design n k) (hx : ((Xof x)ᵀ * Xof x).PosDef) (hn : k+r = n) :
    IdentDistrib (rss x) Chi.stat (gaussPi n) (gaussPi r) := by
  rw [show rss x = _ from funext (residual_eq x)]
  exact projected _ (stU_orth hx) hn

theorem mixture {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure A} {ν : Measure B}
    {ρ : Measure D} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A × B → C} {g : D → C} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, IdentDistrib (fun z => f (x,z)) g ν ρ) :
    IdentDistrib f g (μ.prod ν) ρ := by
  refine ⟨hf.aemeasurable,hg.aemeasurable,?_⟩
  ext S hs
  rw [Measure.map_apply hf hs, Measure.map_apply hg hs, Measure.prod_apply (hf hs)]
  calc
    _ = ∫⁻ _x, ρ (g ⁻¹' S) ∂μ := lintegral_congr_ae (h.mono fun _ he => he.measure_mem_eq hs)
    _ = _ := by simp

theorem measurable_rss : Measurable (fun w : Design n k × (Fin n → ℝ) => rss w.1 w.2) := by
  simp_rw [residual_eq]
  have hm (i : Fin n) (j : Fin k) : Measurable fun x : Design n k => stU x i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_stU)
  simp only [Chi.stat, mulVec, dotProduct, transpose_apply, Pi.sub_apply]
  fun_prop

theorem residual (hn : k+r = n) :
    IdentDistrib (fun w => rss w.1 w.2) Chi.stat ((design n k).prod (gaussPi n)) (gaussPi r) := by
  refine mixture measurable_rss (by unfold Chi.stat; fun_prop) ?_
  exact (ae_gram_posDef (by omega : k ≤ n)).mono fun x hx => conditional x hx hn

theorem independent (hn : k ≤ n) :
    MeasurePreserving (fun w => (w.1, (stU w.1)ᵀ *ᵥ w.2)) ((design n k).prod (gaussPi n))
      ((design n k).prod (gaussPi k)) := by
  refine (MeasurePreserving.id (design n k)).skew_product
    (g := fun x z => (stU x)ᵀ *ᵥ z) ?_ ?_
  · have hm (i : Fin n) (j : Fin k) : Measurable fun x : Design n k => stU x i j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_stU)
    change Measurable (fun w : Design n k × (Fin n → ℝ) => (stU w.1)ᵀ *ᵥ w.2)
    exact measurable_pi_iff.mpr fun j => Finset.measurable_sum Finset.univ fun i _ =>
      ((hm i j).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)
  · filter_upwards [ae_gram_posDef hn] with x hx
    exact (measurePreserving_lin (stU x)ᵀ (by rw [transpose_transpose,stU_orth hx])).map_eq

def form (x : Design n k) (g : Fin k → ℝ) :=
  g ⬝ᵥ (((Xof x)ᵀ * Xof x)⁻¹ *ᵥ g)

theorem excess (x : Design n k) (z : Fin n → ℝ) :
    Chi.stat (beta x z) = form x ((stU x)ᵀ *ᵥ z) := by
  have hp : ((Xof x)ᵀ * Xof x).PosSemidef := posSemidef_conjTranspose_mul_self _
  let R := msq ((Xof x)ᵀ * Xof x)⁻¹
  have hr : R * R = ((Xof x)ᵀ * Xof x)⁻¹ := msq_mul_self hp.inv
  have he : beta x z = R *ᵥ ((stU x)ᵀ *ᵥ z) := by
    rw [stU,transpose_mul,msq_symm,mulVec_mulVec,← Matrix.mul_assoc,hr,beta,mulVec_mulVec]
  have dot (w : Fin k → ℝ) : Chi.stat w = w ⬝ᵥ w := by simp [Chi.stat,dotProduct,pow_two]
  rw [dot,he,dotProduct_mulVec,← mulVec_transpose,show Rᵀ = R from msq_symm _,
    mulVec_mulVec _ R R,hr,dotProduct_comm]
  rfl

theorem measurable_form : Measurable (fun w : Design n k × (Fin k → ℝ) => form w.1 w.2) := by
  have hX : Continuous (Xof : Design n k → Mat n k) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
  have hG : Continuous fun x : Design n k => (Xof x)ᵀ * Xof x := hX.matrix_transpose.matrix_mul hX
  have hm (i j : Fin k) : Measurable fun x : Design n k => ((Xof x)ᵀ * Xof x)⁻¹ i j := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
    exact hG.matrix_det.measurable.inv.mul (hG.matrix_adjugate.matrix_elem i j).measurable
  exact Finset.measurable_sum Finset.univ fun i _ => ((measurable_pi_apply i).comp measurable_snd).mul
    (Finset.measurable_sum Finset.univ fun j _ => ((hm i j).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd))

theorem coefficient (hn : k ≤ n) :
    IdentDistrib (fun w => Chi.stat (beta w.1 w.2)) (fun w => form w.1 w.2)
      ((design n k).prod (gaussPi n)) ((design n k).prod (gaussPi k)) := by
  have mp := independent hn
  have hm := measurable_form (n:=n) (k:=k)
  simp_rw [excess]
  exact ⟨(hm.comp mp.measurable).aemeasurable,hm.aemeasurable,
    (Measure.map_map hm mp.measurable).symm.trans (by rw [mp.map_eq])⟩

end
end GaussianComparison.Quant.Projection
