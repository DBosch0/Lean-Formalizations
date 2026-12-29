import GaussianComparison.Attention.ShortcutResidualNorm

/-! Paper VII, Sections 6 and C. Refreshing one direction of a paired Gaussian array. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def arrayPair (T X : TrainingPairs E n) :=
  ∑ i, (⟪(X i).1,(T i).1⟫_ℝ + ⟪(X i).2,(T i).2⟫_ℝ)

def alongRows (a : Fin n → ℝ × ℝ) (X : TrainingPairs E n) :=
  ∑ i, ((a i).1 • (X i).1 + (a i).2 • (X i).2)

def rowMass (a : Fin n → ℝ × ℝ) := ∑ i, ((a i).1^2+(a i).2^2)

def liftRows (a : Fin n → ℝ × ℝ) (w : E) : TrainingPairs E n :=
  fun i => ((a i).1 • w,(a i).2 • w)

def refreshRows (a : Fin n → ℝ × ℝ) (y : E) (X : TrainingPairs E n) :=
  X + liftRows a (y - alongRows a X)

theorem along_lift (a : Fin n → ℝ × ℝ) (w : E) :
    alongRows a (liftRows a w) = rowMass a • w := by
  simp only [alongRows,liftRows,rowMass,Finset.sum_smul,add_smul,smul_smul,sq]

theorem along_refresh {a : Fin n → ℝ × ℝ} (ha : rowMass a = 1) (y : E) (X : TrainingPairs E n) :
    alongRows a (refreshRows a y X) = y := by
  have hadd (Y : TrainingPairs E n) : alongRows a (X+Y) = alongRows a X + alongRows a Y := by
    simp only [alongRows,Pi.add_apply,Prod.fst_add,Prod.snd_add,smul_add,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel
  rw [refreshRows,hadd,along_lift,ha,one_smul,add_sub_cancel]

theorem array_lift (a : Fin n → ℝ × ℝ) (w : E) (X : TrainingPairs E n) :
    arrayPair (liftRows a w) X = ⟪alongRows a X,w⟫_ℝ := by
  simp only [arrayPair,liftRows,alongRows,sum_inner,inner_add_left,
    real_inner_smul_right,real_inner_smul_left]

theorem array_comm (T X : TrainingPairs E n) : arrayPair T X = arrayPair X T := by
  unfold arrayPair
  exact Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm,real_inner_comm (T _).2]

theorem array_add (T X Y : TrainingPairs E n) :
    arrayPair T (X+Y) = arrayPair T X + arrayPair T Y := by
  simp only [arrayPair,Pi.add_apply,Prod.fst_add,Prod.snd_add,inner_add_left,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem array_sub (T X Y : TrainingPairs E n) :
    arrayPair (X-Y) T = arrayPair X T - arrayPair Y T := by
  simp only [arrayPair,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,inner_sub_right,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem refresh_pairing (a : Fin n → ℝ × ℝ) (y : E) (T X : TrainingPairs E n) :
    arrayPair T (refreshRows a y X) =
      ⟪y,alongRows a T⟫_ℝ + arrayPair (T - liftRows a (alongRows a T)) X := by
  rw [refreshRows,array_add,array_comm T (liftRows _ _),array_lift,inner_sub_right,
    array_sub,array_lift,real_inner_comm y,real_inner_comm (alongRows a X)]
  ring

theorem refresh_energy {a : Fin n → ℝ × ℝ} (ha : rowMass a = 1) (T : TrainingPairs E n) :
    let W := T - liftRows a (alongRows a T)
    ‖alongRows a T‖^2 + arrayPair W W = arrayPair T T := by
  intro W
  have h : alongRows a W = 0 := by
    have he : W = refreshRows a 0 T := by
      ext i <;> simp [W,refreshRows,liftRows,sub_eq_add_neg]
    rw [he,along_refresh ha]
  have hx : arrayPair W W = arrayPair T W := by
    conv_lhs => lhs; unfold W
    rw [array_sub,array_lift,h,inner_zero_left,sub_zero]
  rw [hx,array_comm T W]
  unfold W
  rw [array_sub,array_lift,real_inner_self_eq_norm_sq]
  ring


variable [FiniteDimensional ℝ E]

theorem array_dual (L : StrongDual ℝ (TrainingPairs E n)) :
    ∃ T : TrainingPairs E n, ∀ X, L X = arrayPair T X := by
  let f := fun i => L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => E × E) i)
  let a := fun i => (InnerProductSpace.toDual ℝ E).symm (f i |>.comp (ContinuousLinearMap.inl ℝ E E))
  let b := fun i => (InnerProductSpace.toDual ℝ E).symm (f i |>.comp (ContinuousLinearMap.inr ℝ E E))
  refine ⟨fun i => (a i,b i),fun X => ?_⟩
  have hx : X = ∑ i, Pi.single i (X i) := by
    ext i <;> rw [Finset.sum_apply,Fintype.sum_pi_single]
  conv_lhs => rw [hx,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change f i (X i) = ⟪(X i).1,a i⟫_ℝ + ⟪(X i).2,b i⟫_ℝ
  rw [real_inner_comm (a i),real_inner_comm (b i),
    ← InnerProductSpace.toDual_apply_apply,← InnerProductSpace.toDual_apply_apply]
  unfold a b
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  change f i (X i) = f i ((X i).1,0) + f i (0,(X i).2)
  rw [← map_add]
  congr 1
  ext <;> simp

variable [MeasurableSpace E] [BorelSpace E]

private theorem gaussian_pair_exp (t : E × E) :
    (∫ x, Complex.exp (↑(⟪x.1,t.1⟫_ℝ+⟪x.2,t.2⟫_ℝ)*Complex.I) ∂tokenLaw E) =
      Complex.exp (↑(-((⟪t.1,t.1⟫_ℝ+⟪t.2,t.2⟫_ℝ))/2 : ℝ)) := by
  simp_rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun x : E => Complex.exp (↑⟪x,t.1⟫_ℝ * Complex.I))
      (fun x : E => Complex.exp (↑⟪x,t.2⟫_ℝ * Complex.I)),
    ← charFun_apply,← charFun_apply,charFun_stdGaussian,charFun_stdGaussian,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← Complex.exp_add]
  push_cast
  ring_nf

theorem array_characteristic (T : TrainingPairs E n) :
    (∫ X, Complex.exp (↑(arrayPair T X)*Complex.I) ∂sampleLaw (tokenLaw E) n) =
      Complex.exp (↑(-(arrayPair T T)/2 : ℝ)) := by
  simp only [arrayPair,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x : E × E) =>
    Complex.exp (↑(⟪x.1,(T i).1⟫_ℝ+⟪x.2,(T i).2⟫_ℝ)*Complex.I))]
  simp_rw [gaussian_pair_exp]
  rw [← Complex.exp_sum,← Complex.ofReal_sum,← Finset.sum_div,Finset.sum_neg_distrib]


theorem refresh_law {a : Fin n → ℝ × ℝ} (ha : rowMass a = 1) :
    MeasurePreserving (fun p : E × TrainingPairs E n => refreshRows a p.1 p.2)
      ((stdGaussian E).prod (sampleLaw (tokenLaw E) n)) (sampleLaw (tokenLaw E) n) := by
  have hm : Measurable (fun p : E × TrainingPairs E n => refreshRows a p.1 p.2) := by
    unfold refreshRows liftRows alongRows
    fun_prop
  refine ⟨hm,Measure.ext_of_charFunDual ?_⟩
  funext L
  obtain ⟨T,ht⟩ := array_dual L
  rw [charFunDual_apply,integral_map hm.aemeasurable (by fun_prop),charFunDual_apply]
  simp_rw [ht,refresh_pairing,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul
    (fun y : E => Complex.exp (↑⟪y,alongRows a T⟫_ℝ * Complex.I))
    (fun X => Complex.exp (↑(arrayPair (T - liftRows a (alongRows a T)) X)*Complex.I)),
    ← charFun_apply,charFun_stdGaussian,array_characteristic,array_characteristic,← Complex.exp_add]
  have h := congrArg (fun x : ℝ => (x : ℂ)) (refresh_energy ha T)
  push_cast at h ⊢
  congr 1
  linear_combination -h/2


def energySum (z : Fin n → ℝ × ℝ) := ∑ i, blockEnergy (z i)

def unitRows (z : Fin n → ℝ × ℝ) (i : Fin n) :=
  ((√(energySum z))⁻¹*(blockMul (z i) (z i)).1,
   (√(energySum z))⁻¹*(blockMul (z i) (z i)).2)

theorem unitRows_mass {z : Fin n → ℝ × ℝ} (hz : 0 < energySum z) :
    rowMass (unitRows z) = 1 := by
  simp only [rowMass,unitRows,mul_pow,← mul_add,← Finset.mul_sum]
  change ((√(energySum z))⁻¹)^2 * energySum z = 1
  rw [inv_pow,sq_sqrt hz.le,inv_mul_cancel₀ hz.ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem residual_refresh {z : Fin n → ℝ × ℝ} (hz : 0 < energySum z)
    (y : E) (X : TrainingPairs E n) :
    residualSum z (refreshRows (unitRows z) y X) = residualScale z • y := by
  let W := refreshRows (unitRows z) y X
  have he : alongRows (unitRows z) W = y := along_refresh (unitRows_mass hz) y X
  have hs : 0 < √(energySum z) := by positivity
  simp only [alongRows,unitRows,mul_smul,← smul_add,← Finset.smul_sum] at he
  have ht := congrArg (fun w => √(energySum z) • w) he
  simp only [smul_inv_smul₀ hs.ne'] at ht
  change (2*(n:ℝ))⁻¹ • (∑ i, ((blockMul (z i) (z i)).1 • (W i).1 +
    (blockMul (z i) (z i)).2 • (W i).2)) = _
  rw [ht,residualScale,mul_smul]
  rfl

end
end GaussianComparison.Attention.Shortcut
