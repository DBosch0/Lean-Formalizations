import GaussianComparison.Quant.Edges
import GaussianComparison.Quant.RowInterval

/-! The sharp finite Gaussian covariance interval. -/
namespace GaussianComparison.Quant.SharpInterval
open Matrix MeasureTheory Real GaussianComparison.Gauss GaussianComparison.Static
open GaussianComparison.Cascade GaussianComparison.Limit
open Augmented Edges Projection RowInterval
open scoped MatrixOrder
noncomputable section
variable {n p m : ℕ}

def block (x : Space n p) : Design p n := fun ji => x (iG ji.2 ji.1)

theorem block_mp : MeasurePreserving (block (n:=n) (p:=p))
    (gaussPi (D n p)) (design p n) :=
  (mp_relabel' (Equiv.prodComm (Fin p) (Fin n))).comp mp_Tg

def bad (n p : ℕ) (t : ℝ) :=
  {z : Design p n | ∃ v : Sph p, √n+√p+t < enrm ((Xof z)ᵀ *ᵥ v.val) ∨
    enrm ((Xof z)ᵀ *ᵥ v.val) < √n-√p-t}

theorem measurable_bad (n p : ℕ) (t : ℝ) : MeasurableSet (bad n p t) := by
  unfold bad
  rw [Set.ofPred_exists]
  apply IsOpen.measurableSet
  refine isOpen_iUnion fun v => ?_
  have h : Continuous fun z : Design p n => enrm ((Xof z)ᵀ *ᵥ v.val) :=
    continuous_enrm.comp (by simp only [Xof]; fun_prop)
  exact (isOpen_lt continuous_const h).union (isOpen_lt h continuous_const)

private theorem dimension (hp : 0 < p) {t : ℝ} (ht : 1 ≤ t)
    (hn : 0 < √n - √p - t) : p+2 ≤ n := by
  have h1 : 1 ≤ √p := Real.one_le_sqrt.mpr (by exact_mod_cast hp)
  have h2 := Real.sq_sqrt (Nat.cast_nonneg n)
  have h3 := Real.sq_sqrt (Nat.cast_nonneg p)
  have : (p:ℝ) + 2 ≤ n := by
    nlinarith [sq_le_sq₀ (show 0 ≤ √p+1 by positivity) (Real.sqrt_nonneg n) |>.mpr
      (show √p+1 ≤ √n by linarith)]
  exact_mod_cast this

theorem tail (hn : 0 < n) (hp : 0 < p) {t : ℝ} (ht : 1 ≤ t) :
    (design p n).real (bad n p t) ≤ 2*exp (-t^2/2) := by
  have e : (design p n).real (bad n p t) =
      (gaussPi (D n p)).real (block ⁻¹' bad n p t) :=
    congrArg ENNReal.toReal (block_mp.measure_preimage (measurable_bad n p t).nullMeasurableSet).symm
  have h0 : 0 ≤ t := by linarith
  have hs : (gaussPi (D n p)).real (⋃ v, small n p t v) ≤ exp (-t^2/2) := by
    by_cases h : 0 < √n - √p - t
    · exact small_tail hp (dimension hp ht h) h0
    have he : (⋃ v, small n p t v) = ∅ := by
      ext x
      simp only [Set.mem_iUnion,small,Set.mem_ofPred_eq,Set.notMem_empty,iff_false,not_exists]
      exact fun v => not_lt.mpr ((not_lt.mp h).trans (enrm_nonneg _))
    rw [he,measureReal_empty]; positivity
  rw [e,two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (big_tail n p h0) hs))
  rintro x ⟨v,hv|hv⟩
  · obtain ⟨u,hu,he⟩ := witness hn (Gv (n:=n) x v.val)
    refine Or.inl (Set.mem_iUnion.mpr ⟨(⟨u,hu⟩,v),?_⟩)
    change _ < bil x u v.val
    rw [bil_eq,he]
    exact hv
  · exact Or.inr (Set.mem_iUnion.mpr ⟨v,hv⟩)

private theorem norms {t : ℝ} {z : Design p n} (hz : z ∉ bad n p t) (v : Fin p → ℝ) :
    enrm ((Xof z)ᵀ *ᵥ v) ≤ (√n+√p+t)*enrm v ∧
    (√n-√p-t)*enrm v ≤ enrm ((Xof z)ᵀ *ᵥ v) := by
  by_cases h : enrm v = 0
  · simp [eq_zero_of_enrm h,enrm]
  have hp := (enrm_nonneg v).lt_of_ne (Ne.symm h)
  have he : (enrm v)⁻¹ • v ∈ Sph p := by
    change enrm _ = 1
    rw [enrm_smul,abs_of_pos (by positivity),inv_mul_cancel₀ h]
  have H := not_or.mp (fun h' => hz ⟨⟨_,he⟩,h'⟩)
  simp only [not_lt,mulVec_smul,enrm_smul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul] at H
  exact ⟨(div_le_iff₀ hp).mp H.1,(le_div_iff₀ hp).mp H.2⟩

private theorem quadratic (z : Design p n) (v : Fin p → ℝ) :
    v ⬝ᵥ (sample z *ᵥ v) = (n:ℝ)⁻¹ * enrm ((Xof z)ᵀ *ᵥ v)^2 := by
  rw [sample,smul_mulVec,← mulVec_mulVec,dotProduct_smul,smul_eq_mul,dotProduct_mulVec,
    ← mulVec_transpose,dotProduct,← enrm_mul_self,pow_two]

theorem bounds (hn : 0 < n) {t : ℝ} {z : Design p n} (hz : z ∉ bad n p t) :
    let b := (√p+t)/√n
    sample z ≤ (1+b)^2 • (1 : KM p) ∧
    (b < 1 → (1-b)^2 • (1 : KM p) ≤ sample z) := by
  intro b
  have hs : 0 < √n := by positivity
  have h1 : (sample z).IsHermitian := by
    simp [IsHermitian,sample,transpose_mul]
  have h2 (c : ℝ) : (c • (1 : KM p)).IsHermitian := by simp [IsHermitian]
  have he (c : ℝ) (v : Fin p → ℝ) :
      v ⬝ᵥ ((c^2 • (1:KM p)) *ᵥ v) = (n:ℝ)⁻¹ * ((√n*c)*enrm v)^2 := by
    rw [smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,dotProduct,← enrm_mul_self,
      mul_pow,mul_pow,sq_sqrt (by positivity)]
    field_simp
  constructor
  · apply sub_nonneg.mp
    refine Matrix.nonneg_iff_posSemidef.mpr (posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(h2 _).sub h1,fun v => ?_⟩)
    rw [star_trivial,sub_mulVec,dotProduct_sub,quadratic,he,sub_nonneg,
      show √n*(1+b) = √n+√p+t by unfold b; field_simp; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (enrm_nonneg _) (norms hz v).1 2)
      (by positivity)
  · intro hb
    apply sub_nonneg.mp
    refine Matrix.nonneg_iff_posSemidef.mpr (posSemidef_iff_dotProduct_mulVec.mpr
      ⟨h1.sub (h2 _),fun v => ?_⟩)
    rw [star_trivial,sub_mulVec,dotProduct_sub,quadratic,he,sub_nonneg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hb.le)) (enrm_nonneg _))
    rw [show √n*(1-b) = √n-√p-t by unfold b; field_simp; ring]
    exact (norms hz v).2

theorem gaussian {W P : KM m} (hw : Wᵀ = W) (hp : Pᵀ = P)
    (he : W*W*P*(W*W) = W*W) (he' : P*(W*W)*P = P)
    (hr : (W*W).rank = n) (hn : 0 < n) (hd : 0 < p) (R : KM p)
    {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1) :
    let b := (√p + √(2*log (2/α))) / √n
    (design p m).real {x | let T := cov n P (W * (Xof x)ᵀ * R)
      ¬(RowInterval.lower T b ≤ Rᵀ * R ∧ (b < 1 → Rᵀ * R ≤ upper T b))} ≤ α := by
  let t := √(2*log (2/α))
  have hlog : 1 ≤ 2*log (2/α) := by
    have h : 2 ≤ 2/α := (le_div_iff₀ ha).mpr (by linarith)
    linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ) < 2) h]
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr hlog
  have h : 2 * exp (-t^2/2) = α := by
    unfold t
    rw [Real.sq_sqrt (by linarith : 0 ≤ 2*log (2/α)),
      show -(2*log (2/α))/2 = -log (2/α) by ring,Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
  exact coverage hw hp he he' hr R (by positivity) (bad n p t) (measurable_bad _ _ _)
    ((tail hn hd ht).trans_eq h) (fun _ hz => (bounds hn hz).1) (fun _ hz => (bounds hn hz).2)

end
end GaussianComparison.Quant.SharpInterval
