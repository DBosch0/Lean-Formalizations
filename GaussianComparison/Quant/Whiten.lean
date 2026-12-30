import GaussianComparison.Quant.Schur

/-! From correlated Gaussian columns to a standard design and independent noise. -/
namespace GaussianComparison.Quant.Whiten
open MeasureTheory Matrix GaussianComparison.Gauss
open GaussianComparison.Cascade GaussianComparison.Limit GaussianComparison.Static
open GaussianComparison.Quant.Projection
noncomputable section
variable {p k n : ℕ}

def frame (v : Fin p → ℝ) (U : Mat p k) : Mat p (k+1) :=
  Matrix.of fun i => Matrix.vecCons (v i) (U i)

private theorem orth {v : Fin p → ℝ} {U : Mat p k} (hv : v ⬝ᵥ v = 1)
    (hu : Uᵀ * U = 1) (hz : Uᵀ *ᵥ v = 0) :
    (frame v U)ᵀ * frame v U = 1 := by
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rw [one_apply_eq]; exact hv
    | succ j =>
      rw [one_apply_ne (Fin.succ_ne_zero j).symm]
      change v ⬝ᵥ (fun i => U i j) = 0
      rw [dotProduct_comm]
      exact congrFun hz j
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [one_apply_ne (Fin.succ_ne_zero i)]; exact congrFun hz i
    | succ j =>
      simp only [Matrix.one_apply, Fin.succ_inj]
      exact (congrFun (congrFun hu i) j).trans Matrix.one_apply

def rows (U : Mat p k) (x : Design n p) : Design n k :=
  fun ij => (Xof x * U) ij.1 ij.2

theorem standard (U : Mat p k) (hu : Uᵀ * U = 1) :
    MeasurePreserving (rows U) (design n p) (design n k) := by
  have mp := measurePreserving_lin Uᵀ (by rw [transpose_transpose,hu])
  have pi := measurePreserving_pi (fun _ : Fin n => gaussPi p) (fun _ => gaussPi k)
    (fun _ => mp)
  have h := (mp_uncurry' (A:=Fin n) (B:=Fin k)).comp
    (pi.comp (mp_curry' (A:=Fin n) (B:=Fin p)))
  convert h using 1
  funext x ij
  exact dotProduct_comm (fun i => x (ij.1,i)) (fun i => U i ij.2)

theorem joint (v : Fin p → ℝ) (U : Mat p k) (hv : v ⬝ᵥ v = 1)
    (hu : Uᵀ * U = 1) (hz : Uᵀ *ᵥ v = 0) :
    MeasurePreserving (fun x => (rows U x, Xof x *ᵥ v)) (design n p)
      ((design n k).prod (gaussPi n)) :=
  Schur.split.comp (standard _ (orth hv hu hz))

theorem normal (x : Design p k) (z : Fin p → ℝ)
    (hx : ((Xof x)ᵀ * Xof x).PosDef) :
    (Xof x)ᵀ *ᵥ (z - Xof x *ᵥ beta x z) = 0 := by
  rw [mulVec_sub,mulVec_mulVec,beta,mulVec_mulVec ((Xof x)ᵀ *ᵥ z),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne'), one_mulVec,sub_self]

theorem factor (x : Design p k) (z : Fin p → ℝ)
    (hx : ((Xof x)ᵀ * Xof x).PosDef)
    (hz : ((frame z (Xof x))ᵀ * frame z (Xof x)).PosDef) :
    ∃ (v : Fin p → ℝ) (U : Mat p k) (R : KM k) (s : ℝ),
      v ⬝ᵥ v = 1 ∧ Uᵀ * U = 1 ∧ Uᵀ *ᵥ v = 0 ∧ IsUnit R.det ∧ 0 < s ∧
      Xof x = U * R ∧ z = Xof x *ᵥ beta x z + s • v ∧ rss x z = s^2 := by
  let w := z - Xof x *ᵥ beta x z
  have hw : w ≠ 0 := by
    intro he
    let b := Matrix.vecCons (1:ℝ) (-beta x z)
    have e : frame z (Xof x) *ᵥ b = w := by
      unfold frame b
      rw [Matrix.mulVec_cons,one_smul,mulVec_neg]
      rfl
    have a : b = 0 := hz.mulVec_injective (by rw [← mulVec_mulVec,e,he,mulVec_zero,mulVec_zero])
    simpa [b] using congrFun a 0
  have hp : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
    (fun h => hw (dotProduct_self_eq_zero.mp h.symm))
  let s := Real.sqrt (w ⬝ᵥ w)
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hs' : s^2 = w ⬝ᵥ w := Real.sq_sqrt hp.le
  refine ⟨s⁻¹ • w,stU x,msq ((Xof x)ᵀ * Xof x),s,?_,stU_orth hx,?_,msq_isUnit hx,hs,?_,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← hs']
    field_simp
  · rw [mulVec_smul,stU,transpose_mul,← mulVec_mulVec,show (Xof x)ᵀ *ᵥ w = 0 from normal _ _ hx,
      mulVec_zero,smul_zero]
  · rw [stU,msq_inv hx, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (msq_isUnit hx), Matrix.mul_one]
  · rw [smul_inv_smul₀ hs.ne']; exact (add_sub_cancel _ _).symm
  · rw [hs']; simp [rss,w,Chi.stat,dotProduct,pow_two]

private theorem unique (W : Mat n k) (hw : IsUnit (Wᵀ * W).det)
    (b : Fin k → ℝ) (y : Fin n → ℝ) (h : Wᵀ *ᵥ (y - W *ᵥ b) = 0) :
    (Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ y) = b := by
  rw [mulVec_sub,sub_eq_zero,mulVec_mulVec] at h
  rw [h,mulVec_mulVec,Matrix.nonsing_inv_mul _ hw,one_mulVec]

private theorem solve (x : Design n k) (z : Fin n → ℝ) (hx : ((Xof x)ᵀ * Xof x).PosDef)
    (R : KM k) (hr : IsUnit R.det) (b : Fin k → ℝ) (s : ℝ) :
    let W := Xof x * R
    let y := W *ᵥ b + s • z
    let a := (Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ y)
    R *ᵥ a = R *ᵥ b + s • beta x z ∧ y - W *ᵥ a = s • (z - Xof x *ᵥ beta x z) := by
  intro W y a
  have hw : IsUnit (Wᵀ * W).det := by
    unfold W
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Rᵀ,det_mul,det_mul,det_transpose]
    exact (hr.mul (isUnit_iff_ne_zero.mpr hx.det_pos.ne')).mul hr
  let c := b + s • (R⁻¹ *ᵥ beta x z)
  have hc : R *ᵥ c = R *ᵥ b + s • beta x z := by
    unfold c
    rw [mulVec_add,mulVec_smul,mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hr,one_mulVec]
  have he : y - W *ᵥ c = s • (z - Xof x *ᵥ beta x z) := by
    unfold y W
    rw [← mulVec_mulVec,← mulVec_mulVec,hc,mulVec_add,mulVec_smul,smul_sub]
    abel
  have ha : a = c := unique W hw c y (by
    rw [he,mulVec_smul,show W = Xof x * R from rfl,transpose_mul,← mulVec_mulVec,
      normal x z hx,mulVec_zero,smul_zero])
  rw [ha]
  exact ⟨hc,he⟩

def test (x : Design p k) (z : Fin p → ℝ) (a : Fin k → ℝ) :=
  Chi.stat (z - Xof x *ᵥ a)

private theorem dot {m : ℕ} (w : Fin m → ℝ) : Chi.stat w = w ⬝ᵥ w := by
  simp [Chi.stat,dotProduct,pow_two]

private theorem losses (x : Design p k) (z : Fin p → ℝ)
    (v : Fin p → ℝ) (U : Mat p k) (R : KM k) (s : ℝ)
    (hv : v ⬝ᵥ v = 1) (hu : Uᵀ * U = 1) (hz : Uᵀ *ᵥ v = 0)
    (hr : IsUnit R.det) (he : Xof x = U * R) (hf : z = Xof x *ᵥ beta x z + s • v)
    (g : Design n p) (hg : ((Xof (rows U g))ᵀ * Xof (rows U g)).PosDef) :
    rss (rows (Xof x) g) (Xof g *ᵥ z) = s^2 * rss (rows U g) (Xof g *ᵥ v) ∧
    test x z (beta (rows (Xof x) g) (Xof g *ᵥ z)) =
      s^2 * (1 + Chi.stat (beta (rows U g) (Xof g *ᵥ v))) := by
  let a := beta (rows (Xof x) g) (Xof g *ᵥ z)
  let b := beta (rows U g) (Xof g *ᵥ v)
  have hx : Xof (rows (Xof x) g) = Xof (rows U g) * R := by
    change Xof g * Xof x = Xof g * U * R
    rw [he,Matrix.mul_assoc]
  have hy : Xof g *ᵥ z = (Xof (rows U g) * R) *ᵥ beta x z + s • (Xof g *ᵥ v) := by
    rw [← hx]
    conv_lhs => rw [hf,mulVec_add,mulVec_smul,mulVec_mulVec]
    rfl
  have ha : R *ᵥ a = R *ᵥ beta x z + s • b ∧
      Xof g *ᵥ z - Xof (rows (Xof x) g) *ᵥ a =
        s • (Xof g *ᵥ v - Xof (rows U g) *ᵥ b) := by
    unfold a beta
    rw [hx,hy]
    exact solve _ _ hg R hr _ s
  constructor
  · unfold rss
    rw [ha.2,dot,dot,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  · have h : z - Xof x *ᵥ a = s • (v - U *ᵥ b) := by
      conv_lhs => lhs; rw [hf]
      rw [he,← mulVec_mulVec,← mulVec_mulVec,ha.1,mulVec_add,mulVec_smul,smul_sub]
      abel
    unfold test
    rw [h,dot,dot,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      sub_dotProduct,dotProduct_sub,dotProduct_sub,hv,dotProduct_comm (U *ᵥ b) v,
      dotProduct_mulVec,dotProduct_mulVec,← mulVec_transpose,← mulVec_transpose,
      hz,zero_dotProduct,mulVec_mulVec,hu,one_mulVec]
    ring

open ProbabilityTheory (IdentDistrib)

private theorem transfer {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure A} {ν : Measure B} {ρ : Measure D}
    {f : A → B} {g : B → C} {h : D → C} (mp : MeasurePreserving f μ ν)
    (law : IdentDistrib g h ν ρ) : IdentDistrib (g ∘ f) h μ ρ := by
  have e : IdentDistrib f id μ ν :=
    ⟨mp.measurable.aemeasurable,measurable_id.aemeasurable,by rw [mp.map_eq,Measure.map_id]⟩
  exact (e.comp_of_aemeasurable (u:=g) (by rw [mp.map_eq]; exact law.aemeasurable_fst)).trans law

/-- The response and all predictors use the same standard Gaussian rows. -/
theorem correlated {r : ℕ} (hn : k+r = n) (x : Design p k) (z : Fin p → ℝ)
    (hx : ((Xof x)ᵀ * Xof x).PosDef)
    (hz : ((frame z (Xof x))ᵀ * frame z (Xof x)).PosDef) :
    0 < rss x z ∧
    IdentDistrib (fun g => rss (rows (Xof x) g) (Xof g *ᵥ z) / rss x z)
      Chi.stat (design n p) (gaussPi r) ∧
    IdentDistrib (fun g => test x z (beta (rows (Xof x) g) (Xof g *ᵥ z)) / rss x z - 1)
      Pivots.ratio (design n p) (Pivots.law k (r+1)) := by
  obtain ⟨v,U,R,s,hv,hu,ho,hr,hs,he,hf,hd⟩ := factor x z hx hz
  have mp := joint (n:=n) v U hv hu ho
  have hg := (measurePreserving_fst.comp mp).quasiMeasurePreserving.ae
    (ae_gram_posDef (by omega : k ≤ n))
  have ht := Schur.least_squares hn
  have h1 := transfer mp ht.1
  have h2 := transfer mp ht.2
  simp only [Function.comp_def] at h1 h2
  refine ⟨by rw [hd]; positivity,
    (IdentDistrib.of_ae_eq h1.aemeasurable_fst ?_).symm.trans h1,
    (IdentDistrib.of_ae_eq h2.aemeasurable_fst ?_).symm.trans h2⟩
  · filter_upwards [hg] with g h
    rw [(losses x z v U R s hv hu ho hr he hf g h).1,hd,mul_div_cancel_left₀ _ (by positivity)]
  · filter_upwards [hg] with g h
    rw [(losses x z v U R s hv hu ho hr he hf g h).2,hd,mul_div_cancel_left₀ _ (by positivity)]
    ring

end
end GaussianComparison.Quant.Whiten
