import GaussianComparison.Quant.ScalarClip

/-! Full suffix fits and forward decisions as measurable functions of the metric. -/
namespace GaussianComparison.Quant.Suffix
open MeasureTheory Matrix GaussianComparison.Cascade Clipped
noncomputable section
variable {p : ℕ} {H M : KM p}

/-- Keep the identity rows through j and use the normal equations thereafter. -/
def system (H : KM p) (j : Fin p) : KM p :=
  Matrix.of fun i k => if j < i then H i k else (1 : KM p) i k

def solve (H : KM p) : KM p :=
  Matrix.of fun i j => (system H j)⁻¹ i j

theorem unit (hh : H.PosDef) (j : Fin p) : IsUnit (system H j).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  by_contra hne
  have hz : system H j *ᵥ (x-y) = 0 := by rw [mulVec_sub,h,sub_self]
  have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hh).2 (sub_ne_zero.mpr hne)
  have e : (x-y) ⬝ᵥ (H *ᵥ (x-y)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have he := congrFun hz i
    by_cases hij : j < i
    · have h0 : (H *ᵥ (x-y)) i = 0 := by
        simpa only [system,mulVec,dotProduct,of_apply,ite_eq_left hij,Pi.zero_apply] using he
      exact mul_eq_zero_of_right _ h0
    · have h0 : (x-y) i = 0 := by
        simpa [system,mulVec,dotProduct,Matrix.one_apply,hij] using he
      exact mul_eq_zero_of_left h0 _
  simp [e] at hp

theorem normal (hh : H.PosDef) :
    (solve H).IsLowerTriangular ∧ (∀ i, solve H i i = 1) ∧
      (H * solve H).IsUpperTriangular := by
  have e (i j : Fin p) : (if j < i then (H * solve H) i j else solve H i j) =
      (1 : KM p) i j := by
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ (unit hh j)) i) j
    by_cases hij : j < i
    · simpa [hij,system,Matrix.mul_apply,solve] using h
    · simpa [hij,system,Matrix.mul_apply,solve,Matrix.one_apply] using h
  refine ⟨?_,fun i => by simpa using e i i,?_⟩
  · intro i j h
    change i < j at h
    simpa [h.not_gt,h.ne,Matrix.one_apply] using e i j
  · intro i j h
    change j < i at h
    simpa [h,h.ne',Matrix.one_apply] using e i j

theorem solve_meas : Measurable (solve (p:=p)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have hc : Continuous (fun H : KM p => system H j) := by
    refine continuous_pi fun k => continuous_pi fun l => ?_
    by_cases h : j < k <;> simp [system,h] <;> fun_prop
  have e : (fun H : KM p => solve H i j) =
      fun H => ((system H j).det)⁻¹ * (system H j).adjugate i j := by
    funext H; simp [solve,Matrix.inv_def,Ring.inverse_eq_inv']
  rw [e]
  exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem i j).measurable

def forward (rd : ℝ → ℝ) (M : KM p) (w : Fin p → ℝ) : ℕ → Fin p → ℝ
  | 0 => 0
  | t+1 => fun i => ∑ j ∈ Finset.Iio i, M i j *
      (rd (w j + forward rd M w t j) - w j - forward rd M w t j)

theorem stable (rd : ℝ → ℝ) (M : KM p) (w : Fin p → ℝ) (i : Fin p) :
    ∀ t, i.val ≤ t → forward rd M w (t+1) i = forward rd M w t i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rintro (_|t) ht
    · have he : Finset.Iio i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
        have h := Finset.mem_Iio.mp hj
        omega
      simp [forward,he]
    · conv_lhs => rw [forward]
      conv_rhs => rw [forward]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := Finset.mem_Iio.mp hj
      rw [ih j h t (by omega)]

def error (rd : ℝ → ℝ) (w : Fin p → ℝ) (H : KM p) (i : Fin p) :=
  rd (w i + forward rd (solve H) w p i) - w i

theorem decisions (hh : H.PosDef) (rd : ℝ → ℝ) (w : Fin p → ℝ) :
    error rd w H = solve H *ᵥ (error rd w H - forward rd (solve H) w p) := by
  obtain ⟨hl,hd,_⟩ := normal hh
  funext i
  have h := (stable rd (solve H) w i p i.isLt.le).symm
  conv_rhs at h => rw [forward]
  rw [mulVec,dotProduct,← Finset.sum_erase_add _ _ (Finset.mem_univ i),hd,one_mul]
  have e : (∑ j ∈ Finset.univ.erase i, solve H i j *
      ((error rd w H - forward rd (solve H) w p) j)) = forward rd (solve H) w p i := by
    conv_rhs => rw [h]
    symm
    refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr
      ⟨(Finset.mem_Iio.mp hj).ne,Finset.mem_univ _⟩) ?_
    intro j hj he
    have hij : i < j := lt_of_le_of_ne
      (le_of_not_gt (fun h => he (Finset.mem_Iio.mpr h))) (Finset.mem_erase.mp hj).1.symm
    rw [hl hij,zero_mul]
  rw [e,Pi.sub_apply,add_sub_cancel]

theorem error_meas {rd : ℝ → ℝ} (hr : Measurable rd) (w : Fin p → ℝ) :
    Measurable (error rd w) := by
  have hm (t : ℕ) (i : Fin p) : Measurable fun M : KM p => forward rd M w t i := by
    induction t generalizing i with
    | zero => exact measurable_const
    | succ t ih =>
      simp only [forward]
      exact Finset.measurable_sum _ fun j _ =>
        (show Measurable (fun M : KM p => M i j) by fun_prop).mul
          (((hr.comp (measurable_const.add (ih j))).sub measurable_const).sub (ih j))
  exact measurable_pi_iff.mpr fun i =>
    (hr.comp (measurable_const.add ((hm p i).comp solve_meas))).sub measurable_const

open Bartlett Projection GaussianComparison.Static

def result (rd : ℝ → ℝ) (A : KM p) (w : Fin p → ℝ) (G : KM p) : Out p :=
  let H := A * G * Aᵀ
  let e := error rd w H
  (e,Chi.stat (Aᵀ *ᵥ e),e ⬝ᵥ (H *ᵥ e))

theorem result_meas {rd : ℝ → ℝ} (hr : Measurable rd) (A : KM p) (w : Fin p → ℝ) :
    Measurable (result rd A w) := by
  have hh : Measurable (fun G : KM p => A * G * Aᵀ) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  let e := fun G => error rd w (A * G * Aᵀ)
  have he : Measurable e := (error_meas hr w).comp hh
  change Measurable (fun G => (e G,Chi.stat (Aᵀ *ᵥ e G),e G ⬝ᵥ ((A * G * Aᵀ) *ᵥ e G)))
  simp only [Chi.stat,mulVec,dotProduct]
  fun_prop

theorem triangular_result {A R : KM p} (ha : triangular A) (hr : triangular R)
    (rd : ℝ → ℝ) (w : Fin p → ℝ) :
    result rd A w (square R) = run rd A w R := by
  let B := A * R
  have hb : triangular B := Clipped.product ha hr
  have hn : B.det ≠ 0 := by
    rw [det_of_isUpperTriangular (show B.IsUpperTriangular from fun _ _ h => hb.2 _ _ h)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hb.1 i).ne'
  have hh : (B * Bᵀ).PosDef := by
    have h : (B * Bᵀ).PosSemidef := posSemidef_self_mul_conjTranspose _
    exact h.posDef_iff_det_ne_zero.mpr (by rw [det_mul,det_transpose]; exact mul_ne_zero hn hn)
  obtain ⟨hl,hd,hf⟩ := normal hh
  let e := error rd w (B * Bᵀ)
  have h := actual rd ha hr hl hd hf w e _ (decisions hh rd w) (fun _ => rfl)
  have eq : A * square R * Aᵀ = B * Bᵀ := by
    simp [B,square,transpose_mul,Matrix.mul_assoc]
  unfold result
  rw [eq,h]
  have he : e ⬝ᵥ ((B * Bᵀ) *ᵥ e) = Chi.stat (Bᵀ *ᵥ e) := by
    rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    simp [Chi.stat,dotProduct,pow_two]
  exact congrArg (fun a => (e,Chi.stat (Aᵀ *ᵥ e),a)) he

/-- Unnormalised joint law. The raw sample is X = G Aᵀ, n = d+p. -/
theorem clipped {A : KM p} (ha : triangular A) {rd : ℝ → ℝ} (hr : Measurable rd)
    (w : Fin p → ℝ) (d : ℕ) :
    (design (d+p) p).map (fun g => result rd A w (gram g)) =
      ScalarClip.recursion rd d A w := by
  have h := (bartlett d p).comp (result_meas hr A w)
  rw [← ScalarClip.joint ha hr w d]
  refine h.map_eq.trans (Measure.map_congr ?_)
  exact (triangular_ae d p).mono fun _ hR => triangular_result ha hR rd w

/-- Even an arbitrary deterministic choice at a tie gives a monotone map. -/
theorem nearest {grid : Finset ℝ} {rd : ℝ → ℝ} (mem : ∀ x, rd x ∈ grid)
    (best : ∀ x, ∀ a ∈ grid, |rd x - x| ≤ |a - x|) : Measurable rd := by
  apply Monotone.measurable
  intro x y h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  by_contra! he
  have h1 := sq_le_sq.mpr (best x _ (mem y))
  have h2 := sq_le_sq.mpr (best y _ (mem x))
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr he)]

def normalise (n : ℕ) (o : Out p) : Out p :=
  (o.1,o.2.1 / p,o.2.2 / ((n:ℝ)*p))

theorem finite_grid {A : KM p} (ha : triangular A) {grid : Finset ℝ} {rd : ℝ → ℝ}
    (mem : ∀ x, rd x ∈ grid) (best : ∀ x, ∀ a ∈ grid, |rd x - x| ≤ |a - x|)
    (w : Fin p → ℝ) (d : ℕ) :
    (design (d+p) p).map (fun g => normalise (d+p) (result rd A w (gram g))) =
      (ScalarClip.recursion rd d A w).map (normalise (d+p)) := by
  have hr := nearest mem best
  rw [← clipped ha hr w]
  exact (Measure.map_map (show Measurable (normalise (p:=p) (d+p)) by unfold normalise; fun_prop)
    ((result_meas hr A w).comp gram_meas)).symm

end
end GaussianComparison.Quant.Suffix
