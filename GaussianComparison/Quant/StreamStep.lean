import GaussianComparison.Quant.StreamLaw
namespace GaussianComparison.Quant.StreamStep
open MeasureTheory ProbabilityTheory StreamLaw GaussianComparison.Cascade
open Innovation ClipProcess Clipped WishartStream ScalarClip Real
noncomputable section
variable {rd : ℝ → ℝ} {d p : ℕ}

def feedback (rd : ℝ → ℝ) (x : Past) (i : ℕ) := √(state rd i x/x.1 i)* (x.2 i).2
def weightError (rd : ℝ → ℝ) (x : Past) (i : ℕ) :=
  rd ((x.2 i).1+feedback rd x i)-(x.2 i).1
def output (rd : ℝ → ℝ) (p : ℕ) (x : Past) : Out p :=
  (fun i => weightError rd x i,state rd p x,
    ∑ i ∈ Finset.range p, x.1 i*(weightError rd x i-feedback rd x i)^2)
def restrict (w : ℕ → ℝ) (p : ℕ) (i : Fin p) := w i
def update (rd : ℝ → ℝ) (w : ℕ → ℝ) (p : ℕ) (v : ℝ × Out p × ℝ) :=
  push rd 1 (restrict w (p+1)) v.2.1 v.1 (√(v.2.1.2.1/v.1)*v.2.2)

theorem meas (hr : Measurable rd) (p : ℕ) : Measurable (output rd p) := by
  have h (i : ℕ) := state_meas hr i
  have hf (i) : Measurable (fun x => feedback rd x i) := by unfold feedback; fun_prop
  have he (i) : Measurable (fun x => weightError rd x i) := by unfold weightError; fun_prop
  unfold output
  refine (measurable_pi_iff.mpr (fun i : Fin p => he i.val)).prodMk ((h p).prodMk ?_)
  fun_prop

theorem shift (rd : ℝ → ℝ) (w : ℕ → ℝ) (p : ℕ) (x : ℕ → Pair) :
    output rd (p+1) (merge (w,x)) =
      update rd w p ((x p).1,output rd p (merge (w,x)),-(x p).2) := by
  have hl : last (1 : KM (p+1)) = 0 := by
    funext i
    simp [last]
  have hd : diagEnd (1 : KM (p+1)) = 1 := by simp [diagEnd]
  simp only [update,push,hl,hd,zero_dotProduct,zero_add,one_mul,one_pow,div_one,
    mul_neg,neg_neg,restrict,Fin.val_last,output,Finset.sum_range_succ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    cases i using Fin.lastCases <;> simp [weightError,feedback,merge]
  · simp [state,ClipMoments.loss,merge]
  simp [weightError,feedback,merge]

theorem history (rd : ℝ → ℝ) (w : ℕ → ℝ) (p : ℕ) (x : ℕ → Pair) :
    output rd p (merge (w,cut p x)) = output rd p (merge (w,x)) := by
  have h (i : ℕ) (hi : i ≤ p) : state rd i (merge (w,cut p x)) = state rd i (merge (w,x)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [state,state,ih (by omega)]
      simp [merge,cut,show i < p by omega]
  have hf (i : ℕ) (hi : i < p) :
      feedback rd (merge (w,cut p x)) i = feedback rd (merge (w,x)) i := by
    rw [feedback,feedback,h i hi.le]
    simp [merge,cut,hi]
  have he (i : ℕ) (hi : i < p) :
      weightError rd (merge (w,cut p x)) i = weightError rd (merge (w,x)) i := by
    rw [weightError,weightError,hf i hi]
    rfl
  refine Prod.ext (funext fun i => he _ i.isLt) (Prod.ext (h p le_rfl) ?_)
  simp only [output]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hl := Finset.mem_range.mp hi
  rw [he i hl,hf i hl]
  simp [merge,cut,hl]


theorem neg (d p : ℕ) :
    MeasurePreserving (fun u : Pair => (u.1,-u.2)) ((pivot d p).prod normal)
      ((pivot d p).prod normal) :=
  (MeasurePreserving.id _).prod (show MeasurePreserving (fun x => -x) normal normal
    from ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩)

theorem step_law (hr : Measurable rd) (w : ℕ → ℝ) (d p : ℕ) :
    MeasurePreserving (fun u => output rd p (merge (w,u))) (StreamLaw.noise d)
      (recursion rd d 1 (restrict w p)) := by
  have hm (k) : Measurable (fun u => output rd k (merge (w,u))) :=
    (meas hr k).comp (by unfold merge; fun_prop)
  induction p with
  | zero =>
    refine ⟨hm _,?_⟩
    have he : (fun u => output rd 0 (merge (w,u))) = fun _ => (0,0,0) := by
      ext <;> first | exact Fin.elim0 (by assumption) | simp [output,state]
    rw [he,Measure.map_const,measure_univ,one_smul,recursion]
  | succ p ih =>
    let ρ := recursion rd d (1:KM p) (restrict w p)
    have hi : IsProbabilityMeasure ρ := by
      unfold ρ
      rw [← ih.map_eq]
      exact (Measure.isProbabilityMeasure_map_iff ih.measurable.aemeasurable).mpr inferInstance
    have hp : IsProbabilityMeasure ((StreamLaw.noise d).map (cut p)) :=
      (Measure.isProbabilityMeasure_map_iff (cut_meas p).aemeasurable).mpr inferInstance
    have ht : MeasurePreserving (fun u => output rd p (merge (w,u))) ((StreamLaw.noise d).map (cut p)) ρ := by
      refine ⟨hm _,?_⟩
      rw [Measure.map_map (hm p) (cut_meas p)]
      simp only [Function.comp_def,history]
      exact ih.map_eq
    have hh := (exchange ρ (pivot d p) normal).comp ((ht.prod (neg d p)).comp
      (StreamLaw.split d p))
    have hu : Measurable (update rd w p) := by
      unfold update
      have hu' := (push_meas hr 1 (restrict w (p+1))).comp
        (show Measurable (fun v : ℝ × Out p × ℝ =>
          (v.2.1,v.1,√(v.2.1.2.1/v.1)*v.2.2)) by fun_prop)
      simp only [Function.comp_def] at hu'
      exact hu'
    have hx := (show MeasurePreserving Chi.stat (Gauss.gaussPi (d+p+1)) (pivot d p)
      from ⟨by unfold Chi.stat; fun_prop,rfl⟩).prod (MeasurePreserving.id (ρ.prod normal))
    have he : lead (1:KM (p+1)) = 1 := by ext; simp [lead,Matrix.one_apply]
    refine ⟨hm _,?_⟩
    rw [recursion,he]
    have h1 := (Measure.map_map (μ:=StreamLaw.noise d) hu hh.measurable).symm
    rw [hh.map_eq,← hx.map_eq,Measure.map_map hu hx.measurable] at h1
    simp only [Function.comp_def,Prod.map_apply,history] at h1
    refine Eq.trans (Measure.map_congr (Filter.Eventually.of_forall fun u => ?_)) h1
    exact shift rd w p u
end
end GaussianComparison.Quant.StreamStep
