import GaussianComparison.Quant.StreamStep

namespace GaussianComparison.Quant.WishartMatrix
open MeasureTheory ProbabilityTheory StreamLaw StreamStep WishartStream GaussianComparison.Cascade
open Clipped Projection Bartlett Suffix Matrix ClipProcess Filter Set Topology
noncomputable section
variable {rd : ℝ → ℝ} {d p : ℕ}

abbrev Space (d p : ℕ) := (ℕ → ℝ) × Design (d+p) p
abbrev draws (d p : ℕ) := weights.prod (design (d+p) p)
def solver (rd : ℝ → ℝ) (d p : ℕ) (x : Space d p) :=
  result rd 1 (StreamStep.restrict x.1 p) (gram x.2)

theorem measurable (hr : Measurable rd) (d p : ℕ) : Measurable (solver rd d p) := by
  let w := fun x : Space d p => StreamStep.restrict x.1 p
  let G := fun x : Space d p => gram x.2
  have hw (i) : Measurable (fun x => w x i) := (measurable_pi_apply _).comp measurable_fst
  have hg : Measurable G := gram_meas.comp measurable_snd
  have hs (i j : Fin p) : Measurable (fun x => solve (G x) i j) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (solve_meas.comp hg))
  have hf (t : ℕ) (i : Fin p) :
      Measurable (fun x => forward rd (solve (G x)) (w x) t i) := by
    induction t generalizing i with
    | zero => exact measurable_const
    | succ t ih =>
      simp only [forward]
      exact Finset.measurable_sum _ fun j _ => (hs i j).mul
        (((hr.comp ((hw j).add (ih j))).sub (hw j)).sub (ih j))
  let e := fun x => error rd (w x) (G x)
  have he (i) : Measurable (fun x => e x i) :=
    (hr.comp ((hw i).add (hf p i))).sub (hw i)
  have hm : Measurable e := measurable_pi_iff.mpr he
  have ht (i j) : Measurable fun x => G x i j :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hg)
  have ha : solver rd d p = fun x => (e x,Chi.stat (e x),e x ⬝ᵥ (G x *ᵥ e x)) := by
    ext <;> simp [solver,result,e,w,G]
  rw [ha]
  simp only [Chi.stat,mulVec,dotProduct]
  fun_prop

theorem joint (hr : Measurable rd) (d p : ℕ) :
    (draws d p).map (solver rd d p) = (stream d).map (output rd p) := by
  have hh := merged d
  have hm := meas hr p
  have hn := measurable hr d p
  rw [← hh.map_eq,Measure.map_map hm hh.measurable]
  ext S hs
  rw [Measure.map_apply hn hs,Measure.map_apply (hm.comp hh.measurable) hs,
    Measure.prod_apply (hn hs),Measure.prod_apply ((hm.comp hh.measurable) hs)]
  apply lintegral_congr_ae
  filter_upwards with w
  have ht : triangular (1:KM p) :=
    ⟨fun i => by simp,fun i j h => by simp [h.ne']⟩
  have he := (clipped ht hr (StreamStep.restrict w p) d).trans (step_law hr w d p).map_eq.symm
  have ha := congrArg (fun μ : Measure (Out p) => μ S) he
  simp only [Measure.map_apply (show Measurable (fun g : Design (d+p) p => result rd 1 (StreamStep.restrict w p) (gram g)) from (result_meas hr _ _).comp gram_meas) hs,
    Measure.map_apply (step_law hr w d p).measurable hs] at ha
  exact ha

def partialLoss (p k : ℕ) (o : Out p) :=
  ∑ i ∈ Finset.range k, if hi : i < p then (o.1 ⟨i,hi⟩)^2 else 0

theorem partial_eq (rd : ℝ → ℝ) (x : Innovation.Past) {k : ℕ} (hk : k ≤ p) :
    partialLoss p k (output rd p x) = state rd k x := by
  induction k with
  | zero => simp [partialLoss,state]
  | succ k ih =>
    rw [partialLoss,Finset.sum_range_succ,dite_eq_left (show k < p from hk),state]
    rw [partialLoss] at ih
    rw [ih (Nat.le_of_succ_le hk)]
    simp [output,ClipMoments.loss,weightError,feedback]

theorem calibration (rd : ℝ → ℝ) (x : Innovation.Past) (p n : ℕ) :
    (output rd p x).2.2 / n = total rd false n p x := by
  simp only [output,Finset.sum_div,total,ClipMoments.loss,scale,offset,feedback,
    weightError,Bool.false_eq_true,↓reduceIte]
  exact Finset.sum_congr rfl fun i _ => by ring


def bad (d p : ℕ) (r : ℝ → ℝ) (c ε : ℝ) := {o : Out p |
  (∃ t ∈ Icc (0:ℝ) 1, ε < |partialLoss p ⌊p*t⌋₊ o / p-r t|) ∨
    ε < |o.2.2/(d+p:ℕ)/p-c|}

theorem event (d p : ℕ) (r : ℝ → ℝ) (c ε : ℝ) : MeasurableSet (bad d p r c ε) := by
  apply IsOpen.measurableSet
  have hp (k) : Continuous (partialLoss p k) := by
    unfold partialLoss
    apply continuous_finsetSum
    intro i _
    by_cases hi : i < p <;> simp only [hi,↓reduceDIte] <;> fun_prop
  simp only [bad,Set.ofPred_or,Set.ofPred_exists]
  apply IsOpen.union
  · refine isOpen_iUnion fun t => ?_
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · simp only [ht,true_and]
      exact isOpen_lt continuous_const (((hp ⌊(p:ℝ)*t⌋₊).div_const (p:ℝ)).sub (continuous_const (y:=r t))).abs
    simp [ht]
  exact isOpen_lt continuous_const (by fun_prop)

theorem same (hr : Measurable rd) (d p : ℕ) (r : ℝ → ℝ) (c ε : ℝ) :
    (draws d p).real (solver rd d p ⁻¹' bad d p r c ε) =
      (stream d).real {x | (∃ t ∈ Icc (0:ℝ) 1, ε < |state rd ⌊p*t⌋₊ x/p - r t|) ∨
        ε < |total rd false (d+p) p x / p - c|} := by
  rw [Measure.real,Measure.real,← Measure.map_apply (measurable hr d p) (event d p r c ε),
    joint hr,Measure.map_apply (meas hr _) (event d p r c ε)]
  congr 2
  ext x
  simp only [bad,mem_preimage,mem_ofPred_eq,calibration]
  refine or_congr (exists_congr fun t => and_congr_right fun ht => ?_) Iff.rfl
  have h : ⌊(p:ℝ)*t⌋₊ ≤ p := Nat.floor_le_of_le
    (mul_le_of_le_one_right (by positivity) ht.2)
  rw [partial_eq rd x h]

theorem convergence (hr : Measurable rd) {B α : ℝ} (hb : ∀ y, |rd y| ≤ B)
    (ha : 1 < α) {d : ℕ → ℕ} (hd : Tendsto (fun p => ((d p:ℝ)+p)/p) atTop (𝓝 α)) :
    ∃ r, ClipODE.solution rd α r ∧
      (∀ q, ClipODE.solution rd α q → EqOn r q (Icc 0 1)) ∧
      ∀ ε > 0, Tendsto (fun p => (draws (d p) p).real
        (solver rd (d p) p ⁻¹' bad (d p) p r (ClipLimit.calibration rd α r) ε)) atTop (𝓝 0) := by
  obtain ⟨r,hs,hu,ht⟩ := wishart hr hb ha hd
  exact ⟨r,hs,hu,fun ε he => (ht ε he).congr fun p => (same hr _ _ _ _ _).symm⟩

end
end GaussianComparison.Quant.WishartMatrix
