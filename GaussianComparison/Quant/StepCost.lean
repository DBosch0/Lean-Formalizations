import GaussianComparison.Quant.StepGeometry

namespace GaussianComparison.Quant.StepCost
open MeasureTheory StepEstimate Real Filter Topology ScalarMeans StepResidual
noncomputable section
abbrev Inputs := ℝ × ℝ × ℝ

structure Cost where
  bias : Inputs → ℝ
  second : ℝ
  cont : Continuous bias
  zero : bias 0 = 0

def args (d N : ℕ) (u : ℝ) : Inputs := (1/((d:ℝ)+2),u,allowance d N u)

def fixed (C : ℝ) : Cost := ⟨fun _ => 0,C,continuous_const,rfl⟩

def add (c k : Cost) : Cost :=
  ⟨fun x => c.bias x+k.bias x,2*(c.second+k.second),c.cont.add k.cont,by simp [c.zero,k.zero]⟩

def weight (b : ℝ) (v : ℝ → ℝ) (hv : Continuous v) (h0 : v 0 = 0) (c : Cost) : Cost :=
  ⟨fun x => √(v x.1)*√c.second+b*c.bias x,b^2*c.second,by
    have := c.cont
    fun_prop,by simp [c.zero,h0]⟩

def decision (B : ℝ) : Cost :=
  ⟨fun x => B^2*x.2.2,B^4,by fun_prop,by simp⟩

def product (B L : ℝ) : Cost :=
  ⟨fun x => B^2*x.2.2+B*(x.2.1+2*√x.2.2)*(L+L),budget B L,by fun_prop,by simp⟩

def line (B L : ℝ) : Cost :=
  ⟨fun x => B*(x.2.1+2*√x.2.2)*L,budget B L,by fun_prop,by simp⟩

def pv (a H z r : ℝ) := (H+z)^4*(2*(1/a)^2*r)
def tv (a H r : ℝ) := 2*(H/a^2)^2*r

def pivot (a H z : ℝ) := weight (H+z) (pv a H z) (by unfold pv; fun_prop) (by simp [pv])
def tested (a H : ℝ) := weight (H/a^2) (tv a H) (by unfold tv; fun_prop) (by simp [tv])

def mixed (a H z t : ℝ) := weight ((H+z)*(H+t)*(H/a^2))
  (fun r => 2*((H/a^2)^2*(2*((H+t)^2*pv a H z r+(H+z)^2*pv a H t r))+
    ((H+z)*(H+t))^2*tv a H r)) (by unfold pv tv; fun_prop) (by simp [pv,tv])

theorem small (c : Cost) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ u ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ d in atTop, c.bias (args d N u) < ε := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (c.cont.continuousAt (x:=0) |>.preimage_mem_nhds
    (gt_mem_nhds (show c.bias 0 < ε by rwa [c.zero])))
  obtain ⟨u,hu,hu',ha⟩ := ScalarMeans.small N hδ
  have ht : Tendsto (fun d : ℕ => 1/((d:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨u,hu,?_⟩
  filter_upwards [ha,ht.eventually (gt_mem_nhds hδ)] with d hd hd'
  have hp := hu.1
  have hv : 0 ≤ allowance d N u := by
    unfold allowance
    have hx : 0 ≤ 1-(1-u)/(1+u) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
    positivity
  apply hh
  simpa only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,
    args,abs_of_pos hp,abs_of_nonneg hv,abs_of_pos (by positivity : 0 < 1/((d:ℝ)+2)),max_lt_iff]
    using (show 1/((d:ℝ)+2) < δ ∧ u < δ ∧ allowance d N u < δ from ⟨hd',hu',hd⟩)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {a b B : ℝ} {c k : Cost} {x : Inputs}

def Fits (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) (c : Cost) (x : Inputs) :=
  Estimate μ X a (c.bias x) c.second

theorem Fits.add (h : Fits μ X a c x) (g : Fits μ Y b k x) :
    Fits μ (fun u => X u+Y u) (a+b) (add c k) x := Estimate.add h g

omit [IsProbabilityMeasure μ] in
theorem Fits.scale (h : Fits μ X a c x) {r : ℝ} (hr : |r| ≤ 1) :
    Fits μ (fun u => r*X u) (r*a) c x := by
  have hp := (abs_nonneg _).trans (Estimate.bias h)
  have hc := (integral_nonneg (μ:=μ) (fun u => sq_nonneg (X u))).trans (Estimate.second h)
  refine (Estimate.scale h r).mono (mul_le_of_le_one_left hp hr) (mul_le_of_le_one_left hc ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2

theorem Fits.weight (h : Fits μ X a c x) {v : ℝ → ℝ} (hv : Continuous v) (h0 : v 0 = 0)
    (g : Replacement.Control μ Y b B (v x.1)) :
    Fits μ (fun u => Y u*X u) (b*a) (weight B v hv h0 c) x := Estimate.weight h g
end
end GaussianComparison.Quant.StepCost
