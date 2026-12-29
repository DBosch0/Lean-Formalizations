import GaussianComparison.Attention.ShortcutReturn

/-! Paper VII, Section 6. Moments and expectations of the five scalar averages. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

def energyObs (p : Quad) := blockEnergy p.1
def thirdObs (p : Quad) := thirdForm p.1
def thirdMean := ∫ z, thirdForm z ∂pairLaw (1/4)

private theorem mul_regular {x y : Response} (a : Regular x) (b : Regular y) :
    Regular (fun p => (blockMul p.1 (x p,y p)).1) ∧
    Regular (fun p => (blockMul p.1 (x p,y p)).2) := by
  have ht := response_regular.1
  have hu : Regular (fun p => teacherField p.1.swap) := by
    have hc : Continuous (fun p : Quad => teacherField p.1.swap) := by
      unfold teacherField deviationAt teacherLogit
      fun_prop
    exact ⟨hc,fun _ _ => (memLp_const (1/2:ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact deviation_bound _)⟩
  have h := ht.plus hu
  simp only [blockMul,div_eq_mul_inv]
  exact ⟨((((constantMom _ 2).times ht).times a).minus (h.times b)).times (constantMom _ _),
    ((((constantMom _ 2).times hu).times b).minus (h.times a)).times (constantMom _ _)⟩

theorem return_regular : Regular energyObs ∧ Regular noiseDot ∧ Regular noiseForm ∧
    Regular crossForm ∧ Regular thirdObs := by
  obtain ⟨a,b,c,d⟩ := coord_regular
  obtain ⟨x,y⟩ := mul_regular a b
  obtain ⟨u,v⟩ := mul_regular c d
  obtain ⟨p,q⟩ := mul_regular x y
  exact ⟨(x.powers 2).plus (y.powers 2),(x.times c).plus (y.times d),
    (u.times c).plus (v.times d),(u.times x).plus (v.times y),(p.times x).plus (q.times y)⟩

private theorem odd_mean {f : Response} (hf : Regular f) (h : ∀ p, f (flipN p) = - f p) :
    (∫ p, f p ∂fourLaw) = 0 := by
  have hs : MeasurePreserving (fun x : ℝ => -x) teacherLaw teacherLaw :=
    ⟨by fun_prop,by rw [teacherLaw,gaussianReal_map_neg,neg_zero]⟩
  have hr : MeasurePreserving (fun z => -z) (pairLaw (1/4)) (pairLaw (1/4)) := hs.prod hs
  have hn : MeasurePreserving flipN fourLaw fourLaw := (MeasurePreserving.id _).prod hr
  have hh := transferReal (g := f) hn hf.cont.aestronglyMeasurable
  simp_rw [h,integral_neg] at hh
  linarith

set_option maxHeartbeats 600000 in
theorem noise_form_mean : (∫ p, noiseForm p ∂fourLaw) = tau teacherLaw/4 := by
  let f : Response := fun p => teacherField p.1 * teacherLogit p.2
  let g : Quad → Quad := fun p => (p.1.swap,p.2.swap)
  have hs := Measure.measurePreserving_swap (μ := teacherLaw) (ν := teacherLaw)
  have hg : MeasurePreserving g fourLaw fourLaw := hs.prod hs
  have hi : Integrable f fourLaw := response_int (response_regular.1.times response_regular.2.2.1)
  have he : noiseForm = fun p => (f p + f (g p))/2 := by
    funext p
    simp only [f,g,noiseForm,blockForm,pairDot,blockMul,teacherLogit,Prod.fst_swap,Prod.snd_swap]
    ring
  have hm : (∫ z, teacherLogit z ∂pairLaw (1/4)) = 1/4 := by
    simpa using shifted_logit 0 0 (1/4)
  rw [he,integral_div]
  erw [integral_add hi (hg.integrable_comp_of_integrable hi),
    transferReal (g := f) hg hi.aestronglyMeasurable]
  unfold f
  erw [integral_prod_mul teacherField teacherLogit,hm]
  change (tau teacherLaw * _ + tau teacherLaw * _)/2 = _
  ring

theorem return_means :
    (∫ p, energyObs p ∂fourLaw) = energyMean ∧
    (∫ p, noiseDot p ∂fourLaw) = 0 ∧
    (∫ p, noiseForm p ∂fourLaw) = tau teacherLaw/4 ∧
    (∫ p, crossForm p ∂fourLaw) = 0 ∧
    (∫ p, thirdObs p ∂fourLaw) = thirdMean := by
  obtain ⟨_,hd,_,hx,_⟩ := return_regular
  refine ⟨?_,odd_mean hd ?_,noise_form_mean,odd_mean hx ?_,?_⟩
  · unfold energyObs energyMean
    erw [integral_fun_fst blockEnergy,probReal_univ,one_smul]
  · intro p
    simp only [flipN,noiseDot,pairDot,Prod.fst_neg,Prod.snd_neg]
    ring
  · intro p
    simp only [flipN,crossForm,pairDot,blockMul,Prod.fst_neg,Prod.snd_neg]
    ring
  · unfold thirdObs thirdMean
    erw [integral_fun_fst thirdForm,probReal_univ,one_smul]


def returnObs : Fin 5 → Response := ![energyObs,noiseDot,noiseForm,crossForm,thirdObs]

def returnBox (ε : ℝ) {n : ℕ} (q : Fin n → Quad) :=
  closeAverages fourLaw returnObs ε q

theorem returnObs_regular (i : Fin 5) : Regular (returnObs i) := by
  obtain ⟨a,b,c,d,e⟩ := return_regular
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e

theorem returnBox_measurable (ε : ℝ) (n : ℕ) :
    MeasurableSet {q : Fin n → Quad | returnBox ε q} := by
  unfold returnBox closeAverages
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hc := (returnObs_regular i).cont
  have hm : Measurable (fun q : Fin n → Quad => average (returnObs i) q) :=
    (Finset.measurable_fun_sum _ (fun j _ => hc.measurable.comp (measurable_pi_apply j))).div_const _
  exact measurableSet_le (hm.sub measurable_const).abs measurable_const

theorem returnBox_limit {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun d => (sampleLaw fourLaw (N d)).real {q | ¬returnBox ε q}) atTop (𝓝 0) := by
  have ht : Tendsto (fun d => (N d:ℝ)*ε^2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const (by positivity)
  have hg := tendsto_const_nhds (x := ∑ i, Var[returnObs i;fourLaw]) |>.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with d hd
  exact average_tail (fun i => (returnObs_regular i).lp 2 (by norm_num)) hd he (fun _ h => h)

end
end GaussianComparison.Attention.Shortcut
