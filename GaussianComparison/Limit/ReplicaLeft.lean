/- The left overlap of two independent tilted inner marks, in root coordinates. -/
import GaussianComparison.Limit.ReplicaAngular
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode
variable {n : ℕ}

abbrev InnerArgs := ℝ × (ℝ × ℝ) × (ℝ × ℝ) × ℝ

def along (B r : ℝ) (z : ℝ × ℝ) := √B*r + √(1-B)*z.1
def across (B : ℝ) (z : ℝ × ℝ) := √(1-B)*z.2
def leftCos (B : ℝ) (x : InnerArgs) :=
  (along B x.1 x.2.1 * along B x.1 x.2.2.1 + across B x.2.1 * across B x.2.2.1 * x.2.2.2) /
    (hyp (along B x.1 x.2.1) (across B x.2.1) * hyp (along B x.1 x.2.2.1) (across B x.2.2.1))

def leftPair (hn : 0 < n) (B r : ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) :=
  leftCos B (r,stR hn z.1,stR hn z.2,transverseDot hn z)

def leftTarget (B t : ℝ) := axial B t ^ 2 / (axial B t ^ 2 + radialVar B t)

private theorem left_at {B t : ℝ} (hb : B < 1) (ht : 0 < t) :
    let x : InnerArgs := (1,minimizer B t,minimizer B t,0)
    ContinuousAt (leftCos B) x ∧ leftCos B x = leftTarget B t := by
  intro x
  have hv := sub_pos.mpr hb
  have hw : 0 < radialVar B t := by unfold radialVar; positivity
  have h1 : along B 1 (minimizer B t) = axial B t := by
    unfold along minimizer; dsimp; field_simp; ring
  have h2 : (across B (minimizer B t))^2 = radialVar B t := by
    unfold across minimizer; dsimp; rw [mul_div_cancel₀ _ (by positivity),sq_sqrt hw.le]
  have h3 : hyp (along B 1 (minimizer B t)) (across B (minimizer B t)) *
      hyp (along B 1 (minimizer B t)) (across B (minimizer B t)) =
      axial B t ^ 2 + radialVar B t := by
    rw [← pow_two,hyp,sq_sqrt (by positivity),h1,h2]
  constructor
  · let f := fun y : InnerArgs => along B y.1 y.2.1 * along B y.1 y.2.2.1 + across B y.2.1 * across B y.2.2.1 * y.2.2.2
    let g := fun y : InnerArgs => hyp (along B y.1 y.2.1) (across B y.2.1) * hyp (along B y.1 y.2.2.1) (across B y.2.2.1)
    have hf : Continuous f := by unfold f along across; fun_prop
    have hg : Continuous g := by unfold g hyp along across; fun_prop
    have hn : g x ≠ 0 := by unfold g x; dsimp only; rw [h3]; positivity
    exact hf.continuousAt.div hg.continuousAt hn
  dsimp only [leftCos,x]
  rw [h3,h1,mul_zero,add_zero,← pow_two]; rfl

private theorem close_args {w z : ℝ × ℝ} {a : ℝ} (ha : 0 < a) (h : delta2 w z < 4*(a^2/4)) :
    dist z w < a := by
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  unfold delta2 at h
  constructor
  · nlinarith [sq_abs (z.1-w.1),sq_nonneg (w.2-z.2)]
  nlinarith [sq_abs (z.2-w.2),sq_nonneg (w.1-z.1)]

private theorem dot_tail (hn : 0 < n) {κ : ℝ} (hk : 0 < κ) (B r : ℝ)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (hn' : 1 ≤ η*a^2*(↑(n-1:ℕ):ℝ)) :
    let μ := innerLaw hn κ B r
    (μ.prod μ).real {z | a ≤ |transverseDot hn z|} ≤ η := by
  intro μ
  have : IsProbabilityMeasure μ := inner_prob hn hk B r
  let f := fun z => transverseDot hn z ^ 2 / a^2
  have hi : Integrable f (μ.prod μ) := (transverse_int hn μ).div_const _
  have hp (z) : 0 ≤ f z := by unfold f; positivity
  have he := hi.measure_le_integral (ae_of_all _ hp)
    (s := {z | a ≤ |transverseDot hn z|}) (by
      intro z hz
      rw [show f z = _ from rfl,le_div_iff₀ (by positivity : 0 < a^2),one_mul]
      simpa using pow_le_pow_left₀ ha.le (show a ≤ |transverseDot hn z| from hz) 2)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans ?_
  rw [ENNReal.toReal_ofReal (integral_nonneg hp)]
  unfold f
  rw [integral_div,div_le_iff₀ (by positivity)]
  have hn0 : 0 < (↑(n-1:ℕ):ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ η*a^2) h]
  apply le_of_mul_le_mul_left _ hn0
  rw [mul_comm _ (η*a^2)]
  exact (transverse_pair hn hk B r).trans hn'

set_option maxHeartbeats 600000 in
theorem left_concentration {κ B t ε η : ℝ} (hb0 : 0 ≤ B) (hb : B < 1)
    (ht : 0 < t) (hk : 0 < κ) (he : κ = 2*t*√((axial B t)^2+radialVar B t))
    (hε : 0 < ε) (hη : 0 < η) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      let μ := innerLaw hn κ B (r n)
      (μ.prod μ).real {z | ε ≤ |leftPair hn B (r n) z - leftTarget B t|} ≤ η := by
  obtain ⟨hc,heq⟩ := left_at hb ht
  obtain ⟨a,ha,hclose⟩ := Metric.continuousAt_iff.mp hc ε hε
  let δ := a^2/4
  have hδ : 0 < δ := by unfold δ; positivity
  have htail : Tendsto (fun n : ℕ => exp (-(n*(δ/2)))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hδ)))
  have hn' : Tendsto (fun n : ℕ => η/3*a^2*(↑(n-1:ℕ):ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)).const_mul_atTop (by positivity)
  filter_upwards [inner_concentration hb0 hb ht hk he hδ r hr,hn'.eventually (eventually_ge_atTop 1),
    hr.eventually (Metric.ball_mem_nhds _ ha),htail.eventually (gt_mem_nhds (by positivity :
      0 < η/3))] with n hl hn0 hroot hsmall hn
  intro μ
  have : IsProbabilityMeasure μ := inner_prob hn hk B _
  let E := outside hn (minimizer B t) δ
  have h1 : (μ.prod μ).real (E ×ˢ Set.univ) ≤ η/3 := by
    rw [measureReal_prod_prod,probReal_univ,mul_one]; exact (hl hn).trans hsmall.le
  have h2 : (μ.prod μ).real (Set.univ ×ˢ E) ≤ η/3 := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]; exact (hl hn).trans hsmall.le
  have h3 := dot_tail hn hk B (r n) ha (by positivity : 0 < η/3) hn0
  have hsum := (measureReal_union_le _ _).trans (add_le_add h1 h2)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (((measureReal_union_le _ _).trans
    (add_le_add hsum h3)).trans (by linarith))
  intro z hz
  by_contra hbad
  simp only [Set.mem_union,Set.mem_prod,Set.mem_univ,and_true,true_and,E,outside,Set.mem_ofPred_eq,
    not_or,not_le] at hbad
  have h := hclose (x := (r n,stR hn z.1,stR hn z.2,transverseDot hn z)) (by
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    rw [Real.dist_eq] at hroot
    have hu := close_args ha hbad.1.1
    have hv := close_args ha hbad.1.2
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq] at hu hv
    exact ⟨hroot,hu,hv,hbad.2⟩)
  rw [heq,Real.dist_eq] at h
  exact h.not_ge hz
end GaussianComparison.Limit.Replica
