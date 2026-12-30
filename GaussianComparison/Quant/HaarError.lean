import GaussianComparison.Quant.HaarMaximal
import GaussianComparison.Quant.StepEstimate

namespace GaussianComparison.Quant.HaarError
open HaarSpace HaarPath HaarMaximal MeasureTheory ProbabilityTheory StepEstimate
noncomputable section

theorem product {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    {μ : Measure Ω} {ν : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω × G → ℝ} {C : ℝ} (hf : AEMeasurable F (μ.prod ν))
    (h : ∀ᵐ ω ∂μ, MemLp (fun x => F (ω,x)) 2 ν ∧ (∫ x, F (ω,x)^2 ∂ν) ≤ C) :
    MemLp F 2 (μ.prod ν) := by
  have hm := (hf.pow_const 2).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  refine (integrable_prod_iff hm).mpr ⟨h.mono (fun ω hw => hw.1.integrable_sq),?_⟩
  refine Integrable.mono' (integrable_const C) hm.norm.integral_prod_right' ?_
  filter_upwards [h] with ω hw
  simp only [Real.norm_eq_abs,abs_pow,sq_abs]
  rw [abs_of_nonneg (integral_nonneg (fun y => sq_nonneg (F (ω,y))))]
  exact hw.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n k p : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)
    {η : Measure (Matrix (Fin n) (Fin n) ℝ)}
    (S : ℕ → (ℕ → E) → ℝ) (h : Limit.IsHaarO n η) (hn : p ≤ n)
    (hs : ∀ i, Measurable (S i))
    (hp : ∀ i v w, (∀ j < i, v j = w j) → S i v = S i w)
    (h0 : ∀ v, S 0 v = 0)
    {a C b : ℝ}
    (hm : ∀ j (hj : j < p), ∀ O ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      Estimate (stdGaussian (space e (hj.trans_le hn).le)) (inc e S (hj.trans_le hn) O) 0 b C)

include h hs hp h0 hm

theorem lp (hk : k ≤ p) : MemLp (fun O => S k (dirs e O)) 2 η := by
  have := h.prob
  induction k with
  | zero => simp only [h0]; exact memLp_const _
  | succ k ih =>
    have ht := Nat.lt_of_succ_le hk
    have hv := ht.trans_le hn
    let F := fun v => S (k+1) v - S k v
    have hl := law e h hv F ((hs _).sub (hs _)) (by
      intro v w hw
      unfold F
      rw [hp _ v w (fun i hi => hw _ (Nat.le_of_lt_succ hi)),
        hp _ v w (fun i hi => hw _ hi.le)])
    have hi : MemLp (fun O => F (dirs e O)) 2 η := by
      apply hl.memLp_iff.mpr
      refine product (C:=C) hl.aemeasurable_snd ?_
      filter_upwards [h.supp] with O hO
      have he (x : space e hv.le) :
          F (reveal (dirs e O) k (freshCol e hv O x)) = inc e S hv O x := by
        unfold F inc
        rw [hp k _ (dirs e O) (fun i hi => by simp [reveal,hi])]
      simp only [he]
      exact ⟨(hm k ht O hO).lp,(hm k ht O hO).second⟩
    simpa only [Pi.add_def,F,sub_add_cancel] using hi.add (ih ht.le)

theorem maximal (ha : 0 < a) (hc : 0 ≤ C) (hb : 0 ≤ b) :
    η.real {O | ∃ i ≤ p, a < |S i (dirs e O)|} ≤ p*(2*a*b+C)/a^2 := by
  refine withBias e S h hn hs hp h0 (fun i hi => lp e S h hn hs hp h0 hm hi)
    ha (by positivity) ?_
  intro j hj O hO _
  have hh := hm j hj O hO
  have hv := hh.bias
  rw [sub_zero] at hv
  exact ⟨hh.lp,add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) hh.second⟩


omit h hs hp h0 hm in
theorem transfer {F : E → ℝ} {x : ℝ} (hF : Estimate (SlopeError.sphere E) F x b C) :
    Estimate (stdGaussian E) (fun y => F (DirectionLaw.direction y)) x b C := by
  have hd : Measurable (DirectionLaw.direction (E:=E)) := by unfold DirectionLaw.direction; fun_prop
  have hm := hF.lp.aestronglyMeasurable
  refine ⟨(memLp_map_measure_iff hm hd.aemeasurable).mp hF.lp,?_,?_⟩
  · rw [← integral_map hd.aemeasurable hm]
    exact hF.bias
  rw [← integral_map hd.aemeasurable hF.lp.integrable_sq.aestronglyMeasurable]
  exact hF.second

def bound (C : ℝ) := 2*(|C|+(2+|C|)^2)

omit h hs hp h0 hm in
theorem rescale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} {x r δ : ℝ} (hF : Estimate μ (fun y => r*F y) x b C)
    (hr : 0 < r) (hb : b ≤ δ) (hd : δ ≤ 1) {D : ℝ} (hu : r⁻¹ ≤ D) :
    Estimate μ (fun y => F y - x/r) 0 (D*δ) (D^2*bound C) := by
  have hx : |x| ≤ 2+|C| := by linarith [hF.target,le_abs_self C]
  have hc : 2*(C+x^2) ≤ bound C := by
    unfold bound
    have hv := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hv
    linarith [le_abs_self C]
  have ht := hF.center.scale r⁻¹
  have hp : 0 ≤ b := (abs_nonneg _).trans hF.bias
  have hD := (inv_pos.mpr hr).trans_le hu
  have h1 : |r⁻¹| *b ≤ D*δ := by rw [abs_of_pos (by positivity : 0 < r⁻¹)]; gcongr
  have h2 : (r⁻¹)^2*(2*(C+x^2)) ≤ D^2*bound C :=
    (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) (by unfold bound; positivity))
  simpa only [mul_sub,inv_mul_cancel_left₀ hr.ne',← div_eq_inv_mul,mul_zero] using ht.mono h1 h2

end
end GaussianComparison.Quant.HaarError
