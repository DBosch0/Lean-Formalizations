import GaussianComparison.Quant.Consistency
import GaussianComparison.Quant.RootTail

/-! Passing a finite-width tail estimate to the terminal value. -/
namespace GaussianComparison.Quant.TerminalLimit
open Filter Topology Real MeasureTheory Consistency
noncomputable section

theorem passage (F : ℝ → ℝ) (risk : ℕ → ℝ → ℝ)
    (hn : ∀ n t, 0 ≤ risk n t)
    (ht : ∀ n t u, |t-u| ≤ risk n t + risk n u)
    (hc : ∀ n t u, risk n t ≤ risk n u + |t-u|)
    (b : ℕ → ℝ → ℝ) (r : ℝ → ℝ)
    (hb : ∀ t ≥ 0, Tendsto (fun n => b n t) atTop (𝓝 (r t)))
    (hr : Tendsto r atTop (𝓝 0))
    (he : ∀ t ≥ 0, ∀ᶠ n in atTop, risk n (F t) ≤ b n t) :
    ∃ z, Tendsto F atTop (𝓝 z) ∧ (∀ t ≥ 0, |F t-z| ≤ r t) ∧
      Tendsto (fun n => risk n z) atTop (𝓝 0) := by
  have h (t u : ℝ) (ht' : 0 ≤ t) (hu : 0 ≤ u) : |F t-F u| ≤ r t+r u := by
    refine ge_of_tendsto ((hb t ht').add (hb u hu)) ?_
    filter_upwards [he t ht',he u hu] with n h1 h2
    exact (ht n _ _).trans (add_le_add h1 h2)
  have hs := hr.comp tendsto_natCast_atTop_atTop
  have hq : CauchySeq (fun n : ℕ => F n) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact (h m n (by positivity) (by positivity)).trans_lt
      ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hq
  have hz' (t : ℝ) (ht' : 0 ≤ t) : |F t-z| ≤ r t := by
    have hh := tendsto_const_nhds.add (a:=r t) hs
    rw [add_zero] at hh
    exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub hz).abs) hh
      (fun n => h t n ht' (by positivity))
  refine ⟨z,Metric.tendsto_nhds.mpr ?_,hz',Metric.tendsto_nhds.mpr ?_⟩
  · intro ε hε
    filter_upwards [eventually_ge_atTop (0:ℝ),hr.eventually (gt_mem_nhds hε)] with t ht' he'
    rw [Real.dist_eq]; exact (hz' t ht').trans_lt he'
  intro ε hε
  obtain ⟨t,ht',hh⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hr.eventually (gt_mem_nhds (half_pos hε)))).exists
  filter_upwards [(hb t ht').eventually (gt_mem_nhds hh),he t ht'] with n h1 h2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn n _)]
  have h3 := hc n z (F t)
  rw [abs_sub_comm] at h3
  linarith [hz' t ht']
def ratio (n : ℕ) (t : ℝ) := ((⌈n*exp (-t)⌉₊:ℝ)+1)/(n+1:ℝ)

theorem ceiling (t : ℝ) :
    Tendsto (fun n => ratio n t) atTop (𝓝 (exp (-t))) := by
  have h : Tendsto (fun n : ℕ => 2/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hh := h.mul_const (1+exp (-t))
  rw [zero_mul] at hh
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hh.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hn
  unfold ratio
  rw [abs_le,div_mul_eq_mul_div,← neg_div]
  have h1 := Nat.le_ceil ((n:ℝ)*exp (-t))
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)*exp (-t))
  have h3 := h1
  rw [mul_comm (n:ℝ)] at h3
  constructor <;> field_simp <;> linarith [exp_pos (-t)]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]

theorem terminal {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (Y : ∀ n, Ω n → ℝ) (X : ∀ n, ℝ → Ω n → ℝ)
    (F : ℝ → ℝ) (hy : ∀ n, Integrable (Y n) (μ n))
    (hx : ∀ n t, Integrable (X n t) (μ n))
    (hf : ∀ t ≥ 0, Tendsto (fun n => risk (μ n) (X n t) (F t)) atTop (𝓝 0))
    {C θ : ℝ} (ht : 0 < θ)
    (hb : ∀ t ≥ 0, ∀ᶠ n in atTop,
      (∫ ω, |Y n ω-X n t ω| ∂μ n) ≤ C*(ratio (p n) t)^θ) :
    ∃ z, Tendsto F atTop (𝓝 z) ∧ (∀ t ≥ 0, |F t-z| ≤ C*exp (-θ*t)) ∧
      Tendsto (fun n => risk (μ n) (Y n) z) atTop (𝓝 0) := by
  refine passage F (fun n => risk (μ n) (Y n)) (fun n t =>
    integral_nonneg fun _ => abs_nonneg _) ?_ ?_
    (fun n t => C*(ratio (p n) t)^θ + risk (μ n) (X n t) (F t))
    (fun t => C*exp (-θ*t)) ?_ ?_ ?_
  · intro n t u
    have h := integral_mono (integrable_const (μ:=μ n) |t-u|)
      (((hy n).sub (integrable_const t)).abs.add ((hy n).sub (integrable_const u)).abs)
      (fun ω => show |t-u| ≤ |Y n ω-t|+|Y n ω-u| by
        rw [abs_sub_comm (Y n ω) t]; exact abs_sub_le _ _ _)
    simp only [Pi.add_apply,integral_add ((hy n).sub (integrable_const t)).abs
      ((hy n).sub (integrable_const u)).abs] at h
    simpa [risk] using h
  · intro n t u
    have h := integral_mono ((hy n).sub (integrable_const t)).abs
      (((hy n).sub (integrable_const u)).abs.add (integrable_const |t-u|))
      (fun ω => show |Y n ω-t| ≤ |Y n ω-u|+|t-u| by
        rw [abs_sub_comm t u]; exact abs_sub_le _ _ _)
    simp only [Pi.add_apply,integral_add ((hy n).sub (integrable_const u)).abs
      (integrable_const |t-u|)] at h
    simpa [risk] using h
  · intro t ht'
    have h := ((((ceiling t).comp hp).rpow_const (p:=θ) (Or.inl (exp_pos _).ne')).const_mul C).add
      (hf t ht')
    rwa [add_zero,← exp_mul,show -t*θ = -θ*t by ring] at h
  · have h := (tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (by linarith : -θ < 0) tendsto_id)).const_mul C
    simpa using h
  · intro t ht'
    filter_upwards [hb t ht'] with n hn
    have h := integral_mono ((hy n).sub (integrable_const (F t))).abs
      (((hy n).sub (hx n t)).abs.add ((hx n t).sub (integrable_const (F t))).abs)
      (fun ω => abs_sub_le (Y n ω) (X n t ω) (F t))
    simp only [Pi.add_apply,integral_add ((hy n).sub (hx n t)).abs
      ((hx n t).sub (integrable_const (F t))).abs] at h
    exact h.trans (add_le_add_left hn _)
open scoped RealInnerProductSpace

theorem transfer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) {x y : E} {a h p C U : ℝ}
    (ha : 0 < a) (hh : 0 ≤ h) (hp : 0 < p) (hc : 0 ≤ C)
    (ht : ∀ v, ‖T v‖ ≤ h*‖v‖)
    (hx : ‖x‖ ≤ C*√p) (hy : ‖y‖ ≤ C*√p) (hu : a*‖x-y‖^2 ≤ p*U) :
    |⟪x,T x⟫/p-⟪y,T y⟫/p| ≤ 2*C*h/√a * √U := by
  have hu' := nonneg_of_mul_nonneg_right ((mul_nonneg ha.le (sq_nonneg _)).trans hu) hp
  have he : ‖x-y‖ ≤ √p*√U/√a := by
    rw [le_div_iff₀ (sqrt_pos.mpr ha)]
    have H := sqrt_le_sqrt hu
    rw [sqrt_mul ha.le,sqrt_sq (norm_nonneg _),sqrt_mul hp.le,mul_comm] at H
    exact H
  have h1 : |⟪x-y,T x⟫| ≤ (√p*√U/√a)*(h*(C*√p)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul he
      ((ht x).trans (mul_le_mul_of_nonneg_left hx hh)) (norm_nonneg _) (by positivity))
  have h2 : |⟪y,T (x-y)⟫| ≤ C*√p*(h*(√p*√U/√a)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hy
      ((ht _).trans (mul_le_mul_of_nonneg_left he hh)) (norm_nonneg _) (by positivity))
  rw [← sub_div,abs_div,abs_of_pos hp,
    show ⟪x,T x⟫-⟪y,T y⟫ = ⟪x-y,T x⟫+⟪y,T (x-y)⟫ by
      rw [inner_sub_left,map_sub,inner_sub_right]; ring]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1 h2))
    hp.le).trans_eq ?_
  field_simp
  ring_nf
  rw [sq_sqrt hp.le]
  ring
end
end GaussianComparison.Quant.TerminalLimit
