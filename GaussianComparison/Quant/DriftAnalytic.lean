import GaussianComparison.Quant.DiscIntegral

namespace GaussianComparison.Quant.DriftAnalytic
open DiscEstimate DriftFields FieldDiscs Filter Topology Metric Set
noncomputable section
variable {f : ℂ → ℂ} {x y z : ℂ}

theorem divided (h : AnalyticAt ℂ f x) (y : ℂ) :
    AnalyticAt ℂ (fun z => dd f z y) x := by
  have he : dslope f y = fun z => dd f z y := by
    ext1 z
    by_cases hz : z = y
    · simp [hz,dd]
    simp [dd,hz,dslope_of_ne f hz,slope_def_field]
  exact he ▸ h.dslope y

theorem swap (f : ℂ → ℂ) (x y : ℂ) : dd f x y = dd f y x := by
  by_cases he : x = y
  · rw [he]
  simp only [dd,he,Ne.symm he,↓reduceIte]
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

theorem other (h : AnalyticAt ℂ f x) (y : ℂ) :
    AnalyticAt ℂ (fun z => dd f y z) x := by
  simp_rw [fun z => swap f y z]
  exact divided h y

theorem mixed {K : ℂ × ℂ → ℂ} {p : ℂ → ℂ → ℂ × ℂ} {e : ℂ × ℂ}
    (h : AnalyticAt ℂ K (p x y)) (hp : AnalyticAt ℂ (fun a => p a y) x)
    (hd : ∀ a, HasDerivAt (p a) e y) :
    AnalyticAt ℂ (fun a => deriv (K ∘ p a) y) x := by
  have h' := h.fderiv.comp (f:=fun a => p a y) hp
  refine (((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp h').congr ?_
  have he := hp.continuousAt.eventually h.eventually_analyticAt
  filter_upwards [he] with a ha
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt y (hd a)).deriv.symm

theorem cross {K : ℂ → ℂ → ℂ} {D b : ℂ}
    (h : AnalyticAt ℂ (fun a => deriv (K a) y) x)
    (hy : AnalyticAt ℂ (fun a => K a y) x)
    (hz : AnalyticAt ℂ (fun a => K a 0) x) :
    AnalyticAt ℂ (fun a => op D b y (K a)) x := by
  have hdd : AnalyticAt ℂ (fun a => dd (K a) y 0) x := by
    by_cases he : y = 0
    · simpa [dd,he] using h
    simp only [dd,he,↓reduceIte,div_eq_mul_inv]
    exact (hy.sub hz).mul analyticAt_const
  exact analyticAt_const.mul (h.sub (analyticAt_const.mul hdd))

theorem direct {D : ℂ → ℂ} (b : ℂ) (h : AnalyticAt ℂ f x) (hd : AnalyticAt ℂ D x) :
    AnalyticAt ℂ (fun a => op (D a) b a f) x :=
  hd.mul (h.deriv.sub (analyticAt_const.mul (divided h 0)))

variable {X : State} {s A b : ℂ}

theorem gammaLeft (h : AnalyticAt ℂ X.L x) (y : ℂ) :
    AnalyticAt ℂ (fun a => gamma X s A b a y) x := by
  have c (z : ℂ) : AnalyticAt ℂ (fun a => cov X s a z) x :=
    ((divided h z).sub analyticAt_const).mul analyticAt_const
  exact (analyticAt_const.sub (analyticAt_const.mul
    ((c 0).add analyticAt_const))).add (c y)

theorem gammaRight (h : AnalyticAt ℂ X.L x) (y : ℂ) :
    AnalyticAt ℂ (fun a => gamma X s A b y a) x := by
  have c : AnalyticAt ℂ (fun a => cov X s a 0) x :=
    ((divided h 0).sub analyticAt_const).mul analyticAt_const
  exact (analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.add c))).add
    (((other h y).sub analyticAt_const).mul analyticAt_const)

theorem diagonal (h : AnalyticAt ℂ X.L x) :
    AnalyticAt ℂ (fun a => gamma X s A b a a) x := by
  have c : AnalyticAt ℂ (fun a => cov X s a 0) x :=
    ((divided h 0).sub analyticAt_const).mul analyticAt_const
  have d : AnalyticAt ℂ (fun a => cov X s a a) x := by
    simp only [cov,dd,↓reduceIte]
    exact (h.deriv.sub analyticAt_const).mul analyticAt_const
  exact (analyticAt_const.sub (analyticAt_const.mul (c.add c))).add d

variable {P : ℝ → State} {T V M t : ℝ}

def Joint (P : ℝ → State) (T V : ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ z ∈ disc V, ∀ y ∈ disc V,
    AnalyticAt ℂ (fun p : ℂ × ℂ => (P t).K p.1 p.2) (z,y)

theorem analytic (h : Regular P T V M) (hj : Joint P T V)
    (ht : t ∈ Icc 0 T) (hn : ∀ z ∈ disc V, (P t).R z ≠ 0)
    (hx : x ∈ disc V) (hy : y ∈ disc V) (s A b : ℂ) (j : Tag) :
    AnalyticAt ℂ (fun z => read (drift (P t) s A b) (j,z,y)) x ∧
    AnalyticAt ℂ (fun z => read (drift (P t) s A b) (j,x,z)) y := by
  have h0 := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hx))
    (x:=(0:ℂ))
  have hr (z) (hz : z ∈ disc V) : AnalyticAt ℂ (P t).R z := h.left t ht .R y hy z hz
  have hd (z) (hz : z ∈ disc V) : AnalyticAt ℂ (fun a => ((P t).R a)⁻¹) z :=
    (hr z hz).inv (hn z hz)
  have hJ (z) (hz : z ∈ disc V) : AnalyticAt ℂ (P t).J z := h.left t ht .J y hy z hz
  have hl (z) (hz : z ∈ disc V) : AnalyticAt ℂ (P t).L z := h.left t ht .L y hy z hz
  cases j
  · exact ⟨(hr x hx).add ((hd x hx).mul (hr x hx).deriv),analyticAt_const⟩
  · exact ⟨(hJ x hx).add ((hd x hx).mul (hJ x hx).deriv),analyticAt_const⟩
  · exact ⟨(analyticAt_const.mul (hd x hx)).mul (diagonal (hl x hx)),analyticAt_const⟩
  · exact ⟨analyticAt_const,analyticAt_const⟩
  have h1 : AnalyticAt ℂ (fun a => deriv ((P t).K a) y) x :=
    mixed (K:=fun p => (P t).K p.1 p.2) (p:=fun a b => (a,b)) (x:=x) (y:=y)
      (hj t ht x hx y hy) (analyticAt_id.prod analyticAt_const)
      (fun a => (hasDerivAt_const y a).prodMk (hasDerivAt_id' y))
  have h2 : AnalyticAt ℂ (fun a => deriv (fun z => (P t).K z a) x) y :=
    mixed (K:=fun p => (P t).K p.1 p.2) (p:=fun a b => (b,a)) (x:=y) (y:=x)
      (hj t ht x hx y hy) (analyticAt_const.prod analyticAt_id)
      (fun a => (hasDerivAt_id' x).prodMk (hasDerivAt_const x a))
  have h3 : AnalyticAt ℂ (fun a => (P t).K a y) x := h.left t ht .K y hy x hx
  have h4 : AnalyticAt ℂ ((P t).K x) y := h.right t ht .K x hx y hy
  constructor
  · exact ((direct b h3 (hd x hx)).add (cross (K:=(P t).K) h1 h3
      (h.left t ht .K 0 h0 x hx))).sub
      ((((analyticAt_const.mul (hd x hx)).mul analyticAt_const).mul
      (divided (hJ x hx) y)).mul (gammaLeft (hl x hx) y))
  exact ((cross (K:=fun a z => (P t).K z a) h2 h4 (h.right t ht .K 0 h0 y hy)).add
    (direct b h4 (hd y hy))).sub
    (((analyticAt_const.mul (hd y hy)).mul (other (hJ y hy) x)).mul (gammaRight (hl y hy) x))

end
end GaussianComparison.Quant.DriftAnalytic
