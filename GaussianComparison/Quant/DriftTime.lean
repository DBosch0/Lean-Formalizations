import GaussianComparison.Quant.RealFlow

namespace GaussianComparison.Quant.DriftTime
open DiscEstimate DriftFields FieldDiscs DriftAnalytic DiscIntegral DiscFlow
open MeasureTheory Filter Topology Metric Set
open scoped NNReal
noncomputable section
variable {f : ℝ → ℝ} {s : ℝ → ℂ} {x : ℝ → ℝ≥0} {P : ℝ → State}
    {T V M a B : ℝ} {k : ℝ≥0}

theorem coefficients (hf : Measurable f) (hb : ∀ t, |f t| ≤ B)
    (hk : 0 < k) (hk' : k ≤ 1) (hx : ContinuousOn x (Icc 0 T))
    (hl : ∀ t ∈ Icc 0 T, k ≤ x t) :
    ContinuousOn (fun t => (CutoffMoments.A f (x t):ℂ)) (Icc 0 T) ∧
    ContinuousOn (fun t => (CutoffMoments.slope f (x t):ℂ)) (Icc 0 T) := by
  have h1 : LipschitzOnWith ⟨5*B^2/k,by positivity⟩ (CutoffMoments.A f) (Ici k) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro b hb' a ha
    rw [Real.dist_eq,NNReal.dist_eq]
    exact (CutoffMoments.regular hk hk' ha hb' hf hb).1
  have h2 : LipschitzOnWith ⟨7*(B^2+1)/(k:ℝ)^2,by positivity⟩ (CutoffMoments.slope f) (Ici k) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro b hb' a ha
    rw [Real.dist_eq,NNReal.dist_eq]
    exact (CutoffMoments.regular hk hk' ha hb' hf hb).2.2
  exact ⟨Complex.continuous_ofReal.comp_continuousOn (h1.continuousOn.comp hx hl),
    Complex.continuous_ofReal.comp_continuousOn (h2.continuousOn.comp hx hl)⟩

structure Slice (T V : ℝ) (F : ℝ → ℂ → ℂ) : Prop where
  value : ∀ z ∈ ball 0 V, ContinuousOn (fun t => F t z) (Icc 0 T)
  slope : ∀ z ∈ ball 0 V, ContinuousOn (fun t => deriv (F t) z) (Icc 0 T)

theorem divided {F : ℝ → ℂ → ℂ} (h : Slice T V F) {z y : ℂ}
    (hz : z ∈ ball 0 V) (hy : y ∈ ball 0 V) :
    ContinuousOn (fun t => dd (F t) z y) (Icc 0 T) := by
  by_cases he : z = y
  · simpa [dd,he] using h.slope y hy
  simp only [dd,he,↓reduceIte,div_eq_mul_inv]
  exact ((h.value z hz).sub (h.value y hy)).mul continuousOn_const

theorem left (h : Regular P T V M) (hm : 0 < M) (hc : RealTime P T V)
    (j : Tag) {y : ℂ} (hy : y ∈ ball 0 V) :
    Slice T V (fun t z => read (P t) (j,z,y)) := by
  have h1 := ball_subset_closedBall hy
  refine ⟨fun _ hz => continuity h hm hc _ hz hy,fun z hz => ?_⟩
  exact (time (F:=fun t w => read (P t) (j,w,y)) hm
    (fun t ht w hw => (h.left t ht j y h1 w hw).differentiableAt)
    (fun t ht w hw => h.cap t ht (j,w,y) ⟨hw,h1⟩)
    (fun a ha ha' => continuity h hm hc _ (realBall ha ha') hy) hz).2

theorem right (h : Regular P T V M) (hm : 0 < M) (hc : RealTime P T V)
    {z : ℂ} (hz : z ∈ ball 0 V) : Slice T V (fun t => (P t).K z) := by
  have h1 := ball_subset_closedBall hz
  refine ⟨fun _ hy => continuity h hm hc .K hz hy,fun y hy => ?_⟩
  exact (time (F:=fun t => (P t).K z) hm
    (fun t ht w hw => (h.right t ht .K z h1 w hw).differentiableAt)
    (fun t ht w hw => h.cap t ht (.K,z,w) ⟨h1,hw⟩)
    (fun a ha ha' => continuity h hm hc .K hz (realBall ha ha')) hy).2

theorem varianceTime (h : Regular P T V M) (hm : 0 < M) (hc : RealTime P T V)
    (hv : 0 < V) (hs : ContinuousOn s (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, s t ≠ 0)
    (hx : ∀ t ∈ Icc 0 T, variance (P t) (s t) = (x t : ℝ)) :
    ContinuousOn x (Icc 0 T) := by
  have h0 : (0:ℂ) ∈ ball 0 V := mem_ball_self hv
  have hL : Slice T V (fun t => (P t).L) := left h hm hc .L h0
  have hB : ContinuousOn (fun t => (P t).B) (Icc 0 T) := continuity h hm hc .B h0 h0
  have h1 : ContinuousOn (fun t => variance (P t) (s t)) (Icc 0 T) :=
    ((divided hL h0 h0).sub hB).mul (hs.inv₀ hn)
  refine (continuous_real_toNNReal.comp_continuousOn
    (Complex.continuous_re.comp_continuousOn h1)).congr ?_
  intro t ht
  simp [Function.comp_def,hx t ht]

theorem continuous (hp : Domain s x P T V M a k) (hc : RealTime P T V)
    (hf : Measurable f) (hb : ∀ t, |f t| ≤ B) (ha : 0 < a) (hm : 0 < M)
    (hk : 0 < k) (hk' : k ≤ 1) (hs : ContinuousOn s (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, s t ≠ 0) : RealTime (rhs f s x P) T V := by
  intro j z hz hz' y hy hy'
  have hv := hz.trans hz'
  have h0 : (0:ℂ) ∈ ball 0 V := mem_ball_self hv
  have h1 := realBall hz hz'
  have h2 := realBall hy hy'
  have hR : Slice T V (fun t => (P t).R) := left hp.toRegular hm hc .R h0
  have hJ : Slice T V (fun t => (P t).J) := left hp.toRegular hm hc .J h0
  have hL : Slice T V (fun t => (P t).L) := left hp.toRegular hm hc .L h0
  have hB : ContinuousOn (fun t => (P t).B) (Icc 0 T) := continuity hp.toRegular hm hc .B h0 h0
  obtain ⟨hA,hb'⟩ := coefficients hf hb hk hk'
    (varianceTime hp.toRegular hm hc hv hs hn hp.var) hp.cut
  have d (u) (hu : u ∈ ball 0 V) : ContinuousOn (fun t => ((P t).R u)⁻¹) (Icc 0 T) :=
    (hR.value u hu).inv₀ fun t ht =>
      norm_pos_iff.mp (ha.trans_le (hp.low t ht u (ball_subset_closedBall hu)))
  have c (u v) (hu : u ∈ ball 0 V) (hv : v ∈ ball 0 V) :
      ContinuousOn (fun t => cov (P t) (s t) u v) (Icc 0 T) :=
    ((divided hL hu hv).sub hB).mul (hs.inv₀ hn)
  have g (v) (hv : v ∈ ball 0 V) :
      ContinuousOn (fun t => gamma (P t) (s t) (CutoffMoments.A f (x t))
        (CutoffMoments.slope f (x t)) z v) (Icc 0 T) :=
    (hA.sub (hb'.mul ((c _ _ h1 h0).add (c _ _ hv h0)))).add (c _ _ h1 hv)
  cases j
  · exact (hR.value _ h1).add ((d _ h1).mul (hR.slope _ h1))
  · exact (hJ.value _ h1).add ((d _ h1).mul (hJ.slope _ h1))
  · exact (hs.mul (d _ h1)).mul (g _ h1)
  · exact hs.mul hA
  have l : Slice T V (fun t w => (P t).K w y) := left hp.toRegular hm hc .K h2
  have r := right hp.toRegular hm hc h1
  exact (((d _ h1).mul ((l.slope _ h1).sub (hb'.mul (divided l h1 h0)))).add
    ((d _ h2).mul ((r.slope _ h2).sub (hb'.mul (divided r h2 h0))))).sub
    ((((hs.mul (d _ h1)).mul (d _ h2)).mul (divided hJ h1 h2)).mul (g _ h2))

def Equation (f : ℝ → ℝ) (s : ℝ → ℂ) (x : ℝ → ℝ≥0) (P : ℝ → State) (T V : ℝ) :=
  ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
    ∀ t ∈ Ioo 0 T, HasDerivAt (fun w => read (P w) (j,z,y))
      (read (rhs f s x P t) (j,z,y)) t

theorem integrate (hp : Domain s x P T V M a k) (hc : RealTime P T V)
    (hj : Joint P T V) (he : Equation f s x P T V)
    (hf : Measurable f) (hb : ∀ t, |f t| ≤ B) (ha : 0 < a) (hm : 0 < M)
    (hk : 0 < k) (hk' : k ≤ 1) (hs : ContinuousOn s (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, s t ≠ 0) : RealFlow.Integrated f s x P T V M a k := by
  have hd := continuous hp hc hf hb ha hm hk hk' hs hn
  refine ⟨hp,hj,hd,?_⟩
  intro j z hz hz' y hy hy'
  have aux (t u) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T) (htu : t ≤ u) :
      (∫ w in t..u, read (rhs f s x P w) (j,z,y)) =
      read (P u) (j,z,y) - read (P t) (j,z,y) := by
    have hi := Icc_subset_Icc ht.1 hu.2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htu
      ((hc j z hz hz' y hy hy').mono hi)
      (fun w hw => he j z hz hz' y hy hy' w (Ioo_subset_Ioo ht.1 hu.2 hw))
      (((hd j z hz hz' y hy hy').mono (uIcc_subset_Icc ht hu)).intervalIntegrable)
  intro t ht u hu
  rcases le_total t u with h|h
  · exact (aux t u ht hu h).symm
  rw [intervalIntegral.integral_symm,aux u t hu ht h,neg_sub]

end
end GaussianComparison.Quant.DriftTime
