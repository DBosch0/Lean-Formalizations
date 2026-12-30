import GaussianComparison.Quant.FieldDiscs

namespace GaussianComparison.Quant.DiscFlow
open DriftAlgebra FieldDiscs DriftFields DiscEstimate FieldUniqueness Set Metric MeasureTheory
open scoped NNReal
noncomputable section
variable {I : Type*} {δ : I → ℝ} {X Y : I → State} {z y : I → ℂ}

theorem select (j : I → Tag)
    (hR : Control δ (fun i => (X i).R (z i)) (fun i => (Y i).R (z i)))
    (hJ : Control δ (fun i => (X i).J (z i)) (fun i => (Y i).J (z i)))
    (hL : Control δ (fun i => (X i).L (z i)) (fun i => (Y i).L (z i)))
    (hB : Control δ (fun i => (X i).B) (fun i => (Y i).B))
    (hK : Control δ (fun i => (X i).K (z i) (y i)) (fun i => (Y i).K (z i) (y i))) :
    Control δ (fun i => read (X i) (j i,z i,y i)) (fun i => read (Y i) (j i,z i,y i)) := by
  obtain ⟨A,ha,h1⟩ := hR
  obtain ⟨B,hb,h2⟩ := hJ
  obtain ⟨C,hc,h3⟩ := hL
  obtain ⟨D,hd,h4⟩ := hB
  obtain ⟨E,he,h5⟩ := hK
  refine ⟨A+B+C+D+E,by positivity,fun i => ?_⟩
  have hp := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h1 i).2.2) ha
  have aux {x y : ℂ} {b : ℝ} (h : ‖x‖ ≤ b ∧ ‖y‖ ≤ b ∧ ‖x-y‖ ≤ b*δ i)
      (hl : b ≤ A+B+C+D+E) : ‖x‖ ≤ A+B+C+D+E ∧ ‖y‖ ≤ A+B+C+D+E ∧
        ‖x-y‖ ≤ (A+B+C+D+E)*δ i :=
    ⟨h.1.trans hl,h.2.1.trans hl,h.2.2.trans (mul_le_mul_of_nonneg_right hl hp)⟩
  dsimp only
  cases j i
  · exact aux (h1 i) (by linarith)
  · exact aux (h2 i) (by linarith)
  · exact aux (h3 i) (by linarith)
  · exact aux (h4 i) (by linarith)
  exact aux (h5 i) (by linarith)

def rhs (f : ℝ → ℝ) (s : ℝ → ℂ) (x : ℝ → ℝ≥0) (X : ℝ → State) (t : ℝ) :=
  drift (X t) (s t) (CutoffMoments.A f (x t)) (CutoffMoments.slope f (x t))

structure Domain (s : ℝ → ℂ) (x : ℝ → ℝ≥0) (X : ℝ → State)
    (T V M a : ℝ) (k : ℝ≥0) : Prop extends Regular X T V M where
  low : ∀ t ∈ Icc 0 T, ∀ z ∈ disc V, a ≤ ‖(X t).R z‖
  var : ∀ t ∈ Icc 0 T, variance (X t) (s t) = (x t : ℝ)
  cut : ∀ t ∈ Icc 0 T, k ≤ x t

structure Solution (f : ℝ → ℝ) (s : ℝ → ℂ) (x : ℝ → ℝ≥0) (X : ℝ → State)
    (T V M a : ℝ) (k : ℝ≥0) : Prop extends Domain s x X T V M a k where
  integrable : ∀ i ∈ box V, ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
    IntervalIntegrable (fun w => read (rhs f s x X w) i) volume t u
  step : ∀ i ∈ box V, ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
    read (X u) i - read (X t) i = ∫ w in t..u, read (rhs f s x X w) i

section
variable {f : ℝ → ℝ} {s : ℝ → ℂ} {x y : ℝ → ℝ≥0} {P Q : ℝ → State}
    {T V M a B r R : ℝ} {k : ℝ≥0}
    (hp : Domain s x P T V M a k) (hq : Domain s y Q T V M a k)
    (hf : Measurable f) (hb : ∀ t, |f t| ≤ B) (ha : 0 < a) (hm : 0 < M)
    (hk : 0 < k) (hk' : k ≤ 1) (hs : ∀ t ∈ Icc 0 T, a ≤ ‖s t‖ ∧ ‖s t‖ ≤ M)
include hp hq hf hb ha hm hk hk' hs

theorem compare (hr : 0 ≤ r) (hv : R < V) :
    Control (scale P Q (T:=T) (r:=r) (R:=R))
      (fun p => read (rhs f s x P p.t) p.i)
      (fun p => read (rhs f s y Q p.t) p.i) := by
  have h := bounds hp.toRegular hq.toRegular hv hm hr ha hs
    (fun t ht z hz => ⟨hp.low t ht z (closedBall_subset_closedBall hv.le hz),
      hq.low t ht z (closedBall_subset_closedBall hv.le hz)⟩)
  obtain ⟨h1,h2⟩ := scalar h (x:=fun p => x p.t) (y:=fun p => y p.t)
    (fun p => hp.var _ p.ht) (fun p => hq.var _ p.ht) hk hk'
    (fun p => ⟨hp.cut _ p.ht,hq.cut _ p.ht⟩) hf hb
  obtain ⟨hr',hj,hl,hu,hw⟩ := estimate h h1 h2 (z:=fun p => p.i.2.1)
    (y:=fun p => p.i.2.2) (fun p => p.hi.1) (fun p => p.hi.2)
  exact select (I:=Probe T r R) (δ:=scale P Q) (X:=fun p => rhs f s x P p.t) (Y:=fun p => rhs f s y Q p.t)
    (z:=fun p => p.i.2.1) (y:=fun p => p.i.2.2) (fun p => p.i.1) hr' hj hl hu hw

end

section
variable {f : ℝ → ℝ} {s : ℝ → ℂ} {x y : ℝ → ℝ≥0} {P Q : ℝ → State}
    {T V M a B r R : ℝ} {k : ℝ≥0}
    (hp : Solution f s x P T V M a k) (hq : Solution f s y Q T V M a k)
    (hf : Measurable f) (hb : ∀ t, |f t| ≤ B) (ha : 0 < a) (hm : 0 < M)
    (hk : 0 < k) (hk' : k ≤ 1) (hs : ∀ t ∈ Icc 0 T, a ≤ ‖s t‖ ∧ ‖s t‖ ≤ M)
include hp hq hf hb ha hm hk hk' hs

theorem unique (hv : 0 < V) (hi : ∀ i ∈ box V, read (P 0) i = read (Q 0) i)
    (t : ℝ) (ht : t ∈ Icc 0 T) (i : Index) (hi' : i ∈ box V) :
    read (P t) i = read (Q t) i := by
  let r := V/4
  let u := V/2
  let R := 3*V/4
  have hr : 0 < r := by unfold r; positivity
  have h1 : r < u := by unfold r u; linarith
  have h2 : u < R := by unfold u R; linarith
  have h3 : R < V := by unfold R; linarith
  have sub (a b : ℝ) (hab : a ≤ b) : box a ⊆ box b :=
    fun _ hj => ⟨closedBall_subset_closedBall hab hj.1,closedBall_subset_closedBall hab hj.2⟩
  have h4 := h2.trans h3
  have h5 := h1.trans h4
  obtain ⟨C,hc,hd⟩ := compare hp.toDomain hq.toDomain hf hb ha hm hk hk' hs hr.le h3
  let F := diff (rhs f s x P) (rhs f s y Q)
  have H : Comparison box (diff P Q) F r u T C (M+M+(C+C)) := by
    refine ⟨h1,hc,by positivity,?_,?_,?_,?_,?_⟩
    · intro b hb t ht j hj
      have hj' := sub b V (hb.2.trans h4.le) hj
      exact (norm_sub_le _ _).trans ((add_le_add (hp.cap t ht j hj') (hq.cap t ht j hj')).trans
        (le_add_of_nonneg_right (by positivity)))
    · intro b hb t ht j hj
      let p : Probe T r R := ⟨t,ht,b,⟨hb.1,hb.2.trans h2.le⟩,R,
        ⟨(h1.trans h2).le,le_rfl⟩,hb.2.trans_lt h2,j,hj⟩
      exact (norm_sub_le _ _).trans ((add_le_add (hd p).1 (hd p).2.1).trans
        (le_add_of_nonneg_left (by positivity)))
    · intro b hb j hj t ht w hw
      have hj' := sub b V (hb.2.trans h4.le) hj
      unfold F diff
      rw [intervalIntegral.integral_sub (hp.integrable _ hj' _ ht _ hw)
        (hq.integrable _ hj' _ ht _ hw),← hp.step _ hj' _ ht _ hw,← hq.step _ hj' _ ht _ hw]
      ring
    · intro b hb d hd' hbd t ht j hj
      let p : Probe T r R := ⟨t,ht,b,⟨hb.1,hb.2.trans h2.le⟩,d,⟨hd'.1,hd'.2.trans h2.le⟩,
        hbd,j,hj⟩
      refine (hd p).2.2.trans_eq ?_
      change C*(size box (diff P Q) d t/(d-b)) = _
      ring
    intro t ht he b hb j hj
    exact FieldDiscs.restart hp.toRegular hq.toRegular hr h5.le ht he j
      (sub b V (hb.2.trans h4.le) hj)
  have h0 (j) (hj : j ∈ box r) : diff P Q 0 j = 0 :=
    sub_eq_zero.mpr (hi j (sub r V h5.le hj))
  have he : size box (diff P Q) r t = 0 := by
    refine le_antisymm (Real.iSup_le (fun j : box r => ?_) le_rfl)
      (Real.iSup_nonneg fun _ => norm_nonneg _)
    rw [FieldUniqueness.unique H h0 t ht r ⟨le_rfl,h1.le⟩ _ j.property,norm_zero]
  exact sub_eq_zero.mp (FieldDiscs.restart hp.toRegular hq.toRegular hr h5.le ht he i hi')
end
end
end GaussianComparison.Quant.DiscFlow
