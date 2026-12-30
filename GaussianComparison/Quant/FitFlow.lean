import GaussianComparison.Quant.ShiftUnique

namespace GaussianComparison.Quant.FitFlow
open DiscEstimate DriftFields FieldDiscs DiscIntegral DiscFlow ShiftUnique
open Filter Topology Metric Set
open scoped NNReal
noncomputable section

variable {f : ℝ → ℝ} {s : ℝ → ℂ} {x v : ℝ → ℝ≥0} {P Q : ℝ → State}
    {T V M B : ℝ}

def fit (X : State) : State := { X with J := fun _ => 0, K := fun _ _ => 0 }

theorem zero (z y : ℂ) : dd (fun _ => 0) z y = 0 := by
  simp [dd]

theorem project (hp : ShiftUnique.Path f s x P T V M) (hm : 0 < M) :
    ShiftUnique.Path f s x (fit ∘ P) T V M := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,hp.nz,hp.var,hp.pos⟩
  · rintro t ht ⟨j,z,y⟩ hi
    have h := hp.cap t ht (j,z,y) hi
    cases j <;> first | exact h | exact (norm_zero : ‖(0:ℂ)‖ = 0).le.trans hm.le
  · intro t ht j y hy z hz
    have h := hp.left t ht j y hy z hz
    cases j <;> first | exact h | exact analyticAt_const
  · intro t ht j z hz y hy
    have h := hp.right t ht j z hz y hy
    cases j <;> first | exact h | exact analyticAt_const
  · intro t ht z hz y hy
    exact analyticAt_const
  · intro j z hz hz' y hy hy'
    have h := hp.cont j z hz hz' y hy hy'
    cases j <;> first | exact h | exact continuousOn_const
  intro j z hz hz' y hy hy' t ht
  have h := hp.eqn j z hz hz' y hy hy' t ht
  cases j <;> first | exact h | (simp [FieldDiscs.read,rhs,drift,fit,op,zero]; exact hasDerivAt_const t _)

theorem same (hp : ShiftUnique.Path f s x P T V M) (hq : ShiftUnique.Path f s v Q T V M)
    (hv : 0 < V) (hm : 0 < M) (hf : Measurable f) (hb : ∀ t, |f t| ≤ B)
    (hs : ContinuousOn s (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, s t ≠ 0)
    (hm' : ∀ t ∈ Icc 0 T, ‖s t‖ ≤ M)
    (hi : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
      read (fit (P 0)) (j,z,y) = read (fit (Q 0)) (j,z,y))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    EqOn (P t).R (Q t).R (disc V) ∧ EqOn (P t).L (Q t).L (disc V) ∧
    (P t).B = (Q t).B ∧ x t = v t := by
  have h0 : (0:ℂ) ∈ disc V := mem_closedBall_self hv.le
  have h (j) {z : ℂ} (hz : z ∈ disc V) := ShiftUnique.unique (project hp hm)
    (project hq hm) hv hm hf hb hs hn hm' hi t ht j hz h0
  have hL : EqOn (P t).L (Q t).L (disc V) := fun _ hz => h .L hz
  have hB : (P t).B = (Q t).B := h .B h0
  refine ⟨fun _ hz => h .R hz,hL,hB,?_⟩
  have he := hL.eventuallyEq_of_mem (closedBall_mem_nhds _ hv)
  have hw : variance (P t) (s t) = variance (Q t) (s t) := by
    simp [variance,cov,dd,he.deriv_eq,hB]
  rw [hp.var t ht,hq.var t ht] at hw
  exact NNReal.eq (Complex.ofReal_injective hw)

def avg (X Y : State) : State :=
  { X with J := fun z => (X.J z+Y.J z)/2, K := fun z y => (X.K z y+Y.K z y)/2 }

theorem divided {F G : ℂ → ℂ} {z y : ℂ} (hf : DifferentiableAt ℂ F z)
    (hg : DifferentiableAt ℂ G z) :
    dd (fun w => (F w+G w)/2) z y = (dd F z y+dd G z y)/2 := by
  unfold dd
  split
  · exact ((hf.hasDerivAt.add hg.hasDerivAt).div_const 2).deriv
  ring

theorem opMean {F G : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ F z)
    (hg : DifferentiableAt ℂ G z) (D b : ℂ) :
    op D b z (fun w => (F w+G w)/2) = (op D b z F+op D b z G)/2 := by
  have hd : deriv (fun w => (F w+G w)/2) z = (deriv F z+deriv G z)/2 :=
    ((hf.hasDerivAt.add hg.hasDerivAt).div_const 2).deriv
  rw [op,hd,divided hf hg,op,op]
  ring

theorem agreement {X Y : State} (h : EqOn X.L Y.L (disc V)) (he : X.B = Y.B)
    {z y : ℂ} (hz : z ∈ ball 0 V) (hy : y ∈ ball 0 V) (s A b : ℂ) :
    gamma X s A b z y = gamma Y s A b z y := by
  have h0 : (0:ℂ) ∈ ball 0 V := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hz))
  have hd (a c : ℂ) (ha : a ∈ ball 0 V) (hc : c ∈ ball 0 V) :
      cov X s a c = cov Y s a c := by
    have hh := h.eventuallyEq_of_mem (closedBall_mem_nhds_of_mem ha)
    simp only [cov,dd,hh.deriv_eq,he,h (ball_subset_closedBall ha),h (ball_subset_closedBall hc)]
  rw [gamma,hd z 0 hz h0,hd y 0 hy h0,hd z y hz hy,gamma]

def midpoint (P Q : ℝ → State) (t : ℝ) := avg (P t) (Q t)

theorem equation (hp : ShiftUnique.Path f s x P T V M) (hq : ShiftUnique.Path f s v Q T V M)
    (he : ∀ t ∈ Icc 0 T, EqOn (P t).R (Q t).R (disc V) ∧ EqOn (P t).L (Q t).L (disc V) ∧
      (P t).B = (Q t).B ∧ x t = v t) :
    DriftTime.Equation f s x (midpoint P Q) T V := by
  intro j z hz hz' y hy hy' t ht
  have hu := Ioo_subset_Icc_self ht
  obtain ⟨hr,hl,hb,hx⟩ := he t hu
  have h1 := realBall hz hz'
  have h2 := realBall hy hy'
  have h3 := ball_subset_closedBall h1
  have h4 := ball_subset_closedBall h2
  have hp' := hp.eqn j z hz hz' y hy hy' t ht
  have hq' := hq.eqn j z hz hz' y hy hy' t ht
  have hd := (hp'.add hq').div_const 2
  have hJ : DifferentiableAt ℂ (P t).J z := (hp.left t hu .J y h4 z h3).differentiableAt
  have hJ' : DifferentiableAt ℂ (Q t).J z := (hq.left t hu .J y h4 z h3).differentiableAt
  cases j <;> try exact hp'
  · have hder : deriv (fun w => ((P t).J w+(Q t).J w)/2) z =
        (deriv (P t).J z+deriv (Q t).J z)/2 :=
      ((hJ.hasDerivAt.add hJ'.hasDerivAt).div_const 2).deriv
    convert hd using 1 <;> try rfl
    simp only [FieldDiscs.read,rhs,drift,midpoint,avg,hder,hr h3]
    ring
  have hK : DifferentiableAt ℂ (fun w => (P t).K w y) z :=
    (hp.left t hu .K y h4 z h3).differentiableAt
  have hK' : DifferentiableAt ℂ (fun w => (Q t).K w y) z :=
    (hq.left t hu .K y h4 z h3).differentiableAt
  have hD : DifferentiableAt ℂ ((P t).K z) y := (hp.right t hu .K z h3 y h4).differentiableAt
  have hD' : DifferentiableAt ℂ ((Q t).K z) y := (hq.right t hu .K z h3 y h4).differentiableAt
  have hg (a b c : ℂ) : gamma (avg (P t) (Q t)) a b c z y = gamma (Q t) a b c z y :=
    agreement hl hb h1 h2 a b c
  convert hd using 1 <;> try rfl
  simp only [FieldDiscs.read,rhs,drift,midpoint,hg,agreement hl hb h1 h2]
  simp only [avg,hr h3,hr h4,hx,opMean hK hK',opMean hD hD',divided hJ hJ']
  ring

theorem average (hp : ShiftUnique.Path f s x P T V M) (hq : ShiftUnique.Path f s v Q T V M)
    (he : ∀ t ∈ Icc 0 T, EqOn (P t).R (Q t).R (disc V) ∧ EqOn (P t).L (Q t).L (disc V) ∧
      (P t).B = (Q t).B ∧ x t = v t) :
    ShiftUnique.Path f s x (midpoint P Q) T V M := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,equation hp hq he,hp.nz,hp.var,hp.pos⟩
  · rintro t ht ⟨j,z,y⟩ hi
    have h := hp.cap t ht (j,z,y) hi
    have h' := hq.cap t ht (j,z,y) hi
    have h1 : ‖(read (P t) (j,z,y) + read (Q t) (j,z,y))/2‖ ≤ M := by
      rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      exact (norm_add_le _ _).trans ((add_le_add h h').trans_eq (by ring))
    cases j <;> first | exact h | exact h1
  · intro t ht j y hy z hz
    have h := hp.left t ht j y hy z hz
    have h' := (h.add (hq.left t ht j y hy z hz)).div_const (c:=2)
    cases j <;> first | exact h | exact h'
  · intro t ht j z hz y hy
    have h := hp.right t ht j z hz y hy
    have h' := (h.add (hq.right t ht j z hz y hy)).div_const (c:=2)
    cases j <;> first | exact h | exact h'
  · intro t ht z hz y hy
    exact ((hp.joint t ht z hz y hy).add (hq.joint t ht z hz y hy)).div_const
  intro j z hz hz' y hy hy'
  have h := hp.cont j z hz hz' y hy hy'
  have h' := (h.add (hq.cont j z hz hz' y hy hy')).div_const 2
  cases j <;> first | exact h | exact h'

theorem prediction {Z : ℝ → State} {w : ℝ → ℝ≥0}
    (hp : ShiftUnique.Path f s x P T V M) (hq : ShiftUnique.Path f s v Q T V M)
    (hz : ShiftUnique.Path f s w Z T V M)
    (hv : 0 < V) (hm : 0 < M) (hf : Measurable f) (hb : ∀ t, |f t| ≤ B)
    (hs : ContinuousOn s (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, s t ≠ 0)
    (hm' : ∀ t ∈ Icc 0 T, ‖s t‖ ≤ M)
    (hi : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
      read (fit (P 0)) (j,z,y) = read (fit (Q 0)) (j,z,y))
    (ha : ∀ j, ∀ z : ℝ, 0 < z → z < V → ∀ y : ℝ, 0 < y → y < V →
      read (avg (P 0) (Q 0)) (j,z,y) = read (Z 0) (j,z,y))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ((P t).K 0 0+(Q t).K 0 0)/2 = (Z t).K 0 0 :=
  ShiftUnique.unique (average hp hq (same hp hq hv hm hf hb hs hn hm' hi)) hz
    hv hm hf hb hs hn hm' ha t ht .K (mem_closedBall_self hv.le) (mem_closedBall_self hv.le)
end
end GaussianComparison.Quant.FitFlow
