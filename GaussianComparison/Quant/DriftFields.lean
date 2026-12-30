import GaussianComparison.Quant.DriftAlgebra
import GaussianComparison.Quant.CutoffMoments

namespace GaussianComparison.Quant.DriftFields
open DiscEstimate DriftAlgebra
open scoped NNReal
noncomputable section

structure State where
  R : ℂ → ℂ
  J : ℂ → ℂ
  L : ℂ → ℂ
  B : ℂ
  K : ℂ → ℂ → ℂ

def cov (X : State) (s z y : ℂ) := (dd X.L z y - X.B)*s⁻¹
def variance (X : State) (s : ℂ) := cov X s 0 0
def gamma (X : State) (s A b z y : ℂ) :=
  A - b*(cov X s z 0 + cov X s y 0) + cov X s z y

def op (D b z : ℂ) (f : ℂ → ℂ) := D*(deriv f z - b*dd f z 0)
def drift (X : State) (s A b : ℂ) : State where
  R z := X.R z + (X.R z)⁻¹*deriv X.R z
  J z := X.J z + (X.R z)⁻¹*deriv X.J z
  L z := s*(X.R z)⁻¹*gamma X s A b z z
  B := s*A
  K z y := op (X.R z)⁻¹ b z (fun w => X.K w y) + op (X.R y)⁻¹ b y (X.K z) -
    s*(X.R z)⁻¹*(X.R y)⁻¹*dd X.J z y*gamma X s A b z y

variable {I : Type*} {δ r R : I → ℝ} {u v M a : ℝ} {X Y : I → State}
    {s : I → ℂ}

structure Bounds (δ r R : I → ℝ) (u v M a : ℝ) (X Y : I → State) (s : I → ℂ) : Prop where
  nonneg : ∀ i, 0 ≤ r i
  positive : 0 < a
  Rs : Slice δ r R u v M (fun i => (X i).R) (fun i => (Y i).R)
  Js : Slice δ r R u v M (fun i => (X i).J) (fun i => (Y i).J)
  Ls : Slice δ r R u v M (fun i => (X i).L) (fun i => (Y i).L)
  Bs : Control δ (fun i => (X i).B) (fun i => (Y i).B)
  left : ∀ y : I → ℂ, (∀ i, y i ∈ disc (r i)) →
    Slice δ r R u v M (fun i z => (X i).K z (y i)) (fun i z => (Y i).K z (y i))
  right : ∀ z : I → ℂ, (∀ i, z i ∈ disc (r i)) →
    Slice δ r R u v M (fun i => (X i).K (z i)) (fun i => (Y i).K (z i))
  lower : ∀ i z, z ∈ disc (r i) → a ≤ ‖(X i).R z‖ ∧ a ≤ ‖(Y i).R z‖
  scale : Control δ s s
  away : ∀ i, a ≤ ‖s i‖

theorem value {f g : I → ℂ → ℂ} (h : Slice δ r R u v M f g)
    (hr : ∀ i, 0 ≤ r i) {z : I → ℂ} (hz : ∀ i, z i ∈ disc (r i)) :
    Control δ (fun i => f i (z i)) (fun i => g i (z i)) := by
  refine ⟨M+|u|,add_pos_of_pos_of_nonneg h.pos (abs_nonneg _),fun i => ?_⟩
  obtain ⟨ha,hb⟩ := h.radii i
  have he := h.gap i _ (Metric.closedBall_subset_closedBall ha.le (hz i))
  have hp := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans he) (sub_pos.mpr ha)
  obtain ⟨h1,h2⟩ := h.cap i _ (Metric.closedBall_subset_closedBall
    (ha.le.trans (hb.trans h.spare.le)) (hz i))
  have hm : M ≤ M+|u| := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨h1.trans hm,h2.trans hm,he.trans ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [h.pos,hr i,le_abs_self u]) hp

variable (h : Bounds δ r R u v M a X Y s)
include h
theorem covariance {z y : I → ℂ} (hz : ∀ i, z i ∈ disc (r i)) (hy : ∀ i, y i ∈ disc (r i)) :
    Control δ (fun i => cov (X i) (s i) (z i) (y i))
      (fun i => cov (Y i) (s i) (z i) (y i)) :=
  ((h.Ls.tests hz hy).2.sub h.Bs).mul
    (h.scale.inv h.positive (fun i => ⟨h.away i,h.away i⟩))

theorem zero : ∀ i, (0:ℂ) ∈ disc (r i) :=
  fun i => Metric.mem_closedBall_self (h.nonneg i)

theorem innovation {A A' b b' : I → ℂ} (ha : Control δ A A') (hb : Control δ b b')
    {z y : I → ℂ} (hz : ∀ i, z i ∈ disc (r i)) (hy : ∀ i, y i ∈ disc (r i)) :
    Control δ (fun i => gamma (X i) (s i) (A i) (b i) (z i) (y i))
      (fun i => gamma (Y i) (s i) (A' i) (b' i) (z i) (y i)) :=
  (ha.sub (hb.mul ((covariance h hz (zero h)).add (covariance h hy (zero h))))).add
    (covariance h hz hy)
theorem estimate {A A' b b' : I → ℂ} (ha : Control δ A A') (hb : Control δ b b')
    {z y : I → ℂ} (hz : ∀ i, z i ∈ disc (r i)) (hy : ∀ i, y i ∈ disc (r i)) :
    let F := fun i => drift (X i) (s i) (A i) (b i)
    let G := fun i => drift (Y i) (s i) (A' i) (b' i)
    Control δ (fun i => (F i).R (z i)) (fun i => (G i).R (z i)) ∧
    Control δ (fun i => (F i).J (z i)) (fun i => (G i).J (z i)) ∧
    Control δ (fun i => (F i).L (z i)) (fun i => (G i).L (z i)) ∧
    Control δ (fun i => (F i).B) (fun i => (G i).B) ∧
    Control δ (fun i => (F i).K (z i) (y i)) (fun i => (G i).K (z i) (y i)) := by
  have hr := value h.Rs h.nonneg hz
  have hd := hr.inv h.positive (fun i => h.lower i _ (hz i))
  have he := (value h.Rs h.nonneg hy).inv h.positive (fun i => h.lower i _ (hy i))
  have hj := h.Js.tests hz hy
  have hl := (h.left y hy).tests hz (zero h)
  have hk := (h.right z hz).tests hy (zero h)
  exact ⟨hr.add (hd.mul (h.Rs.tests hz hz).1),
    (value h.Js h.nonneg hz).add (hd.mul hj.1),
    (h.scale.mul hd).mul (innovation h ha hb hz hz),h.scale.mul ha,
    ((hd.mul (hl.1.sub (hb.mul hl.2))).add (he.mul (hk.1.sub (hb.mul hk.2)))).sub
      ((((h.scale.mul hd).mul he).mul hj.2).mul (innovation h ha hb hz hy))⟩

theorem scalar {x y : I → ℝ≥0} (hx : ∀ i, variance (X i) (s i) = (x i : ℝ))
    (hy : ∀ i, variance (Y i) (s i) = (y i : ℝ)) {k : ℝ≥0} (hk : 0 < k) (hk' : k ≤ 1)
    (hl : ∀ i, k ≤ x i ∧ k ≤ y i) {f : ℝ → ℝ} {B : ℝ}
    (hm : Measurable f) (hf : ∀ t, |f t| ≤ B) :
    Control δ (fun i => CutoffMoments.A f (x i)) (fun i => CutoffMoments.A f (y i)) ∧
    Control δ (fun i => CutoffMoments.slope f (x i)) (fun i => CutoffMoments.slope f (y i)) := by
  have hv : Control δ (fun i => ((x i : ℝ):ℂ)) (fun i => ((y i : ℝ):ℂ)) := by
    simp_rw [← hx,← hy]
    exact covariance h (zero h) (zero h)
  obtain ⟨C,hc,he⟩ := hv
  have hp : (0:ℝ) < k := hk
  have hi (i) : |(x i:ℝ)-y i| ≤ C*δ i := by
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using (he i).2.2
  have hn (i) := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hi i)) hc
  have hq (q : ℝ≥0) : |CutoffMoments.A f q| ≤ B^2 := by
    have h1 (t : ℝ) : ‖f t ^ 2‖ ≤ B^2 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf _) _
    rw [← Real.norm_eq_abs]
    exact (MeasureTheory.norm_integral_le_of_norm_le (MeasureTheory.integrable_const (B^2))
      (Filter.Eventually.of_forall h1)).trans_eq (by simp)
  have h1 (i) := CutoffMoments.regular hk hk' (hl i).2 (hl i).1 hm hf
  have h2 (i) := CutoffMoments.regular hk hk' (hl i).1 (hl i).2 hm hf
  refine ⟨⟨B^2+5*B^2/k*C+1,by positivity,fun i => ?_⟩,
    ⟨2*(B^2+1)/k+7*(B^2+1)/(k:ℝ)^2*C,by positivity,fun i => ?_⟩⟩
  · simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h3 : B^2 ≤ B^2+5*B^2/k*C+1 := by
      linarith [show 0 ≤ 5*B^2/k*C by positivity]
    refine ⟨(hq _).trans h3,(hq _).trans h3,(h1 i).1.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (hi i) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg B]) (hn i)
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine ⟨(h2 i).2.1.trans (le_add_of_nonneg_right (by positivity)),
    (h1 i).2.1.trans (le_add_of_nonneg_right (by positivity)),(h1 i).2.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (hi i) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (hn i)
end
end GaussianComparison.Quant.DriftFields
