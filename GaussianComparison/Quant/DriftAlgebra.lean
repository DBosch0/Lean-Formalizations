import GaussianComparison.Quant.DiscEstimate

/-! Uniform product estimates. The error scale can depend on all the indices,
including the two radii. Multiplication never squares this scale. -/
namespace GaussianComparison.Quant.DriftAlgebra
open DiscEstimate
noncomputable section
variable {I : Type*} {δ : I → ℝ} {x y f g : I → ℂ}

def Control (δ : I → ℝ) (x y : I → ℂ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ i, ‖x i‖ ≤ C ∧ ‖y i‖ ≤ C ∧ ‖x i - y i‖ ≤ C*δ i

theorem Control.add (hx : Control δ x y) (hf : Control δ f g) :
    Control δ (fun i => x i + f i) (fun i => y i + g i) := by
  obtain ⟨C,hc,hm⟩ := hx
  obtain ⟨D,hd,hn⟩ := hf
  refine ⟨C+D,by positivity,fun i => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hm i
  obtain ⟨h4,h5,h6⟩ := hn i
  refine ⟨(norm_add_le _ _).trans (add_le_add h1 h4),
    (norm_add_le _ _).trans (add_le_add h2 h5),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h3 h6)

theorem Control.sub (hx : Control δ x y) (hf : Control δ f g) :
    Control δ (fun i => x i - f i) (fun i => y i - g i) := by
  obtain ⟨C,hc,hm⟩ := hx
  obtain ⟨D,hd,hn⟩ := hf
  refine ⟨C+D,by positivity,fun i => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hm i
  obtain ⟨h4,h5,h6⟩ := hn i
  refine ⟨(norm_sub_le _ _).trans (add_le_add h1 h4),
    (norm_sub_le _ _).trans (add_le_add h2 h5),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h3 h6)

theorem Control.mul (hx : Control δ x y) (hf : Control δ f g) :
    Control δ (fun i => x i * f i) (fun i => y i * g i) := by
  obtain ⟨C,hc,hm⟩ := hx
  obtain ⟨D,hd,hn⟩ := hf
  refine ⟨C*D+C*D,by positivity,fun i => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hm i
  obtain ⟨h4,h5,h6⟩ := hn i
  have hp : C*D ≤ C*D+C*D := le_add_of_nonneg_right (by positivity)
  rw [norm_mul,norm_mul]
  refine ⟨(mul_le_mul h1 h4 (norm_nonneg _) hc.le).trans hp,
    (mul_le_mul h2 h5 (norm_nonneg _) hc.le).trans hp,?_⟩
  rw [show x i*f i-y i*g i = x i*(f i-g i)+(x i-y i)*g i by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul h1 h6 (norm_nonneg _) hc.le)
    (mul_le_mul h3 h5 (norm_nonneg _) ((norm_nonneg _).trans h3))).trans_eq (by ring)

theorem Control.inv (hx : Control δ x y) {a : ℝ} (ha : 0 < a)
    (hl : ∀ i, a ≤ ‖x i‖ ∧ a ≤ ‖y i‖) :
    Control δ (fun i => (x i)⁻¹) (fun i => (y i)⁻¹) := by
  obtain ⟨C,hc,hm⟩ := hx
  refine ⟨a⁻¹+C/(a*a),by positivity,fun i => ?_⟩
  obtain ⟨h1,h2⟩ := hl i
  have hd := (hm i).2.2
  have hp : 0 ≤ δ i := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hd) hc
  have he : a⁻¹ ≤ a⁻¹+C/(a*a) := le_add_of_nonneg_right (by positivity)
  rw [norm_inv,norm_inv]
  refine ⟨(inv_anti₀ ha h1).trans ?_,?_,?_⟩
  · exact he
  · exact (inv_anti₀ ha h2).trans he
  have hx := norm_pos_iff.mp (ha.trans_le h1)
  have hy := norm_pos_iff.mp (ha.trans_le h2)
  rw [show (x i)⁻¹-(y i)⁻¹ = (y i-x i)/(x i*y i) by field_simp,
    norm_div,norm_mul,norm_sub_rev]
  exact (div_le_div₀ ((norm_nonneg _).trans hd) hd (by positivity)
    (mul_le_mul h1 h2 ha.le (ha.trans_le h1).le)).trans
    (by rw [mul_div_right_comm]; gcongr; exact le_add_of_nonneg_left (by positivity))


structure Slice (δ r R : I → ℝ) (u v M : ℝ) (f g : I → ℂ → ℂ) : Prop where
  pos : 0 < M
  spare : u < v
  radii : ∀ i, r i < R i ∧ R i ≤ u
  analytic : ∀ i z, z ∈ disc v → DifferentiableAt ℂ (f i) z ∧ DifferentiableAt ℂ (g i) z
  cap : ∀ i z, z ∈ disc v → ‖f i z‖ ≤ M ∧ ‖g i z‖ ≤ M
  gap : ∀ i z, z ∈ disc (R i) → ‖f i z - g i z‖ ≤ δ i*(R i-r i)

variable {r R : I → ℝ} {u v M : ℝ} {F G : I → ℂ → ℂ}

theorem Slice.tests (h : Slice δ r R u v M F G) {z w : I → ℂ}
    (hz : ∀ i, z i ∈ disc (r i)) (hw : ∀ i, w i ∈ disc (r i)) :
    Control δ (fun i => deriv (F i) (z i)) (fun i => deriv (G i) (z i)) ∧
    Control δ (fun i => dd (F i) (z i) (w i)) (fun i => dd (G i) (z i) (w i)) := by
  have hm : 0 < M/(v-u) := div_pos h.pos (sub_pos.mpr h.spare)
  let C := M/(v-u)+1
  have hc : 0 < C := by unfold C; positivity
  have h1 : M/(v-u) ≤ C := le_add_of_nonneg_right zero_le_one
  have h2 : 1 ≤ C := le_add_of_nonneg_left hm.le
  have he (i : I) :
      ‖deriv (F i) (z i) - deriv (G i) (z i)‖ ≤ C*δ i ∧
      ‖dd (F i) (z i) (w i) - dd (G i) (z i) (w i)‖ ≤ C*δ i := by
    obtain ⟨ha,hb⟩ := h.radii i
    have hh := both ha (f:=F i) (g:=G i)
      (fun x hx => (h.analytic i x (Metric.closedBall_subset_closedBall (hb.trans h.spare.le) hx)).1)
      (fun x hx => (h.analytic i x (Metric.closedBall_subset_closedBall (hb.trans h.spare.le) hx)).2)
      (h.gap i) (hz i) (hw i)
    rw [mul_div_cancel_right₀ _ (sub_pos.mpr ha).ne'] at hh
    have ht := le_mul_of_one_le_left ((norm_nonneg _).trans hh.1) h2
    exact ⟨hh.1.trans ht,hh.2.trans ht⟩
  have hs (i) : disc (r i) ⊆ disc u :=
    Metric.closedBall_subset_closedBall ((h.radii i).1.le.trans (h.radii i).2)
  refine ⟨⟨C,hc,fun i => ⟨?_,?_,(he i).1⟩⟩,⟨C,hc,fun i => ⟨?_,?_,(he i).2⟩⟩⟩
  · exact (derivative h.spare (fun x hx => (h.analytic i x hx).1)
      (fun x hx => (h.cap i x hx).1) (hs i (hz i))).trans h1
  · exact (derivative h.spare (fun x hx => (h.analytic i x hx).2)
      (fun x hx => (h.cap i x hx).2) (hs i (hz i))).trans h1
  · exact (divided h.spare (fun x hx => (h.analytic i x hx).1)
      (fun x hx => (h.cap i x hx).1) (hs i (hz i)) (hs i (hw i))).trans h1
  exact (divided h.spare (fun x hx => (h.analytic i x hx).2)
    (fun x hx => (h.cap i x hx).2) (hs i (hz i)) (hs i (hw i))).trans h1
end
end GaussianComparison.Quant.DriftAlgebra
