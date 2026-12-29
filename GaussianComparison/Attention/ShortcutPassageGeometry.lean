import GaussianComparison.Attention.ShortcutHorizon

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d K t : ℕ}
  {X : Fin n → Example E} {u v h x y : E} {r C m c ε p l L : ℝ}

def exitFactor (B c : ℝ) := 40 + B + 1000*B/c

def exitTolerance (B c : ℝ) := 0.001/(B*exitFactor B c)

theorem exit_constants {B : ℝ} (hb : 1 ≤ B) (hc : 0 < c) :
    B ≤ exitFactor B c ∧ 1 ≤ exitFactor B c ∧ 0 < exitTolerance B c ∧
    exitTolerance B c ≤ 0.001 ∧ exitTolerance B c*B*exitFactor B c = 0.001 := by
  have hp : 0 < B := by linarith
  have hd : B ≤ exitFactor B c := by unfold exitFactor; linarith [show 0 < 1000*B/c by positivity]
  have ht := hb.trans hd
  have hh := zero_lt_one.trans_le ht
  refine ⟨hd,ht,?_,?_,?_⟩ <;> unfold exitTolerance
  · positivity
  · exact div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le hb ht)
  · field_simp

theorem scalar_passage {a b q W B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ W)
    (hc : 0 < c) (hB : 1 ≤ B) (hq : 0.04*c*a ≤ q)
    (h1 : q ≤ W+B*b+exitTolerance B c*(a+b))
    (h2 : 0.06*b ≤ W+2*B*exitTolerance B c*(a+b)) :
    a+b ≤ exitFactor B c*W := by
  let D := exitFactor B c
  let e := exitTolerance B c
  have hp := zero_lt_one.trans_le hB
  obtain ⟨_,ht,he,_,heq⟩ := exit_constants hB hc
  have hs : 0 ≤ a+b := by positivity
  have hd : 0 < D := zero_lt_one.trans_le ht
  have hi : e ≤ e*B := le_mul_of_one_le_right he.le hB
  have h3 : q ≤ B*(W+b+e*(a+b)) := by
    unfold e
    linarith only [h1,mul_le_mul_of_nonneg_right hB hw,mul_le_mul_of_nonneg_right hi hs]
  have h4 : b ≤ 17*(W+2*B*e*(a+b)) := by
    unfold e
    linarith only [h2,hb]
  have h5 : a ≤ (450*B/c)*(W+2*B*e*(a+b)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [hq,h3,mul_le_mul_of_nonneg_left h4 hp.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi hs) hp.le,show 0 ≤ B*B*e*(a+b) by positivity]
  have h6 : 2*(a+b) ≤ D*(W+2*B*e*(a+b)) := by
    have hD : 2*(450*B/c)+34 ≤ D := by
      unfold D exitFactor
      field_simp
      linarith [mul_pos hp hc]
    linarith only [h4,h5,mul_le_mul_of_nonneg_right hD
      (show 0 ≤ W+2*B*e*(a+b) by positivity)]
  change e*B*D = _ at heq
  change _ ≤ D*W
  linarith only [h6,congrArg (fun z => z*(a+b)) heq,hs]

omit [InnerProductSpace ℝ E] in
theorem residual_triangle {a b z : E} : ‖a-b‖ ≤ ‖a-z‖ + ‖z-b‖ := by
  simpa only [dist_eq_norm] using dist_triangle a z b

theorem close_ranking {z : E} {q : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (ha : 0.05 ≤ ⟪u,x⟫_ℝ) (hb : |⟪v,x⟫_ℝ| ≤ 0.001)
    (hc : ‖z-q • x‖ ≤ 0.005*‖z‖) :
    0.03*‖z‖ ≤ |⟪u,z⟫_ℝ|-|⟪v,z⟫_ℝ| := by
  have hi := abs_real_inner_le_norm u (z-q • x)
  have hj := abs_real_inner_le_norm v (z-q • x)
  rw [hu,one_mul,inner_sub_right,real_inner_smul_right] at hi
  rw [hv,one_mul,inner_sub_right,real_inner_smul_right] at hj
  have ht := abs_sub_abs_le_abs_sub (q*⟪u,x⟫_ℝ) ⟪u,z⟫_ℝ
  rw [abs_sub_comm,abs_mul] at ht
  have hh := abs_sub_abs_le_abs_sub ⟪v,z⟫_ℝ (q*⟪v,x⟫_ℝ)
  rw [abs_mul] at hh
  have hn := norm_sub_norm_le z (q • x)
  rw [norm_smul,Real.norm_eq_abs,hx,mul_one] at hn
  linarith only [ht,hh,hn,hi,hj,hc,norm_nonneg z,
    mul_le_mul_of_nonneg_left (ha.trans (le_abs_self _)) (abs_nonneg q),
    mul_le_mul_of_nonneg_left hb (abs_nonneg q)]


structure PassageShape (z x y w : E) (q a b B c : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  x1 : ‖x‖ = 1
  y1 : ‖y‖ = 1
  xy : |⟪x,y⟫_ℝ| ≤ exitTolerance B c
  lower : 0.04*c*a ≤ q
  upper : q ≤ B*a
  size : ‖w‖ ≤ B*b
  proj : 0.06*b ≤ ⟪y,w⟫_ℝ
  err : ‖z-(q • x+w)‖ ≤ exitTolerance B c*(a+b)

variable {z w : E} {q a b B : ℝ}

theorem PassageShape.covers (h : PassageShape z x y w q a b B c) (hB : 1 ≤ B) (hc : 0 < c) :
    a+b ≤ exitFactor B c*‖z‖ := by
  have ha := h.a0
  have hb := h.b0
  have hq := (show 0 ≤ 0.04*c*a by positivity).trans h.lower
  apply scalar_passage ha hb (norm_nonneg _) hc hB h.lower
  · have hi := norm_sub_norm_le (q • x) (-w)
    rw [sub_neg_eq_add,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hq,h.x1] at hi
    have hj := norm_sub_norm_le (q • x+w) z
    rw [norm_sub_rev] at hj
    linarith only [hi,hj,h.err,h.size]
  · have hi := abs_real_inner_le_norm y (z-(q • x+w))
    have hj := abs_real_inner_le_norm y z
    rw [h.y1,one_mul,inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_comm x y] at hi
    rw [h.y1,one_mul] at hj
    have ht := (abs_nonneg _).trans h.xy
    have hh := mul_le_mul h.upper h.xy (abs_nonneg _) (hq.trans h.upper)
    linarith only [(abs_le.mp hi).1,h.err,(abs_le.mp hj).2,h.proj,hh,
      mul_le_mul_of_nonneg_left (neg_le_abs ⟪x,y⟫_ℝ) hq,
      mul_le_mul_of_nonneg_right hB (mul_nonneg ht (add_nonneg ha hb)),
      mul_nonneg (mul_nonneg (zero_le_one.trans hB) ht) hb]

theorem PassageShape.accuracy (h : PassageShape z x y w q a b B c) (hB : 1 ≤ B) (hc : 0 < c) :
    B*(exitTolerance B c*(a+b)) ≤ 0.001*‖z‖ := by
  obtain ⟨_,_,he,_,heq⟩ := exit_constants hB hc
  linarith only [mul_le_mul_of_nonneg_left (h.covers hB hc)
    (mul_nonneg (zero_le_one.trans hB) he.le),congrArg (fun t => t*‖z‖) heq]


theorem PassageShape.ranking (h : PassageShape z x y w q a b B c) (hB : 1 ≤ B) (hc : 0 < c)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : 0.05 ≤ ⟪v,x⟫_ℝ) (hy : 0.05 ≤ ⟪u,y⟫_ℝ)
    (hux : |⟪u,x⟫_ℝ| ≤ 0.001) (hvy : |⟪v,y⟫_ℝ| ≤ 0.001) :
    (b ≤ exitTolerance B c*(a+b) → 0.03*‖z‖ ≤ |⟪v,z⟫_ℝ|-|⟪u,z⟫_ℝ|) ∧
    (a ≤ exitTolerance B c*(a+b) → ‖w-along y w‖ ≤ exitTolerance B c*(a+b) →
       0.03*‖z‖ ≤ |⟪u,z⟫_ℝ|-|⟪v,z⟫_ℝ|) := by
  have hi := h.accuracy hB hc
  have hh := (norm_nonneg _).trans h.err
  have ht := mul_le_mul_of_nonneg_right hB hh
  have hp := zero_le_one.trans hB
  constructor
  · intro hb
    apply close_ranking (q := q) hv hu h.x1 hx hux
    have he := residual_triangle (a := z) (z := q • x+w) (b := q • x)
    rw [add_sub_cancel_left] at he
    linarith only [he,h.err,h.size,hi,ht,norm_nonneg z,mul_le_mul_of_nonneg_left hb hp]
  · intro ha hw
    apply close_ranking (q := ⟪y,w⟫_ℝ) hu hv h.y1 hy hvy
    have he := residual_triangle (a := z) (z := q • x+w) (b := along y w)
    rw [add_sub_assoc] at he
    have hj := norm_add_le (q • x) (w-along y w)
    have ha' := h.a0
    have hq := (show 0 ≤ 0.04*c*a by positivity).trans h.lower
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq,h.x1] at hj
    change ‖z-along y w‖ ≤ _
    linarith only [he,h.err,h.upper,hj,hw,hi,ht,norm_nonneg z,mul_le_mul_of_nonneg_left ha hp]

end
end GaussianComparison.Attention.Shortcut
