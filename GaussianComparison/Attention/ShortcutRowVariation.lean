import GaussianComparison.Attention.ShortcutTraceVariance

namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {X : Fin n → Example E} {B C : ℝ} {u v w : E}

def rowDistance (x y : E × E) := √(‖x.1-y.1‖^2+‖x.2-y.2‖^2)

omit [InnerProductSpace ℝ E] in
theorem row_distance_bounds (x y : E × E) :
    ‖x.1-y.1‖ ≤ rowDistance x y ∧ ‖x.2-y.2‖ ≤ rowDistance x y := by
  constructor <;> apply le_sqrt_of_sq_le <;> linarith [sq_nonneg ‖x.1-y.1‖,sq_nonneg ‖x.2-y.2‖]

theorem gram_variation {x y : E × E} {d : ℝ} (hd : 1 ≤ d)
    (hx : gramWeight d x ≤ 1) (hy : gramWeight d y ≤ 1) :
    |gramWeight d x-gramWeight d y| ≤ 2*rowDistance x y := by
  have hp : 0 < d := by linarith
  let f := fun z : E × E => (1/2:ℝ) • z.1-(1/2:ℝ) • z.2
  have h (z : E × E) (hz : gramWeight d z ≤ 1) : ‖f z‖ ≤ d := by
    have hi : ‖f z‖^2/d ≤ 1 := hz
    rw [div_le_iff₀ hp] at hi
    nlinarith
  have hi : |‖f x‖-‖f y‖| ≤ rowDistance x y := by
    apply (abs_norm_sub_norm_le _ _).trans
    rw [show f x-f y = (1/2:ℝ) • ((x.1-y.1)-(x.2-y.2)) by unfold f; module,
      norm_smul,Real.norm_of_nonneg (by norm_num)]
    obtain ⟨h1,h2⟩ := row_distance_bounds x y
    linarith only [norm_sub_le (x.1-y.1) (x.2-y.2),h1,h2]
  change |‖f x‖^2/d-‖f y‖^2/d| ≤ _
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  linarith only [mul_le_mul (add_le_add (h x hx) (h y hy)) hi (abs_nonneg _) (by positivity)]

theorem logit_variation {a b c d F G D : ℝ} (ha : |a| ≤ F) (hb : |b| ≤ F)
    (hc : |c| ≤ G) (he : |a-c| ≤ D) (hf : |b-d| ≤ D) :
    |a*(a-b)-c*(c-d)| ≤ 2*(F+G)*D := by
  have hp := (abs_nonneg _).trans ha
  have hg := (abs_nonneg _).trans hc
  have hd := (abs_nonneg _).trans he
  rw [show a*(a-b)-c*(c-d) = (a-c)*(a-b)+c*((a-c)-(b-d)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul he ((abs_sub a b).trans (add_le_add ha hb)) (abs_nonneg _) hd,
    mul_le_mul hc ((abs_sub _ _).trans (add_le_add he hf)) (abs_nonneg _) hg]

theorem score_row_variation {a b c d t s k l F G T U D : ℝ}
    (ha : |a-b| ≤ 2*(F+G)*D) (hb : |a| ≤ 2*F^2) (hc : |c-d| ≤ 2*(T+U)*D)
    (ht : t = deviationAt c) (hs : s = deviationAt d)
    (hk : |k| ≤ 1) (hl : |l| ≤ 1) (he : |k-l| ≤ 2*D)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hD : 0 ≤ D) :
    |k*t*a-l*s*b| ≤ (2*(1+T+U)*F^2+F+G)*D := by
  have hi : |t-s| ≤ (T+U)*D := by
    rw [ht,hs,deviationAt,deviationAt,show 0.7*(sigmoid c-1/2)+0.03-
      (0.7*(sigmoid d-1/2)+0.03) = 0.7*(sigmoid c-sigmoid d) by ring,abs_mul,
      abs_of_pos (by norm_num)]
    linarith only [edge_sigmoid c d,hc,show 0 ≤ (T+U)*D by positivity]
  have hj : |k*t-l*s| ≤ (1+T+U)*D := by
    rw [show k*t-l*s = (k-l)*s+k*(t-s) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul he (hs.symm ▸ deviation_bound d : |s| ≤ 1/2)
      (abs_nonneg _) (by positivity),mul_le_mul hk hi (abs_nonneg _) zero_le_one]
  rw [show k*t*a-l*s*b = (k*t-l*s)*a+l*s*(a-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul]
  have hh := mul_le_mul hl (hs.symm ▸ deviation_bound d : |s| ≤ 1/2) (abs_nonneg _) zero_le_one
  linarith only [mul_le_mul hj hb (abs_nonneg _) (by positivity),
    mul_le_mul hh ha (abs_nonneg _) (by norm_num)]


def variationCost (F G T U : ℝ) := 2*(1+T+U)*F^2+F+G

theorem variation_sq {F G T U : ℝ} (hf : 0 ≤ F) (ht : 0 ≤ T) (hu : 0 ≤ U) :
    variationCost F G T U ^2 ≤ 200*(1+F^6+G^2+T^6+U^6) := by
  have h (a : ℝ) (ha : 0 ≤ a) : (a*F^2)^2 ≤ a^6+F^6 := by
    rw [mul_pow,← pow_mul,show 2*2=(4:ℕ) by decide]
    rcases le_total a F with h|h
    · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) (pow_nonneg hf 4),
        pow_nonneg ha 6]
    · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf h 4) (sq_nonneg a),
        pow_nonneg hf 6]
  have h1 : F^2 ≤ 1+F^6 := by
    rcases le_total F 1 with h|h
    · linarith [pow_le_pow_left₀ hf h 2,pow_nonneg hf 6]
    · linarith [pow_le_pow_right₀ h (by decide : 2 ≤ (6:ℕ))]
  have hh (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  unfold variationCost
  linarith only [h 1 zero_le_one,h T ht,h U hu,h1,
    hh (2*(1+T+U)*F^2) (F+G),hh F G,hh (F^2) (T*F^2+U*F^2),hh (T*F^2) (U*F^2),
    pow_nonneg ht 6,pow_nonneg hu 6,pow_nonneg hf 6,sq_nonneg G]

theorem input_bounds (v u w : E) (d : ℝ) (x : E × E) :
    let F := fieldSize (gaussianExample v d x) u w
    |(inputs u w x).1| ≤ F ∧ |(inputs u w x).2| ≤ F := by
  have hi := field_control (gaussianExample v d x) u
  have h1 := (hi.1 w).1
  have h2 := (hi.2 w).1
  rw [inner_add_left] at h1
  rw [inner_sub_left] at h2
  simp only [inputs,field,innerSL_apply_apply,real_inner_smul_left,sub_eq_add_neg,
    gaussianExample,real_inner_comm w x.1,real_inner_comm w x.2] at h1 h2 ⊢
  exact ⟨h1,h2⟩

theorem inputs_diff (u : E) (hw : ‖w‖ = 1) (x y : E × E) :
    |(inputs u w x).1-(inputs u w y).1| ≤ rowDistance x y ∧
    |(inputs u w x).2-(inputs u w y).2| ≤ rowDistance x y := by
  have h (a b : E) (hi : ‖a-b‖ ≤ rowDistance x y) :
      |field w a-field w b| ≤ rowDistance x y := by
    rw [← map_sub,field,innerSL_apply_apply]
    apply (abs_real_inner_le_norm _ _).trans
    rw [norm_smul,hw,Real.norm_of_nonneg (by norm_num)]
    linarith only [hi,norm_nonneg (a-b)]
  simp only [inputs,add_sub_add_right_eq_sub]
  exact ⟨h _ _ (row_distance_bounds x y).1,h _ _ (row_distance_bounds x y).2⟩


def pairControl (z : FieldPair) (F : ℝ) := |z.1| ≤ F ∧ |z.2| ≤ F

theorem pair_logit_control {z w : FieldPair} {F G D : ℝ}
    (h : pairControl z F) (g : pairControl w G) (hd : pairControl (z-w) D) :
    |teacherLogit z-teacherLogit w| ≤ 2*(F+G)*D ∧ |teacherLogit z| ≤ 2*F^2 := by
  refine ⟨logit_variation h.1 h.2 g.1 hd.1 hd.2,?_⟩
  rw [teacherLogit,abs_mul]
  linarith only [mul_le_mul h.1 ((abs_sub _ _).trans (add_le_add h.1 h.2))
    (abs_nonneg _) ((abs_nonneg _).trans h.1)]

def testPairCost (k : ℝ) (z a : FieldPair) :=
  k*teacherField z*teacherLogit a + k*teacherField z.swap*teacherLogit a.swap

theorem test_pair_change {z t a b : FieldPair} {F G T U D k l : ℝ}
    (ha : pairControl a F) (hb : pairControl b G) (hz : pairControl z T)
    (ht : pairControl t U) (he : pairControl (a-b) D) (hh : pairControl (z-t) D)
    (hk : |k| ≤ 1) (hl : |l| ≤ 1) (hd : |k-l| ≤ 2*D) :
    |testPairCost k z a-testPairCost l t b| ≤ 2*variationCost F G T U*D := by
  have hi {z t a b : FieldPair} (ha : pairControl a F) (hb : pairControl b G)
      (hz : pairControl z T) (ht : pairControl t U) (he : pairControl (a-b) D)
      (hh : pairControl (z-t) D) :
      |k*teacherField z*teacherLogit a-l*teacherField t*teacherLogit b| ≤
        variationCost F G T U*D :=
    score_row_variation (pair_logit_control ha hb he).1 (pair_logit_control ha hb he).2
      (pair_logit_control hz ht hh).1 rfl rfl hk hl hd
      ((abs_nonneg _).trans hz.1) ((abs_nonneg _).trans ht.1) ((abs_nonneg _).trans he.1)
  have hs {z : FieldPair} {R : ℝ} (h : pairControl z R) : pairControl z.swap R := ⟨h.2,h.1⟩
  have hj := hi (hs ha) (hs hb) (hs hz) (hs ht) (hs he) (hs hh)
  rw [testPairCost,testPairCost,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  linarith only [hi ha hb hz ht he hh,hj]

end
end GaussianComparison.Attention.Shortcut
