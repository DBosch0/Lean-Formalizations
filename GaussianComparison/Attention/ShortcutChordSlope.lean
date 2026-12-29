import GaussianComparison.Attention.ShortcutSphereProbe
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : Fin n → Example E} {u w z a b : E} {r T t l : ℝ} {i : Fin n}

theorem chord_curve {v p y q : ℝ} (hv : |v| ≤ 1/2)
    (ht : 10^11 ≤ T) (hl : |l| *T ≤ 0.01) (h₁ : T/40 ≤ t) (h₂ : t ≤ T)
    (hy : |y| ≤ 1) (hq : |q| = 1) (he : |p| = |l|) :
    T^2/40000-1 ≤ fieldCurve v (t+l*y) p y q := by
  have hs : |l| ≤ 1 := by nlinarith [abs_nonneg l]
  have hd : |l*y| ≤ |l| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy
  have h₃ : |t+l*y| ≤ 2*T := (abs_add_le _ _).trans (by
    rw [abs_of_nonneg (by linarith : 0 ≤ t)]; linarith)
  have hp : |(t+l*y)*p| ≤ 0.04 := by
    rw [abs_mul,he]
    linarith only [mul_le_mul_of_nonneg_right h₃ (abs_nonneg l),hl]
  have hi : T/50 ≤ |(t+l*y)*q+p*y| := by
    have hh := abs_sub_abs_le_abs_add ((t+l*y)*q) (p*y)
    rw [abs_mul,abs_mul,he,hq] at hh
    linarith only [hh,mul_le_of_le_one_right (abs_nonneg l) hy,hs,h₁,ht,
      le_abs_self (t+l*y),(abs_le.mp hd).1]
  have hb : |2*score 2 v ((t+l*y)*p)*y*q| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_mul,hq,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    have hh := (score_bounds hv ((t+l*y)*p)).1
    nlinarith only [mul_le_mul hh hy (abs_nonneg _) (by norm_num)]
  have hm := pow_le_pow_left₀ (by linarith) hi 2
  rw [sq_abs] at hm
  have hc := slope_near_zero hv hp
  unfold fieldCurve
  linarith only [(abs_le.mp hb).1,mul_le_mul hc hm (sq_nonneg _) (by linarith : 0 ≤ scoreD v ((t+l*y)*p))]

theorem chord_main (h : PairLift X u i a b) (hz : SphereProbe X u i z)
    (hb : boundedExample (X i)) (ht : 10^11 ≤ T) (hl : |l| *T ≤ 0.01)
    (h₁ : T/40 ≤ t) (h₂ : t ≤ T) :
    T^2/200000 ≤ pairCurve (X i) u (t • (a+b)+l • z) z := by
  have he : (X i).p+2 • u = deltaRow (X i) u := by unfold deltaRow Example.p; rw [two_smul]; abel
  have hd : ⟪deltaRow (X i) u,t • (a+b)+l • z⟫_ℝ = l := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hz.unit,deltaRow,
      inner_sub_left,inner_add_right,inner_add_right,h.xa,h.xb,h.ya,h.yb]
    ring
  rw [pairCurve,row_curve,row_curve,he,inner_neg_left,inner_neg_left,hd,hz.unit,
    inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,inner_add_right,inner_add_right,
    h.xa,h.xb,h.ya,h.yb,add_zero,zero_add,mul_one]
  have hi := chord_curve hb.1 ht hl h₁ h₂ hz.first (q := 1) (by norm_num) (p := l) rfl
  have hj := chord_curve hb.2.1 ht hl h₁ h₂ hz.second (q := -1) (by norm_num) (abs_neg l)
  have hh := pow_le_pow_left₀ (by norm_num) ht 2
  refine le_trans ?_ (mul_le_mul (show 0.2 ≤ (X i).k/2 by linarith [hb.2.2.1])
    (add_le_add hi hj) (by linarith) (by linarith [hb.2.2.1]))
  linarith

theorem chord_other (h : PairLift X u i a b) (hz : SphereProbe X u i z)
    (ht : 10^11 ≤ T) (hl : |l| *T ≤ 0.01) (h₁ : T/40 ≤ t) (h₂ : t ≤ T)
    (j : Fin n) (hj : j ≠ i) :
    pairFieldsSq (X j) u (t • (a+b)+l • z) ≤ 0.000000000001*T^2 := by
  have hs : |l| ≤ 1 := by nlinarith [abs_nonneg l]
  have hi (x : E) (ha : |⟪x,a⟫_ℝ| ≤ 0.0000001) (hb : |⟪x,b⟫_ℝ| ≤ 0.0000001)
      (hc : |⟪x,z⟫_ℝ| ≤ 0.0000001) : ⟪x,t • (a+b)+l • z⟫_ℝ^2 ≤ (0.0000003*T)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_add_right]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ t)]
    linarith only [mul_le_mul h₂ ((abs_add_le _ _).trans (add_le_add ha hb)) (abs_nonneg _)
      (by linarith : 0 ≤ T),mul_le_mul hs hc (abs_nonneg _) zero_le_one,ht]
  obtain ⟨ha,hb⟩ := h.cross j hj
  have hc := hz.cross j hj
  unfold pairFieldsSq
  linarith only [hi _ ha.1 hb.1 hc.1,hi _ ha.2 hb.2 hc.2,sq_nonneg T]


theorem chord_slope (hd : RoughDesign X u) (h : PairLift X u i a b)
    (hz : SphereProbe X u i z) (hr : 0 ≤ r)
    (ht : 10^11 ≤ T) (hl : |l| * T ≤ 0.01) (h₁ : T/40 ≤ t) (h₂ : t ≤ T) :
    stepCurve X r u (t • (a+b)+l • z) z ≤ -(T^2/(200000*n)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  let y := t • (a+b)+l • z
  let M := 16*(0.000000000001*T^2)+2
  have hm : 0 ≤ M := by unfold M; positivity
  have hi (j) (hj : j ∈ univ.erase i) :
      -(M*pairFieldsSq (X j) u z) ≤ pairCurve (X j) u y z := by
    obtain ⟨ha,hb,hc,hk⟩ := hd.bounded j
    apply (abs_le.mp ((pair_curve_bound (X j) u y z ha hb (abs_le.mpr ⟨by linarith,hk⟩)).trans
      (mul_le_mul_of_nonneg_right ?_ (by unfold pairFieldsSq; positivity)))).1
    unfold M y
    linarith only [chord_other h hz ht hl h₁ h₂ j (mem_erase.mp hj).1]
  have hh := sum_le_sum hi
  rw [sum_neg_distrib,← mul_sum] at hh
  have he : ∑ j ∈ univ.erase i, pairFieldsSq (X j) u z ≤ 200 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (fun j _ _ => by unfold pairFieldsSq; positivity)).trans ((hd.stack z).trans
        (by linarith [hz.small]))
  have hu := mul_le_mul_of_nonneg_left he hm
  change (1-2*r)*‖z‖^2 - 2*(n:ℝ)⁻¹*∑ j, pairCurve (X j) u y z ≤ _
  rw [← add_sum_erase _ _ (mem_univ i)]
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sub,← mul_assoc (n:ℝ) (2*_⁻¹),show (n:ℝ)*(2*(n:ℝ)⁻¹) = 2 by field_simp,
    show (n:ℝ)* -(T^2/(200000*n)) = -T^2/200000 by field_simp]
  have hj : T^2/200000 ≤ pairCurve (X i) u y z := chord_main h hz (hd.bounded i) ht hl h₁ h₂
  unfold M at hh hu
  linarith only [hh,hu,hj,hz.small,mul_nonneg hn.le (mul_nonneg hr (sq_nonneg ‖z‖)),
    pow_le_pow_left₀ (by norm_num) ht 2]

end
end GaussianComparison.Attention.Shortcut
