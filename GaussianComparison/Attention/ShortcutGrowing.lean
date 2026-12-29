import GaussianComparison.Attention.ShortcutOrder

/-! Paper VII, Theorem 3.2. Uniform comparisons for schedules on one reused sample. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- y is the teacher coordinate oriented to be positive at the start.
P is just the teacher coordinate of the cubic term. -/
structure Growing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  M : E → Bool → E
  P : E → Bool → ℝ
  y : E →ₗ[ℝ] ℝ
  m : E →ₗ[ℝ] ℝ
  C : ℝ
  K : ℝ
  lower : 0.95 ≤ C
  upper : C ≤ 1.39
  gain : 0 < K
  ynorm : ∀ x, |y x| ≤ ‖x‖
  growth : ∀ x b, ‖M x b‖ ≤ 1.39*‖x‖
  stable : ∀ x z b, ‖M x b - M z b‖ ≤ 1.39*‖x-z‖
  teacher : ∀ x b, y (M x b) = C*y x
  position : ∀ x b, 0.95*|m x| ≤ |m (M x b)|
  commute : ∀ x, M (M x false) true = M (M x true) false
  swap : ∀ x, K * y x * (m x)^2 ≤
    (C*P x false + P (M x false) true) - (C*P x true + P (M x true) false)

variable (G : Growing E)

def track (z : E × ℝ) (b : Bool) := (G.M z.1 b,G.C*z.2 + G.P z.1 b)

theorem track_first (s : List Bool) (z : E × ℝ) :
    (s.foldl (track G) z).1 = s.foldl G.M z.1 := by
  induction s generalizing z with
  | nil => rfl
  | cons b s ih => exact ih (track G z b)

theorem track_suffix (s : List Bool) (x : E) (u v : ℝ) :
    (s.foldl (track G) (x,u)).2 - (s.foldl (track G) (x,v)).2 =
      G.C^s.length*(u-v) := by
  induction s generalizing x u v with
  | nil => simp
  | cons b s ih =>
    simp only [List.foldl_cons,track,List.length_cons,pow_succ]
    rw [ih]
    ring

theorem track_prefix (s : List Bool) (x : E) (hy : 0 ≤ G.y x) :
    0.95^s.length*G.y x ≤ G.y (s.foldl G.M x) ∧
    0.95^s.length*|G.m x| ≤ |G.m (s.foldl G.M x)| := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,pow_succ,G.teacher]
    constructor
    · rw [mul_right_comm,mul_comm _ (0.95:ℝ)]
      exact mul_le_mul G.lower ih.1 (by positivity) (by linarith [G.lower])
    · rw [mul_right_comm,mul_comm _ (0.95:ℝ)]
      exact (mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0:ℝ) ≤ 0.95)).trans (G.position _ _)

theorem track_gain (l r : List Bool) (x : E) (hy : 0 ≤ G.y x) :
    G.K * G.y x * (G.m x)^2 * 0.95^(3*(l.length+2+r.length)) ≤
      ((l ++ false :: true :: r).foldl (track G) (x,0)).2 -
      ((l ++ true :: false :: r).foldl (track G) (x,0)).2 := by
  let z := l.foldl (track G) (x,0)
  have h := track_prefix G l x hy
  rw [← show z.1 = _ from track_first G l (x,0)] at h
  have hk := G.gain
  have hc : 0 < G.C := by linarith [G.lower]
  have hh : 0 ≤ G.y z.1 := le_trans (by positivity) h.1
  have hem : (0.95^l.length*|G.m x|)^2 ≤ (G.m z.1)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h.2 2
  have hswap := (mul_le_mul (mul_le_mul_of_nonneg_left h.1 hk.le) hem
    (sq_nonneg _) (by positivity)).trans (G.swap z.1)
  simp only [List.foldl_append,List.foldl_cons]
  change _ ≤ (r.foldl (track G) (track G (track G z false) true)).2 -
    (r.foldl (track G) (track G (track G z true) false)).2
  simp only [track,G.commute]
  rw [track_suffix]
  calc
    _ ≤ G.K * G.y x * (G.m x)^2 * 0.95^(3*l.length+r.length) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    _ = 0.95^r.length * (G.K * (0.95^l.length*G.y x) * (0.95^l.length*|G.m x|)^2) := by
      rw [pow_add,mul_comm 3,pow_mul,mul_pow,sq_abs]
      ring
    _ ≤ G.C^r.length * (G.K * (0.95^l.length*G.y x) * (0.95^l.length*|G.m x|)^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) G.lower _) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith


/-- A single pair of maps is tested throughout the ball. No independence between steps. -/
structure LocalControl (D : E → Bool → E) (δ J R : ℝ) : Prop where
  nonneg : 0 ≤ δ
  constant : 0 ≤ J
  size : ∀ x b, ‖x‖ ≤ R → ‖D x b‖ ≤ 1.4*‖x‖
  first : ∀ x b, ‖x‖ ≤ R → ‖D x b - G.M x b‖ ≤ J*(δ*‖x‖ + ‖x‖^3)
  third : ∀ x z b r, ‖x‖ ≤ r → ‖z‖ ≤ r → r ≤ R →
    |G.y (D x b) - G.C*G.y x - G.P z b| ≤ J*(δ*r + r^5 + r^2*‖x-z‖)

def cost (J : ℝ) := 100*J*(1+2*J)

structure Tracks (J δ r : ℝ) (x : E) (z : E × ℝ) : Prop where
  actual : ‖x‖ ≤ r
  reference : ‖z.1‖ ≤ r
  first : ‖x-z.1‖ ≤ 2*J*r^3
  third : |G.y x - G.y z.1 - z.2| ≤ cost J*(δ*r + r^5)

variable {G} {D : E → Bool → E} {δ J R : ℝ}

theorem tracks_step (h : LocalControl G D δ J R) (b : Bool)
    {x : E} {z : E × ℝ} {r : ℝ} (hr : r ≤ R) (hd : δ ≤ r^2)
    (t : Tracks G J δ r x z) : Tracks G J δ (1.4*r) (D x b) (track G z b) := by
  have hj := h.constant
  have hδ := h.nonneg
  have h0 := (norm_nonneg x).trans t.actual
  have hx := t.actual.trans hr
  constructor
  · exact (h.size x b hx).trans (by gcongr; exact t.actual)
  · exact (G.growth _ _).trans (by nlinarith [t.reference])
  · change ‖D x b - G.M z.1 b‖ ≤ _
    have e := (norm_sub_le_norm_sub_add_norm_sub (D x b) (G.M x b) (G.M z.1 b)).trans
      (add_le_add (h.first x b hx) (G.stable _ _ b))
    apply e.trans
    have h1 : δ*‖x‖ + ‖x‖^3 ≤ r^2*r + r^3 := by
      have := t.actual
      gcongr
    linarith [mul_le_mul_of_nonneg_left h1 hj,t.first,mul_nonneg hj (pow_nonneg h0 3)]
  · change |G.y (D x b) - G.y (G.M z.1 b) - (G.C*z.2 + G.P z.1 b)| ≤ _
    rw [G.teacher,show G.y (D x b) - G.C*G.y z.1 - (G.C*z.2 + G.P z.1 b) =
      (G.y (D x b) - G.C*G.y x - G.P z.1 b) + G.C*(G.y x-G.y z.1-z.2) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by linarith [G.lower] : 0 < G.C)]
    have he := h.third x z.1 b r t.actual t.reference hr
    have hu := mul_le_mul G.upper t.third (abs_nonneg _) (by norm_num)
    refine (add_le_add he hu).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.first (sq_nonneg r)) hj
    unfold cost
    unfold cost at hu
    linarith only [h1,mul_nonneg (sq_nonneg J) (mul_nonneg hδ h0),
      mul_nonneg hj (pow_nonneg h0 5),mul_nonneg (sq_nonneg J) (pow_nonneg h0 5)]

theorem tracks_list (h : LocalControl G D δ J R) {x : E} {e : ℝ} (hx : ‖x‖ ≤ e)
    (hd : δ ≤ e^2) (s : List Bool) (hr : e*1.4^s.length ≤ R) :
    Tracks G J δ (e*1.4^s.length) (s.foldl D x) (s.foldl (track G) (x,0)) := by
  have he := (norm_nonneg x).trans hx
  have hj := h.constant
  have hδ := h.nonneg
  induction s using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one,List.foldl_nil]
    refine ⟨hx,hx,?_,?_⟩ <;> simp [cost] <;> positivity
  | append_singleton s b ih =>
    simp only [List.length_append,List.length_singleton,pow_succ] at hr
    simp only [List.length_append,List.length_singleton,pow_succ,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    have hh : e ≤ e*1.4^s.length := le_mul_of_one_le_right he (one_le_pow₀ (by norm_num))
    have hs : e*1.4^s.length ≤ R := by linarith
    rw [show e*(1.4^s.length*1.4) = 1.4*(e*1.4^s.length) by ring]
    exact tracks_step h b hs (hd.trans (pow_le_pow_left₀ he hh 2)) (ih hs)


theorem linear_teacher (G : Growing E) (s : List Bool) (x : E) :
    G.y (s.foldl G.M x) = G.C^s.length * G.y x := by
  induction s generalizing x with
  | nil => simp
  | cons b s ih => simp [ih,G.teacher,pow_succ,mul_assoc]

theorem tracked_positive {x : E} {e : ℝ} (hy : 0 ≤ G.y x) (s : List Bool)
    (t : Tracks G J δ e (s.foldl D x) (s.foldl (track G) (x,0)))
    (small : 2*J*e^3 < 0.95^s.length * G.y x) : 0 < G.y (s.foldl D x) := by
  have h := (G.ynorm _).trans t.first
  rw [map_sub,track_first] at h
  have hh := (track_prefix G s x hy).1
  linarith [(abs_le.mp h).1]

theorem growing_order (h : LocalControl G D δ J R) {x : E} {e : ℝ} (hx : ‖x‖ ≤ e)
    (hy : 0 ≤ G.y x) (hd : δ ≤ e^2) (T : ℕ) (hr : e*1.4^T ≤ R)
    (small : 2*J*(e*1.4^T)^3 < 0.95^T * G.y x)
    (gap : 2*cost J*(δ*(e*1.4^T)+(e*1.4^T)^5) <
      G.K * G.y x * (G.m x)^2 * 0.95^(3*T)) :
    ∀ s : List Bool, s.length = T → s ≠ sortedGates s →
      |G.y (s.foldl D x)| < |G.y ((sortedGates s).foldl D x)| := by
  apply optimal_order (fun s => |G.y (s.foldl D x)|) T
  intro l r len
  let a := l ++ true :: false :: r
  let b := l ++ false :: true :: r
  have ha : a.length = T := by simp [a]; omega
  have hb : b.length = T := by simp [b]; omega
  have ta := tracks_list h hx hd a (by rwa [ha])
  have tb := tracks_list h hx hd b (by rwa [hb])
  change |G.y (a.foldl D x)| < |G.y (b.foldl D x)|
  rw [abs_of_pos (tracked_positive hy a ta (by rwa [ha])),
    abs_of_pos (tracked_positive hy b tb (by rwa [hb]))]
  have ea := ta.third
  have eb := tb.third
  rw [track_first,linear_teacher,ha] at ea
  rw [track_first,linear_teacher,hb] at eb
  have hg : G.K*G.y x*(G.m x)^2*0.95^(3*T) ≤
      (b.foldl (track G) (x,0)).2 - (a.foldl (track G) (x,0)).2 := by
    rw [← len]
    exact track_gain G l r x hy
  linarith only [hg,gap,(abs_le.mp ea).2,(abs_le.mp eb).1]


open Real

def tolerance (r : ℝ) := exp (-r)^2 * exp (-(0.498*r))
def decay (r : ℝ) := exp (-(0.001*r))

private theorem power_budget {a b : ℝ} (ha : 0.001 ≤ a) (hb : 0 ≤ b)
    (h : b ≤ exp (a-0.001)) {T : ℕ} {r : ℝ} (ht : (T:ℝ) ≤ r) :
    exp (-(a*r))*b^T ≤ decay r := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h T) (exp_pos _).le).trans
  rw [← exp_natCast_mul,← exp_add,decay,exp_le_exp]
  nlinarith

private theorem exp_small : (1.4:ℝ)/0.95^3 ≤ exp (0.498-0.001) := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 5)
  norm_num [Finset.sum_range_succ,Nat.factorial]

private theorem exp_large : (1.4:ℝ)^5/0.95^3 ≤ exp (2-0.001) := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem horizon_bounds {T : ℕ} {r : ℝ} (ht : (T:ℝ) ≤ r) :
    exp (-r)*1.4^T ≤ decay r ∧
    exp (-r)^2*(1.4^3/0.95)^T ≤ decay r ∧
    exp (-(0.498*r))*(1.4/0.95^3)^T ≤ decay r ∧
    exp (-r)^2*(1.4^5/0.95^3)^T ≤ decay r := by
  have h : exp (-r)^2 = exp (-(2*r)) := by rw [sq,← exp_add]; congr 1; ring
  rw [h]
  refine ⟨?_,power_budget (by norm_num) (by norm_num) (le_trans (by norm_num) exp_large) ht,
    power_budget (by norm_num) (by norm_num) exp_small ht,
    power_budget (by norm_num) (by norm_num) exp_large ht⟩
  simpa using power_budget (a := 1) (b := 1.4) (by norm_num) (by norm_num)
    (le_trans (by norm_num) (le_trans exp_small (exp_le_exp.mpr (by norm_num)))) ht

theorem horizon_estimates {T : ℕ} {r W δ : ℝ} (ht : (T:ℝ) ≤ r) (hw : 0 ≤ W)
    (hδ : δ ≤ tolerance r) :
    let ε := exp (-r)
    let e := ε*W*1.4^T
    e ≤ W*decay r ∧
    e^3 ≤ W^3*decay r*(0.95^T*ε) ∧
    δ*e+e^5 ≤ (W+W^5)*decay r*(ε^3*0.95^(3*T)) := by
  obtain ⟨h1,h2,h3,h4⟩ := horizon_bounds ht
  dsimp only
  have hp : (0:ℝ) < 0.95^T := by positivity
  rw [div_pow,← mul_div_assoc,div_le_iff₀ hp] at h2
  have hq : (0:ℝ) < (0.95^3)^T := by positivity
  rw [div_pow,← mul_div_assoc,div_le_iff₀ hq] at h3 h4
  refine ⟨by linarith [mul_le_mul_of_nonneg_left h1 hw],?_,?_⟩
  · rw [← pow_mul,mul_comm 3,pow_mul] at h2
    linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ W^3*exp (-r))]
  · rw [← pow_mul,mul_comm 5,pow_mul] at h4
    rw [pow_mul]
    unfold tolerance at hδ
    apply (add_le_add (mul_le_mul_of_nonneg_right hδ (by positivity)) le_rfl).trans
    linarith only [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ W*exp (-r)^3),
      mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ W^5*exp (-r)^3)]


theorem decay_zero : Tendsto decay atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 0.001))

/-- The smallness threshold is independent of the sample, the horizon and the reference
coefficients as long as they satisfy the four common margins. -/
theorem uniform_growing (W J R c k : ℝ) (hw : 1 ≤ W) (hr : 0 < R)
    (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ r : ℝ in atTop, ∀ (G : Growing E) (D : E → Bool → E) (δ : ℝ) (w : E),
    ‖w‖ ≤ W → c ≤ G.y w → k ≤ G.K*G.y w*(G.m w)^2 →
    LocalControl G D δ J R → δ ≤ tolerance r →
    ∀ T : ℕ, (T:ℝ) ≤ r → ∀ s : List Bool, s.length = T → s ≠ sortedGates s →
      |G.y (s.foldl D (exp (-r) • w))| <
        |G.y ((sortedGates s).foldl D (exp (-r) • w))| := by
  have small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ r in atTop, a*decay r < b := by
    have h := decay_zero.const_mul a
    rw [mul_zero] at h
    exact h.eventually_lt_const hb
  filter_upwards [small W hr,small (2*J*W^3) hc,small (2*cost J*(W+W^5)) hk,
    eventually_ge_atTop 0] with r h1 h2 h3 h0
  intro G D δ w hw' hc' hk' h hδ T ht
  have hj := h.constant
  have hW : 0 < W := by linarith
  have hy : G.y (exp (-r) • w) = exp (-r)*G.y w := by simp
  obtain ⟨hr',hs,hg⟩ := horizon_estimates ht hW.le hδ
  refine growing_order h (e := exp (-r)*W) ?_ ?_ ?_ T (hr'.trans h1.le) ?_ ?_
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    gcongr
  · rw [hy]
    exact mul_nonneg (exp_pos _).le (hc.le.trans hc')
  · apply hδ.trans
    rw [tolerance,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (exp_le_one_iff.mpr (by linarith)).trans (one_le_pow₀ hw)
  · rw [hy]
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*J)).trans_lt
    linarith only [mul_lt_mul_of_pos_right (h2.trans_le hc')
      (by positivity : 0 < 0.95^T*exp (-r))]
  · rw [hy,map_smul,smul_eq_mul]
    have hcost : 0 ≤ cost J := by unfold cost; positivity
    apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*cost J)).trans_lt
    linarith only [mul_lt_mul_of_pos_right (h3.trans_le hk')
      (by positivity : 0 < exp (-r)^3*0.95^(3*T))]

end
end GaussianComparison.Attention.Shortcut
