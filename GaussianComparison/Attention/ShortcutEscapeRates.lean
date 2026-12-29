import GaussianComparison.Attention.ShortcutCertificate
import GaussianComparison.Attention.Proportional

/-! Paper VII, Theorem 6.4. Constants separating the escape and suppression clocks. -/
namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

private theorem exp_sixteen {x : ℝ} (hx : 0 ≤ x) (hu : x < 16) :
    exp x ≤ (1/(1-x/16))^16 := by
  have he := exp_bound_div_one_sub_of_interval (x := x/16) (by linarith) (by linarith)
  have hp := pow_le_pow_left₀ (exp_pos _).le he 16
  rw [← exp_natCast_mul,show (↑(16:ℕ):ℝ)*(x/16) = x by norm_num; ring] at hp
  exact hp

theorem empirical_clock : 1 < 19.5 * log 1.0528 := by
  have h : exp (2/39) < 1.0528 :=
    (exp_sixteen (by norm_num) (by norm_num)).trans_lt (by norm_num)
  linarith [(lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 1.0528)).mpr h]

private theorem upper_teacher_log {x : ℝ} (hx : 0 < x) (hu : x ≤ 1.039212) :
    log x < 0.0385 := by
  apply (log_lt_iff_lt_exp hx).mpr
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.0385/32+1) (add_one_le_exp _) 32
  rw [← exp_natCast_mul,show (↑(32:ℕ):ℝ)*(0.0385/32) = 0.0385 by norm_num] at h
  exact hu.trans_lt (lt_of_lt_of_le (by norm_num) h)

theorem escape_clocks {t b α : ℝ} (hm : MomentBox t b) (hl : 2 ≤ α) (hu : α ≤ 4) :
    let d := 0.02/α
    let a := 9*t/4-d
    let e := t/4-d
    let P := log (1+a)
    let H := log (1+(b-d))
    let U := log (1+e)
    0 < H ∧ H < 0.0385 ∧ H-U < 0.027 ∧ 0.128 < P-U ∧
      20.49 < critical a (b-d) e ∧ 25.97 < 1/H := by
  intro d a e P H U
  have hα : 0 < α := by linarith
  have hd : 0.005 ≤ d := (le_div_iff₀ hα).mpr (by linarith)
  have hd' : d ≤ 0.01 := (div_le_iff₀ hα).mpr (by linarith)
  obtain ⟨he,heb,hba,_⟩ := (parameter_box hm hl hu).1
  change 0 < e at he
  change e < b-d at heb
  change b-d < a at hba
  obtain ⟨ht,ht',hb,hb'⟩ := hm
  have hh : 0 < H := log_pos (by linarith)
  have hh' : H < 0.0385 := upper_teacher_log (by linarith) (by linarith)
  have h1 : H-U < 0.027 := by
    unfold H U
    rw [← log_div (by linarith) (by linarith)]
    apply (log_le_sub_one_of_pos (by exact div_pos (by linarith) (by linarith))).trans_lt
    rw [sub_lt_iff_lt_add,div_lt_iff₀ (by linarith)]
    unfold e
    linarith
  have h2 : 0.128 < P-U := by
    unfold P U
    rw [← log_div (by linarith) (by linarith), lt_log_iff_exp_lt (div_pos (by linarith) (by linarith))]
    have hu' : exp 0.128 ≤ 1.1372 :=
      (exp_sixteen (by norm_num) (by norm_num)).trans (by norm_num)
    apply hu'.trans_lt
    rw [lt_div_iff₀ (by linarith)]
    unfold a e
    linarith
  refine ⟨hh,hh',h1,h2,?_,(lt_div_iff₀ hh).mpr (by linarith)⟩
  change 20.49 < (P-H)/(H*(P-U))
  rw [lt_div_iff₀ (mul_pos hh (by linarith))]
  nlinarith [mul_pos (sub_pos.mpr hh') (show 0 < P-U by linarith)]


theorem rayleigh_margin {t b α i j : ℝ} (hm : MomentBox t b) (hl : 0 < α) (hu : α ≤ 4)
    (hi : 0.0076 ≤ i) (hi' : i ≤ 0.008) (hj : 0.0015 ≤ j) :
    let B := 1-0.02/α+t/4
    let C := 1-0.02/α+b
    let c₂ := i / (4*α)
    let c₃ := j / (4*α)^2
    1.05379 < (C+B)/2+√c₂+c₃/(2*c₂) := by
  intro B C c₂ c₃
  have h : 0 < i := by linarith
  have ha : i/16 ≤ c₂ := div_le_div_of_nonneg_left h.le (by positivity) (by linarith)
  have hs : 0.021794+(i-0.0076) ≤ √c₂ := by
    have he := sq_sqrt (show 0 ≤ c₂ by linarith)
    nlinarith only [he,ha,hi,hi',sqrt_nonneg c₂,
      mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hi')]
  have hr : 0.006167-(i-0.0076) ≤ j/(32*i) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (i-0.0076)]
  have hx : 0 ≤ j/(8*i)-0.02 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  have hy := div_le_div_of_nonneg_left hx hl hu
  have eq : c₃/(2*c₂)-0.02/α = (j/(8*i)-0.02)/α := by
    unfold c₂ c₃
    field_simp
    ring
  have hz : (j/(8*i)-0.02)/4 = j/(32*i)-0.005 := by field_simp; ring
  unfold C B
  obtain ⟨ht,_,hb,_⟩ := hm
  linarith only [ht,hb,hs,hr,hy,eq,hz]

theorem fast_clock : 1 < 19.2 * log 1.0536 := by
  have h : exp (5/96) < 1.0536 := by
    have he := exp_sixteen (x := 5/192) (by norm_num) (by norm_num)
    rw [show (5:ℝ)/96 = 5/192+5/192 by norm_num, exp_add]
    exact (mul_self_le_mul_self (exp_pos _).le he).trans_lt (by norm_num)
  linarith [(lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 1.0536)).mpr h]


open GaussianComparison.Attention.Proportional Filter

theorem fast_exit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E → E} (hs : ∀ x y, inner ℝ x (M y) = inner ℝ (M x) y)
    {w : ℕ → E} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hb : 21*C*r^2 < 0.0001)
    (hdef : ∀ k, ‖w k‖ < r → ‖w (k+1) - M (w k)‖ ≤ C*‖w k‖^2*‖w k‖)
    {j T : ℕ} (hj : j ≤ T) (hp : 0 < ‖w j‖) (hg : 1.0537 ≤ ‖w (j+1)‖ / ‖w j‖)
    (ht : log (r / ‖w j‖) ≤ ((T:ℝ) - j) * log 1.0536) :
    ∃ k ≤ T, r ≤ ‖w k‖ := by
  by_contra! hn
  have hi : ∀ i ≤ T-j, 0 ≤ ‖w (j+i)‖ ∧ ‖w (j+i)‖ < r :=
    fun i hi => ⟨norm_nonneg _,hn _ (by omega)⟩
  have h := persistent_growth_rate (l := 1.0536) (g := 1.0537) (x := fun i => ‖w (j+i)‖)
    (by norm_num) (by norm_num) hC (by linarith) (by simpa using hp) hg (T-j) hi
    (fun i hi h₁ h₂ => ratio_step hs h₁ h₂
      (hdef (j+i) (hn _ (by omega))) (hdef (j+i+1) (hn _ (by omega))))
  rw [Nat.add_sub_of_le hj, Nat.add_zero] at h
  have he : r / ‖w j‖ ≤ (1.0536:ℝ)^(T-j) := by
    rw [← log_le_log_iff (div_pos hr hp) (by positivity), log_pow,Nat.cast_sub hj]
    exact ht
  exact (hn T le_rfl).not_ge (((div_le_iff₀ hp).mp he).trans h)

theorem exit_budget (J : ℕ) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ j ≤ J, j ≤ ⌈19.2*R⌉₊ ∧
      R+B ≤ ((⌈19.2*R⌉₊:ℝ) - j)*log 1.0536 := by
  have hl : 0 < log 1.0536 := log_pos (by norm_num)
  have hd : 0 < 19.2*log 1.0536-1 := sub_pos.mpr fast_clock
  filter_upwards [eventually_ge_atTop (J:ℝ),
    eventually_ge_atTop ((B+J*log 1.0536)/(19.2*log 1.0536-1))] with R hR hB j hj
  have hu := Nat.le_ceil (19.2*R)
  have hj' : (j:ℝ) ≤ J := by exact_mod_cast hj
  have hh := (div_le_iff₀ hd).mp hB
  constructor
  · exact_mod_cast (show (j:ℝ) ≤ (⌈19.2*R⌉₊:ℝ) by linarith)
  · nlinarith [mul_le_mul_of_nonneg_right hu hl.le,mul_le_mul_of_nonneg_right hj' hl.le]

end
end GaussianComparison.Attention.Shortcut
