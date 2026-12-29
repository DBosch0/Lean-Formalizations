import GaussianComparison.Attention.ShortcutSimplexSecant

/-! Paper VII. Uniform small-field expansion in the maximum norm for either sign. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def fastGain (ρ : ℝ) := ρ+simplexGain
def slowGain (ρ : ℝ) := ρ+simplexA^2*simplexGain

structure SmallOn (ρ δ : ℝ) (z : Plane) : Prop where
  low : 0.99 ≤ ρ
  high : ρ ≤ 1
  mix : |δ| ≤ 0.05
  size : ‖z‖ ≤ 0.01

variable {ρ δ : ℝ} {z : Plane}

theorem signed_rates (hl : 0.99 ≤ ρ) (hu : ρ ≤ 1) :
    1.19 < fastGain ρ ∧ fastGain ρ < 1.21 ∧
    1.10 < slowGain ρ ∧ slowGain ρ < 1.12 ∧ slowGain ρ+0.087 < fastGain ρ ∧
    fastGain ρ < slowGain ρ ^ 3 := by
  have hx : 1.10 < slowGain ρ := by
    unfold slowGain simplexA
    linarith [gain_range.1]
  have hy : fastGain ρ < 1.21 := by unfold fastGain; linarith [gain_range.2]
  refine ⟨?_,hy,hx,?_,?_,lt_trans hy ?_⟩
  · unfold fastGain; linarith [gain_range.1]
  · unfold slowGain simplexA; linarith [gain_range.2]
  · unfold slowGain fastGain simplexA; linarith [gain_range.1]
  · exact lt_of_lt_of_le (by norm_num : (1.21:ℝ) < 1.10^3)
      (pow_le_pow_left₀ (by norm_num) hx.le _)

structure StepCoeffs (ρ δ : ℝ) (z : Plane) (A C u v : ℝ) : Prop where
  form : signedPlane ρ δ 1 z = (A*z.1+δ*u*z.2,δ*v*z.1+C*z.2)
  upper : A ∈ Icc (1.18:ℝ) 1.22
  lower : C ∈ Icc (1.09:ℝ) 1.13
  fast : |A-fastGain ρ| ≤ 28*‖z‖^2
  slow : |C-slowGain ρ| ≤ 28*‖z‖^2
  right : u ∈ Icc (0.14:ℝ) 0.16
  left : v ∈ Icc (0.14:ℝ) 0.16

theorem SmallOn.coeffs (h : SmallOn ρ δ z) : ∃ A C u v, StepCoeffs ρ δ z A C u v := by
  obtain ⟨a,b,ha,hb,he⟩ := signed_secants z
  have hu : 28*‖z‖^2 ≤ 0.0028 := by nlinarith [norm_nonneg z,h.size]
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  refine ⟨ρ+a,ρ+simplexA^2*b,simplexA*b,simplexA*a,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he,coupledStep]
    ext <;> ring
  · constructor <;> linarith [gain_range.1,gain_range.2,h.low,h.high]
  · unfold simplexA; constructor <;> linarith [gain_range.1,gain_range.2,h.low,h.high]
  · simpa [fastGain] using ha
  · unfold slowGain simplexA; rw [abs_le]; constructor <;> nlinarith
  · unfold simplexA; constructor <;> linarith [gain_range.1,gain_range.2]
  · unfold simplexA; constructor <;> linarith [gain_range.1,gain_range.2]

theorem SmallOn.expansion (h : SmallOn ρ δ z) :
    1.08*‖z‖ ≤ ‖signedPlane ρ δ 1 z‖ ∧ ‖signedPlane ρ δ 1 z‖ ≤ 1.23*‖z‖ := by
  obtain ⟨A,C,u,v,k⟩ := h.coeffs
  have hm : |z.1| ≤ ‖z‖ := norm_fst_le z
  have hc : |z.2| ≤ ‖z‖ := norm_snd_le z
  have bound {x a : ℝ} (hx : |x| ≤ ‖z‖) (ha : a ∈ Icc (0.14:ℝ) 0.16) :
      |δ*a*x| ≤ 0.008*‖z‖ := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [ha.1] : 0 ≤ a)]
    apply mul_le_mul _ hx (abs_nonneg _) (by norm_num)
    exact (mul_le_mul h.mix ha.2 (by linarith [ha.1]) (by norm_num)).trans (by norm_num)
  have h₁ := bound hc k.right
  have h₂ := bound hm k.left
  have hA : |A*z.1| = A*|z.1| := by rw [abs_mul,abs_of_nonneg (by linarith [k.upper.1] : 0 ≤ A)]
  have hC : |C*z.2| = C*|z.2| := by rw [abs_mul,abs_of_nonneg (by linarith [k.lower.1] : 0 ≤ C)]
  rw [k.form]
  change 1.08*‖z‖ ≤ max |A*z.1+δ*u*z.2| |δ*v*z.1+C*z.2| ∧
    max |A*z.1+δ*u*z.2| |δ*v*z.1+C*z.2| ≤ 1.23*‖z‖
  constructor
  · have he : ‖z‖ = max |z.1| |z.2| := rfl
    rcases le_total |z.1| |z.2| with hle|hle
    · apply le_max_of_le_right
      rw [max_eq_right hle] at he
      have ht := abs_sub_abs_le_abs_add (C*z.2) (δ*v*z.1)
      rw [add_comm (C*z.2)] at ht
      nlinarith [k.lower.1,abs_nonneg z.2]
    · apply le_max_of_le_left
      rw [max_eq_left hle] at he
      nlinarith [abs_sub_abs_le_abs_add (A*z.1) (δ*u*z.2),k.upper.1,abs_nonneg z.1]
  · apply max_le
    · refine (abs_add_le _ _).trans ?_
      nlinarith [k.upper.2,abs_nonneg z.1]
    · refine (abs_add_le _ _).trans ?_
      nlinarith [k.lower.2,abs_nonneg z.2]


def onOrbit (ρ δ : ℝ) (z : Plane) (n : ℕ) := (signedPlane ρ δ 1)^[n] z

theorem on_succ (ρ δ : ℝ) (z : Plane) (n : ℕ) :
    onOrbit ρ δ z (n+1) = signedPlane ρ δ 1 (onOrbit ρ δ z n) :=
  Function.iterate_succ_apply' _ _ _

def OnPrefix (ρ δ : ℝ) (z : Plane) (n : ℕ) :=
  ∀ i < n, SmallOn ρ δ (onOrbit ρ δ z i)

variable {n : ℕ}

theorem OnPrefix.cut (h : OnPrefix ρ δ z n) {i : ℕ} (hi : i ≤ n) : OnPrefix ρ δ z i :=
  fun j hj => h j (hj.trans_le hi)

theorem OnPrefix.growth (h : OnPrefix ρ δ z n) :
    1.08^n * ‖z‖ ≤ ‖onOrbit ρ δ z n‖ := by
  induction n with
  | zero => simp [onOrbit]
  | succ n ih =>
    rw [on_succ,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (h.cut n.le_succ)) (by norm_num)).trans
      (h n n.lt_succ_self).expansion.1

theorem OnPrefix.cost (h : OnPrefix ρ δ z n) :
    ∑ i ∈ Finset.range n, 28*‖onOrbit ρ δ z i‖^2 ≤ 170*‖onOrbit ρ δ z n‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,on_succ]
    have he := pow_le_pow_left₀ (by positivity) (h n n.lt_succ_self).expansion.1 2
    nlinarith [ih (h.cut n.le_succ),sq_nonneg ‖onOrbit ρ δ z n‖]

theorem simplex_exit (h : SmallOn ρ δ z) {b : ℝ} (hb : b ≤ 0.01) (hz : ‖z‖ < b)
    (hp : 0 < ‖z‖) :
    ∃ n : ℕ, 0 < n ∧ OnPrefix ρ δ z n ∧ b ≤ ‖onOrbit ρ δ z n‖ ∧
      ‖onOrbit ρ δ z n‖ ≤ 1.23*b ∧ ∀ i < n, ‖onOrbit ρ δ z i‖ < b := by
  have mk (n : ℕ) (hn : ∀ i < n, ‖onOrbit ρ δ z i‖ < b) : OnPrefix ρ δ z n :=
    fun i hi => ⟨h.low,h.high,h.mix,(hn i hi).le.trans hb⟩
  have hex : ∃ n, b ≤ ‖onOrbit ρ δ z n‖ := by
    by_contra! hne
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (b/‖z‖) (by norm_num : (1:ℝ) < 1.08)
    exact (hne k).not_ge (((div_lt_iff₀ hp).mp hk).le.trans (mk k (fun i _ => hne i)).growth)
  let n := Nat.find hex
  have he : b ≤ ‖onOrbit ρ δ z n‖ := Nat.find_spec hex
  have hn : ∀ i < n, ‖onOrbit ρ δ z i‖ < b := fun i hi => lt_of_not_ge (Nat.find_min hex hi)
  have hpos : 0 < n := Nat.pos_of_ne_zero (by intro h0; rw [h0] at he; exact hz.not_ge he)
  refine ⟨n,hpos,mk n hn,he,?_,hn⟩
  have hi : n-1 < n := by omega
  rw [← Nat.sub_add_cancel hpos,on_succ]
  exact ((mk n hn _ hi).expansion.2).trans (mul_le_mul_of_nonneg_left (hn _ hi).le (by norm_num))

end
end GaussianComparison.Attention.Shortcut
