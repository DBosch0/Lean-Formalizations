import GaussianComparison.Quant.PrefixMaximal

namespace GaussianComparison.Quant.GridClock
open Real Filter Topology Set FieldDiscs StepGeometry
noncomputable section

def index (p : ℕ) (t : ℝ) := p-⌈p*exp (-t)⌉₊
def time (p i : ℕ) := log ((p:ℝ)/(p-i:ℕ))
def scale (p : ℕ) (t : ℝ) := ((p-index p t:ℕ):ℝ)/p

variable {p i k : ℕ} {t u U : ℝ}

theorem rem (p : ℕ) (ht : 0 ≤ t) : p-index p t = ⌈p*exp (-t)⌉₊ := by
  refine Nat.sub_sub_self (Nat.ceil_le.mpr (mul_le_of_le_one_right (by positivity) ?_))
  exact exp_le_one_iff.mpr (by linarith)

theorem zero (p : ℕ) : index p 0 = 0 := by simp [index]

theorem mono (p : ℕ) : Monotone (index p) := by
  intro t u h
  exact Nat.sub_le_sub_left (Nat.ceil_mono
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) (by positivity))) _

theorem lt (hp : 0 < p) (t : ℝ) : index p t < p :=
  Nat.sub_lt hp (Nat.ceil_pos.mpr (by positivity))

theorem before (hp : 0 < p) (hi : i < p) (ht : 0 ≤ t) :
    time p i ≤ t ↔ i ≤ index p t := by
  have hd : 0 < ((p-i:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  rw [time,log_le_iff_le_exp (by positivity),div_le_iff₀ hd,index,
    show i ≤ p-⌈p*exp (-t)⌉₊ ↔ ⌈p*exp (-t)⌉₊ ≤ p-i by
      have hf : ⌈p*exp (-t)⌉₊ ≤ p := (rem p ht) ▸ Nat.sub_le _ _
      omega,Nat.ceil_le,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos t),mul_comm (exp t)]

theorem ratio (hp : 0 < p) (ht : 0 ≤ t) :
    (p:ℝ)/(p-index p t:ℕ) ≤ exp t :=
  (log_le_iff_le_exp (div_pos (by positivity)
    (by exact_mod_cast Nat.sub_pos_of_lt (lt hp t)))).mp
      ((before hp (lt hp t) ht).mpr le_rfl)

theorem grows (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun p => p-index p t) atTop atTop := by
  have h : Tendsto (fun p : ℕ => (p:ℝ)*exp (-t)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (exp_pos _)
  exact tendsto_atTop.2 fun n => (h.eventually (eventually_ge_atTop (n:ℝ))).mono
    fun p hp => by rw [rem p ht]; exact_mod_cast hp.trans (Nat.le_ceil _)

theorem close (hp : 0 < p) (ht : 0 ≤ t) :
    dist (scale p t) (exp (-t)) ≤ 1/p := by
  have hh : (0:ℝ) < p := by positivity
  rw [scale,rem p ht,Real.dist_eq,abs_of_nonneg
    (sub_nonneg.mpr ((le_div_iff₀ hh).mpr (by rw [mul_comm]; exact Nat.le_ceil _))),
    sub_le_iff_le_add,div_le_iff₀ hh,add_mul,div_mul_cancel₀ _ hh.ne',mul_comm (exp _)]
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (p:ℝ)*exp (-t))]

theorem start (hp : 0 < p) : time p 0 = 0 := by
  simp [time,div_self (by positivity : (p:ℝ) ≠ 0)]

theorem gap (hi : i+1 < p) :
    1/((p-i:ℕ):ℝ) ≤ time p (i+1)-time p i ∧
    time p (i+1)-time p i ≤ 1/(((p-i:ℕ):ℝ)-1) := by
  let d : ℝ := (p-i:ℕ)
  have hd : 2 ≤ d := by unfold d; exact_mod_cast (show 2 ≤ p-i by omega)
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have h1 : 0 < d-1 := by linarith
  have h2 : 0 < d := by linarith
  have h3 : ((p-(i+1):ℕ):ℝ) = d-1 := by rw [← Nat.sub_sub,Nat.cast_sub (by omega),Nat.cast_one]
  rw [time,time,h3,log_div hp.ne' h1.ne',log_div hp.ne' h2.ne']
  have hl := log_le_sub_one_of_pos (div_pos h1 h2)
  have hu := log_le_sub_one_of_pos (div_pos h2 h1)
  rw [log_div h1.ne' h2.ne',show (d-1)/d = 1-1/d by field_simp] at hl
  rw [log_div h2.ne' h1.ne',show d/(d-1) = 1+1/(d-1) by field_simp; ring] at hu
  change 1/d ≤ _ ∧ _ ≤ 1/(d-1)
  constructor <;> linarith


theorem cell (hi : i+1 < p) (ht : 0 ≤ t) (ha : t ∈ Ico (time p i) (time p (i+1))) :
    index p t = i := by
  have hp : 0 < p := by omega
  have h1 := (before hp (by omega : i < p) ht).mp ha.1
  have h2 := mt (before hp hi ht).mpr (not_le.mpr ha.2)
  omega

theorem nonneg (hi : i < p) : 0 ≤ time p i := by
  have h : 0 < ((p-i:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  exact log_nonneg ((le_div_iff₀ h).mpr
    (by rw [one_mul]; exact_mod_cast Nat.sub_le p i))

theorem step (hi : i+1 < p) : time p i ≤ time p (i+1) :=
  sub_nonneg.mp ((by positivity : 0 ≤ 1/((p-i:ℕ):ℝ)).trans (gap hi).1)

theorem distance (hi : i+1 < p) (j : Tag) :
    |(time p (i+1)-time p i) - 1/clock (p-i) j| ≤
      1/((p-(i+1):ℕ):ℝ) - 1/((p-i:ℕ):ℝ) := by
  obtain ⟨h1,h2⟩ := gap hi
  rw [← Nat.sub_sub,Nat.cast_sub (by omega),Nat.cast_one,abs_le]
  cases j <;> simp only [clock] <;> constructor <;> linarith

theorem partialStep (hu : 0 ≤ u) (hi : index p u + 1 < p) :
    0 ≤ u - time p (index p u) ∧ u - time p (index p u) ≤ 1/((p-(index p u+1):ℕ):ℝ) := by
  have hp : 0 < p := by omega
  have h1 := (before hp (lt hp u) hu).mpr le_rfl
  have h2 : u < time p (index p u+1) :=
    lt_of_not_ge (fun he => (Nat.not_succ_le_self _) ((before hp hi hu).mp he))
  rw [← Nat.sub_sub,Nat.cast_sub (by omega),Nat.cast_one]
  exact ⟨sub_nonneg.mpr h1,(sub_le_sub_right h2.le _).trans (gap hi).2⟩

end
end GaussianComparison.Quant.GridClock
