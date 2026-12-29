import GaussianComparison.Attention.ShortcutTraceLaw

namespace GaussianComparison.Attention.Shortcut
open Real Set Filter Topology
noncomputable section

def betweenSteps (f : ℕ → ℝ) (t : ℝ) :=
  f ⌊t⌋₊ + (t-⌊t⌋₊)*(f (⌊t⌋₊+1)-f ⌊t⌋₊)

theorem between_nat (f : ℕ → ℝ) (k : ℕ) : betweenSteps f k = f k := by
  simp [betweenSteps]

theorem between_mono {f : ℕ → ℝ} (hf : Monotone f) :
    MonotoneOn (betweenSteps f) (Ici 0) := by
  intro s hs t ht h
  have hl := Nat.floor_mono h
  have hp (k : ℕ) := sub_nonneg.mpr (hf (Nat.le_succ k))
  unfold betweenSteps
  rcases hl.eq_or_lt with he|he
  · rw [he]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (hp _)) _
  · have hi := hf (Nat.succ_le_of_lt he)
    linarith only [hi,mul_nonneg (sub_nonneg.mpr (Nat.floor_le (mem_Ici.mp ht))) (hp ⌊t⌋₊),
      mul_nonneg (sub_nonneg.mpr (Nat.lt_floor_add_one s).le) (hp ⌊s⌋₊)]

theorem between_affine (f : ℕ → ℝ) (a b t : ℝ) :
    betweenSteps (fun k => a*k+b*f k) t = a*t+b*betweenSteps f t := by
  unfold betweenSteps
  push_cast
  ring

theorem between_slopes {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ k, a ≤ f (k+1)-f k ∧ f (k+1)-f k ≤ b)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    a*(t-s) ≤ betweenSteps f t-betweenSteps f s ∧
    betweenSteps f t-betweenSteps f s ≤ b*(t-s) := by
  have ht := hs.trans hst
  have hi (x y : ℝ) (hh : ∀ k, 0 ≤ x+y*(f (k+1)-f k)) :
      x*s+y*betweenSteps f s ≤ x*t+y*betweenSteps f t := by
    simp only [← between_affine]
    refine between_mono (monotone_nat_of_le_succ ?_) hs ht hst
    intro k
    push_cast
    linarith only [hh k]
  constructor
  · linarith only [hi (-a) 1 (fun k => by linarith [(h k).1])]
  · linarith only [hi b (-1) (fun k => by linarith [(h k).2])]

def scoreQ (Z : ℕ → ℝ) (P T R t : ℝ) :=
  P*(T-t)-R+betweenSteps (fun k => log (Z k)) t

variable {Z : ℕ → ℝ} {l d : ℝ}

theorem TraceLaw.score_slopes (h : TraceLaw Z l d)
    (P T R : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (P-log l)*(t-s) ≤ scoreQ Z P T R s-scoreQ Z P T R t ∧
    scoreQ Z P T R s-scoreQ Z P T R t ≤ (P-log 0.4)*(t-s) := by
  have hi (k : ℕ) : log 0.4 ≤ log (Z (k+1))-log (Z k) ∧
      log (Z (k+1))-log (Z k) ≤ log l := by
    rw [← log_div (h.pos _).ne' (h.pos _).ne']
    exact ⟨log_le_log (by norm_num) ((le_div_iff₀ (h.pos k)).mpr (h.lo k)),
      log_le_log (div_pos (h.pos _) (h.pos k)) ((div_le_iff₀ (h.pos k)).mpr (h.hi k))⟩
  obtain ⟨ha,hb⟩ := between_slopes (f := fun k => log (Z k)) hi hs hst
  unfold scoreQ
  constructor <;> linarith


structure ScoreRoot (Q : ℝ → ℝ) (T K : ℝ) : Prop where
  interior : K ∈ Ioo 0 T
  zero : Q K = 0
  unique : ∀ t ≥ 0, Q t = 0 → t = K

theorem TraceLaw.root (h : TraceLaw Z l d) {P T R : ℝ} (hp : log l < P)
    (ht : 0 ≤ T) (h₀ : 0 < scoreQ Z P T R 0) (h₁ : scoreQ Z P T R T < 0) :
    ∃ K, ScoreRoot (scoreQ Z P T R) T K ∧
      scoreQ Z P T R 0 ≤ (P-log 0.4)*K ∧
      -scoreQ Z P T R T ≤ (P-log 0.4)*(T-K) := by
  let Q := scoreQ Z P T R
  have ha : StrictAntiOn Q (Ici 0) := by
    intro s hs t _ hst
    exact sub_pos.mp ((mul_pos (sub_pos.mpr hp) (sub_pos.mpr hst)).trans_le
      (h.score_slopes P T R hs hst.le).1)
  have hd (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      dist (Q s) (Q t) ≤ (P-log 0.4).toNNReal * dist s t := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
      (ha.antitoneOn hs (hs.trans hst) hst)),abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact (h.score_slopes P T R hs hst).2.trans (mul_le_mul_of_nonneg_right
      (Real.le_coe_toNNReal _) (sub_nonneg.mpr hst))
  have hc : LipschitzOnWith (P-log 0.4).toNNReal Q (Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht'
    rcases le_total s t with hst|hst
    · exact hd s t hs.1 hst
    rw [dist_comm,dist_comm s]
    exact hd t s ht'.1 hst
  obtain ⟨K,hK,hz⟩ := intermediate_value_Icc' ht hc.continuousOn
    (show (0:ℝ) ∈ Icc (Q T) (Q 0) from ⟨h₁.le,h₀.le⟩)
  have hi : K ∈ Ioo 0 T := ⟨lt_of_le_of_ne hK.1 (by rintro rfl; exact h₀.ne hz.symm),
    lt_of_le_of_ne hK.2 (by rintro rfl; exact h₁.ne hz)⟩
  refine ⟨K,⟨hi,hz,fun t ht' he => ha.injOn ht' hi.1.le (he.trans hz.symm)⟩,?_⟩
  change scoreQ Z P T R K = 0 at hz
  constructor <;> linarith [(h.score_slopes P T R (s := 0) le_rfl hK.1).2,
    (h.score_slopes P T R hK.1 hK.2).2]


theorem TraceLaw.end_bound (h : TraceLaw Z l d) (hl : 1.0525 < l) (hd : 0 < d)
    {T : ℝ} (ht : 0 ≤ T) (P : ℝ) :
    scoreQ Z P T (log l*T) T ≤ log 2 + max (-log d) (-(log l-log 1.0525)*(T-1)) := by
  let k := ⌊T⌋₊
  have hp : 0 < l := by linarith
  have hg := log_lt_log (by norm_num) hl
  have hb := (h.score_slopes P T (log l*T) (Nat.cast_nonneg k) (Nat.floor_le ht)).1
  unfold scoreQ at *
  rw [between_nat] at hb
  have ha : log (Z k) ≤ log 2 + max (log (l^k/d)) (log ((1.0525:ℝ)^k)) := by
    have hm : 0 < max (l^k/d) ((1.0525:ℝ)^k) := by positivity
    apply le_trans (log_le_log (h.pos k) (show Z k ≤
        2*max (l^k/d) ((1.0525:ℝ)^k) by
      linarith only [h.edge k,le_max_left (l^k/d) ((1.0525:ℝ)^k),
        le_max_right (l^k/d) ((1.0525:ℝ)^k)]))
    rw [log_mul (by norm_num) hm.ne']
    rcases le_total (l^k/d) ((1.0525:ℝ)^k) with he|he
    · rw [max_eq_right he]; exact add_le_add_right (le_max_right _ _) _
    · rw [max_eq_left he]; exact add_le_add_right (le_max_left _ _) _
  rw [log_div (by positivity) hd.ne',log_pow,log_pow] at ha
  have hk : T < (k:ℝ)+1 := Nat.lt_floor_add_one T
  rcases le_total ((k:ℝ)*log l-log d) (k*log 1.0525) with he|he
  · rw [max_eq_right he] at ha
    linarith only [hb,ha,mul_pos (sub_pos.mpr hg) (show 0 < (k:ℝ)+1-T by linarith),
      le_max_right (-log d) (-(log l-log 1.0525)*(T-1))]
  · rw [max_eq_left he] at ha
    linarith only [hb,ha,le_max_left (-log d) (-(log l-log 1.0525)*(T-1))]

end
end GaussianComparison.Attention.Shortcut
