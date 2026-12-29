import GaussianComparison.Attention.ShortcutTuned

/-! Paper VII. Tracking the tuned slow line with a weighted cubic error. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

def tunedError (Y : ℝ) := 30000*Y^3

structure TunedTrack (r Y : ℝ) (z : Plane) : Prop where
  fast : |z.1-r*Y| ≤ r*tunedError Y
  slow : |z.2-Y| ≤ tunedError Y

variable {ρ r Y : ℝ} {z : Plane}

theorem TunedTrack.box (h : TunedTrack r Y z) (hr : 0 < r) (hu : r ≤ 0.05)
    (hp : 0 < Y) (hy : Y ≤ 0.001) :
    |z.1| ≤ 2*r*Y ∧ |z.2| ≤ 2*Y ∧ 0.9*Y ≤ z.2 ∧ ‖z‖ ≤ 2*Y := by
  have he : tunedError Y ≤ 0.1*Y := by
    unfold tunedError
    nlinarith [mul_le_mul_of_nonneg_right (show Y^2 ≤ 0.001^2 by nlinarith) hp.le]
  obtain ⟨hx,hx'⟩ := abs_le.mp h.fast
  obtain ⟨hc,hc'⟩ := abs_le.mp h.slow
  have ha : |z.1| ≤ 2*r*Y := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left he hr.le]
  have hb : |z.2| ≤ 2*Y := by rw [abs_le]; constructor <;> linarith
  refine ⟨ha,hb,by linarith,?_⟩
  exact max_le (ha.trans (by nlinarith)) hb

private theorem term_bound {x a b X U V : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ U)
    (hb : |b| ≤ V) : |x*a*b| ≤ X*U*V := by
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul hx ha (abs_nonneg _) ((abs_nonneg _).trans hx))
    hb (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans ha))

private theorem pair_bound {x a X U : ℝ} (hx : |x| ≤ X) (ha : |a| ≤ U) :
    |x*a| ≤ X*U := by
  rw [abs_mul]
  exact mul_le_mul hx ha (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem tuned_error_growth {N : ℝ} (hn : 1.10 ≤ N) (hp : 0 < Y) :
    1.31*tunedError Y+448*Y^3 ≤ tunedError (N*Y) := by
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hn 3)
    (by positivity : 0 ≤ Y^3)
  unfold tunedError
  rw [mul_pow]
  linarith [show 0 < Y^3 by positivity]

theorem TunedTrack.step (h : TunedTrack r Y z) (hs : SimplexRates ρ)
    (hr : 0 < r) (hu : r ≤ 0.05) (hp : 0 < Y) (hy : Y ≤ 0.001) :
    TunedTrack r (tunedSlow ρ r*Y) (signedPlane ρ (tunedMix r) 1 z) := by
  obtain ⟨hm,hc,_,hn⟩ := h.box hr hu hp hy
  obtain ⟨a,b,ha,hb,he⟩ := signed_secants z
  have hsq : 28*‖z‖^2 ≤ 112*Y^2 := by nlinarith [norm_nonneg z]
  have hmix : |tunedMix r*simplexA| ≤ r := by
    obtain ⟨hl,hg⟩ := tuned_interval hr hu
    unfold simplexA
    rw [abs_le]
    constructor <;> linarith
  have hx := (tuned_cross_bound hr hu).1
  have h₁ : |fastGain ρ| ≤ 1.21 := by
    rw [abs_of_pos hs.fast_pos]
    exact (signed_rates hs.low hs.high.le).2.1.le
  have h₂ : |slowGain ρ| ≤ 1.12 := by
    rw [abs_of_pos hs.slow_pos]
    exact (signed_rates hs.low hs.high.le).2.2.2.1.le
  have hi := tuned_error_growth (hs.tuned_gap hr hu).1.le hp
  have ht := tuned_eigen_identity ρ (by rw [abs_of_pos hr]; linarith : |r| < 1)
  rw [he,coupledStep]
  constructor
  · have eq : (ρ+a)*z.1+tunedMix r*simplexA*b*z.2 - r*(tunedSlow ρ r*Y) =
        (fastGain ρ*(z.1-r*Y)+tunedCross r*(z.2-Y)) +
        ((a-simplexGain)*z.1+tunedMix r*simplexA*(b-simplexGain)*z.2) := by
      unfold fastGain tunedCross at ht ⊢
      linarith only [congrArg (fun x => x*Y) ht]
    dsimp only
    rw [eq]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    refine (add_le_add (add_le_add (pair_bound h₁ h.fast) (pair_bound hx h.slow))
      (add_le_add (pair_bound (ha.trans hsq) hm) (term_bound hmix (hb.trans hsq) hc))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hi hr.le]
  · have eq : tunedMix r*simplexA*a*z.1+(ρ+simplexA^2*b)*z.2-tunedSlow ρ r*Y =
        (tunedCross r*(z.1-r*Y)+slowGain ρ*(z.2-Y)) +
        (tunedMix r*simplexA*(a-simplexGain)*z.1+simplexA^2*(b-simplexGain)*z.2) := by
      unfold tunedSlow slowGain tunedCross
      ring
    dsimp only
    rw [eq]
    have hu' : r ≤ 1 := by linarith
    have hp' : 0 ≤ tunedError Y := by unfold tunedError; positivity
    have hx' : |tunedCross r| ≤ 0.1 := hx.trans (by linarith)
    have hm' : |z.1| ≤ 2*Y := hm.trans (by nlinarith)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    refine (add_le_add (add_le_add (pair_bound hx' (h.fast.trans
      (mul_le_of_le_one_left hp' hu'))) (pair_bound h₂ h.slow))
      (add_le_add (term_bound (hmix.trans hu') (ha.trans hsq) hm')
        (term_bound (by norm_num [simplexA] : |simplexA^2| ≤ 1) (hb.trans hsq) hc))).trans ?_
    linarith only [hi,hp']


theorem SimplexRates.tuned_track (hs : SimplexRates ρ) (hr : 0 < r) (hu : r ≤ 0.05)
    {c : ℝ} (hc : 0 < c) (n : ℕ) (hy : tunedSlow ρ r^n*c ≤ 0.001) :
    TunedTrack r (tunedSlow ρ r^n*c) (onOrbit ρ (tunedMix r) (r*c,c) n) := by
  have hn : 1 < tunedSlow ρ r := by linarith [(hs.tuned_gap hr hu).1]
  have hp : 0 < tunedSlow ρ r := by linarith
  induction n with
  | zero =>
    constructor <;> simp only [onOrbit,Function.iterate_zero_apply,pow_zero,one_mul,
      sub_self,abs_zero,tunedError] <;> positivity
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hy ⊢
    have he := (le_mul_of_one_le_left (by positivity) hn.le).trans hy
    rw [on_succ]
    exact (ih he).step hs hr hu (by positivity) he

theorem TunedTrack.fast_projection (h : TunedTrack r Y z)
    (hr : 0 < r) (hu : r ≤ 0.05) :
    |z.1-r*z.2| ≤ 4*|tunedMix r| *tunedError Y := by
  have he : z.1-r*z.2 = (z.1-r*Y)-r*(z.2-Y) := by ring
  have hp := (abs_nonneg _).trans h.slow
  have ht : 2*r ≤ 4*|tunedMix r| := by
    linarith [(tuned_interval hr hu).2,neg_le_abs (tunedMix r)]
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos hr]
  linarith [h.fast,mul_le_mul_of_nonneg_left h.slow hr.le,mul_le_mul_of_nonneg_right ht hp]

end
end GaussianComparison.Attention.Shortcut
