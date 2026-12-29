import GaussianComparison.Attention.ShortcutDelayEntropy
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {f g : ℝ → ℝ} {B L h x y : ℝ}

structure ScoreSmooth (f g : ℝ → ℝ) (B L : ℝ) : Prop where
  deriv : ∀ x, HasDerivAt f (g x) x
  bound : ∀ x, |x| ≤ B → |g x| ≤ L
  lip : ∀ x y, |x| ≤ B → |y| ≤ B → |g x-g y| ≤ L*|x-y|

def pieceCount (B L h : ℝ) := ⌊4*B*L/h⌋₊+1
def fieldPiece (B L h x : ℝ) : Fin (pieceCount B L h) :=
  ⟨min ⌊(x+B)*2*L/h⌋₊ ⌊4*B*L/h⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem piece_mesh (hl : 0 ≤ L) (hh : 0 < h) (hx : |x| ≤ B) (hy : |y| ≤ B)
    (he : fieldPiece B L h x = fieldPiece B L h y) : L*|x-y| ≤ h/2 := by
  have aux (t : ℝ) (ht : |t| ≤ B) :
      ((fieldPiece B L h t).val:ℝ) ≤ (t+B)*2*L/h ∧
      (t+B)*2*L/h < ((fieldPiece B L h t).val:ℝ)+1 := by
    have h₁ : 0 ≤ t+B := by linarith [(abs_le.mp ht).1]
    have h₂ : ⌊(t+B)*2*L/h⌋₊ ≤ ⌊4*B*L/h⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [(abs_le.mp ht).2]) hl) hh.le)
    simp only [fieldPiece,min_eq_left h₂]
    exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have ha := aux x hx
  rw [he] at ha
  have hb := aux y hy
  have hi := (div_lt_iff₀ hh).mp (ha.2.trans_le (add_le_add_left hb.1 1))
  have hj := (div_lt_iff₀ hh).mp (hb.2.trans_le (add_le_add_left ha.1 1))
  rw [add_mul _ 1 h,div_mul_cancel₀ _ hh.ne'] at hi hj
  rw [← abs_of_nonneg hl,← abs_mul,abs_le]
  constructor <;> linarith

theorem ScoreSmooth.upper (hs : ScoreSmooth f g B L) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |f x-f y| ≤ L*|x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (𝕜 := ℝ) (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a _ => (hs.deriv a).hasDerivWithinAt)
      (fun a ha => by rw [Real.norm_eq_abs]; exact hs.bound a (abs_le.mpr ha))
      (abs_le.mp hy) (abs_le.mp hx)

private theorem lower_piece (hs : ScoreSmooth f g B L) (hl : 0 ≤ L) (hh : 0 < h)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hg : h ≤ |g x|) (hxy : x < y)
    (he : fieldPiece B L h x = fieldPiece B L h y) :
    h/2*|y-x| ≤ |f y-f x| := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun l => (hs.deriv l).continuousAt
  obtain ⟨z,hz,hm⟩ := exists_hasDerivAt_eq_slope f g hxy hc.continuousOn fun i _ => hs.deriv i
  have hz' : |z| ≤ B := abs_le.mpr ⟨(abs_le.mp hx).1.trans hz.1.le,hz.2.le.trans (abs_le.mp hy).2⟩
  have hi := (hs.lip x z hx hz').trans ((mul_le_mul_of_nonneg_left
    (show |x-z| ≤ |x-y| by rw [abs_of_neg (sub_neg.mpr hz.1),abs_of_neg (sub_neg.mpr hxy)]
                           linarith [hz.2]) hl).trans (piece_mesh hl hh hx hy he))
  have hj : h/2 ≤ |g z| := by linarith [abs_sub_abs_le_abs_sub (g x) (g z)]
  rw [← (eq_div_iff (sub_pos.mpr hxy).ne').mp hm,abs_mul]
  exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)

theorem ScoreSmooth.lower (hs : ScoreSmooth f g B L) (hl : 0 ≤ L) (hh : 0 < h)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hg : h ≤ |g x|) (hg' : h ≤ |g y|)
    (he : fieldPiece B L h x = fieldPiece B L h y) :
    |x-y| ≤ 2/h*|f x-f y| := by
  have h₁ : h/2*|x-y| ≤ |f x-f y| := by
    rcases lt_trichotomy x y with hi|rfl|hi
    · rw [abs_sub_comm x,abs_sub_comm (f x)]
      exact lower_piece hs hl hh hx hy hg hi he
    · simp
    · exact lower_piece hs hl hh hy hx hg' hi he.symm
  rw [div_mul_eq_mul_div,le_div_iff₀ hh]
  linarith

end
end GaussianComparison.Attention.Shortcut
