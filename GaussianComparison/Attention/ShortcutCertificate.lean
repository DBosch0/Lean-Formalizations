import GaussianComparison.Attention.ShortcutTail
import GaussianComparison.Attention.ShortcutMatched

/-! Paper VII, Appendix A. Sharp ridge interval for the cubic basin hypotheses. -/
namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def MomentBox (t b : ℝ) : Prop :=
  0.069894 ≤ t ∧ t ≤ 0.069911 ∧ 0.044195 ≤ b ∧ b ≤ 0.044212

theorem ridge_range {t b : ℝ} (h : MomentBox t b) (d : ℝ) :
    bandParams (9*t/4-d) (b-d) (t/4-d) ↔
      (31*b-18*t)/23 < d ∧ d < t/4 := by
  obtain ⟨ht,ht',hb,hb'⟩ := h
  constructor
  · rintro ⟨he,_,_,_,_,hm⟩
    constructor <;> linarith
  · rintro ⟨hl,hu⟩
    unfold bandParams
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem parameter_box {t b α : ℝ} (h : MomentBox t b) (hl : 2 ≤ α) (hu : α ≤ 4) :
    let d := 0.02/α
    let a := 9*t/4-d
    let e := t/4-d
    let r := √(16*e) / √(16*a/31)
    bandParams a (b-d) e ∧ 0.00008129 < 8*a/31-(b-d) ∧
      admissible a (b-d) e ∧ r ≤ 1.6 ∧ a*r*(1+r) < 0.632 := by
  intro d a e r
  have hα : 0 < α := by linarith
  have hd : 0.005 ≤ d := (le_div_iff₀ hα).mpr (by linarith)
  have hd' : d ≤ 0.01 := (div_le_iff₀ hα).mpr (by linarith)
  obtain ⟨ht,ht',hb,hb'⟩ := h
  have hp : bandParams a (b-d) e :=
    (ridge_range ⟨ht,ht',hb,hb'⟩ d).mpr (by constructor <;> linarith)
  have ⟨he,heb,hba,_,hab,hgap⟩ := hp
  have ha : 0 < a := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : a*r^2 = 31*e := by
    unfold r
    rw [div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
  have hr1 : 1 ≤ r := by
    have h1 : 1 ≤ r^2 := (mul_le_mul_iff_right₀ ha).mp (by rw [hs]; unfold a e; linarith)
    nlinarith
  have hr2 : r ≤ 1.6 := by
    have h2 : r^2 ≤ 1.6^2 := (mul_le_mul_iff_right₀ ha).mp (by rw [hs]; unfold a e; linarith)
    nlinarith
  have h3 : a*r*(1+r) < 0.632 := by
    have h4 : 31*e+1.6*a < 0.632 := by unfold a e; linarith
    nlinarith [mul_le_mul_of_nonneg_left hr2 ha.le]
  exact ⟨hp, by unfold a; linarith,
    ⟨he,heb,hba,by unfold a; linarith,hab,hgap,hr1,by change a*r*(1+r) < 1; linarith⟩,hr2,h3⟩


open MeasureTheory

def teacherBoxIntegral (F : Fields → ℝ) :=
  ∫ z in box2 4, density2 (1/4) z * F z

theorem moments_of_quadrature {u v : ℝ}
    (hu : |teacherBoxIntegral teacherField - u| ≤ 0.000008)
    (hv : |teacherBoxIntegral (fun z => teacherField z * teacherLogit z) - v| ≤ 0.000008)
    (hu' : |u - 0.0699025| ≤ 0.00000049)
    (hv' : |v - 0.0442035| ≤ 0.00000049) :
    MomentBox (tau teacherLaw) (beta teacherLaw) := by
  have ⟨ht,hb⟩ := teacher_truncation
  unfold teacherBoxIntegral at hu hv
  rw [abs_lt] at ht hb
  rw [abs_le] at hu hv hu' hv'
  norm_num at ht hb
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


theorem basin_ridge_range {t b : ℝ} (h : MomentBox t b) (d : ℝ) :
    let a := 9*t/4-d
    let e := t/4-d
    let r := √(16*e) / √(16*a/31)
    (bandParams a (b-d) e ∧ a*r*(1+r) < 1) ↔
      (31*b-18*t)/23 < d ∧ d < t/4 := by
  intro a e r
  refine ⟨fun h' => (ridge_range h d).mp h'.1, fun hd => ?_⟩
  have hp := (ridge_range h d).mpr hd
  refine ⟨hp, ?_⟩
  obtain ⟨he,heb,hba,_,_,_⟩ := hp
  change 0 < e at he
  have ha : 0 < a := lt_trans he (lt_trans heb hba)
  have hs : a*r^2 = 31*e := by
    unfold r
    rw [div_pow,sq_sqrt (mul_nonneg (by norm_num) he.le),sq_sqrt (by positivity)]
    field_simp
  have hu : a + 93*e < 2 := by
    unfold a e
    obtain ⟨ht,ht',hb,hb'⟩ := h
    linarith [hd.1]
  nlinarith [mul_nonneg ha.le (sq_nonneg (r-1))]

end
end GaussianComparison.Attention.Shortcut
