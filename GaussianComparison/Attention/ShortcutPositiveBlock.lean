import GaussianComparison.Attention.ShortcutStackNorm

namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

def blockRadius (z : Fields) := √((teacherField z+teacherField z.swap)^2+
    (teacherField z-teacherField z.swap)^2)

def topWeight (z : Fields) := edgeLambda (teacherField z+teacherField z.swap)
    (teacherField z-teacherField z.swap)

def topCos (z : Fields) := (teacherField z-teacherField z.swap)/blockRadius z
def topSin (z : Fields) := (teacherField z+teacherField z.swap)/blockRadius z
def topProj (z w : Fields) : Fields :=
  (((1+topCos z)*w.1-topSin z*w.2)/2, ((1-topCos z)*w.2-topSin z*w.1)/2)

theorem radius_bounds (z : Fields) :
    0 < blockRadius z ∧ teacherField z+teacherField z.swap ≤ blockRadius z := by
  have hs := blockSum_pos z
  unfold blockSum at hs
  have hh : 0 < teacherField z+teacherField z.swap := by linarith
  have he : teacherField z+teacherField z.swap ≤ blockRadius z :=
    le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨hh.trans_le he,he⟩

theorem top_circle (z : Fields) : topCos z ^ 2 + topSin z ^ 2 = 1 := by
  unfold topCos topSin
  rw [div_pow,div_pow,← add_div,add_comm]
  have hr := (radius_bounds z).1
  rw [show blockRadius z ^ 2 = _ from sq_sqrt (by positivity :
    0 ≤ (teacherField z+teacherField z.swap)^2+(teacherField z-teacherField z.swap)^2)]
  exact div_self (by rw [← show blockRadius z ^ 2 = _ from sq_sqrt (by positivity :
    0 ≤ (teacherField z+teacherField z.swap)^2+(teacherField z-teacherField z.swap)^2)]
                     positivity)

theorem top_pair (z x y : Fields) :
    pairDot (topProj z x) (topProj z y) = pairDot (topProj z x) y := by
  unfold pairDot topProj
  linear_combination (x.1*y.1+x.2*y.2)/4 * top_circle z

theorem top_energy (z w : Fields) :
    fieldEnergy (topProj z w) = pairDot (topProj z w) w := by
  rw [← top_pair]
  simp [fieldEnergy,pairDot,sq]

theorem top_energy_range (z w : Fields) :
    0 ≤ fieldEnergy (topProj z w) ∧ fieldEnergy (topProj z w) ≤ fieldEnergy w := by
  constructor
  · unfold fieldEnergy; positivity
  · have he := top_energy z w
    unfold fieldEnergy pairDot at *
    linarith only [he,sq_nonneg (w.1-(topProj z w).1),sq_nonneg (w.2-(topProj z w).2)]

theorem top_dominates (z w : Fields) :
    blockForm z w ≤ topWeight z * fieldEnergy (topProj z w) := by
  have h := mul_nonneg (sub_nonneg.mpr (radius_bounds z).2)
    (sub_nonneg.mpr (top_energy_range z w).2)
  have hr := (radius_bounds z).1
  have hc : topCos z * blockRadius z = teacherField z-teacherField z.swap :=
    div_mul_cancel₀ _ hr.ne'
  have hs : topSin z * blockRadius z = teacherField z+teacherField z.swap :=
    div_mul_cancel₀ _ hr.ne'
  change _ ≤ ((teacherField z+teacherField z.swap+blockRadius z)/4)*_
  rw [top_energy] at h ⊢
  unfold blockForm pairDot blockMul topProj fieldEnergy at *
  dsimp only at *
  linear_combination h/4 - (w.1^2-w.2^2)/4 * hc + (w.1*w.2)/2 * hs


theorem spectral_square {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 0.5) (x y : ℝ) :
    -(spectralCost l)*y^2 ≤ l*x*y + l*x^2 - l^2*x^2/0.505 := by
  have hp : 0 < 0.505-l := by linarith
  unfold spectralCost
  rw [neg_mul,div_mul_eq_mul_div,neg_div' ,div_le_iff₀ (by positivity)]
  linear_combination (200/0.505) * mul_nonneg hl (sq_nonneg (2*(0.505-l)*x+0.505*y))

theorem spectral_pair {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 0.5) (x y : Fields) :
    -(spectralCost l)*fieldEnergy y ≤
      l*pairDot x y + l*fieldEnergy x - l^2*fieldEnergy x/0.505 := by
  unfold fieldEnergy pairDot
  linear_combination spectral_square hl hu x.1 y.1 + spectral_square hl hu x.2 y.2

theorem spectral_projected (z x y : Fields) :
    -(edgeFunction true z)*fieldEnergy (topProj z y) ≤
      topWeight z*pairDot (topProj z x) y + topWeight z*fieldEnergy (topProj z x) -
      topWeight z^2*fieldEnergy (topProj z x)/0.505 := by
  obtain ⟨hl,hu,_⟩ := edge_lambda_range z
  rw [← top_pair]
  exact spectral_pair hl (hu.trans (by norm_num)) _ _


def bulkVector (z : Fields) (b : Bool) (w : Fields) : Fields :=
  if b then (0.5*w.1,0.5*w.2) else
    (topWeight z * (topProj z w).1,topWeight z * (topProj z w).2)

def bulkCost (z : Fields) (b : Bool) (w : Fields) :=
  if b then 0.5*fieldEnergy w else topWeight z*fieldEnergy (topProj z w)

def splitCost (z y : Fields) :=
  edgeFunction true z * fieldEnergy (topProj z y) + 0.00001*(fieldEnergy y)^2

theorem bulk_self (z w : Fields) (b : Bool) :
    pairDot (bulkVector z b w) w = bulkCost z b w := by
  cases b
  · simp only [bulkVector,bulkCost,Bool.false_eq_true,↓reduceIte,top_energy,pairDot]
    ring
  · simp [bulkVector,bulkCost,pairDot,fieldEnergy]
    ring

theorem bulk_split (z w y : Fields) (b : Bool) :
    -(splitCost z y + (if b then 4100000 else 0)) ≤
      pairDot (bulkVector z b w) y + bulkCost z b w - fieldEnergy (bulkVector z b w)/0.505 := by
  unfold splitCost
  cases b
  · simp only [bulkVector,bulkCost,Bool.false_eq_true,↓reduceIte]
    have h := spectral_projected z w y
    unfold fieldEnergy pairDot at *
    linear_combination h + 0.00001 * sq_nonneg (y.1^2+y.2^2)
  · simp only [bulkVector,bulkCost,↓reduceIte]
    have h := spectral_pair (by norm_num : (0:ℝ) ≤ 0.5) le_rfl w y
    have he : 0 ≤ edgeFunction true z := by
      obtain ⟨ha,hb,_⟩ := edge_lambda_range z
      exact div_nonneg (mul_nonneg (by norm_num) ha)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr (hb.trans (by norm_num))))
    have hi := mul_nonneg he (top_energy_range z y).1
    have hh : spectralCost 0.5*fieldEnergy y ≤ 0.00001*fieldEnergy y^2+4100000 := by
      norm_num [spectralCost]
      nlinarith [sq_nonneg (fieldEnergy y-631250)]
    unfold fieldEnergy pairDot at *
    linear_combination h + hh + hi

end
end GaussianComparison.Attention.Shortcut
