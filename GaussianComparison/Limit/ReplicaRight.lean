/- Quantitative control of the actual right overlap for two independent
selected marks, on the good-code event. -/
import GaussianComparison.Limit.ReplicaMass
import GaussianComparison.Limit.ReplicaTransverse
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode Outer
variable {p m : ℕ}

def repeatsOrFar (r ε : ℝ) (C : Code p m) (w : Fin m → ℝ) :=
  ∑ i, ∑ j, if i = j ∨ 3*ε < |gR0 C i j - r^2| then w i*w j else 0

private theorem sum_bound {r ε t : ℝ} (C : Code p m) (w : Fin m → ℝ)
    (W : Mat p 1 → ℝ) (V : Mat p 1 × Mat p 1 → ℝ)
    (_hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (ht : 0 ≤ t)
    (hW : totalOne W C ≤ 1) (hV : totalTwo V C ≤ 1) (hv : ∀ z, 0 ≤ V z)
    (h1 : ∀ i, w i*w i ≤ t*(w i + W (C i)))
    (h2 : ∀ i j, 3*ε < |gR0 C i j-r^2| → w i*w j ≤ t*V (C i,C j)) :
    repeatsOrFar r ε C w ≤ 3*t := by
  let D := fun i j => (if i = j then t*(w i + W (C i)) else 0) +
    t * omitDiag i j (V (C i,C j))
  refine le_trans (b := ∑ i, ∑ j, D i j) (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) ?_
  · by_cases h : i = j
    · subst j; simpa [D,omitDiag] using h1 i
    simp only [D,omitDiag,ite_false,zero_add,h,false_or]
    split
    · exact h2 _ _ ‹_›
    exact mul_nonneg ht (hv _)
  have he : ∑ i, ∑ j, D i j = t*((∑ i, w i)+totalOne W C)+ t*totalTwo V C := by
    simp only [D,sum_add_distrib,sum_ite_eq,Finset.mem_univ,ite_true,← mul_sum,
      totalOne,totalTwo]
  rw [he,hs]
  nlinarith

def budget (r γ η v : ℝ) := slope r*v - γ - peakRate r + 2*η
def W1 (hp : 2 ≤ p) (r γ η : ℝ) := boostedWeight r γ η (axis0 hp) (ortho hp)
def W2 (hp : 2 ≤ p) (r γ η : ℝ) (z : Mat p 1 × Mat p 1) :=
  W1 hp r γ η z.1 * boostedWeight r γ η (axis0 hp) (rest hp z.1) z.2

private theorem w_exp (hp : 2 ≤ p) (r γ η : ℝ) (e : Fin p → ℝ) (R : Mat p 1) :
    boostedWeight r γ η (axis0 hp) e R = exp (p * (budget r γ η (cosine (axis0 hp) R)
      + ((cosine (axis0 hp) R-r)^2+(cosine e R)^2)/2 - 4*η)) := by
  unfold boostedWeight boosted boost budget
  rw [← exp_add]; congr 1; ring

private theorem exp_bad {ε r v w a b η : ℝ} (he : 0 < ε) (hd : 18*η ≤ ε^2)
    (h : ε < |v-r| ∨ ε < |w-r| ∨ ε < |b|) :
    9*η ≤ ((v-r)^2+a^2)/2 + ((w-r)^2+b^2)/2 := by
  have hh (t : ℝ) (ht : ε < |t|) : ε^2 ≤ t^2 := by
    simpa using pow_le_pow_left₀ he.le ht.le 2
  rcases h with h|h|h
  · linarith [hh _ h,sq_nonneg a,sq_nonneg (w-r),sq_nonneg b]
  · linarith [hh _ h,sq_nonneg a,sq_nonneg (v-r),sq_nonneg b]
  linarith [hh _ h,sq_nonneg a,sq_nonneg (v-r),sq_nonneg (w-r)]

set_option maxHeartbeats 600000 in
theorem right_good (hp : 2 ≤ p) {r γ η ε : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (he : 0 < ε) (hη : 0 < η) (hd : 18*η ≤ ε^2)
    (hg : slope r * ε + 3*η ≤ γ - Cf r)
    (C : Code p m) (hc : ∀ i, sqn (C i) = p)
    (hW : totalOne (W1 hp r γ η) C ≤ 1) (hV : totalTwo (W2 hp r γ η) C ≤ 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hb : ∀ i, w i ≤ exp (p * budget r γ η (cosine (axis0 hp) (C i)))) :
    repeatsOrFar r ε C w ≤ 3 * exp (-(p*η)) := by
  let v := fun i => cosine (axis0 hp) (C i)
  have hpu : 0 < p := by omega
  have hv (i) : |v i| ≤ 1 := cosine_unit hpu (sum_e0_sq hpu) (hc i)
  have hu (i) : w i ≤ 1 := (single_le_sum (fun j _ => hw j) (mem_univ i)).trans hs.le
  have hnn (R) : 0 ≤ W1 hp r γ η R := by unfold W1 boostedWeight boosted; positivity
  apply sum_bound C w _ _ hw hs (exp_pos _).le hW hV
  · intro z; unfold W2 W1 boostedWeight boosted; positivity
  · intro i
    by_cases h : |v i-r| ≤ ε
    · have hsmall : w i ≤ exp (-(p*η)) := by
        apply (hb i).trans
        rw [exp_le_exp,← mul_neg]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hsl : 0 ≤ slope r := div_nonneg hr (by nlinarith)
        change budget r γ η (v i) ≤ _
        unfold budget peakRate
        linarith [mul_le_mul_of_nonneg_left (abs_le.mp h).2 hsl]
      exact mul_le_mul hsmall (le_add_of_nonneg_right (hnn _)) (hw _) (exp_pos _).le
    refine (mul_le_of_le_one_left (hw i) (hu i)).trans ((hb i).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hw i)) (exp_pos _).le)
    rw [W1,w_exp,← exp_add,exp_le_exp]
    have hq : ε^2 ≤ (v i-r)^2 := by simpa using pow_le_pow_left₀ he.le (le_of_not_ge h) 2
    have hh : 5*η ≤ ((v i-r)^2+(cosine (ortho hp) (C i))^2)/2 := by
      linarith [sq_nonneg (cosine (ortho hp) (C i))]
    unfold v at hh
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg p)]
  intro i j hij
  have hg' : ε < |v i-r| ∨ ε < |v j-r| ∨ ε < |cosine (rest hp (C i)) (C j)| := by
    by_contra! h
    have hh := root_overlap (hv j) (by rw [abs_of_nonneg hr]; exact hr'.le : |r| ≤ 1)
      h.1 h.2.1 ((transverse_bound hp (hc i) (C j)).trans h.2.2)
    change |v i*v j + (gR0 C i j - v i*v j) - r^2| ≤ _ at hh
    rw [add_sub_cancel] at hh
    exact hij.not_ge hh
  refine (mul_le_mul (hb i) (hb j) (hw _) (exp_pos _).le).trans ?_
  rw [W2,W1,w_exp,w_exp,← exp_add,← exp_add,← exp_add,exp_le_exp]
  have hq := exp_bad (a := cosine (ortho hp) (C i)) he hd hg'
  unfold v at hq
  linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg p)]
end GaussianComparison.Limit.Replica
