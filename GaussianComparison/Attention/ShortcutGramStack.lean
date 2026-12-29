import GaussianComparison.Attention.ShortcutGramInteger
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

theorem gram_sum_le {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (z : ι → ℝ) {L : ℝ}
    (hs : ∀ j k, K j k = K k j) (hl : ∀ j, ∑ k, |K j k| ≤ L) :
    ∑ j, ∑ k, K j k * (z j*z k) ≤ L * ∑ j, z j^2 := by
  have h (j k : ι) : 2*(K j k*(z j*z k)) ≤ |K j k| *z j^2+|K k j| *z k^2 := by
    rw [← hs j k]
    rcases le_total 0 (K j k) with ha|ha
    · rw [abs_of_nonneg ha]; linarith [mul_nonneg ha (sq_nonneg (z j-z k))]
    · rw [abs_of_nonpos ha]; linarith [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (z j+z k))]
  have ht := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun k _ => h j k))
  simp only [← Finset.mul_sum,sum_add_distrib] at ht
  rw [sum_comm (f := fun j k => |K k j| *z k^2)] at ht
  have hb : ∑ j, ∑ k, |K j k| *z j^2 ≤ L*∑ j, z j^2 := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hl j) (sq_nonneg _)
  linarith

theorem gram_energy (Y : ℕ → PassageSpace) (m : ℕ) (z : PassageSpace) :
    ∑ i ∈ range m, ⟪Y i,z⟫_ℝ^2 =
    ∑ j, ∑ k, (∑ i ∈ range m, Y i j*Y i k)*(z j*z k) := by
  simp only [PiLp.inner_apply,Real.inner_apply,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

theorem split_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = ∑ j : Fin n, (f (2*j.val)+f (2*j.val+1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (2*i)+f (2*i+1))]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,add_assoc]

structure GramChecks (s : PassageSeed) (j n : ℕ) : Prop where
  check : ∀ k < n, gramTest s (j+k) = true

theorem GramChecks.stack {s : PassageSeed} (h : GramChecks s 0 128) (hc : CacheBatch s 0 1024)
    (z : PassageSpace) : ∑ i, pairFieldsSq (passageDesign s i) 0 z ≤ 1280*‖z‖^2 := by
  have hh : ∑ i ∈ range (2*512), ⟪passageVector s i,z⟫_ℝ^2 ≤ 1280*‖z‖^2 := by
    rw [gram_energy,EuclideanSpace.norm_eq,sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs,sq_abs]
    apply gram_sum_le
    · intro j k; simp_rw [mul_comm (passageVector s _ j)]
    · intro j
      refine le_trans ?_ (hc.gram j.isLt (by simpa using h.check j j.isLt))
      unfold gramRow
      exact le_of_eq (sum_congr rfl fun k _ => congrArg abs (sum_congr rfl fun i _ => by
        change (unbias s i j.val/(passageUnit:ℝ))*passageVector s i k = _
        ring))
  rw [split_pairs] at hh
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hh
  rw [pairFieldsSq,add_zero,sub_zero,(passage_tokens s i).1,(passage_tokens s i).2,
    ← passage_vector_eq s i 0,← passage_vector_eq s i 1]
  rfl

theorem gram_checks {s : PassageSeed} {i k : ℕ}
    (h : digitRun (fun j => gramTest s (Nat.add i j)) k = true) : GramChecks s i k :=
  ⟨(digit_run _ _).mp h⟩

theorem GramChecks.join {s : PassageSeed} {i k m : ℕ}
    (h : GramChecks s i k) (h' : GramChecks s (i+k) m) : GramChecks s i (k+m) := by
  constructor
  intro j hj
  by_cases h₀ : j < k
  · exact h.check _ h₀
  rw [show i+j=i+k+(j-k) by omega]
  exact h'.check _ (by omega)
end
end GaussianComparison.Attention.Shortcut
