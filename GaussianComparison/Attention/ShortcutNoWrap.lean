import GaussianComparison.Attention.ShortcutShellSquare

/-! Paper VII. Uniqueness of the four signed integer sums given the shell residues. -/
namespace GaussianComparison.Attention.Shortcut
noncomputable section

theorem grid_target_bound (z : ℤ) : |gridTarget z| ≤ 10^34 := by
  have ht := grid_prob_range z.natAbs
  unfold gridTarget gridScale
  unfold gridScale at ht
  rw [abs_le]
  dsimp only
  split <;> omega

private theorem value_bound (k : TeacherIndex) {i j t u : ℤ} (hi : |i| ≤ 1536) (hj : |j| ≤ 1536)
    (ht : |t| ≤ 10^34) (hu : |u| ≤ 10^34) :
    |integerValue k t u i j| ≤ 10^111 := by
  have hs := (abs_add_le t u).trans (add_le_add ht hu)
  have hx : |2*t*i-(t+u)*j| ≤ 10^38 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ht (abs_nonneg 2)) hi
      (abs_nonneg _) (by positivity)) (mul_le_mul hs hj (abs_nonneg _) (by positivity))).trans
    norm_num
  have hy : |2*u*j-(t+u)*i| ≤ 10^38 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hu (abs_nonneg 2)) hj
      (abs_nonneg _) (by positivity)) (mul_le_mul hs hi (abs_nonneg _) (by positivity))).trans
    norm_num
  generalize ex : 2*t*i-(t+u)*j = x at hx
  generalize ey : 2*u*j-(t+u)*i = y at hy
  cases k
  · exact ht.trans (by norm_num)
  · change |t*i*(i-j)| ≤ _
    rw [abs_mul,abs_mul]
    apply (mul_le_mul (mul_le_mul ht hi (abs_nonneg _) (by positivity))
      ((abs_sub i j).trans (add_le_add hi hj)) (abs_nonneg _) (by positivity)).trans
    norm_num
  · simp only [integerValue]
    rw [ex,ey]
    apply (abs_add_le _ _).trans
    simp only [abs_pow]
    exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx 2)
      (pow_le_pow_left₀ (abs_nonneg _) hy 2)).trans (by norm_num)
  · simp only [integerValue]
    rw [ex,ey]
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    simp only [abs_mul,abs_pow]
    calc
      _ ≤ |(2:ℤ)| *10^34*(10^38)^2 + |(2:ℤ)| *(10^34+10^34)*10^38*10^38 +
          |(2:ℤ)| *10^34*(10^38)^2 := by gcongr
      _ ≤ _ := by norm_num


theorem integer_node_bound (k : TeacherIndex) {i j : ℤ} (hi : |i| ≤ 1536) (hj : |j| ≤ 1536) :
    |integerNode k i j| ≤ 10^175 := by
  have hf (x : ℤ) : |(integerFactor x : ℤ)| ≤ 10^32 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast grid_exp_range (2*x^2).natAbs
  unfold integerNode
  rw [abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul (hf i) (hf j) (by positivity) (by positivity))
    (value_bound k hi hj (grid_target_bound _) (grid_target_bound _))
    (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem integer_sum_bound {f : ℤ → ℤ} {B : ℤ} (h : ∀ i, |i| ≤ 1536 → |f i| ≤ B) :
    |integerSum 768 f| ≤ 10^5*B := by
  have hb : 0 ≤ B := (abs_nonneg _).trans (h 0 (by norm_num))
  unfold integerSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range 768, 90*B := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      have hu (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ 4) :
          -(B) ≤ f (edgeIndex i+j) ∧ f (edgeIndex i+j) ≤ B := by
        apply abs_le.mp
        apply h
        rw [abs_le]
        unfold edgeIndex
        omega
      have h₀ := hu 0 le_rfl (by norm_num)
      rw [add_zero] at h₀
      have h₁ := hu 1 (by norm_num) (by norm_num)
      have h₂ := hu 2 (by norm_num) (by norm_num)
      have h₃ := hu 3 (by norm_num) (by norm_num)
      have h₄ := hu 4 (by norm_num) le_rfl
      rw [integerPanel,abs_le]
      omega
    _ ≤ _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; norm_num; linarith

theorem integer_bound (k : TeacherIndex) : |integerRule k| ≤ 10^185 := by
  unfold integerRule
  apply (integer_sum_bound (B := 10^5*10^175) ?_).trans (by norm_num)
  exact fun _ hj => integer_sum_bound (fun _ hi => integer_node_bound k hi hj)

theorem candidate_unique (k : TeacherIndex)
    (h : (integerRule k : ShellRing) = (candidateNumerator k : ShellRing)) :
    integerRule k = candidateNumerator k := by
  have ht := ((ZMod.intCast_eq_intCast_iff _ _ shellBase).mp h).dvd
  have hc : |candidateNumerator k| ≤ 10^185 := by cases k <;> decide +kernel
  have he := (abs_sub _ _).trans (add_le_add hc (integer_bound k))
  have hb : (10:ℤ)^185 + 10^185 < shellBase := by decide +kernel
  have hu := he.trans_lt hb
  rw [← Int.natCast_natAbs] at hu
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht (by omega))).symm

theorem rule_of_shells {a b c d : ℕ} (h : ShellCert 1 1536 a b c d)
    (ht : ∀ k, signedNode k 0 0 + (shellSelect a b c d k : ℤ) = candidateNumerator k)
    (k : TeacherIndex) : integerRule k = candidateNumerator k := by
  apply candidate_unique
  rw [integer_square,square_shells,h,← ht k,Int.cast_add,Int.cast_natCast]
end
end GaussianComparison.Attention.Shortcut
