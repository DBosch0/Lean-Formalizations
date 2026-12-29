import GaussianComparison.Attention.ShortcutSparseLaw
namespace GaussianComparison.Attention.Shortcut
open Real Finset ContinuousLinearMap MeasureTheory ProbabilityTheory Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n d m : ℕ} {s : Finset (Fin n)}

theorem sparse_entropy (hm : 0 < m) (hm' : (m:ℝ) ≤ 0.0000000001*n)
    (hn : (n:ℝ) ≤ 5*d) :
    (201:ℝ)^(m*2) * (2*exp (-(d:ℝ)/64)) ≤
      2*exp (-7*m*deleteLog ((m:ℝ)/n)) := by
  have hp : 0 < (m:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by linarith
  let δ := (m:ℝ)/n
  have ha : 0 < δ := by unfold δ; positivity
  have hb : δ ≤ 0.0000000001 := (div_le_iff₀ hn').mpr hm'
  have hh := delete_log_moment ha (by linarith) 2
  norm_num [Nat.factorial] at hh
  have hi : δ*deleteLog δ ≤ 0.0001 := by
    have he : (δ*deleteLog δ)^2 ≤ 0.0000000001*6 := by
      linarith only [mul_le_mul hb hh (by positivity) (by norm_num)]
    nlinarith
  have hj : (m:ℝ)*deleteLog δ ≤ 0.0001*n := by
    have ht := mul_le_mul_of_nonneg_right hi hn'.le
    rw [mul_right_comm,show δ*(n:ℝ) = m from div_mul_cancel₀ _ hn'.ne'] at ht
    exact ht
  rw [← exp_log (show (0:ℝ) < 201 by norm_num),← exp_natCast_mul,mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  push_cast
  linarith only [hj,hm',hn,hn',mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<201)) hp.le]

def SparseLower (X : Fin n → Example E) (s : Finset (Fin n)) (u : E) :=
  ∀ q : SparseVec s, √(n:ℝ)/20*‖q‖ ≤ ‖adjoint (readMap X s u) q‖

theorem lower_from_net (X : Fin n → Example E) (s : Finset (Fin n))
    (hm : (s.card:ℝ) ≤ 0.0000000001*n) (ha : ‖readMap X s 0‖ ≤ 4*√(n:ℝ))
    (h : ∀ x : SparseVec s, ‖x‖ = 1 → ∃ q, dist x q ≤ 0.01 ∧
      √(n:ℝ)/8 ≤ ‖adjoint (readMap X s 0) q‖) {u : E} (hu : ‖u‖ ≤ 1) :
    SparseLower X s u := by
  let A := adjoint (readMap X s 0)
  let B := adjoint (readMap X s u)
  have hab : ‖B-A‖ ≤ 0.01*√(n:ℝ) := by
    unfold A B
    rw [← map_sub,adjoint.norm_map]
    refine (readMap_shift X s hu).trans (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi (x : SparseVec s) (hx : ‖x‖ = 1) : √(n:ℝ)/20 ≤ ‖B x‖ := by
    obtain ⟨q,hq,hh⟩ := h x hx
    rw [dist_eq_norm] at hq
    have h₁ := (A.le_opNorm (x-q)).trans (mul_le_mul
      (show ‖A‖ ≤ 4*√(n:ℝ) by unfold A; rw [adjoint.norm_map]; exact ha) hq
        (norm_nonneg _) (by positivity))
    have h₂ := ((B-A).le_opNorm x).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))
    rw [map_sub] at h₁
    rw [sub_apply,hx] at h₂
    change √(n:ℝ)/8 ≤ ‖A q‖ at hh
    linarith only [h₁,h₂,hh,norm_sub_norm_le (A q) (A x),norm_sub_norm_le (A x) (B x),
      norm_sub_rev (A q) (A x),norm_sub_rev (A x) (B x),sqrt_nonneg (n:ℝ)]
  intro q
  by_cases hq : q = 0
  · simp [hq]
  have hp := norm_pos_iff.mpr hq
  have hh := hi (‖q‖⁻¹ • q) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ hp.ne'])
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← div_eq_inv_mul] at hh
  exact (le_div_iff₀ hp).mp hh


def sparseBad (v : E) (d : ℝ) (s : Finset (Fin n)) :=
  {X : TrainingPairs E n | (s.card:ℝ) ≤ 0.0000000001*n ∧
    ‖readMap (sampleDesign v d X) s 0‖ ≤ 4*√(n:ℝ) ∧
      ∃ u, ‖u‖ ≤ 1 ∧ ¬ SparseLower (sampleDesign v d X) s u}

variable [MeasurableSpace E] [BorelSpace E]

theorem sparse_subset_tail (b : OrthonormalBasis (Fin d) ℝ E) (hn : (n:ℝ) ≤ 5*d)
    (v : E) (hs : s.Nonempty) :
    (sampleLaw (tokenLaw E) n).real (sparseBad v d s) ≤
      2*exp (-7*s.card*deleteLog ((s.card:ℝ)/n)) := by
  classical
  by_cases hm : (s.card:ℝ) ≤ 0.0000000001*n
  swap
  · simp [sparseBad,hm]; positivity
  obtain ⟨C,hc,hd,ht⟩ := GaussianComparison.Static.net_of_bounded
    (S := {x : SparseVec s | ‖x‖ = 1}) (by norm_num : (0:ℝ) < 0.01) zero_le_one
    (fun _ hx => le_of_eq hx)
  have hi : (C.card:ℝ) ≤ 201^(s.card*2) := by
    simpa [SparseVec,show (1:ℝ)+2/0.01 = 201 by norm_num] using hd
  let D := fun q : ↥C => {X : TrainingPairs E n |
      ‖adjoint (readMap (sampleDesign v d X) s 0) q.val‖ < √(n:ℝ)/8}
  have hh : sparseBad v d s ⊆ ⋃ q, D q := by
    rintro X ⟨_,hx,u,hu,hf⟩
    by_contra he
    apply hf
    refine lower_from_net _ _ hm hx ?_ hu
    intro x h
    obtain ⟨q,hq,hq'⟩ := ht x h
    exact ⟨q,hq',le_of_not_gt fun hlt => he (Set.mem_iUnion.mpr ⟨⟨q,hq⟩,hlt⟩)⟩
  refine (measureReal_mono hh).trans ((measureReal_iUnion_fintype_le D).trans ?_)
  apply (sum_le_sum (s := univ) fun q : ↥C => fun _ =>
    sparse_test b hn v (show ‖q.val‖ = 1 from hc q.property)).trans
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans
    (sparse_entropy (card_pos.mpr hs) hm hn)


theorem sparse_union (b : OrthonormalBasis (Fin d) ℝ E) (hn : (n:ℝ) ≤ 5*d)
    (hp : 0 < n) (v : E) :
    (sampleLaw (tokenLaw E) n).real {X | ¬∀ s : Finset (Fin n), s.Nonempty →
      X ∉ sparseBad v d s} ≤ 2004/(n:ℝ)^4 := by
  refine le_trans (measureReal_mono ?_) (subset_family _ hp
    (fun s _ => sparseBad v d s) (fun s hs _ => sparse_subset_tail b hn v hs))
  intro X hx
  by_contra he
  exact hx fun s hs h => he ⟨s,hs,0,Nat.zero_le _,h⟩

end
end GaussianComparison.Attention.Shortcut
