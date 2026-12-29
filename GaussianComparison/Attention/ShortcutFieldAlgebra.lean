import GaussianComparison.Attention.ShortcutModeTest

namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {X : Fin n → Example E} {B C : ℝ} {u v w : E}

theorem selected_sq_eq (X : Fin n → Example E) (s : Finset (Fin n)) (u w : E) :
    ‖selectedFields X s u w‖^2 = ∑ i ∈ s, pairFieldsSq (X i) u w := by
  rw [EuclideanSpace.norm_eq,sq_sqrt (by positivity),Fintype.sum_prod_type]
  simp only [selectedFields,WithLp.ofLp_toLp,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Real.norm_eq_abs,sq_abs]
  rw [← Finset.sum_attach s (fun i => pairFieldsSq (X i) u w)]
  rfl

def fieldWeight (s : Finset (Fin n)) :=
  √((s.card:ℝ)*(deleteLog ((s.card:ℝ)/n))^3)

theorem fieldWeight_sq {s : Finset (Fin n)} (hs : s.Nonempty) :
    fieldWeight s^2 = (s.card:ℝ)*(deleteLog ((s.card:ℝ)/n))^3 := by
  have hp := Finset.card_pos.mpr hs
  have hh : s.card ≤ n := by simpa using s.card_le_univ
  have hn : 0 < n := hp.trans_le hh
  have hd := delete_log_ge (show 0 < (s.card:ℝ)/n by positivity)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hh))
  have he : 0 < deleteLog ((s.card:ℝ)/n) := by linarith
  exact sq_sqrt (by positivity)

theorem fieldMoments_iff :
    FieldMoments X w B ↔ ‖w‖ ≤ B ∧ ∀ g : E, ‖g‖ ≤ 1 → ∀ s : Finset (Fin n), s.Nonempty →
      ‖selectedFields X s g w‖ ≤ B*fieldWeight s := by
  constructor
  · rintro ⟨hw,h⟩
    refine ⟨hw,fun g hg s hs => ?_⟩
    have hp := (norm_nonneg _).trans hw
    apply le_of_sq_le_sq _ (show 0 ≤ B*fieldWeight s from mul_nonneg hp (sqrt_nonneg _))
    rw [selected_sq_eq,mul_pow,fieldWeight_sq hs]
    linarith only [h g hg s hs]
  · rintro ⟨hw,h⟩
    refine ⟨hw,fun g hg s hs => ?_⟩
    have hi := pow_le_pow_left₀ (norm_nonneg _) (h g hg s hs) 2
    rw [selected_sq_eq,mul_pow,fieldWeight_sq hs] at hi
    linarith only [hi]

theorem FieldMoments.mono (h : FieldMoments X w B) (hc : B ≤ C) : FieldMoments X w C := by
  rw [fieldMoments_iff] at h ⊢
  exact ⟨h.1.trans hc,fun g hg s hs => (h.2 g hg s hs).trans
    (mul_le_mul_of_nonneg_right hc (sqrt_nonneg _))⟩

theorem FieldMoments.add (h : FieldMoments X v B) (k : FieldMoments X w C) :
    FieldMoments X (v+w) (B+C) := by
  rw [fieldMoments_iff] at h k ⊢
  refine ⟨(norm_add_le _ _).trans (add_le_add h.1 k.1),fun g hg s hs => ?_⟩
  have he : selectedFields X s g (v+w) = selectedFields X s g v + selectedFields X s g w := by
    ext ⟨i,j⟩
    fin_cases j <;> simp [selectedFields,inner_add_right]
  rw [he,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 g hg s hs) (k.2 g hg s hs))

theorem FieldMoments.smul (h : FieldMoments X v B) (a : ℝ) :
    FieldMoments X (a • v) (|a| * B) := by
  rw [fieldMoments_iff] at h ⊢
  refine ⟨?_,fun g hg s hs => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
  have he : selectedFields X s g (a • v) = a • selectedFields X s g v := by
    ext ⟨i,j⟩
    fin_cases j <;> simp [selectedFields,real_inner_smul_right]
  rw [he,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 g hg s hs) (abs_nonneg _)

theorem FieldMoments.finSum {ι : Type*} (s : Finset ι) {f : ι → E} {b : ι → ℝ}
    (h : ∀ i ∈ s, FieldMoments X (f i) (b i)) :
    FieldMoments X (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FieldMoments,SubsetTail,pairFieldsSq]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))


theorem PowerFields.iter {M : E →L[ℝ] E} {l : ℝ} (h : PowerFields X M l v C)
    (hl : 0 < l) (i : ℕ) : FieldMoments X (M^[i] v) (l^i*pathConstant C) := by
  have ht := (h i).smul (l^i)
  rwa [flight_linear,smul_smul,mul_inv_cancel₀ (by positivity),one_smul,abs_of_pos (by positivity)] at ht

theorem FieldMoments.six {a : ℝ} (h : FieldMoments X v (a*B)) (hu : ‖u‖ ≤ 1) :
    ∑ i, fieldSize (X i) u v ^ 6 ≤ n*(√(momentFactor (B^2) 3)*a^3)^2 := by
  have hp : 0 ≤ momentFactor (B^2) 3 := by unfold momentFactor; positivity
  rw [mul_pow,Real.sq_sqrt hp]
  apply (h.sum hu 3).trans
  exact le_of_eq (by unfold momentFactor; ring)

end
end GaussianComparison.Attention.Shortcut
