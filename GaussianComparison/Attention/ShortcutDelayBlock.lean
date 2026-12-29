import GaussianComparison.Attention.ShortcutDelayAxis
namespace GaussianComparison.Attention.Shortcut
open Module Metric ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (P : Submodule ℝ E) (Q : Submodule ℝ (Channel n))
  (A M : ChannelMap E n) (w : E) (a : Channel n)

def freeBlock (P : Submodule ℝ E) (Q : Submodule ℝ (Channel n))
    (A M : ChannelMap E n) : ChannelMap E n :=
  A + Qᗮ.starProjection.comp (M.comp Pᗮ.starProjection)

def addColumn (P : Submodule ℝ E) (Q : Submodule ℝ (Channel n))
    (A : ChannelMap E n) (w : E) (z : Channel n) : ChannelMap E n :=
  A + rankOne ℝ (Qᗮ.starProjection z) (freshAxis P w)

def addRow (P : Submodule ℝ E) (Q : Submodule ℝ (Channel n))
    (A : ChannelMap E n) (a : Channel n) (z : E) : ChannelMap E n :=
  A + rankOne ℝ (freshAxis Q a) (Pᗮ.starProjection z)

theorem block_weight (hw : w ∈ P) : freeBlock P Q A M w = A w := by
  simp [freeBlock,unseen_zero P hw]

theorem block_score (ha : a ∈ Q) :
    adjoint (freeBlock P Q A M) a = adjoint A a := by
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left,adjoint_inner_left]
  simp only [freeBlock,add_apply,comp_apply,inner_add_right,← Qᗮ.inner_starProjection_left_eq_right,unseen_zero Q ha,inner_zero_left,add_zero]

theorem block_column (z : Channel n) :
    freeBlock P Q A (replaceColumn (freshAxis P w) z M) =
    freeBlock (enlarge P w) Q (addColumn P Q A w z) M := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [freeBlock,replaceColumn,addColumn,comp_apply,add_apply,rankOne_apply,
    unseen_enlarge,outside_inner P (axis_outside P w)]
  simp only [map_add,map_sub,map_smul]
  module

theorem block_row (z : E) :
    freeBlock P Q A (replaceRow (freshAxis Q a) z M) =
    freeBlock P (enlarge Q a) (addRow P Q A a z) M := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [freeBlock,replaceRow,addRow,comp_apply,add_apply,rankOne_apply,
    unseen_enlarge,map_add,map_smul,inner_sub_left,adjoint_inner_left,
    Submodule.starProjection_eq_self_iff.mpr (axis_outside Q a),
    Pᗮ.inner_starProjection_left_eq_right]
  module

theorem column_answer (z : Channel n) :
    freeBlock (enlarge P w) Q (addColumn P Q A w z) M w =
    A w + ‖Pᗮ.starProjection w‖ • Qᗮ.starProjection z := by
  rw [block_weight _ _ _ _ _ (enlarge_self _ _),addColumn,add_apply,rankOne_apply,fresh_dot]

theorem row_answer (z : E) :
    adjoint (freeBlock P (enlarge Q a) (addRow P Q A a z) M) a =
    adjoint A a + ‖Qᗮ.starProjection a‖ • Pᗮ.starProjection z := by
  rw [block_score _ _ _ _ _ (enlarge_self _ _)]
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left,inner_add_left,adjoint_inner_left,addRow,add_apply,rankOne_apply,
    inner_add_right,real_inner_smul_right,real_inner_smul_left,← real_inner_comm a (freshAxis Q a),
    fresh_dot,mul_comm]


def Revealed (P : Submodule ℝ E) (Q : Submodule ℝ (Channel n)) (A : ChannelMap E n) :=
  ∀ x ∈ Pᗮ, A x ∈ Q

theorem revealed_column (h : Revealed P Q A) (z : Channel n) :
    Revealed (enlarge P w) Q (addColumn P Q A w z) := by
  intro x hx
  have he := ((enlarge P w).mem_orthogonal x).mp hx (freshAxis P w) (fresh_enlarged P w)
  rw [addColumn,add_apply,rankOne_apply,he,zero_smul,add_zero]
  exact h x (Submodule.orthogonal_le (show P ≤ enlarge P w from le_sup_left) hx)

theorem revealed_row (h : Revealed P Q A) (z : E) :
    Revealed P (enlarge Q a) (addRow P Q A a z) := by
  intro x hx
  rw [addRow,add_apply,rankOne_apply]
  exact (enlarge Q a).add_mem ((show Q ≤ enlarge Q a from le_sup_left) (h x hx))
    ((enlarge Q a).smul_mem _ (fresh_enlarged Q a))

theorem revealed_transpose (h : Revealed P Q A) :
    adjoint A a ∈ P ⊔ Q.map (adjoint A).toLinearMap := by
  have hh : adjoint A (Qᗮ.starProjection a) ∈ P := by
    rw [← Submodule.orthogonal_orthogonal P]
    apply (Pᗮ.mem_orthogonal _).mpr
    intro x hx
    rw [real_inner_comm,adjoint_inner_left,real_inner_comm]
    exact (Q.mem_orthogonal _).mp (Qᗮ.starProjection_apply_mem a) _ (h x hx)
  rw [Submodule.starProjection_orthogonal,sub_apply,id_apply,map_sub] at hh
  exact Submodule.mem_sup.mpr ⟨_,hh,_,⟨_,Q.starProjection_apply_mem a,rfl⟩,sub_add_cancel _ _⟩

end
end GaussianComparison.Attention.Shortcut
