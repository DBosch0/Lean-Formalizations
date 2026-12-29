import GaussianComparison.Attention.ShortcutDelayGradient
import GaussianComparison.Attention.ShortcutDelayNoise
namespace GaussianComparison.Attention.Shortcut
open Module Metric ContinuousLinearMap InnerProductSpace Real
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (P : Submodule ℝ E) (Q : Submodule ℝ (Channel n))
  (A M : ChannelMap E n) (w u : E) (a : Channel n)

def knownSpan := enlarge (enlarge P w ⊔ Q.map (adjoint A).toLinearMap) u

theorem known_includes : enlarge P w ≤ knownSpan P Q A w u :=
  le_trans le_sup_left le_sup_left

theorem known_rank :
    finrank ℝ (knownSpan P Q A w u) ≤ finrank ℝ P + finrank ℝ Q + 2 := by
  have h := enlarge_rank (enlarge P w ⊔ Q.map (adjoint A).toLinearMap) u
  have hi := (enlarge P w).finrank_sup_add_finrank_inf_eq (Q.map (adjoint A).toLinearMap)
  have hm := Submodule.finrank_map_le (adjoint A).toLinearMap Q
  have he := enlarge_rank P w
  unfold knownSpan
  omega

theorem known_transpose (h : Revealed P Q A) (z : Channel n) :
    adjoint (addColumn P Q A w z) a ∈ knownSpan P Q A w u := by
  have he : adjoint (addColumn P Q A w z) a =
      adjoint A a + ⟪Qᗮ.starProjection z,a⟫_ℝ • freshAxis P w := by
    apply ext_inner_right ℝ
    intro x
    rw [adjoint_inner_left,addColumn,add_apply,rankOne_apply,inner_add_right,
      inner_add_left,adjoint_inner_left,real_inner_smul_right,real_inner_smul_left,
      real_inner_comm a (Qᗮ.starProjection z),mul_comm]
  rw [he]
  apply Submodule.add_mem
  · have hi : P ⊔ Q.map (adjoint A).toLinearMap ≤ knownSpan P Q A w u :=
      le_trans (sup_le_sup_right (show P ≤ enlarge P w from le_sup_left) _) le_sup_left
    exact hi (revealed_transpose P Q A a h)
  · exact Submodule.smul_mem _ _ (known_includes P Q A w u (fresh_enlarged P w))

theorem unseen_nested {W : Submodule ℝ E} (hi : P ≤ W) (y : E) :
    Wᗮ.starProjection (Pᗮ.starProjection y) = Wᗮ.starProjection y := by
  rw [Submodule.starProjection_orthogonal P,sub_apply,id_apply,map_sub,
    unseen_zero W (hi (P.starProjection_apply_mem y)),sub_zero]

theorem projected_update (W : Submodule ℝ E) (Y : Fin n → E) (v : E) (d r : ℝ)
    (c : Channel n) (y : E) (hw : w ∈ W) (hu : u ∈ W) (hi : P ≤ W)
    (hk : adjoint A a ∈ W)
    (ha : delayScore M Y v u w d false = a) (hc : delayScore M Y v u w d true = c)
    (hm : adjoint M a = adjoint A a + ‖Qᗮ.starProjection a‖ • Pᗮ.starProjection y) :
    -Wᗮ.starProjection (update (sampleDesign v d (channelPairs M Y)) r u w) =
      (2/(n:ℝ)) • Wᗮ.starProjection (diffTranspose Y c) +
      (‖Qᗮ.starProjection a‖/(n:ℝ)) • Wᗮ.starProjection y := by
  rw [channel_update,ha,hc,hm]
  simp only [map_sub,map_add,map_smul,unseen_zero W hw,unseen_zero W hu,unseen_zero W hk,
    unseen_nested P hi,smul_zero,zero_add,add_zero,zero_sub,neg_neg]
  simp only [div_eq_mul_inv]
  module

theorem unseen_shorter {W : Submodule ℝ E} (hi : P ≤ W) (y : E) :
    ‖Wᗮ.starProjection y‖ ≤ infDist y (P : Set E) := by
  rw [unseen_distance]
  exact infDist_le_infDist_of_subset (SetLike.coe_subset_coe.mpr hi) ⟨0,P.zero_mem⟩
end
end GaussianComparison.Attention.Shortcut
