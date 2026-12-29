import GaussianComparison.Attention.ShortcutDelayTangent
import GaussianComparison.Attention.ShortcutDelayScores
import GaussianComparison.Attention.ShortcutDelayInverse
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module ContinuousLinearMap
noncomputable section
variable {n : ℕ} (Q : Submodule ℝ (Channel n)) (I : Finset (Fin n)) (b : Channel n) (τ : ℝ)

def exposedField (z : Channel n) := b + (τ/2) • Qᗮ.starProjection z

theorem exposed_diff (x : Channel n) (z w : tangentSpace Q I) :
    exposedField Q b τ (x+z.val)-exposedField Q b τ (x+w.val) = (τ/2) • (z.val-w.val) := by
  unfold exposedField
  rw [add_sub_add_left_eq_sub,← smul_sub,← map_sub,add_sub_add_left_eq_sub,
    Submodule.starProjection_eq_self_iff.mpr (Qᗮ.sub_mem z.property.1 w.property.1)]

theorem exposed_iso (ht : 0 < τ) (x : Channel n) (z w : tangentSpace Q I) :
    ‖cutMap I (exposedField Q b τ (x+z.val))-cutMap I (exposedField Q b τ (x+w.val))‖ =
      τ/2*‖z-w‖ := by
  rw [← map_sub,exposed_diff,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact congrArg (fun a => τ/2*a) (tangent_norm Q I (z-w))

theorem exposed_support (x : Channel n) (z w : tangentSpace Q I) (g : Bool)
    (k t s y : Fin n → ℝ) {i : Fin n} (hi : i ∉ I) :
    (localScores g k t s y (exposedField Q b τ (x+z.val)) -
     localScores g k t s y (exposedField Q b τ (x+w.val))) i = 0 := by
  have he := congrArg (fun a : Channel n => a i) (exposed_diff Q I b τ x z w)
  simp only [PiLp.sub_apply,PiLp.smul_apply,tangent_outside Q I z hi,tangent_outside Q I w hi,
    sub_self,smul_zero,sub_eq_zero] at he
  simp only [localScores,vectorScore,PiLp.sub_apply,he,sub_self]

theorem projection_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) {a c : E} {r : ℝ}
    (ha : ‖Wᗮ.starProjection a‖ ≤ r) (hc : ‖Wᗮ.starProjection c‖ ≤ r) :
    ∃ v ∈ W, ‖a-c-v‖ ≤ 2*r := by
  refine ⟨W.starProjection (a-c),(W.orthogonalProjectionOnto (a-c)).property,?_⟩
  have h := (norm_sub_le _ _).trans (add_le_add ha hc)
  rw [← map_sub,Submodule.starProjection_orthogonal,sub_apply,id_apply,← two_mul] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) (D : Channel n →ₗ[ℝ] E)

def weakScore (g : Bool) (R : ℝ) (q : Channel n) : Prop :=
  if g then ‖Wᗮ.starProjection (D q)‖ ≤ n/40*R
  else ‖Qᗮ.starProjection q‖ ≤ R*√(n:ℝ)/2

theorem weak_pair {X : Fin n → Example E} (h : SparseLower X I 0)
    (hn : 0 < n) (g : Bool)
    (hD : ∀ q : Channel n, (∀ i ∉ I, q i = 0) → D q = differenceAdjoint X I (cutMap I q)) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (↥I)), finrank ℝ V ≤ max (finrank ℝ Q) (finrank ℝ W) ∧
      ∀ R a c, weakScore Q W D g R a → weakScore Q W D g R c →
        (∀ i ∉ I, (a-c) i = 0) →
        ∃ v : V, ‖cutMap I a-cutMap I c-v.val‖ ≤ R*√(n:ℝ) := by
  cases g
  · refine ⟨Q.map (cutMap I), (Submodule.finrank_map_le _ _).trans (le_max_left _ _),?_⟩
    intro R a c ha hc _
    obtain ⟨v,hv,he⟩ := projection_pair Q (a := a) (c := c) (r := R*√(n:ℝ)/2) ha hc
    refine ⟨⟨cutMap I v,⟨v,hv,rfl⟩⟩,?_⟩
    rw [← map_sub,← map_sub]
    exact (cut_contract I _).trans (by linarith)
  · obtain ⟨V,hv,hp⟩ := h.pullback hn W
    refine ⟨V,hv.trans (le_max_right _ _),?_⟩
    intro R a c ha hc hs
    obtain ⟨v,hv',he⟩ := projection_pair W (a := D a) (c := D c) (r := n/40*R) ha hc
    rw [← map_sub]
    apply hp
    refine ⟨v,hv',?_⟩
    rw [← hD _ hs,map_sub]
    linarith

theorem cut_local (g : Bool) (k t s y : Fin n → ℝ) (a : Channel n) :
    cutMap I (localScores g k t s y a) = localScores g (fun i => k i.val)
      (fun i => t i.val) (fun i => s i.val) (fun i => y i.val) (cutMap I a) := rfl

theorem exposed_slab {X : Fin n → Example E} (h : SparseLower X I 0)
    (hn : 0 < n) (g : Bool)
    (hD : ∀ q : Channel n, (∀ i ∉ I, q i = 0) → D q = differenceAdjoint X I (cutMap I q))
    (k t s y : Fin n → ℝ) {A B : ℝ} (hb : 1 ≤ B) (ht : 0 < τ)
    (hd : ∀ i ∈ I, |k i| ≤ 1 ∧ t i ∈ Set.Icc (0:ℝ) 1 ∧ s i ∈ Set.Icc (0:ℝ) 1 ∧ |y i| ≤ B)
    (hA : 800*B^2 ≤ A) (hk : 800*B^2*n ≤ A*((finrank ℝ (tangentSpace Q I):ℝ)-1))
    (hv : 4*(max (finrank ℝ Q) (finrank ℝ W):ℝ) ≤ (finrank ℝ (tangentSpace Q I):ℝ)-1)
    {S : Set (Channel n)} (hm : MeasurableSet S)
    (hr : ∀ z ∈ S, ∀ i ∈ I, |exposedField Q b τ z i| ≤ B ∧
      exp (-(B^2)) ≤ |sumScoreD g (k i) (t i) (s i) (y i) (exposedField Q b τ z i)|)
    (hs : ∀ z ∈ S, weakScore Q W D g (τ*exp (-2*A)) (localScores g k t s y (exposedField Q b τ z))) :
    (stdGaussian (Channel n)).real S ≤ exp (-7*n) := by
  obtain ⟨V,hV,hp⟩ := weak_pair Q I W D h hn g hD
  apply split_bound (tangentSpace Q I) hm (exp_pos _).le
  intro x
  refine logistic_slab V g (fun i => k i.val) (fun i => t i.val) (fun i => s i.val)
    (fun i => y i.val) (fun z => cutMap I (exposedField Q b τ (x+z.val))) hb ht
    (fun i => hd i.val i.property) (exposed_iso Q I b τ ht x)
    (fun z hz i => hr _ hz i.val i.property) (by exact_mod_cast hn) ?_ ?_ hA hk ?_ ?_
  · have he := (tangentSpace Q I).finrank_le
    simp only [Channel,finrank_euclideanSpace,Fintype.card_fin] at he
    exact_mod_cast he
  · simp only [Fintype.card_coe,Nat.cast_le]
    simpa using Finset.card_le_univ I
  · apply le_trans _ hv
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hV) (by norm_num)
  · intro z hz w hw
    rw [← mul_assoc τ,← cut_local,← cut_local]
    exact hp _ _ _ (hs (x+z.val) hz) (hs (x+w.val) hw) (fun _ hi => exposed_support Q I b τ x z w g k t s y hi)
end
end GaussianComparison.Attention.Shortcut
