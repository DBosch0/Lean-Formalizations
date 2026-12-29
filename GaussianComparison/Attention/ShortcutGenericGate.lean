import GaussianComparison.Attention.ShortcutPairWitness
/-! Paper VII, Theorem 10.1. From scalar separation to the almost-sure gate conclusions. -/
namespace GaussianComparison.Attention.Shortcut
open Set Module Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def testFunctional (a b : E) : E × E →L[ℝ] ℝ :=
  (innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ E E) +
    (innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ E E)

theorem test_action (a b x y : E) :
    testFunctional a b (x,y) = ⟪x,a⟫_ℝ + ⟪y,b⟫_ℝ := by
  change ⟪a,x⟫_ℝ + ⟪b,y⟫_ℝ = _
  rw [real_inner_comm a x,real_inner_comm b y]

theorem functional_rank [FiniteDimensional ℝ E] {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (A : Z →ₗ[ℝ] (E × E))
    (h : ∀ a b : E, (∀ x, testFunctional a b (A x) = 0) → a = 0 ∧ b = 0) :
    Function.Surjective A := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro f hf
  let a := (InnerProductSpace.toDual ℝ E).symm
    (f.comp (LinearMap.inl ℝ E E)).toContinuousLinearMap
  let b := (InnerProductSpace.toDual ℝ E).symm
    (f.comp (LinearMap.inr ℝ E E)).toContinuousLinearMap
  have he (z : E × E) : testFunctional a b z = f z := by
    obtain ⟨x,y⟩ := z
    change ⟪a,x⟫_ℝ + ⟪b,y⟫_ℝ = f (x,y)
    unfold a b
    rw [InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply]
    change f (x,0) + f (0,y) = _
    rw [← map_add]; simp
  obtain ⟨ha,hb⟩ := h a b fun x => (he _).trans
    ((Submodule.mem_dualAnnihilator f).mp hf _ ⟨x,rfl⟩)
  change f = 0
  apply LinearMap.ext
  rintro ⟨x,y⟩
  rw [← he,ha,hb,test_action]
  simp

theorem pair_grad_smooth (R : Example E) (u : E) : ContDiff ℝ ⊤ (R.grad u) :=
  (row_smooth _ _ _ _).add (row_smooth _ _ _ _)

theorem gradient_direction (R : Fin n → Example E) (ρ : ℝ) (u w q : E) :
    fderiv ℝ (empGrad R ρ u) w q = ρ • q +
      (n:ℝ)⁻¹ • ∑ i, fderiv ℝ ((R i).grad u) w q := by
  have hh := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((pair_grad_smooth (R i) u).differentiable (by simp) w).hasFDerivAt
  have he := ((hasFDerivAt_id w).const_smul ρ).add
    (hh.const_smul (Fintype.card (Fin n) : ℝ)⁻¹)
  change HasFDerivAt (empGrad R ρ u) _ w at he
  rw [he.fderiv]
  simp

theorem gate_pair_sum (v u w q a b : E) (d ρ l : ℝ) (X : Fin n → E × E) :
    testFunctional a b (gateSystem v u d ρ l (X,w,q)) =
      (ρ * ⟪w,a⟫_ℝ + (ρ-l)*⟪q,b⟫_ℝ) +
        (n:ℝ)⁻¹ * ∑ i, pairTest v u d (X i) w q a b := by
  simp only [gateSystem,test_action,gradient_direction,empGrad,inner_add_left,inner_sub_left,
    real_inner_smul_left,sum_inner,Fintype.card_fin]
  simp only [← pair_test_eq,Finset.sum_add_distrib,sampleDesign]
  ring

attribute [local irreducible] pairTest gateSystem testFunctional

theorem test_null_gradient (v u w q a b : E) (d ρ l : ℝ) (X : Fin n → E × E)
    (h : ∀ Z, testFunctional a b (fderiv ℝ (gateSystem v u d ρ l) (X,w,q) (Z,0)) = 0)
    (i : Fin n) : fderiv ℝ (fun Y => pairTest v u d Y w q a b) (X i) = 0 := by
  let F := fun Y => pairTest v u d Y w q a b
  have hf' := (analytic_pair_test v u d).comp
    (show ContDiff ℝ ⊤ (fun Y : E × E => (Y,w,q,a,b)) by fun_prop)
  have hf : ContDiff ℝ ⊤ F := hf'
  let P := fun j : Fin n => (ContinuousLinearMap.proj j : (Fin n → E × E) →L[ℝ] E × E)
  have hh := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hf.differentiable (by simp) (X j)).hasFDerivAt.comp X (P j).hasFDerivAt)
  let J := (ContinuousLinearMap.id ℝ (Fin n → E × E)).prod
    (0 : (Fin n → E × E) →L[ℝ] E × E)
  have ht : HasFDerivAt (fun Y => (Y,w,q)) J X :=
    (hasFDerivAt_id X).prodMk (hasFDerivAt_const (w,q) X)
  have hg := (((gate_system_smooth (n := n) v u d ρ l).differentiable
    (by simp) (X,w,q)).hasFDerivAt.comp X ht)
  have hl := (testFunctional a b).hasFDerivAt.comp X hg
  have hr := (hh.const_smul (n:ℝ)⁻¹).const_add (ρ * ⟪w,a⟫_ℝ + (ρ-l)*⟪q,b⟫_ℝ)
  have he := hl.congr_of_eventuallyEq (Eventually.of_forall (fun Y =>
    (gate_pair_sum v u w q a b d ρ l Y).symm))
  have hd := he.unique hr
  apply ContinuousLinearMap.ext
  intro z
  let Z : Fin n → E × E := Pi.single i z
  have hZ := DFunLike.congr_fun hd Z
  change testFunctional a b (fderiv ℝ (gateSystem v u d ρ l) (X,w,q) (Z,0)) = _ at hZ
  rw [h] at hZ
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  simp only [smul_apply,sum_apply,ContinuousLinearMap.comp_apply,smul_eq_mul] at hZ
  have heq : ∑ j, fderiv ℝ F (X j) (P j Z) = fderiv ℝ F (X i) z := by
    rw [Finset.sum_eq_single i]
    · simp [P,Z]
    · intro j _ hji
      simp [P,Z,hji]
    · simp
  rw [heq] at hZ
  exact (mul_eq_zero.mp hZ.symm).resolve_left (inv_ne_zero hn)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_full_design_rank {v u : E} (hu : ⟪v,u⟫_ℝ = 0) {d : ℝ} (hd : 0 < d)
    (hn : 3*finrank ℝ E+4 < n) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, ∀ (ρ l : ℝ) (w q : E), w ≠ 0 → q ≠ 0 →
      FullDesignRank v u d ρ l (X,w,q) := by
  filter_upwards [gaussian_pair_separation hu hd hn] with X hx
  intro ρ l w q hw hq
  let A := (fderiv ℝ (gateSystem v u d ρ l) (X,w,q)).toLinearMap.comp
    (LinearMap.inl ℝ (Fin n → E × E) (E × E))
  exact functional_rank A fun a b h =>
    hx w q a b hw hq (test_null_gradient v u w q a b d ρ l X h)

/-- Theorem 10.1 for both gates, with the strengthened sample threshold. -/
theorem gaussian_generic_gate (μ : Measure E) [μ.IsAddHaarMeasure] [μ.InnerRegular]
    {v : E} {u : Bool → E} (hu : ∀ b, ⟪v,u b⟫_ℝ = 0)
    {d ρ : ℝ} (hd : 0 < d) (hr : 0 < ρ) (h₁ : ρ ≠ 1) (hj : 1-2*ρ ≠ 0)
    (hn : 3*finrank ℝ E+4 < n) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, GateConclusions μ (sampleDesign v d X) ρ u := by
  filter_upwards [gate_of_rank (n := n) μ v u hd.le hr h₁ hj,
    ae_all_iff.mpr (fun b => gaussian_full_design_rank (hu b) hd hn)] with X h hg
  apply h
  intro b a _ w q hw hq _
  exact hg b ρ a w q hw (norm_ne_zero_iff.mp (by rw [hq]; norm_num))

theorem paper_generic_gate [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] [μ.InnerRegular]
    {v u : E} (hu : ⟪v,u⟫_ℝ = 0) (hn : 3*finrank ℝ E+4 < n) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, GateConclusions μ
      (sampleDesign v (finrank ℝ E) X) (0.01*finrank ℝ E/n) (fun b => if b then u else 0) := by
  have hd : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast Module.finrank_pos
  have hn' : 3*(finrank ℝ E:ℝ)+4 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hr : 0.01*(finrank ℝ E:ℝ)/n < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  exact gaussian_generic_gate μ (fun b => by cases b <;> simp [hu]) hd
    (by positivity) (by linarith) (by linarith) hn

end
end GaussianComparison.Attention.Shortcut
