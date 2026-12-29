import GaussianComparison.Attention.ShortcutPairTest

/-! Common token translations reduce the parameter dimension in Theorem 10.1. -/
namespace GaussianComparison.Attention.Shortcut
open Set Module Filter TopologicalSpace MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}

abbrev FourWeights := ℝ × ℝ × ℝ × ℝ

def combineFour (v w q b : E) (c : FourWeights) :=
  c.1 • v + c.2.1 • w + c.2.2.1 • q + c.2.2.2 • b

omit [FiniteDimensional ℝ E] in
theorem four_span {v w q b a : E}
    (h : ∀ z, ⟪z,w⟫_ℝ = 0 → ⟪z,q⟫_ℝ = 0 → ⟪z,b⟫_ℝ = 0 → ⟪z,v⟫_ℝ = 0 →
      ⟪z,a⟫_ℝ = 0) :
    ∃ c, combineFour v w q b c = a := by
  let M : FourWeights →ₗ[ℝ] E :=
    { toFun := combineFour v w q b
      map_add' := by intro x y; simp [combineFour,add_smul]; abel
      map_smul' := by intro t x; simp [combineFour,smul_add,smul_smul] }
  have he (c : FourWeights) : M c = combineFour v w q b c := rfl
  change a ∈ M.range
  rw [← M.range.orthogonal_orthogonal,Submodule.mem_orthogonal]
  intro z hz
  have hh := (M.range.mem_orthogonal' z).mp hz
  apply h z
  · exact hh _ ⟨(0,1,0,0),by simp [he,combineFour]⟩
  · exact hh _ ⟨(0,0,1,0),by simp [he,combineFour]⟩
  · exact hh _ ⟨(0,0,0,1),by simp [he,combineFour]⟩
  · exact hh _ ⟨(1,0,0,0),by simp [he,combineFour]⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem gaussian_jet_const {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {f : (E × E) × P → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hn : finrank ℝ P < n) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, ∀ p,
      (∀ i, fderiv ℝ (fun Y => f (Y,p)) (X i) = 0) → ∀ Y, f (Y,p) = f (0,p) := by
  let G := fun p Y => f (Y,p)
  have hg : ContDiff ℝ ⊤ (Function.uncurry G) :=
    hf.comp (show ContDiff ℝ ⊤ (fun t : P × (E × E) => t.swap) by
      simp only [Prod.swap]; fun_prop)
  have hd : ContDiff ℝ ⊤ (fun t : (E × E) × P => fderiv ℝ (G t.2) t.1) :=
    ContDiff.fderiv (f := fun t : (E × E) × P => G t.2)
      (hg.comp (show ContDiff ℝ ⊤ (fun z : ((E × E) × P) × (E × E) => (z.1.2,z.2))
        by fun_prop)) contDiff_fst le_top
  have he (k : ℕ) := gaussian_analytic_exclusion
    (hd.clm_apply (g := fun _ => denseSeq (E × E) k) contDiff_const) hn
  filter_upwards [ae_all_iff.mpr he] with X h
  intro p hp Y
  have h0 (Z : E × E) : fderiv ℝ (G p) Z = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hz : (fderiv ℝ (G p) Z : E × E → ℝ) = (fun _ => 0) := by
      apply (denseRange_denseSeq _).equalizer (by fun_prop) continuous_const
      funext k
      change fderiv ℝ (G p) Z (denseSeq _ k) = 0
      by_contra hn'
      obtain ⟨i,hi⟩ := h k p ⟨Z,hn'⟩
      exact hi (by change fderiv ℝ (fun Y => f (Y,p)) (X i) _ = 0; rw [hp i]; rfl)
    exact congrFun hz v
  have hh : ContDiff ℝ ⊤ (G p) := hf.comp
    (show ContDiff ℝ ⊤ (fun Y : E × E => (Y,p)) by fun_prop)
  exact is_const_of_fderiv_eq_zero (hh.differentiable (by simp)) h0 Y 0

abbrev PairArgs (E : Type*) := E × E × E × FourWeights

def reducedTest (v u : E) (d : ℝ) (x : (E × E) × PairArgs E) :=
  pairTest v u d x.1 x.2.1 x.2.2.1 (combineFour v x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) x.2.2.2.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reduced_analytic (v u : E) (d : ℝ) : ContDiff ℝ ⊤ (reducedTest v u d) := by
  have he := (analytic_pair_test v u d).comp
    (show ContDiff ℝ ⊤ (fun x : (E × E) × PairArgs E =>
      (x.1,x.2.1,x.2.2.1,combineFour v x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2,x.2.2.2.1))
      by unfold combineFour; fun_prop)
  exact he

theorem pair_constancy {v u : E} (hv : ⟪v,u⟫_ℝ = 0) {d : ℝ} (hd : 0 < d)
    (hn : 3*finrank ℝ E + 4 < n) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, ∀ w q a b : E, w ≠ 0 →
      (∀ i, fderiv ℝ (fun Y => pairTest v u d Y w q a b) (X i) = 0) →
        ∀ Y, pairTest v u d Y w q a b = 0 := by
  have hs : finrank ℝ (PairArgs E) < n := by
    simp [PairArgs,FourWeights,finrank_prod]
    omega
  filter_upwards [generic_translation hv hd (show finrank ℝ E < n by omega),
    gaussian_jet_const (reduced_analytic v u d) hs] with X hX h
  intro w q a b hw h0 Y
  obtain ⟨i,hi⟩ := hX w hw
  obtain ⟨c,hc⟩ : ∃ c, combineFour v w q b c = a := by
    apply four_span
    intro z hw' hq hb hv'
    exact (mul_eq_zero.mp
      (pair_translation_deriv v u d (X i) w q a b z hw' hq hb hv' (h0 i))).resolve_left hi
  subst a
  refine (h (w,q,b,c) h0 Y).trans ?_
  simp [reducedTest,pairTest,gaussianExample]

end
end GaussianComparison.Attention.Shortcut
