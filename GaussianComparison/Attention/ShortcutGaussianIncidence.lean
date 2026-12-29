import GaussianComparison.Attention.ShortcutIncidence
/-! Transfer incidence estimates to the Gaussian training law. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Set Module
noncomputable section

theorem sample_absolute {V : Type*} [MeasurableSpace V] {μ ν : Measure V}
    [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) (n : ℕ) :
    sampleLaw μ n ≪ sampleLaw ν n := by
  induction n with
  | zero =>
    unfold sampleLaw
    rw [Measure.pi_of_empty,Measure.pi_of_empty]
  | succ n ih =>
    have hm := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0)
    have hn := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0)
    unfold sampleLaw
    rw [← hm.map_eq,← hn.map_eq]
    exact (h.prod ih).map hm.measurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem standard_absolute (μ : Measure E) [μ.IsAddHaarMeasure] :
    stdGaussian E ≪ μ := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  let e := b.equivFun.symm.toContinuousLinearEquiv
  have he : (fun x : Fin (finrank ℝ E) → ℝ => ∑ i, x i • stdOrthonormalBasis ℝ E i) = e := by
    funext x
    exact (b.equivFun_symm_apply x).symm
  unfold stdGaussian
  rw [he]
  have ha := sample_absolute (gaussianReal_absolutelyContinuous 0 one_ne_zero) (finrank ℝ E)
  have hi := e.isAddHaarMeasure_map volume
  exact (ha.map e.continuous.measurable).trans
    (Measure.absolutelyContinuous_isAddHaarMeasure (volume.map e) μ)

theorem training_absolute (n : ℕ) :
    sampleLaw (tokenLaw E) n ≪ (Measure.addHaar : Measure (Fin n → E × E)) := by
  have h := standard_absolute (Measure.addHaar : Measure E)
  exact (sample_absolute (h.prod h) n).trans
    (Measure.absolutelyContinuous_isAddHaarMeasure _ _)

variable {n : ℕ}
    {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem gaussian_incidence {ι : Type*} [Countable ι]
    (S : Set ((Fin n → E × E) × P)) (f : ι → (Fin n → E × E) × P → F)
    (hd : finrank ℝ P < finrank ℝ F)
    (h : ∀ x ∈ S, ∃ i, f i x = 0 ∧ ∃ A : ((Fin n → E × E) × P) →L[ℝ] F,
      HasStrictFDerivAt (f i) A x ∧ A.range = ⊤) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, ∀ p, (X,p) ∉ S := by
  have hh := countable_zero_projection Measure.addHaar
    (ContinuousLinearMap.fst ℝ (Fin n → E × E) P) S f (by rw [Module.finrank_prod]; omega) h
  rw [ae_iff]
  apply (training_absolute n)
  apply measure_mono_null _ hh
  intro X hx
  change ¬ ∀ p, (X,p) ∉ S at hx
  push Not at hx
  obtain ⟨p,hp⟩ := hx
  exact ⟨(X,p),hp,rfl⟩

open scoped InnerProductSpace

abbrev GateArgs (E : Type*) (n : ℕ) := (Fin n → E × E) × E × E

def gateSystem (v u : E) (d ρ a : ℝ) (x : GateArgs E n) :=
  let G := empGrad (sampleDesign v d x.1) ρ u
  (G x.2.1, fderiv ℝ G x.2.1 x.2.2 - a • x.2.2)

def sphereSystem (v u : E) (d ρ a : ℝ) (x : GateArgs E n) :=
  (gateSystem v u d ρ a x, ‖x.2.2‖^2-1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gate_system_smooth (v u : E) (d ρ a : ℝ) :
    ContDiff ℝ ⊤ (gateSystem (n := n) v u d ρ a) := by
  have hh := analytic_design_grad (n := n) v u d ρ
  have ht : ContDiff ℝ ⊤ (Function.uncurry (fun X : Fin n → E × E =>
      fderiv ℝ (empGrad (sampleDesign v d X) ρ u))) := by
    exact ContDiff.fderiv (f := fun x : (Fin n → E × E) × E =>
      empGrad (sampleDesign v d x.1) ρ u) (g := Prod.snd)
      (hh.comp (show ContDiff ℝ ⊤ (fun y : ((Fin n → E × E) × E) × E => (y.1.1,y.2))
        by fun_prop)) contDiff_snd le_top
  have hl : ContDiff ℝ ⊤ (fun x : GateArgs E n => (x.1,x.2.1)) := by fun_prop
  exact (hh.comp hl).prodMk (((ht.comp hl).clm_apply (g := fun x => x.2.2)
    (by fun_prop)).sub (contDiff_const.smul (contDiff_snd.comp contDiff_snd)))

def FullDesignRank (v u : E) (d ρ a : ℝ) (x : GateArgs E n) : Prop :=
  ∀ y : E × E, ∃ X : Fin n → E × E, fderiv ℝ (gateSystem v u d ρ a) x (X,0) = y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sphere_regular (v u : E) (d ρ a : ℝ) (x : GateArgs E n)
    (hx : ‖x.2.2‖ = 1) (hr : FullDesignRank v u d ρ a x) :
    ∃ A : GateArgs E n →L[ℝ] (E × E) × ℝ,
      HasStrictFDerivAt (sphereSystem v u d ρ a) A x ∧ A.range = ⊤ := by
  let B := fderiv ℝ (gateSystem v u d ρ a) x
  let Q := (ContinuousLinearMap.snd ℝ E E).comp
    (ContinuousLinearMap.snd ℝ (Fin n → E × E) (E × E))
  let L := ((2:ℝ) • innerSL ℝ x.2.2).comp Q
  have hq : HasFDerivAt (fun t : GateArgs E n => ‖t.2.2‖^2-1) L x := by
    have ht := ((ridge_deriv 2 x.2.2).comp x Q.hasFDerivAt).sub_const 1
    simpa [L,Function.comp_def,map_smul,Q] using ht
  refine ⟨B.prod L,?_,?_⟩
  · have hh : ContDiff ℝ 1 (sphereSystem (n := n) v u d ρ a) :=
      ((gate_system_smooth v u d ρ a).of_le le_top).prodMk
        ((ContDiff.norm_sq ℝ (contDiff_snd.comp contDiff_snd)).sub contDiff_const)
    exact hh.contDiffAt.hasStrictFDerivAt
      ((((gate_system_smooth v u d ρ a).differentiable (by simp) x).hasFDerivAt).prodMk hq)
      one_ne_zero
  apply LinearMap.range_eq_top.mpr
  rintro ⟨y,t⟩
  let z : GateArgs E n := (0,0,(t/2) • x.2.2)
  obtain ⟨X,hX⟩ := hr (y-B z)
  refine ⟨(X,0)+z,Prod.ext ?_ ?_⟩
  · change B ((X,0)+z) = y
    rw [map_add,show B (X,0) = y-B z from hX,sub_add_cancel]
  · change L ((X,0)+z) = t
    simp [L,Q,z,hx]
    ring

theorem gaussian_regular_exclusion (v u : E) (d ρ a : ℝ) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, ∀ w q : E, ‖q‖ = 1 →
      gateSystem v u d ρ a (X,w,q) = 0 → ¬ FullDesignRank v u d ρ a (X,w,q) := by
  let S : Set (GateArgs E n) := {x | ‖x.2.2‖ = 1 ∧ gateSystem v u d ρ a x = 0 ∧
    FullDesignRank v u d ρ a x}
  have he := gaussian_incidence S (fun _ : Unit => sphereSystem v u d ρ a)
    (by simp [Module.finrank_prod])
    (by
      rintro x ⟨hx,hg,hr⟩
      exact ⟨(),by simp [sphereSystem,hx,hg],sphere_regular v u d ρ a x hx hr⟩)
  filter_upwards [he] with X h
  exact fun w q hq hg hr => h (w,q) ⟨hq,hg,hr⟩

def DesignRankEvent (v u : E) (d ρ : ℝ) (X : Fin n → E × E) : Prop :=
  ∀ (a : ℝ), a = 0 ∨ a = 1 → ∀ w q : E, w ≠ 0 → ‖q‖ = 1 →
    gateSystem v u d ρ a (X,w,q) = 0 → FullDesignRank v u d ρ a (X,w,q)

theorem rank_away (v u : E) (d ρ : ℝ) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, DesignRankEvent v u d ρ X →
      AwayRegular (sampleDesign v d X) ρ u := by
  filter_upwards [gaussian_regular_exclusion (n := n) v u d ρ 0,
    gaussian_regular_exclusion (n := n) v u d ρ 1] with X h₀ h₁
  intro hr w hw hf y hy
  by_contra hn
  let q := ‖y‖⁻¹ • y
  have hq : ‖q‖ = 1 := by
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  unfold update at hf
  rw [sub_eq_self] at hf
  have hg := (smul_eq_zero.mp hf).resolve_left (by norm_num)
  rcases hy with h|h
  · have he : gateSystem v u d ρ 0 (X,w,q) = 0 := by
      simp [gateSystem,hg,q,map_smul,h]
    exact h₀ w q hq he (hr 0 (.inl rfl) w q hw hq he)
  · have he : gateSystem v u d ρ 1 (X,w,q) = 0 := by
      simp [gateSystem,hg,q,map_smul,h]
    exact h₁ w q hq he (hr 1 (.inr rfl) w q hw hq he)

theorem gate_of_rank (μ : Measure E) [μ.IsAddHaarMeasure] [μ.InnerRegular]
    (v : E) (u : Bool → E) {d ρ : ℝ} (hd : 0 ≤ d) (hr : 0 < ρ)
    (h₁ : ρ ≠ 1) (hj : 1-2*ρ ≠ 0) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, (∀ b, DesignRankEvent v (u b) d ρ X) →
      GateConclusions μ (sampleDesign v d X) ρ u := by
  filter_upwards [gaussian_gate_reduction (n := n) μ v u hd hr h₁ hj,
    ae_all_iff.mpr (fun b => rank_away (n := n) v (u b) d ρ)] with X h hh
  exact fun he => h (fun b => hh b (he b))

end
end GaussianComparison.Attention.Shortcut
