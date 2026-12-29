import GaussianComparison.Attention.ShortcutGaussianIncidence

/-! Analytic incidence with one independent scalar condition per sample, Paper VII. -/
namespace GaussianComparison.Attention.Shortcut
open Set Module Topology Filter TopologicalSpace MeasureTheory
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def directionalJet (f : V → ℝ) (v : V) : ℕ → V → ℝ
  | 0 => f
  | k+1 => fun x => fderiv ℝ (directionalJet f v k) x v

theorem jet_analytic {f : V → ℝ} (hf : ContDiff ℝ ⊤ f) (v : V) (k : ℕ) :
    ContDiff ℝ ⊤ (directionalJet f v k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact (ih.fderiv_right le_top).clm_apply contDiff_const

theorem line_jet {f : V → ℝ} (hf : ContDiff ℝ ⊤ f) (x v : V) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f (x+t • v)) =
      fun t : ℝ => directionalJet f v k (x+t • v) := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ht : HasDerivAt (fun r : ℝ => x+r • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact ((((jet_analytic hf v k).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
      t ht).deriv

theorem simple_jet {f : V → ℝ} (hf : ContDiff ℝ ⊤ f) {x v : V}
    (hx : f x = 0) (hn : f (x+v) ≠ 0) :
    ∃ k, directionalJet f v k x = 0 ∧ fderiv ℝ (directionalJet f v k) x v ≠ 0 := by
  let g := fun t : ℝ => f (x+t • v)
  have hg : AnalyticOnNhd ℝ g univ :=
    (hf.comp (show ContDiff ℝ ⊤ (fun t : ℝ => x+t • v) by fun_prop)).analyticOnNhd
  have ho : analyticOrderAt g 0 ≠ ⊤ := by
    intro he
    have ha := hg.eqOn_of_preconnected_of_eventuallyEq
      (show AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) univ by intro _ _; exact analyticAt_const)
      isPreconnected_univ (mem_univ 0) (analyticOrderAt_eq_top.mp he)
    exact hn (by simpa [g] using ha (mem_univ 1))
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp ho
  obtain ⟨hl,hn'⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (hg 0 (mem_univ _))).mp hm.symm
  have he (k : ℕ) : iteratedDeriv k g 0 = directionalJet f v k x := by
    unfold g
    simp [line_jet hf]
  cases m with
  | zero => exact (hn' (by rw [he]; exact hx)).elim
  | succ k =>
    refine ⟨k,(he k).symm.trans (hl k (Nat.lt_succ_self _)),?_⟩
    rw [he] at hn'
    exact hn'

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ V]

def chartJet (f : V × P → ℝ) (i : ℕ × ℕ) :=
  directionalJet f (denseSeq V i.1,0) i.2

theorem countable_jets {f : V × P → ℝ} (hf : ContDiff ℝ ⊤ f) (x : V) (p : P)
    (hx : f (x,p) = 0) (hn : ∃ y, f (y,p) ≠ 0) :
    ∃ i : ℕ × ℕ, chartJet f i (x,p) = 0 ∧
      fderiv ℝ (chartJet f i) (x,p) (denseSeq V i.1,0) ≠ 0 := by
  have ho : IsOpen {v : V | f (x+v,p) ≠ 0} :=
    isOpen_ne_fun (hf.continuous.comp (show Continuous (fun v : V => (x+v,p)) by fun_prop))
      continuous_const
  obtain ⟨y,hy⟩ := hn
  obtain ⟨i,hi⟩ := (denseRange_denseSeq V).exists_mem_open ho
    ⟨y-x,by simp [hy]⟩
  have he : f ((x,p)+(denseSeq V i,(0:P))) ≠ 0 := by
    simpa using (show f (x+denseSeq V i,p) ≠ 0 from hi)
  obtain ⟨k,hk⟩ := simple_jet hf hx he
  exact ⟨(i,k),hk⟩

variable {n : ℕ}

def sampleChart (f : V × P → ℝ) (I : Fin n → ℕ × ℕ) (x : (Fin n → V) × P) :=
  fun i => chartJet f (I i) (x.1 i,x.2)

def pairExtract (i : Fin n) : ((Fin n → V) × P) →L[ℝ] (V × P) :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → V) P)).prod
    (ContinuousLinearMap.snd ℝ (Fin n → V) P)

theorem sample_chart_regular {f : V × P → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x : Fin n → V) (p : P) (hx : ∀ i, f (x i,p) = 0) (hn : ∃ y, f (y,p) ≠ 0) :
    ∃ I, sampleChart f I (x,p) = 0 ∧ ∃ A : ((Fin n → V) × P) →L[ℝ] (Fin n → ℝ),
      HasStrictFDerivAt (sampleChart f I) A (x,p) ∧ A.range = ⊤ := by
  choose I hI hg using fun i => countable_jets hf (x i) p (hx i) hn
  let B := fun i => fderiv ℝ (chartJet f (I i)) (x i,p)
  let A := ContinuousLinearMap.pi (fun i => (B i).comp (pairExtract i))
  have ha (i : Fin n) : ContDiff ℝ ⊤ (chartJet f (I i)) := jet_analytic hf _ _
  have hc : ContDiff ℝ ⊤ (sampleChart f I) :=
    contDiff_pi.mpr fun i => (ha i).comp (show ContDiff ℝ ⊤ (fun x : (Fin n → V) × P => (x.1 i,x.2)) by fun_prop)
  refine ⟨I,funext hI,A,hc.contDiffAt.hasStrictFDerivAt ?_ (by simp),?_⟩
  · exact (hasFDerivAt_pi (φ := fun i => chartJet f (I i) ∘ pairExtract i)).mpr
      fun i => ((ha i).differentiable (by simp) _).hasFDerivAt.comp (x,p)
        (pairExtract (V := V) (P := P) i).hasFDerivAt
  apply LinearMap.range_eq_top.mpr
  intro y
  let v := fun i => denseSeq V (I i).1
  let c := fun i => y i/B i (v i,0)
  refine ⟨(fun i => c i • v i,0),funext fun i => ?_⟩
  change B i (c i • v i,0) = y i
  rw [show (c i • v i,(0:P)) = c i • (v i,(0:P)) by simp,map_smul,smul_eq_mul]
  exact div_mul_cancel₀ _ (hg i)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ P]

theorem gaussian_analytic_exclusion {f : (E × E) × P → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hd : finrank ℝ P < n) :
    ∀ᵐ X ∂sampleLaw (tokenLaw E) n, ∀ p, (∃ y, f (y,p) ≠ 0) → ∃ i, f (X i,p) ≠ 0 := by
  let S : Set ((Fin n → E × E) × P) :=
    {x | (∀ i, f (x.1 i,x.2) = 0) ∧ ∃ y, f (y,x.2) ≠ 0}
  have hh := gaussian_incidence S (sampleChart f)
    (by simpa [Module.finrank_pi] using hd)
    (fun x hx => sample_chart_regular hf x.1 x.2 hx.1 hx.2)
  filter_upwards [hh] with X h
  intro p hp
  by_contra! hn
  exact h p ⟨hn,hp⟩

end
end GaussianComparison.Attention.Shortcut
