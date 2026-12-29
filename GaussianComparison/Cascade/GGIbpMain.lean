/-
Paper V, **`lem:ggibp`** (from fluctuations to Ghirlanda–Guerra identities).

The field is built from countably many independent standard Gaussians, as the perturbation fields of the paper are
(Gaussian tensors at the vertices of the tree): `Y(ω,ω')(c) = Σ_j a_j(ω,c) ξ_j(ω')` with `ξ = T(ω') ~ Γ`, finitely many
non-zero `a_j(ω,c)` at each point and `Σ_j a_j(ω,c)² = 1`. Its covariance is `κ(ω;c,c') = Σ_j a_j(ω,c)a_j(ω,c')`.

Route. At fixed outer disorder `ω` this is `FOK.ibp_fix` (`GGIbpFix.lean`). Here the replica averages are shown to be
measurable in `(ω, ξ)` (they are kernel integrals), the expectation over `P ⊗ P'` is moved to `P ⊗ Γ` by `T`, and the
identities are integrated over `ω`.
-/
import GaussianComparison.Cascade.GGIbpFix
import GaussianComparison.Cascade.Lower

open MeasureTheory ProbabilityTheory Finset Real Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

open GGIbp

variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]

/-- The field `Ỹ(ω,ξ,c) = Σ_j a_j(ω,c) ξ_j`. -/
def Yt (a : Ω → C → ℕ → ℝ) (ω : Ω) (ξ : ℕ → ℝ) (c : C) : ℝ := ∑' j, a ω c j * ξ j

lemma measurable_tsum_supp {X : Type*} [MeasurableSpace X] {g : ℕ → X → ℝ} (hg : ∀ j, Measurable (g j))
    (hs : ∀ x, ∃ N, ∀ j, N ≤ j → g j x = 0) : Measurable fun x => ∑' j, g j x := by
  refine measurable_of_tendsto_metrizable (f := fun N x => ∑ j ∈ range N, g j x)
    (fun N => Finset.measurable_sum _ fun j _ => hg j) (tendsto_pi_nhds.2 fun x => ?_)
  obtain ⟨N, hN⟩ := hs x
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM => ?_
  rw [tsum_eq_sum (s := range M) fun j hj => hN j (le_trans hM (not_lt.1 (Finset.mem_range.not.1 hj)))]

lemma measurable_Yt {a : Ω → C → ℕ → ℝ} (ha : ∀ j, Measurable fun x : Ω × C => a x.1 x.2 j)
    (hs : ∀ ω c, ∃ N, ∀ j, N ≤ j → a ω c j = 0) :
    Measurable fun x : (Ω × (ℕ → ℝ)) × C => Yt a x.1.1 x.1.2 x.2 := by
  refine measurable_tsum_supp (g := fun (j : ℕ) (x : (Ω × (ℕ → ℝ)) × C) => a x.1.1 x.2 j * x.1.2 j)
    (fun j => ((ha j).comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((measurable_pi_apply j).comp measurable_fst.snd)) fun x => ?_
  obtain ⟨N, hN⟩ := hs x.1.1 x.2
  exact ⟨N, fun j hj => by simp [hN j hj]⟩

/-- The hypotheses on the field. -/
structure FieldOK (P : Measure Ω) (m : Ω → Measure C) (H : Ω → C → ℝ) (a : Ω → C → ℕ → ℝ)
    (κ : Ω → C → C → ℝ) : Prop where
  hm : Measurable m
  prob : ∀ ω, IsProbabilityMeasure (m ω)
  hH : Measurable (Function.uncurry H)
  hHi : ∀ᵐ ω ∂P, Integrable (fun c => exp (H ω c)) (m ω)
  ha : ∀ j, Measurable fun x : Ω × C => a x.1 x.2 j
  supp : ∀ ω c, ∃ N, ∀ j, N ≤ j → a ω c j = 0
  norm : ∀ ω c, ∑' j, a ω c j ^ 2 = 1
  κa : ∀ ω c c', κ ω c c' = ∑' j, a ω c j * a ω c' j
  κm : Measurable fun x : Ω × C × C => κ x.1 x.2.1 x.2.2

variable {P : Measure Ω} {m : Ω → Measure C} {H : Ω → C → ℝ} {a : Ω → C → ℕ → ℝ} {κ : Ω → C → C → ℝ}

lemma FieldOK.fok (h : FieldOK P m H a κ) {ω : Ω} (hω : Integrable (fun c => exp (H ω c)) (m ω)) :
    FOK (m ω) (H ω) (a ω) (κ ω) (Yt a ω) where
  hH := h.hH.comp (f := fun c : C => (ω, c)) (by fun_prop)
  hHi := hω
  supp := h.supp ω
  κa := h.κa ω
  diag c := by
    rw [h.κa, ← h.norm ω c]
    exact tsum_congr fun j => (sq (a ω c j)).symm
  κm := h.κm.comp (f := fun x : C × C => (ω, x.1, x.2)) (by fun_prop)
  Ym := (measurable_Yt h.ha h.supp).comp (f := fun x : (ℕ → ℝ) × C => ((ω, x.1), x.2)) (by fun_prop)
  Ya _ _ := rfl

lemma FieldOK.diag (h : FieldOK P m H a κ) (ω : Ω) (c : C) : κ ω c c = 1 := by
  rw [h.κa, ← h.norm ω c]
  exact tsum_congr fun j => (sq (a ω c j)).symm

lemma FieldOK.measurable_Yc (h : FieldOK P m H a κ) (ω : Ω) (ξ : ℕ → ℝ) : Measurable (Yt a ω ξ) :=
  (measurable_Yt h.ha h.supp).comp (f := fun c : C => ((ω, ξ), c)) (by fun_prop)

lemma FieldOK.κ_abs (h : FieldOK P m H a κ) (ω : Ω) (c c' : C) : |κ ω c c'| ≤ 1 := by
  have := h.prob ω
  have hF : FOK (m ω) (fun _ => 0) (a ω) (κ ω) (Yt a ω) :=
    { hH := measurable_const
      hHi := by simp only [exp_zero]; exact integrable_const _
      supp := h.supp ω
      κa := h.κa ω
      diag := fun c => by
        rw [h.κa, ← h.norm ω c]
        exact tsum_congr fun j => (sq (a ω c j)).symm
      κm := h.κm.comp (f := fun x : C × C => (ω, x.1, x.2)) (by fun_prop)
      Ym := (measurable_Yt h.ha h.supp).comp (f := fun x : (ℕ → ℝ) × C => ((ω, x.1), x.2)) (by fun_prop)
      Ya := fun _ _ => rfl }
  exact hF.κ_abs c c'

/-- The Gibbs measure at `(ω, ξ)`. -/
def Gq (m : Ω → Measure C) (H : Ω → C → ℝ) (a : Ω → C → ℕ → ℝ) (b : ℝ) (q : Ω × (ℕ → ℝ)) : Measure C :=
  Gb (m q.1) (H q.1) (Yt a q.1) b q.2

lemma measurable_pi_fam (hm : Measurable m) (hp : ∀ ω, IsProbabilityMeasure (m ω)) (s : ℕ) :
    Measurable fun ω => Measure.pi fun _ : Fin s => m ω := by
  have : ∀ ω, IsProbabilityMeasure (Measure.pi fun _ : Fin s => m ω) := fun ω => by
    have := hp ω; infer_instance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨A, hA, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hA i (Set.mem_univ i))).comp hm

/-- The kernel `ω ↦ m(ω)`, seen on `Ω × (ℕ → ℝ)`. -/
def km (h : FieldOK P m H a κ) : Kernel (Ω × (ℕ → ℝ)) C :=
  Kernel.comap ⟨m, h.hm⟩ Prod.fst measurable_fst

instance (h : FieldOK P m H a κ) : IsMarkovKernel (km h) :=
  ⟨fun q => h.prob q.1⟩

/-- The kernel `ω ↦ m(ω)^{⊗s}`, seen on `Ω × (ℕ → ℝ)`. -/
def kpi (h : FieldOK P m H a κ) (s : ℕ) : Kernel (Ω × (ℕ → ℝ)) (Fin s → C) :=
  Kernel.comap ⟨fun ω => Measure.pi fun _ : Fin s => m ω, measurable_pi_fam h.hm h.prob s⟩ Prod.fst measurable_fst

instance (h : FieldOK P m H a κ) (s : ℕ) : IsMarkovKernel (kpi h s) :=
  ⟨fun q => by have := h.prob q.1; show IsProbabilityMeasure (Measure.pi fun _ : Fin s => m q.1); infer_instance⟩

lemma FieldOK.measurable_hq (h : FieldOK P m H a κ) (b : ℝ) :
    Measurable fun x : (Ω × (ℕ → ℝ)) × C => hf (H x.1.1) (Yt a x.1.1) b x.1.2 x.2 := by
  unfold hf
  exact (h.hH.comp (measurable_fst.fst.prodMk measurable_snd)).add ((measurable_Yt h.ha h.supp).const_mul b)

lemma FieldOK.measurable_Z (h : FieldOK P m H a κ) (b : ℝ) :
    Measurable fun q : Ω × (ℕ → ℝ) => Zf (m q.1) (H q.1) (Yt a q.1) b q.2 := by
  exact ((h.measurable_hq b).exp.stronglyMeasurable.integral_kernel_prod_right' (κ := km h)).measurable

/-- **Replica averages are measurable** in `(ω, ξ)`. -/
lemma FieldOK.measurable_avg (h : FieldOK P m H a κ) (b : ℝ) {s : ℕ} (hs : s ≠ 0)
    {F : (Ω × (ℕ → ℝ)) × (Fin s → C) → ℝ} (hF : Measurable F) :
    Measurable fun q : Ω × (ℕ → ℝ) => ∫ x, F (q, x) ∂(Measure.pi fun _ => Gq m H a b q) := by
  have hW : Measurable fun z : (Ω × (ℕ → ℝ)) × (Fin s → C) =>
      F z * Psi (m z.1.1) (H z.1.1) (Yt a z.1.1) b z.2 z.1.2 := by
    unfold Psi
    have h1 : ∀ i, Measurable fun z : (Ω × (ℕ → ℝ)) × (Fin s → C) =>
        exp (hf (H z.1.1) (Yt a z.1.1) b z.1.2 (z.2 i)) := fun i =>
      (h.measurable_hq b).exp.comp (f := fun z : (Ω × (ℕ → ℝ)) × (Fin s → C) => (z.1, z.2 i)) (by fun_prop)
    exact hF.mul ((Finset.measurable_prod _ fun i _ => h1 i).div
      (((h.measurable_Z b).comp measurable_fst).pow_const s))
  have hM : Measurable fun q : Ω × (ℕ → ℝ) =>
      ∫ x, F (q, x) * Psi (m q.1) (H q.1) (Yt a q.1) b x q.2 ∂(Measure.pi fun _ : Fin s => m q.1) :=
    (hW.stronglyMeasurable.integral_kernel_prod_right' (κ := kpi h s)).measurable
  have e : (fun q : Ω × (ℕ → ℝ) => ∫ x, F (q, x) ∂(Measure.pi fun _ => Gq m H a b q)) = fun q =>
      ∫ x, F (q, x) * Psi (m q.1) (H q.1) (Yt a q.1) b x q.2 ∂(Measure.pi fun _ : Fin s => m q.1) := by
    funext q
    have := h.prob q.1
    have hc : Measurable (hf (H q.1) (Yt a q.1) b q.2) :=
      (h.measurable_hq b).comp (f := fun c : C => (q, c)) (by fun_prop)
    unfold Gq Gb
    rw [integral_pi_tilted (m q.1) hc hs]
    rfl
  rw [e]; exact hM

/-- A replica average at `q = (ω, ξ)`. -/
def avg (m : Ω → Measure C) (H : Ω → C → ℝ) (a : Ω → C → ℕ → ℝ) (b : ℝ) {s : ℕ}
    (F : Ω × (ℕ → ℝ) → (Fin s → C) → ℝ) (q : Ω × (ℕ → ℝ)) : ℝ :=
  ∫ x, F q x ∂(Measure.pi fun _ => Gq m H a b q)

lemma FieldOK.measurable_avg' (h : FieldOK P m H a κ) (b : ℝ) {s : ℕ} (hs : s ≠ 0)
    {F : Ω × (ℕ → ℝ) → (Fin s → C) → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (avg m H a b F) :=
  h.measurable_avg b hs (F := fun z => F z.1 z.2) hF

lemma Gq_univ_le (q : Ω × (ℕ → ℝ)) (b : ℝ) : Gq m H a b q Set.univ ≤ 1 := by
  unfold Gq Gb; exact prob_le_one

lemma abs_avg_le (b : ℝ) {s : ℕ} {F : Ω × (ℕ → ℝ) → (Fin s → C) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ q x, |F q x| ≤ B) (q : Ω × (ℕ → ℝ)) : |avg m H a b F q| ≤ B := by
  unfold avg
  have : IsFiniteMeasure (Gq m H a b q) := by unfold Gq Gb; infer_instance
  have h1 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin s => Gq m H a b q) (C := B)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB q x)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (mul_le_of_le_one_right hB0 ?_)
  rw [measureReal_def, Measure.pi_univ]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  exact Finset.prod_le_one fun i _ => Gq_univ_le q b

lemma integral_pi_eval' (μ : Measure C) [IsProbabilityMeasure μ] {s : ℕ} (i₀ : Fin s) {f : C → ℝ}
    (hf : Measurable f) : ∫ x : Fin s → C, f (x i₀) ∂(Measure.pi fun _ => μ) = ∫ c, f c ∂μ := by
  have e := measurePreserving_eval (fun _ : Fin s => μ) i₀
  have := integral_map (μ := Measure.pi fun _ : Fin s => μ) e.measurable.aemeasurable
    (f := f) (by rw [e.map_eq]; exact hf.aestronglyMeasurable)
  rw [e.map_eq] at this
  exact this.symm

lemma integral_pi_init (μ : Measure C) [IsProbabilityMeasure μ] {s : ℕ} {g : (Fin s → C) → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) :
    ∫ x : Fin (s + 1) → C, g (fun i => x i.castSucc) ∂(Measure.pi fun _ => μ) =
      ∫ y, g y ∂(Measure.pi fun _ => μ) := by
  rw [integral_pi_last μ (F := fun y _ => g y) (hg.comp measurable_fst) (B := B) fun y _ => hB y]
  simp

lemma FieldOK.measurable_absY (h : FieldOK P m H a κ) {s : ℕ} (i₀ : Fin s) :
    Measurable (Function.uncurry fun (q : Ω × (ℕ → ℝ)) (x : Fin s → C) => |Yt a q.1 q.2 (x i₀)|) :=
  ((measurable_Yt h.ha h.supp).comp
    (f := fun z : (Ω × (ℕ → ℝ)) × (Fin s → C) => ((z.1.1, z.1.2), z.2 i₀)) (by fun_prop)).abs

lemma FieldOK.avg_absY_eq (h : FieldOK P m H a κ) (b : ℝ) {s : ℕ} (hs : s ≠ 0) (i₀ : Fin s) {ω : Ω}
    (hω : Integrable (fun c => exp (H ω c)) (m ω)) (ξ : ℕ → ℝ) :
    avg m H a b (fun q (x : Fin s → C) => |Yt a q.1 q.2 (x i₀)|) (ω, ξ) =
      ∫ x, |Yt a ω ξ (x i₀)| * Psi (m ω) (H ω) (Yt a ω) b x ξ ∂(Measure.pi fun _ => m ω) := by
  have := h.prob ω
  exact (h.fok hω).integral_Gb b hs ξ _

/-- `E⟨|Y(x_{i₀})|⟩` is finite: the average is integrable on `P ⊗ Γ`. -/
lemma FieldOK.integrable_J [IsProbabilityMeasure P] (h : FieldOK P m H a κ) (b : ℝ) {s : ℕ} (hs : s ≠ 0)
    (i₀ : Fin s) : Integrable (avg m H a b (fun q (x : Fin s → C) => |Yt a q.1 q.2 (x i₀)|)) (P.prod Γ) := by
  have hmeas := h.measurable_avg' b hs (h.measurable_absY i₀)
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [h.hHi] with ω hω
    have := h.prob ω
    have hI := ((h.fok hω).integrable_absY_Psi b i₀).1.integral_prod_left
    exact hI.congr (Filter.Eventually.of_forall fun ξ => (h.avg_absY_eq b hs i₀ hω ξ).symm)
  · refine Integrable.of_bound
      (hmeas.norm.stronglyMeasurable.integral_prod_right' (ν := Γ)).aestronglyMeasurable
      (Mc (2 * s * |b|)) ?_
    filter_upwards [h.hHi] with ω hω
    have := h.prob ω
    obtain ⟨hI, hle⟩ := (h.fok hω).integrable_absY_Psi b i₀
    have hnn : ∀ ξ, 0 ≤ avg m H a b (fun q (x : Fin s → C) => |Yt a q.1 q.2 (x i₀)|) (ω, ξ) := fun ξ =>
      integral_nonneg fun _ => abs_nonneg _
    simp_rw [Real.norm_of_nonneg (hnn _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun ξ => hnn ξ)]
    simp_rw [h.avg_absY_eq b hs i₀ hω]
    rw [← integral_prod _ hI]
    exact hle

/-! ### Iterated almost-everywhere statements on `P ⊗ Γ` -/

section Iter

variable {P : Measure Ω} [IsProbabilityMeasure P]

lemma integral_eq_of_iter {f g : Ω × (ℕ → ℝ) → ℝ} (hf : Integrable f (P.prod Γ)) (hg : Integrable g (P.prod Γ))
    (h : ∀ᵐ ω ∂P, ∀ᵐ ξ ∂Γ, f (ω, ξ) = g (ω, ξ)) : ∫ q, f q ∂(P.prod Γ) = ∫ q, g q ∂(P.prod Γ) := by
  rw [integral_prod _ hf, integral_prod _ hg]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  exact integral_congr_ae hω

lemma integral_le_of_iter {f g : Ω × (ℕ → ℝ) → ℝ} (hf : Integrable f (P.prod Γ)) (hg : Integrable g (P.prod Γ))
    (h : ∀ᵐ ω ∂P, ∀ᵐ ξ ∂Γ, f (ω, ξ) ≤ g (ω, ξ)) : ∫ q, f q ∂(P.prod Γ) ≤ ∫ q, g q ∂(P.prod Γ) := by
  rw [integral_prod _ hf, integral_prod _ hg]
  refine integral_mono_ae hf.integral_prod_left hg.integral_prod_left ?_
  filter_upwards [h, hf.prod_right_ae, hg.prod_right_ae] with ω hω h1 h2
  exact integral_mono_ae h1 h2 hω

lemma integrable_of_iter {f g : Ω × (ℕ → ℝ) → ℝ} (hf : Measurable f) (hg : Integrable g (P.prod Γ))
    (h : ∀ᵐ ω ∂P, ∀ᵐ ξ ∂Γ, |f (ω, ξ)| ≤ g (ω, ξ)) : Integrable f (P.prod Γ) := by
  refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [h, hg.prod_right_ae] with ω h1 h2
    exact h2.mono' (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (h1.mono fun ξ hξ => by rw [Real.norm_eq_abs]; exact hξ)
  · refine hg.integral_prod_left.mono'
      (hf.norm.stronglyMeasurable.integral_prod_right' (ν := Γ)).aestronglyMeasurable ?_
    filter_upwards [h, hg.prod_right_ae] with ω h1 h2
    have hfi : Integrable (fun ξ => f (ω, ξ)) Γ :=
      h2.mono' (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (h1.mono fun ξ hξ => by rw [Real.norm_eq_abs]; exact hξ)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact integral_mono_ae hfi.norm h2 (h1.mono fun ξ hξ => by simp only [Real.norm_eq_abs]; exact hξ)

lemma integrable_of_bdd {f : Ω × (ℕ → ℝ) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ q, |f q| ≤ B) :
    Integrable f (P.prod Γ) :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB q)

end Iter

/-! ### Facts at a good point -/

lemma FieldOK.good (h : FieldOK P m H a κ) (b : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ ξ ∂Γ, IsProbabilityMeasure (Gq m H a b (ω, ξ)) ∧ Integrable (Yt a ω ξ) (Gq m H a b (ω, ξ)) := by
  filter_upwards [h.hHi] with ω hω
  have := h.prob ω
  filter_upwards [(h.fok hω).ae_prob b, (h.fok hω).ae_integrable_Y b] with ξ h1 h2
  exact ⟨h1, h2⟩

lemma integrable_pi_eval_of {μ : Measure C} [IsProbabilityMeasure μ] {s : ℕ} (i₀ : Fin s) {f : C → ℝ}
    (hf : Integrable f μ) : Integrable (fun x : Fin s → C => f (x i₀)) (Measure.pi fun _ => μ) :=
  ((measurePreserving_eval (fun _ : Fin s => μ) i₀).integrable_comp hf.aestronglyMeasurable).2 hf

lemma integrable_pi_bdd {μ : Measure C} [IsProbabilityMeasure μ] {s : ℕ} {g : (Fin s → C) → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) : Integrable g (Measure.pi fun _ => μ) :=
  Integrable.of_bound hg.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)

/-! ### The lemma -/

/-- **`lem:ggibp`** (from fluctuations to GG identities). The energy contains `τxY`, where `Y` is a centred Gaussian
field with covariance `κ` (unit diagonal) built from i.i.d. standard Gaussians `ξ = T(ω')` independent of the rest of
the energy: `Y(ω,ω')(c) = Σ_j a_j(ω,c) ξ_j`. Then `Δ(φ,s,κ) ≤ (τxs)⁻¹ E⟨|Y − E⟨Y⟩|⟩` for every `s ≥ 1` and `|φ| ≤ 1`. -/
theorem lem_ggibp {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω')
    [IsProbabilityMeasure P'] {m : Ω → Measure C} {H : Ω → C → ℝ} {a : Ω → C → ℕ → ℝ} {κ : Ω → C → C → ℝ}
    (hfield : FieldOK P m H a κ) {T : Ω' → ℕ → ℝ} (hT : MeasurePreserving T P' Γ) {Y : Ω × Ω' → C → ℝ}
    (hY : ∀ ω ω' c, Y (ω, ω') c = ∑' j, a ω c j * T ω' j)
    {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s) {φ : Ω → (Fin s → C) → ℝ}
    (hφ : Measurable (Function.uncurry φ)) (hφ1 : ∀ ω c, |φ ω c| ≤ 1) :
    let G : Ω × Ω' → Measure C := fun ω => (m ω.1).tilted fun c => H ω.1 c + τ * x * Y ω c
    gDef (P.prod P') G s (fun ω => φ ω.1) (fun ω => κ ω.1) ≤
      (τ * x * s)⁻¹ * repE (P.prod P') G 1 fun ω c => |Y ω (c 0) - repE (P.prod P') G 1 fun ω c => Y ω (c 0)| := by
  obtain rfl : Y = fun w c => Yt a w.1 (T w.2) c := funext fun w => funext fun c => hY w.1 w.2 c
  intro G
  set b := τ * x with hb_def
  have hb : 0 < b := mul_pos hτ hx
  have hs0 : s ≠ 0 := by omega
  set i₀ : Fin s := ⟨0, by omega⟩ with hi₀
  -- the transfer from `P ⊗ P'` to `P ⊗ Γ`
  have htr : ∀ {t : ℕ} (ht : t ≠ 0) (F : Ω × (ℕ → ℝ) → (Fin t → C) → ℝ), Measurable (Function.uncurry F) →
      repE (P.prod P') G t (fun w x => F (w.1, T w.2) x) = ∫ q, avg m H a b F q ∂(P.prod Γ) := by
    intro t ht F hF
    have mp := (MeasurePreserving.id P).prod hT
    unfold repE
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (hfield.measurable_avg' b ht hF).aestronglyMeasurable]
    rfl
  have hc : (i₀.castSucc : Fin (s + 1)) = 0 := Fin.ext rfl
  -- measurability
  have mφ : ∀ {t : ℕ} (f : (Ω × (ℕ → ℝ)) × (Fin t → C) → Fin s → C), Measurable f →
      Measurable fun z : (Ω × (ℕ → ℝ)) × (Fin t → C) => φ z.1.1 (f z) := fun {t} f hf =>
    hφ.comp (f := fun z : (Ω × (ℕ → ℝ)) × (Fin t → C) => (z.1.1, f z)) (measurable_fst.fst.prodMk hf)
  have mκ : ∀ {t : ℕ} (i j : Fin t), Measurable fun z : (Ω × (ℕ → ℝ)) × (Fin t → C) => κ z.1.1 (z.2 i) (z.2 j) :=
    fun {t} i j => hfield.κm.comp (f := fun z : (Ω × (ℕ → ℝ)) × (Fin t → C) => (z.1.1, z.2 i, z.2 j)) (by fun_prop)
  have mY : ∀ {t : ℕ} (i : Fin t), Measurable fun z : (Ω × (ℕ → ℝ)) × (Fin t → C) => Yt a z.1.1 z.1.2 (z.2 i) :=
    fun {t} i => (measurable_Yt hfield.ha hfield.supp).comp
      (f := fun z : (Ω × (ℕ → ℝ)) × (Fin t → C) => ((z.1.1, z.1.2), z.2 i)) (by fun_prop)
  have mcs : Measurable fun z : (Ω × (ℕ → ℝ)) × (Fin (s + 1) → C) => fun i : Fin s => z.2 i.castSucc :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd
  have mA : Measurable (Function.uncurry fun (q : Ω × (ℕ → ℝ)) (x : Fin (s + 1) → C) =>
      φ q.1 (fun i => x i.castSucc) * κ q.1 (x 0) (x (Fin.last s))) := (mφ _ mcs).mul (mκ _ _)
  have mB : Measurable (Function.uncurry fun (q : Ω × (ℕ → ℝ)) (x : Fin s → C) => φ q.1 x) :=
    mφ _ measurable_snd
  have mK : Measurable (Function.uncurry fun (q : Ω × (ℕ → ℝ)) (x : Fin 2 → C) => κ q.1 (x 0) (x 1)) := mκ _ _
  have mC : ∀ i : Fin s, Measurable (Function.uncurry fun (q : Ω × (ℕ → ℝ)) (x : Fin (s + 1) → C) =>
      φ q.1 (fun i => x i.castSucc) * κ q.1 (x 0) (x i.castSucc)) := fun i => (mφ _ mcs).mul (mκ _ _)
  have mY1 : Measurable (Function.uncurry fun (q : Ω × (ℕ → ℝ)) (x : Fin 1 → C) => Yt a q.1 q.2 (x 0)) := mY _
  have mφY : Measurable (Function.uncurry fun (q : Ω × (ℕ → ℝ)) (x : Fin s → C) => φ q.1 x * Yt a q.1 q.2 (x i₀)) :=
    (mφ _ measurable_snd).mul (mY _)
  have mL : Measurable (Function.uncurry fun (q : Ω × (ℕ → ℝ)) (x : Fin s → C) =>
      φ q.1 x * ∑ i, κ q.1 (x i₀) (x i)) :=
    (mφ _ measurable_snd).mul (Finset.measurable_sum _ fun i _ => mκ _ _)
  -- the averages that occur
  set fA := fun (q : Ω × (ℕ → ℝ)) (x : Fin (s + 1) → C) => φ q.1 (fun i => x i.castSucc) * κ q.1 (x 0) (x (Fin.last s))
    with hfA
  set fB := fun (q : Ω × (ℕ → ℝ)) (x : Fin s → C) => φ q.1 x with hfB
  set fK := fun (q : Ω × (ℕ → ℝ)) (x : Fin 2 → C) => κ q.1 (x 0) (x 1) with hfK
  set fC := fun (i : Fin s) (q : Ω × (ℕ → ℝ)) (x : Fin (s + 1) → C) =>
    φ q.1 (fun i => x i.castSucc) * κ q.1 (x 0) (x i.castSucc) with hfC
  set fY := fun (q : Ω × (ℕ → ℝ)) (x : Fin 1 → C) => Yt a q.1 q.2 (x 0) with hfY
  set fφY := fun (q : Ω × (ℕ → ℝ)) (x : Fin s → C) => φ q.1 x * Yt a q.1 q.2 (x i₀) with hfφY
  set fL := fun (q : Ω × (ℕ → ℝ)) (x : Fin s → C) => φ q.1 x * ∑ i, κ q.1 (x i₀) (x i) with hfL
  have eA : repE (P.prod P') G (s + 1) (fun ω x => φ ω.1 (fun i => x i.castSucc) * κ ω.1 (x 0) (x (Fin.last s))) =
      ∫ q, avg m H a b fA q ∂(P.prod Γ) := htr (by omega) fA mA
  have eB : repE (P.prod P') G s (fun ω => φ ω.1) = ∫ q, avg m H a b fB q ∂(P.prod Γ) := htr hs0 fB mB
  have eK : repE (P.prod P') G 2 (fun ω x => κ ω.1 (x 0) (x 1)) = ∫ q, avg m H a b fK q ∂(P.prod Γ) :=
    htr (by omega) fK mK
  have eC : ∀ i : Fin s, repE (P.prod P') G (s + 1)
      (fun ω x => φ ω.1 (fun i => x i.castSucc) * κ ω.1 (x 0) (x i.castSucc)) =
      ∫ q, avg m H a b (fC i) q ∂(P.prod Γ) := fun i => htr (by omega) (fC i) (mC i)
  have eY : repE (P.prod P') G 1 (fun ω c => Yt a ω.1 (T ω.2) (c 0)) = ∫ q, avg m H a b fY q ∂(P.prod Γ) :=
    htr one_ne_zero fY mY1
  set EY := ∫ q, avg m H a b fY q ∂(P.prod Γ) with hEY
  set fR := fun (q : Ω × (ℕ → ℝ)) (x : Fin 1 → C) => |Yt a q.1 q.2 (x 0) - EY| with hfR
  have mR : Measurable (Function.uncurry fR) := ((mY _).sub measurable_const).abs
  have eR : repE (P.prod P') G 1 (fun ω c => |Yt a ω.1 (T ω.2) (c 0) - EY|) = ∫ q, avg m H a b fR q ∂(P.prod Γ) :=
    htr one_ne_zero fR mR
  show |repE (P.prod P') G (s + 1) (fun ω x => φ ω.1 (fun i => x i.castSucc) * κ ω.1 (x 0) (x (Fin.last s))) -
      (s : ℝ)⁻¹ * (repE (P.prod P') G s (fun ω => φ ω.1) * repE (P.prod P') G 2 fun ω x => κ ω.1 (x 0) (x 1)) -
      (s : ℝ)⁻¹ * ∑ i : Fin s, if (i : ℕ) = 0 then 0 else
        repE (P.prod P') G (s + 1) fun ω x => φ ω.1 (fun i => x i.castSucc) * κ ω.1 (x 0) (x i.castSucc)| ≤
    (b * s)⁻¹ * repE (P.prod P') G 1 fun ω c => |Yt a ω.1 (T ω.2) (c 0) - repE (P.prod P') G 1 fun ω c => Yt a ω.1 (T ω.2) (c 0)|
  rw [eY, eR, eA, eB, eK]
  simp_rw [eC]
  -- integrability on `P ⊗ Γ`
  have hκ1 : ∀ ω c c', |κ ω c c'| ≤ 1 := hfield.κ_abs
  have hφκ : ∀ (y : Fin s → C) (ω : Ω) (c c' : C), |φ ω y * κ ω c c'| ≤ 1 := fun y ω c c' => by
    rw [abs_mul]; exact mul_le_one' (hφ1 _ _) (abs_nonneg _) (hκ1 _ _ _)
  have iA : Integrable (avg m H a b fA) (P.prod Γ) :=
    integrable_of_bdd (hfield.measurable_avg' b (by omega) mA) fun q => abs_avg_le b zero_le_one (fun q x => hφκ _ _ _ _) q
  have iB : Integrable (avg m H a b fB) (P.prod Γ) :=
    integrable_of_bdd (hfield.measurable_avg' b hs0 mB) fun q => abs_avg_le b zero_le_one (fun q x => hφ1 _ _) q
  have iK : Integrable (avg m H a b fK) (P.prod Γ) :=
    integrable_of_bdd (hfield.measurable_avg' b (by omega) mK) fun q => abs_avg_le b zero_le_one (fun q x => hκ1 _ _ _) q
  have iC : ∀ i, Integrable (avg m H a b (fC i)) (P.prod Γ) := fun i =>
    integrable_of_bdd (hfield.measurable_avg' b (by omega) (mC i)) fun q =>
      abs_avg_le b zero_le_one (fun q x => hφκ _ _ _ _) q
  have hLb : ∀ (q : Ω × (ℕ → ℝ)) (x : Fin s → C), |fL q x| ≤ s := fun q x => by
    simp only [hfL]; rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans (mul_le_of_le_one_left (Nat.cast_nonneg s) (hφ1 _ _))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin s))) => hκ1 q.1 (x i₀) (x i)
    simpa using this
  have iL : Integrable (avg m H a b fL) (P.prod Γ) :=
    integrable_of_bdd (hfield.measurable_avg' b hs0 mL) fun q => abs_avg_le b (Nat.cast_nonneg s) hLb q
  -- the averages with `Y`, bounded by `E⟨|Y|⟩` at good points
  have good := hfield.good b
  have iφY : Integrable (avg m H a b fφY) (P.prod Γ) := by
    refine integrable_of_iter (hfield.measurable_avg' b hs0 mφY) (hfield.integrable_J b hs0 i₀) ?_
    filter_upwards [good] with ω hω
    filter_upwards [hω] with ξ ⟨hp, hYi⟩
    have hi := integrable_pi_eval_of (s := s) i₀ hYi
    have hφm : Measurable (φ ω) := hφ.comp (f := fun x => (ω, x)) (by fun_prop)
    have hi2 : Integrable (fun x => φ ω x * Yt a ω ξ (x i₀)) (Measure.pi fun _ => Gq m H a b (ω, ξ)) :=
      hi.bdd_mul hφm.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hφ1 ω x)
    refine (abs_integral_le_integral_abs).trans (integral_mono hi2.abs hi.abs fun x => ?_)
    show |φ ω x * Yt a ω ξ (x i₀)| ≤ |Yt a ω ξ (x i₀)|
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hφ1 _ _)
  have iJ1 := hfield.integrable_J b one_ne_zero (0 : Fin 1)
  have iY : Integrable (avg m H a b fY) (P.prod Γ) := by
    refine integrable_of_iter (hfield.measurable_avg' b one_ne_zero mY1) iJ1 (ae_of_all _ fun ω => ae_of_all _ fun ξ => ?_)
    exact abs_integral_le_integral_abs
  have iR : Integrable (avg m H a b fR) (P.prod Γ) := by
    refine integrable_of_iter (hfield.measurable_avg' b one_ne_zero mR) (iJ1.add (integrable_const |EY|)) ?_
    filter_upwards [good] with ω hω
    filter_upwards [hω] with ξ ⟨hp, hYi⟩
    have hi := integrable_pi_eval_of (s := 1) 0 hYi
    have h0 : 0 ≤ avg m H a b fR (ω, ξ) := integral_nonneg fun _ => abs_nonneg _
    rw [abs_of_nonneg h0]
    have := hp
    calc avg m H a b fR (ω, ξ) = ∫ x, |Yt a ω ξ (x 0) - EY| ∂(Measure.pi fun _ => Gq m H a b (ω, ξ)) := rfl
      _ ≤ ∫ x, (|Yt a ω ξ (x 0)| + |EY|) ∂(Measure.pi fun _ => Gq m H a b (ω, ξ)) :=
          integral_mono (hi.sub (integrable_const EY)).abs (hi.abs.add (integrable_const _)) fun x => abs_sub _ _
      _ = avg m H a b (fun q (x : Fin 1 → C) => |Yt a q.1 q.2 (x 0)|) (ω, ξ) + |EY| := by
          rw [integral_add hi.abs (integrable_const _)]; simp [avg]
  -- (F1) integration by parts, integrated over `ω`
  have F1 : ∫ q, avg m H a b fφY q ∂(P.prod Γ) =
      b * ∫ q, avg m H a b fL q ∂(P.prod Γ) - b * s * ∫ q, avg m H a b fA q ∂(P.prod Γ) := by
    rw [integral_prod _ iφY, integral_prod _ iL, integral_prod _ iA, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (iL.integral_prod_left.const_mul _) (iA.integral_prod_left.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [hfield.hHi] with ω hω
    have := hfield.prob ω
    have hφm : Measurable (φ ω) := hφ.comp (f := fun x => (ω, x)) (by fun_prop)
    have e := (hfield.fok hω).ibp_fix b i₀ hφm (hφ1 ω)
    simp only [hc] at e
    exact e
  -- (F2) the sum over the replicas
  have F2 : ∫ q, avg m H a b fL q ∂(P.prod Γ) = ∫ q, avg m H a b fB q ∂(P.prod Γ) +
      ∑ i : Fin s, if (i : ℕ) = 0 then 0 else ∫ q, avg m H a b (fC i) q ∂(P.prod Γ) := by
    have iS : Integrable (fun q => ∑ i : Fin s, if (i : ℕ) = 0 then 0 else avg m H a b (fC i) q) (P.prod Γ) :=
      integrable_finsetSum _ fun i _ => by split_ifs; exacts [integrable_zero _ _ _, iC i]
    have e2 : ∑ i : Fin s, (if (i : ℕ) = 0 then 0 else ∫ q, avg m H a b (fC i) q ∂(P.prod Γ)) =
        ∫ q, ∑ i : Fin s, (if (i : ℕ) = 0 then 0 else avg m H a b (fC i) q) ∂(P.prod Γ) := by
      rw [integral_finsetSum _ fun i _ => by split_ifs; exacts [integrable_zero _ _ _, iC i]]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [e2, ← integral_add iB iS]
    refine integral_eq_of_iter iL (iB.add iS) ?_
    filter_upwards [good] with ω hω
    filter_upwards [hω] with ξ ⟨hp, hYi⟩
    have := hp
    have hφm : Measurable (φ ω) := hφ.comp (f := fun x => (ω, x)) (by fun_prop)
    have hκm : ∀ i j : Fin s, Measurable fun x : Fin s → C => κ ω (x i) (x j) := fun i j =>
      hfield.κm.comp (f := fun x : Fin s → C => (ω, x i, x j)) (by fun_prop)
    have hsplit : avg m H a b fL (ω, ξ) =
        ∑ i, ∫ x, φ ω x * κ ω (x i₀) (x i) ∂(Measure.pi fun _ => Gq m H a b (ω, ξ)) := by
      unfold avg; simp only [hfL, Finset.mul_sum]
      exact integral_finsetSum _ fun i _ =>
        integrable_pi_bdd (hφm.mul (hκm _ _)) fun x => hφκ x ω _ _
    have hterm : ∀ i : Fin s, ∫ x, φ ω x * κ ω (x i₀) (x i) ∂(Measure.pi fun _ => Gq m H a b (ω, ξ)) =
        (if (i : ℕ) = 0 then avg m H a b fB (ω, ξ) else 0) +
          (if (i : ℕ) = 0 then 0 else avg m H a b (fC i) (ω, ξ)) := by
      intro i
      split_ifs with hi
      · have : i = i₀ := Fin.ext hi
        subst this
        rw [add_zero]
        unfold avg
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hfB, hfield.diag, mul_one]
      · rw [zero_add]
        unfold avg
        rw [← integral_pi_init (Gq m H a b (ω, ξ)) (g := fun y => φ ω y * κ ω (y i₀) (y i))
          (hφm.mul (hκm _ _)) (B := 1) fun y => hφκ y ω _ _]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hfC, hc]
    rw [hsplit, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_eq_single i₀ (fun j _ hj => by rw [if_neg]; exact fun h => hj (Fin.ext h)) (by simp)]
    simp [hi₀]
  -- (F3) the mean of `Y`
  have F3 : EY = b - b * ∫ q, avg m H a b fK q ∂(P.prod Γ) := by
    rw [hEY, integral_prod _ iY, integral_prod _ iK, ← integral_const_mul]
    have e0 : b - ∫ ω, b * ∫ ξ, avg m H a b fK (ω, ξ) ∂Γ ∂P =
        ∫ ω, (b - b * ∫ ξ, avg m H a b fK (ω, ξ) ∂Γ) ∂P := by
      rw [integral_sub (integrable_const b) (iK.integral_prod_left.const_mul b)]; simp
    rw [e0]
    refine integral_congr_ae ?_
    filter_upwards [hfield.hHi, good] with ω hω hg
    have := hfield.prob ω
    have e := (hfield.fok hω).ibp_fix b (0 : Fin 1) (φ := fun _ => (1 : ℝ)) measurable_const (fun _ => by simp)
    have e1 : ∫ ξ, ∫ x : Fin 1 → C, (1 : ℝ) * ∑ i : Fin 1, κ ω (x 0) (x i)
        ∂(Measure.pi fun _ => Gb (m ω) (H ω) (Yt a ω) b ξ) ∂Γ = 1 := by
      rw [integral_congr_ae (g := fun _ => (1 : ℝ)) ?_]
      · simp
      filter_upwards [hg] with ξ ⟨hp, _⟩
      have : IsProbabilityMeasure (Gb (m ω) (H ω) (Yt a ω) b ξ) := hp
      simp [hfield.diag]
    have e2 : (fun x : Fin (1 + 1) → C => (fun _ => (1 : ℝ)) (fun i => x (Fin.castSucc i)) *
        κ ω (x (Fin.castSucc 0)) (x (Fin.last 1))) = fun x => κ ω (x 0) (x 1) := by
      funext x; simp
    rw [e1, e2] at e
    simp only [one_mul, Nat.cast_one, mul_one] at e
    exact e
  -- (F4) the fluctuation bound
  have F4 : |∫ q, avg m H a b fφY q ∂(P.prod Γ) - EY * ∫ q, avg m H a b fB q ∂(P.prod Γ)| ≤
      ∫ q, avg m H a b fR q ∂(P.prod Γ) := by
    rw [← integral_const_mul, ← integral_sub iφY (iB.const_mul EY)]
    refine (abs_integral_le_integral_abs).trans (integral_le_of_iter (iφY.sub (iB.const_mul EY)).abs iR ?_)
    filter_upwards [good] with ω hω
    filter_upwards [hω] with ξ ⟨hp, hYi⟩
    have := hp
    have hi := integrable_pi_eval_of (s := s) i₀ hYi
    have hφm : Measurable (φ ω) := hφ.comp (f := fun x => (ω, x)) (by fun_prop)
    have hYc := hfield.measurable_Yc ω ξ
    have hd : Integrable (fun x : Fin s → C => Yt a ω ξ (x i₀) - EY) (Measure.pi fun _ => Gq m H a b (ω, ξ)) :=
      hi.sub (integrable_const EY)
    have hi2 : Integrable (fun x => φ ω x * (Yt a ω ξ (x i₀) - EY)) (Measure.pi fun _ => Gq m H a b (ω, ξ)) :=
      hd.bdd_mul hφm.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hφ1 ω x)
    have hφi : Integrable (φ ω) (Measure.pi fun _ => Gq m H a b (ω, ξ)) :=
      integrable_pi_bdd hφm fun x => hφ1 ω x
    have hYi2 : Integrable (fun x => φ ω x * Yt a ω ξ (x i₀)) (Measure.pi fun _ => Gq m H a b (ω, ξ)) :=
      hi.bdd_mul hφm.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hφ1 ω x)
    calc |avg m H a b fφY (ω, ξ) - EY * avg m H a b fB (ω, ξ)|
        = |∫ x, φ ω x * (Yt a ω ξ (x i₀) - EY) ∂(Measure.pi fun _ => Gq m H a b (ω, ξ))| := by
          unfold avg
          rw [← integral_const_mul, ← integral_sub hYi2 (hφi.const_mul EY)]
          congr 1; refine integral_congr_ae (ae_of_all _ fun x => ?_)
          ring
      _ ≤ ∫ x, |Yt a ω ξ (x i₀) - EY| ∂(Measure.pi fun _ => Gq m H a b (ω, ξ)) :=
          (abs_integral_le_integral_abs).trans (integral_mono hi2.abs hd.abs fun x => by
            show |φ ω x * (Yt a ω ξ (x i₀) - EY)| ≤ |Yt a ω ξ (x i₀) - EY|
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hφ1 _ _))
      _ = ∫ c, |Yt a ω ξ c - EY| ∂(Gq m H a b (ω, ξ)) :=
          integral_pi_eval' _ i₀ (f := fun c => |Yt a ω ξ c - EY|) (hYc.sub measurable_const).abs
      _ = ∫ x : Fin 1 → C, |Yt a ω ξ (x 0) - EY| ∂(Measure.pi fun _ => Gq m H a b (ω, ξ)) :=
          (integral_pi_eval' _ 0 (f := fun c => |Yt a ω ξ c - EY|) (hYc.sub measurable_const).abs).symm
      _ = avg m H a b fR (ω, ξ) := rfl
  -- the algebra
  set A := ∫ q, avg m H a b fA q ∂(P.prod Γ)
  set B := ∫ q, avg m H a b fB q ∂(P.prod Γ)
  set K := ∫ q, avg m H a b fK q ∂(P.prod Γ)
  set S := ∑ i : Fin s, if (i : ℕ) = 0 then 0 else ∫ q, avg m H a b (fC i) q ∂(P.prod Γ)
  set R := ∫ q, avg m H a b fR q ∂(P.prod Γ)
  have hsr : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs0
  have key : A - (s : ℝ)⁻¹ * (B * K) - (s : ℝ)⁻¹ * S =
      -(∫ q, avg m H a b fφY q ∂(P.prod Γ) - EY * B) / (b * s) := by
    rw [F1, F2, F3]; field_simp; ring
  rw [key, abs_div, abs_neg, abs_of_pos (mul_pos hb hsr), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left F4 (inv_nonneg.2 (mul_pos hb hsr).le)

end GaussianComparison.Cascade
