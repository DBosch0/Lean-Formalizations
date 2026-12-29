/-
Paper V, tools for `app:cavity`: averages over a Gibbs measure of functions of fresh Gaussian fields depend continuously on
the covariances between replicas (`mm`).

A configuration is `(s, ξ)`, with `s` from a probability measure `κ₀` on a countable set and `ξ` a noise that is averaged
inside `s`. A fresh field `h(s, ξ, y) ∈ ℝ^D` is given, whose values at replicas are jointly Gaussian (`Fld.law`). For a
weight `w(θ(s), x(s), h)` with values in `[b, B]`, `b > 0`, let `X = ⟨w⟩`. Then `E[⟨A Ψ w w⟩ g(X)]` for continuous `g`
is a limit of combinations of `E⟨A F_n⟩`, with `F_n` a continuous function of the covariances of `n + 2` replicas. So for
two fields it differs little if their covariances are close on average. No interpolation is used.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavTilt
import GaussianComparison.Cascade.FunctionalsC

open Finset Real MeasureTheory Filter Topology ProbabilityTheory Matrix
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

lemma mp_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

/-! ### Replicas -/

section Rep

variable {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]

lemma rep_split {G : S → S → ℝ} (hG : Measurable (Function.uncurry G)) {C : ℝ} (hGb : ∀ x y, |G x y| ≤ C) {f : S → ℝ}
    (hf : Measurable f) {B : ℝ} (hfb : ∀ x, |f x| ≤ B) (n : ℕ) :
    ∫ z : Fin (n + 2) → S, G (z 0) (z 1) * ∏ i : Fin n, f (z i.succ.succ) ∂(Measure.pi fun _ => ν) =
      (∫ x, ∫ y, G x y ∂ν ∂ν) * (∫ x, f x ∂ν) ^ n := by
  have hP : ∀ {m : ℕ} (z : Fin m → S), |∏ i, f (z i)| ≤ B ^ m := fun {m} z => by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hfb _).trans (by simp)
  have hPm : ∀ {m : ℕ}, Measurable fun z : Fin m → S => ∏ i, f (z i) := fun {m} =>
    Finset.measurable_fun_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  have mp1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => ν) 0).symm
  have e1 : ∫ z : Fin (n + 2) → S, G (z 0) (z 1) * ∏ i : Fin n, f (z i.succ.succ) ∂(Measure.pi fun _ => ν) =
      ∫ q : S × (Fin (n + 1) → S), G q.1 (q.2 0) * ∏ i : Fin n, f (q.2 i.succ) ∂(ν.prod (Measure.pi fun _ => ν)) := by
    rw [← mp1.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => S) 0).symm q 0 = q.1 := rfl
    have hs : ∀ j : Fin (n + 1), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => S) 0).symm q j.succ = q.2 j := fun j => rfl
    have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => S) 0).symm q 1 = q.2 0 := hs 0
    simp only [h0, h1, hs]
  have mp2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
  have hm1 : Measurable fun q : S × (Fin (n + 1) → S) => G q.1 (q.2 0) * ∏ i : Fin n, f (q.2 i.succ) :=
    (hG.comp (f := fun q : S × (Fin (n + 1) → S) => (q.1, q.2 0)) (by fun_prop)).mul
      (hPm.comp (f := fun q : S × (Fin (n + 1) → S) => fun i : Fin n => q.2 i.succ) (by fun_prop))
  have hb1 : ∀ q : S × (Fin (n + 1) → S), ‖G q.1 (q.2 0) * ∏ i : Fin n, f (q.2 i.succ)‖ ≤ C * B ^ n := fun q => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hGb _ _) (hP fun i : Fin n => q.2 i.succ) (abs_nonneg _) ((abs_nonneg _).trans (hGb q.1 q.1))
  rw [e1, integral_prod _ ((integrable_const (C * B ^ n)).mono' hm1.aestronglyMeasurable (Eventually.of_forall hb1)),
    ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have e2 : ∫ z : Fin (n + 1) → S, G x (z 0) * ∏ i : Fin n, f (z i.succ) ∂(Measure.pi fun _ => ν) =
      ∫ q : S × (Fin n → S), G x q.1 * ∏ i : Fin n, f (q.2 i) ∂(ν.prod (Measure.pi fun _ => ν)) := by
    rw [← mp2.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S) 0).symm q 0 = q.1 := rfl
    have hs : ∀ j : Fin n, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S) 0).symm q j.succ = q.2 j := fun j => rfl
    simp only [h0, hs]
  rw [e2, integral_prod_mul (fun y => G x y) fun z : Fin n → S => ∏ i, f (z i), integral_fintype_prod_eq_pow]
  simp

/-- The law of two distinct replicas. -/
lemma pair_map {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun z : ι → S => (z i, z j)) (Measure.pi fun _ => ν) (ν.prod ν) := by
  have hm : Measurable fun z : ι → S => (z i, z j) := by fun_prop
  refine ⟨hm, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
  rw [Measure.map_apply hm (hs.prod ht)]
  have e : (fun z : ι → S => (z i, z j)) ⁻¹' s ×ˢ t =
      Set.univ.pi fun l => if l = i then s else if l = j then t else Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · rintro ⟨h1, h2⟩ l
      split_ifs with a b
      · rw [a]; exact h1
      · rw [b]; exact h2
      · trivial
    · intro h
      refine ⟨by simpa using h i, ?_⟩
      have := h j
      rwa [if_neg hij.symm, if_pos rfl] at this
  rw [e, Measure.pi_pi, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  have h3 : ∏ l ∈ (univ.erase i).erase j, ν (if l = i then s else if l = j then t else Set.univ) = 1 :=
    Finset.prod_eq_one fun l hl => by
      have h1 := Finset.ne_of_mem_erase hl
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      simp [h1, h2]
  rw [h3]; simp [hij.symm]

end Rep

/-! ### Gaussian laws and block covariances -/

/-- `N(0, A)`. -/
def gLaw {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) : Measure (I → ℝ) :=
  (gaussV (E := I) 1).map fun g => CFC.sqrt A *ᵥ g

lemma measurable_mv {I J : Type} [Fintype I] [Fintype J] (A : Matrix J I ℝ) : Measurable fun g : I → ℝ => A *ᵥ g :=
  (continuous_const.matrix_mulVec continuous_id).measurable

instance {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) : IsProbabilityMeasure (gLaw A) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_mv _).aemeasurable).2 inferInstance

/-- A linear image of a standard Gaussian vector has the law `gLaw` of its covariance. -/
lemma gLaw_of_lin {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] (T : Matrix I E ℝ) :
    (gaussV (E := E) 1).map (fun g => T *ᵥ g) = gLaw (T * Tᵀ) := by
  refine gaussV_map_cov T (CFC.sqrt (T * Tᵀ)) ?_
  have hp : (T * Tᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose T
  have h0 : (0 : Matrix I I ℝ) ≤ T * Tᵀ := Matrix.nonneg_iff_posSemidef.2 hp
  have hs : (CFC.sqrt (T * Tᵀ))ᵀ = CFC.sqrt (T * Tᵀ) := by
    have := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (T * Tᵀ))).1
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
  rw [hs, CFC.sqrt_mul_sqrt_self _ h0]

/-- The covariance of the values at `q` replicas: `Sd(s_i)` on the diagonal and `S(s_i,s_j)` off the diagonal. -/
def BM {S0 D : Type} {q : ℕ} (S : S0 → S0 → Matrix D D ℝ) (Sd : S0 → Matrix D D ℝ) (s : Fin q → S0) :
    Matrix (Fin q × D) (Fin q × D) ℝ :=
  Matrix.of fun a b => if a.1 = b.1 then Sd (s a.1) a.2 b.2 else S (s a.1) (s b.1) a.2 b.2

/-! ### The continuous functions of the covariances -/

section FF

variable {D X E' : Type} [Fintype D] [DecidableEq D] [Fintype E'] {q : ℕ}
  (Ψ : X → X → (D → ℝ) → (D → ℝ) → ℝ) (w : (E' → ℝ) → X → (D → ℝ) → ℝ)

/-- The integrand of `F_n`. -/
def Fi (n : ℕ) (x : Fin (n + 2) → X) (θ : Fin (n + 2) → E' → ℝ) (η : Fin (n + 2) × D → ℝ) : ℝ :=
  Ψ (x 0) (x 1) (fun d => η (0, d)) (fun d => η (1, d)) * ∏ i, w (θ i) (x i) fun d => η (i, d)

/-- `F_n`. -/
def FF (n : ℕ) (x : Fin (n + 2) → X) (θ : Fin (n + 2) → E' → ℝ) (Sg : Matrix (Fin (n + 2) × D) (Fin (n + 2) × D) ℝ) : ℝ :=
  ∫ η, Fi Ψ w n x θ η ∂gLaw Sg

/-- The standing assumptions on `Ψ` and on the weight. -/
structure WOK (b B : ℝ) : Prop where
  b0 : 0 < b
  B1 : 1 ≤ B
  Ψc : ∀ x x', Continuous fun p : (D → ℝ) × (D → ℝ) => Ψ x x' p.1 p.2
  Ψ1 : ∀ x x' h h', |Ψ x x' h h'| ≤ 1
  wc : ∀ x, Continuous fun p : (E' → ℝ) × (D → ℝ) => w p.1 x p.2
  wb : ∀ θ x h, w θ x h ∈ Set.Icc b B

variable {Ψ w} {b B : ℝ} (hW : WOK Ψ w b B)
include hW

lemma WOK.wabs (θ : E' → ℝ) (x : X) (h : D → ℝ) : |w θ x h| ≤ B := by
  have := hW.wb θ x h
  rw [abs_of_nonneg (hW.b0.le.trans this.1)]; exact this.2

lemma Fi_cont (n : ℕ) (x : Fin (n + 2) → X) :
    Continuous fun p : (Fin (n + 2) → E' → ℝ) × (Fin (n + 2) × D → ℝ) => Fi Ψ w n x p.1 p.2 := by
  unfold Fi
  refine ((hW.Ψc (x 0) (x 1)).comp (f := fun p : (Fin (n + 2) → E' → ℝ) × (Fin (n + 2) × D → ℝ) =>
    ((fun d => p.2 (0, d)), fun d => p.2 (1, d))) (by fun_prop)).mul (continuous_finsetProd _ fun i _ => ?_)
  exact (hW.wc (x i)).comp (f := fun p : (Fin (n + 2) → E' → ℝ) × (Fin (n + 2) × D → ℝ) => (p.1 i, fun d => p.2 (i, d)))
    (by fun_prop)

lemma Fi_bd (n : ℕ) (x : Fin (n + 2) → X) (θ : Fin (n + 2) → E' → ℝ) (η : Fin (n + 2) × D → ℝ) :
    |Fi Ψ w n x θ η| ≤ B ^ (n + 2) := by
  unfold Fi
  rw [abs_mul, Finset.abs_prod]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hW.Ψ1 _ _ _ _)).trans ?_
  exact (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hW.wabs _ _ _).trans (by simp)

lemma FF_bd (n : ℕ) (x : Fin (n + 2) → X) (θ : Fin (n + 2) → E' → ℝ) (Sg) : |FF Ψ w n x θ Sg| ≤ B ^ (n + 2) := by
  have := norm_integral_le_of_norm_le_const (μ := gLaw Sg) (f := Fi Ψ w n x θ) (C := B ^ (n + 2))
    (Eventually.of_forall fun η => Fi_bd hW n x θ η)
  simpa [FF] using this

/-- The bounded pairs `(θ, Σ)` with `Σ` positive semi-definite. -/
def KP (E' D : Type) [Fintype D] [Fintype E'] (q : ℕ) (R : ℝ) : Set ((Fin q → E' → ℝ) × Matrix (Fin q × D) (Fin q × D) ℝ) :=
  {p | (∀ i e, |p.1 i e| ≤ R) ∧ p.2.PosSemidef ∧ ∀ a b, |p.2 a b| ≤ R}

omit hW in
lemma isClosed_psd (I : Type) [Fintype I] : IsClosed {S : Matrix I I ℝ | S.PosSemidef} := by
  have : {S : Matrix I I ℝ | S.PosSemidef} = {S | Sᵀ = S} ∩ ⋂ w : I → ℝ, {S | 0 ≤ w ⬝ᵥ (S *ᵥ w)} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [posSemidef_iff_dotProduct_mulVec]
    simp only [star_trivial, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  rw [this]
  exact (isClosed_eq (by fun_prop) continuous_id).inter
    (isClosed_iInter fun w => isClosed_le continuous_const (by fun_prop))

omit hW in
lemma KP_compact (R : ℝ) : IsCompact (KP E' D q R) := by
  have h1 : IsCompact (Set.univ.pi fun _ : Fin q => Set.univ.pi fun _ : E' => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsCompact (Set.univ.pi fun _ : Fin q × D => Set.univ.pi fun _ : Fin q × D => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hc : IsClosed (KP E' D q R) := by
    have c1 : IsClosed {p : (Fin q → E' → ℝ) × Matrix (Fin q × D) (Fin q × D) ℝ | ∀ i e, |p.1 i e| ≤ R} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
    have c2 : IsClosed {p : (Fin q → E' → ℝ) × Matrix (Fin q × D) (Fin q × D) ℝ | p.2.PosSemidef} :=
      (isClosed_psd _).preimage continuous_snd
    have c3 : IsClosed {p : (Fin q → E' → ℝ) × Matrix (Fin q × D) (Fin q × D) ℝ | ∀ a b, |p.2 a b| ≤ R} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((continuous_snd.matrix_elem i j).abs) continuous_const
    exact c1.inter (c2.inter c3)
  refine (h1.prod h2).of_isClosed_subset hc fun p hp => ⟨fun i _ e _ => abs_le.1 (hp.1 i e), fun a _ b _ => abs_le.1 (hp.2.2 a b)⟩

lemma FF_contOn (n : ℕ) (x : Fin (n + 2) → X) (R : ℝ) :
    ContinuousOn (fun p : (Fin (n + 2) → E' → ℝ) × Matrix (Fin (n + 2) × D) (Fin (n + 2) × D) ℝ => FF Ψ w n x p.1 p.2)
      (KP E' D (n + 2) R) := by
  have hc := Fi_cont hW n x
  have hG : Continuous fun p : (Fin (n + 2) → E' → ℝ) × (Fin (n + 2) × D → Fin (n + 2) × D → ℝ) =>
      ∫ g, Fi Ψ w n x p.1 (fun a => ∑ b, p.2 a b * g b) ∂gaussV (E := Fin (n + 2) × D) 1 := by
    refine continuous_of_dominated (bound := fun _ => B ^ (n + 2)) (fun p => ?_)
      (fun p => Eventually.of_forall fun g => Fi_bd hW n x _ _) (integrable_const _) (Eventually.of_forall fun g => ?_)
    · exact (hc.comp (f := fun g : Fin (n + 2) × D → ℝ => (p.1, fun a => ∑ b, p.2 a b * g b)) (by fun_prop)).aestronglyMeasurable
    · exact hc.comp (f := fun p : (Fin (n + 2) → E' → ℝ) × (Fin (n + 2) × D → Fin (n + 2) × D → ℝ) =>
        (p.1, fun a => ∑ b, p.2 a b * g b)) (by fun_prop)
  have e : (fun p : (Fin (n + 2) → E' → ℝ) × Matrix (Fin (n + 2) × D) (Fin (n + 2) × D) ℝ => FF Ψ w n x p.1 p.2) =
      (fun p : (Fin (n + 2) → E' → ℝ) × (Fin (n + 2) × D → Fin (n + 2) × D → ℝ) =>
        ∫ g, Fi Ψ w n x p.1 (fun a => ∑ b, p.2 a b * g b) ∂gaussV (E := Fin (n + 2) × D) 1) ∘
        fun p => (p.1, (CFC.sqrt p.2 : Matrix (Fin (n + 2) × D) (Fin (n + 2) × D) ℝ)) := by
    funext p
    unfold FF gLaw
    exact integral_map (measurable_mv _).aemeasurable
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  rw [e]
  have hs : ContinuousOn (fun p : (Fin (n + 2) → E' → ℝ) × Matrix (Fin (n + 2) × D) (Fin (n + 2) × D) ℝ => CFC.sqrt p.2)
      (KP E' D (n + 2) R) :=
    (Bridge.cont_sqrt_psd (K := Fin (n + 2) × D)).comp continuousOn_snd fun p hp => hp.2.1
  exact hG.comp_continuousOn (continuousOn_fst.prodMk hs)

/-- The modulus of continuity near a bounded set, as a linear bound. -/
lemma FF_modulus [Finite X] (n : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Fin (n + 2) → X) (θ θ' : Fin (n + 2) → E' → ℝ)
    (Sg Sg' : Matrix (Fin (n + 2) × D) (Fin (n + 2) × D) ℝ), Sg.PosSemidef → (θ', Sg') ∈ KP E' D (n + 2) R →
    |FF Ψ w n x θ Sg - FF Ψ w n x θ' Sg'| ≤ ε + K * (∑ i, ∑ e, |θ i e - θ' i e| + ∑ a, ∑ b, |Sg a b - Sg' a b|) := by
  have hBn : (0 : ℝ) ≤ B ^ (n + 2) := pow_nonneg (by linarith [hW.B1]) _
  have h1 : ∀ x : Fin (n + 2) → X, ∃ η > 0, ∀ p ∈ KP E' D (n + 2) (R + 1), ∀ p' ∈ KP E' D (n + 2) (R + 1), dist p p' < η →
      dist (FF Ψ w n x p.1 p.2) (FF Ψ w n x p'.1 p'.2) < ε := fun x =>
    Metric.uniformContinuousOn_iff.1 ((KP_compact (R + 1)).uniformContinuousOn_of_continuous (FF_contOn hW n x (R + 1))) ε hε
  choose η hη hu using h1
  have := Fintype.ofFinite (Fin (n + 2) → X)
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ > 0, ∀ x, η₀ ≤ η x := by
    refine ⟨(∑ x, (η x)⁻¹ + 1)⁻¹, by have := Finset.sum_nonneg fun (x : Fin (n + 2) → X) (_ : x ∈ univ) => (inv_pos.2 (hη x)).le; positivity, fun x => ?_⟩
    rw [inv_le_comm₀ (by have := Finset.sum_nonneg fun (x : Fin (n + 2) → X) (_ : x ∈ univ) => (inv_pos.2 (hη x)).le; positivity) (hη x)]
    have := Finset.single_le_sum (f := fun x => (η x)⁻¹) (fun x _ => (inv_pos.2 (hη x)).le) (mem_univ x)
    linarith
  set η₁ := min (η₀ / 2) 1
  have hη₁ : 0 < η₁ := lt_min (by linarith) one_pos
  refine ⟨2 * B ^ (n + 2) / η₁, by positivity, fun x θ θ' Sg Sg' hS hp' => ?_⟩
  set d := ∑ i, ∑ e, |θ i e - θ' i e| + ∑ a, ∑ b, |Sg a b - Sg' a b|
  have hd1 : ∀ i e, |θ i e - θ' i e| ≤ d := fun i e => by
    have a1 := Finset.single_le_sum (f := fun e => |θ i e - θ' i e|) (fun _ _ => abs_nonneg _) (mem_univ e)
    have a2 := Finset.single_le_sum (f := fun i => ∑ e, |θ i e - θ' i e|) (fun _ _ => by positivity) (mem_univ i)
    have a3 : 0 ≤ ∑ a, ∑ b, |Sg a b - Sg' a b| := by positivity
    simp only [d]; linarith
  have hd2 : ∀ a b, |Sg a b - Sg' a b| ≤ d := fun a b => by
    have a1 := Finset.single_le_sum (f := fun b => |Sg a b - Sg' a b|) (fun _ _ => abs_nonneg _) (mem_univ b)
    have a2 := Finset.single_le_sum (f := fun a => ∑ b, |Sg a b - Sg' a b|) (fun _ _ => by positivity) (mem_univ a)
    have a3 : 0 ≤ ∑ i, ∑ e, |θ i e - θ' i e| := by positivity
    simp only [d]; linarith
  have hd0 : 0 ≤ d := by positivity
  by_cases hd : d ≤ η₁
  · have hR : ∀ {u v : ℝ}, |v| ≤ R → |u - v| ≤ d → |u| ≤ R + 1 := fun {u v} h1 h2 => by
      have := abs_add_le (u - v) v
      rw [sub_add_cancel] at this
      linarith [min_le_right (η₀ / 2) 1]
    have m1 : (θ, Sg) ∈ KP E' D (n + 2) (R + 1) :=
      ⟨fun i e => hR (hp'.1 i e) (hd1 i e), hS, fun a b => hR (hp'.2.2 a b) (hd2 a b)⟩
    have m2 : (θ', Sg') ∈ KP E' D (n + 2) (R + 1) :=
      ⟨fun i e => (hp'.1 i e).trans (by linarith), hp'.2.1, fun a b => (hp'.2.2 a b).trans (by linarith)⟩
    have hdist : dist (θ, Sg) (θ', Sg') < η x := by
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (show η₀ / 2 < η₀ by linarith) (hle x))
      refine le_trans ?_ (hd.trans (min_le_left _ _))
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · exact (dist_pi_le_iff hd0).2 fun i => (dist_pi_le_iff hd0).2 fun e => by rw [Real.dist_eq]; exact hd1 i e
      · rw [dist_eq_norm]
        exact (Matrix.norm_le_iff hd0).2 fun a b => by rw [Real.norm_eq_abs]; exact hd2 a b
    have := hu x _ m1 _ m2 hdist
    rw [Real.dist_eq] at this
    have h3 : 0 ≤ 2 * B ^ (n + 2) / η₁ * d := by positivity
    linarith
  · push Not at hd
    have h3 : 2 * B ^ (n + 2) ≤ 2 * B ^ (n + 2) / η₁ * d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη₁]
      exact mul_le_mul_of_nonneg_left hd.le (by positivity)
    have h4 := abs_sub (FF Ψ w n x θ Sg) (FF Ψ w n x θ' Sg')
    linarith [FF_bd hW n x θ Sg, FF_bd hW n x θ' Sg']

end FF

/-! ### The fields -/

section Main

variable {D X E' S0 N Y : Type} [Fintype D] [DecidableEq D] [Fintype E'] [MeasurableSpace S0] [MeasurableSpace N]
  [MeasurableSpace Y] [Countable S0] [MeasurableSingletonClass S0]

/-- A fresh field with values in `ℝ^D`: after averaging over the noises, its values at `q` replicas are Gaussian with
covariance `BM S Sd`. -/
structure FldOK (κN : Measure N) (Q : Measure Y) (h : S0 → N → Y → D → ℝ) (S : S0 → S0 → Matrix D D ℝ)
    (Sd : S0 → Matrix D D ℝ) : Prop where
  meas : ∀ s, Measurable fun p : N × Y => h s p.1 p.2
  psd : ∀ {q : ℕ} (s : Fin q → S0), (BM S Sd s).PosSemidef
  law : ∀ {q : ℕ} (s : Fin q → S0), ((Measure.pi fun _ : Fin q => κN).prod Q).map
    (fun z (a : Fin q × D) => h (s a.1) (z.1 a.1) z.2 a.2) = gLaw (BM S Sd s)

variable (Ψ : X → X → (D → ℝ) → (D → ℝ) → ℝ) (w : (E' → ℝ) → X → (D → ℝ) → ℝ)

/-- `E[⟨A Ψ w w⟩ g(⟨w⟩)]`. -/
def TT (κ0 : Measure S0) (κN : Measure N) (Q : Measure Y) (h : S0 → N → Y → D → ℝ) (θ : S0 → E' → ℝ) (xx : S0 → X)
    (A : S0 → S0 → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ y, (∫ p, ∫ p', A p.1 p'.1 * (Ψ (xx p.1) (xx p'.1) (h p.1 p.2 y) (h p'.1 p'.2 y) *
    (w (θ p.1) (xx p.1) (h p.1 p.2 y) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 y))) ∂(κ0.prod κN) ∂(κ0.prod κN)) *
    g (∫ p, w (θ p.1) (xx p.1) (h p.1 p.2 y) ∂(κ0.prod κN)) ∂Q

variable {Ψ w} {b B : ℝ} (hW : WOK Ψ w b B) (κ0 : Measure S0) [IsProbabilityMeasure κ0] (κN : Measure N)
  [IsProbabilityMeasure κN] (Q : Measure Y) [IsProbabilityMeasure Q] {h : S0 → N → Y → D → ℝ} {S : S0 → S0 → Matrix D D ℝ}
  {Sd : S0 → Matrix D D ℝ} (hh : FldOK κN Q h S Sd) (θ : S0 → E' → ℝ) (xx : S0 → X) {A : S0 → S0 → ℝ}
  (hA : ∀ s s', |A s s'| ≤ 1)
include hh hW

omit hW in
lemma FldOK.jm : Measurable fun p : S0 × N × Y => h p.1 p.2.1 p.2.2 :=
  measurable_from_prod_countable_right fun s => hh.meas s

lemma w_jm : Measurable fun p : (S0 × N) × Y => w (θ p.1.1) (xx p.1.1) (h p.1.1 p.1.2 p.2) := by
  have h1 : Measurable fun p : S0 × N × Y => w (θ p.1) (xx p.1) (h p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right fun s =>
      ((hW.wc (xx s)).comp (f := fun u : D → ℝ => (θ s, u)) (by fun_prop)).measurable.comp (hh.meas s)
  exact h1.comp (f := fun p : (S0 × N) × Y => (p.1.1, p.1.2, p.2)) (by fun_prop)

lemma G_jm : Measurable fun p : ((S0 × N) × (S0 × N)) × Y => A p.1.1.1 p.1.2.1 *
    (Ψ (xx p.1.1.1) (xx p.1.2.1) (h p.1.1.1 p.1.1.2 p.2) (h p.1.2.1 p.1.2.2 p.2) *
      (w (θ p.1.1.1) (xx p.1.1.1) (h p.1.1.1 p.1.1.2 p.2) * w (θ p.1.2.1) (xx p.1.2.1) (h p.1.2.1 p.1.2.2 p.2))) := by
  have h1 : Measurable fun p : (S0 × S0) × (N × N) × Y => A p.1.1 p.1.2 *
      Ψ (xx p.1.1) (xx p.1.2) (h p.1.1 p.2.1.1 p.2.2) (h p.1.2 p.2.1.2 p.2.2) :=
    measurable_from_prod_countable_right fun s => by
      have a1 : Measurable fun q : (N × N) × Y => (h s.1 q.1.1 q.2, h s.2 q.1.2 q.2) :=
        ((hh.meas s.1).comp (f := fun q : (N × N) × Y => (q.1.1, q.2)) (by fun_prop)).prodMk
          ((hh.meas s.2).comp (f := fun q : (N × N) × Y => (q.1.2, q.2)) (by fun_prop))
      exact ((hW.Ψc (xx s.1) (xx s.2)).measurable.comp a1).const_mul (A s.1 s.2)
  have h2 := h1.comp (f := fun p : ((S0 × N) × (S0 × N)) × Y => ((p.1.1.1, p.1.2.1), (p.1.1.2, p.1.2.2), p.2)) (by fun_prop)
  have h3 := (w_jm hW κN Q hh θ xx).comp (f := fun p : ((S0 × N) × (S0 × N)) × Y => (p.1.1, p.2)) (by fun_prop)
  have h4 := (w_jm hW κN Q hh θ xx).comp (f := fun p : ((S0 × N) × (S0 × N)) × Y => (p.1.2, p.2)) (by fun_prop)
  convert h2.mul (h3.mul h4) using 1
  funext p; simp only [Function.comp, Pi.mul_apply]; ring

include hA in
omit hh in
lemma G_bd (y : Y) (p p' : S0 × N) : |A p.1 p'.1 * (Ψ (xx p.1) (xx p'.1) (h p.1 p.2 y) (h p'.1 p'.2 y) *
    (w (θ p.1) (xx p.1) (h p.1 p.2 y) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 y)))| ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := by linarith [hW.B1]
  rw [abs_mul, abs_mul, abs_mul]
  refine (mul_le_of_le_one_left (by positivity) (hA _ _)).trans ((mul_le_of_le_one_left (by positivity) (hW.Ψ1 _ _ _ _)).trans ?_)
  rw [pow_two]; exact mul_le_mul (hW.wabs _ _ _) (hW.wabs _ _ _) (abs_nonneg _) hB0

/-- `X(y) ∈ [b,B]`. -/
lemma X_mem (y : Y) : ∫ p, w (θ p.1) (xx p.1) (h p.1 p.2 y) ∂(κ0.prod κN) ∈ Set.Icc b B := by
  have hm : Measurable fun p : S0 × N => w (θ p.1) (xx p.1) (h p.1 p.2 y) :=
    (w_jm hW κN Q hh θ xx).comp measurable_prodMk_right
  have hi : Integrable (fun p : S0 × N => w (θ p.1) (xx p.1) (h p.1 p.2 y)) (κ0.prod κN) :=
    (integrable_const B).mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => hW.wabs _ _ _)
  constructor
  · have := integral_mono (integrable_const b) hi fun p => (hW.wb (θ p.1) (xx p.1) (h p.1 p.2 y)).1
    simpa using this
  · have := integral_mono hi (integrable_const B) fun p => (hW.wb (θ p.1) (xx p.1) (h p.1 p.2 y)).2
    simpa using this

lemma X_meas : Measurable fun y => ∫ p, w (θ p.1) (xx p.1) (h p.1 p.2 y) ∂(κ0.prod κN) :=
  (StronglyMeasurable.integral_prod_right (f := fun (y : Y) (p : S0 × N) => w (θ p.1) (xx p.1) (h p.1 p.2 y))
    ((w_jm hW κN Q hh θ xx).comp (f := fun q : Y × (S0 × N) => (q.2, q.1)) (by fun_prop)).stronglyMeasurable).measurable

lemma Num_meas : Measurable fun y => ∫ p, ∫ p', A p.1 p'.1 * (Ψ (xx p.1) (xx p'.1) (h p.1 p.2 y) (h p'.1 p'.2 y) *
    (w (θ p.1) (xx p.1) (h p.1 p.2 y) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 y))) ∂(κ0.prod κN) ∂(κ0.prod κN) := by
  have h1 := StronglyMeasurable.integral_prod_right (ν := κ0.prod κN) (f := fun (q : Y × (S0 × N)) (p' : S0 × N) =>
    A q.2.1 p'.1 * (Ψ (xx q.2.1) (xx p'.1) (h q.2.1 q.2.2 q.1) (h p'.1 p'.2 q.1) *
    (w (θ q.2.1) (xx q.2.1) (h q.2.1 q.2.2 q.1) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 q.1))))
    ((G_jm (A := A) hW κN Q hh θ xx).comp (f := fun q : (Y × (S0 × N)) × (S0 × N) => ((q.1.2, q.2), q.1.1))
      (by fun_prop)).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right (ν := κ0.prod κN) (f := fun (y : Y) (p : S0 × N) => ∫ p', A p.1 p'.1 *
    (Ψ (xx p.1) (xx p'.1) (h p.1 p.2 y) (h p'.1 p'.2 y) *
    (w (θ p.1) (xx p.1) (h p.1 p.2 y) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 y))) ∂(κ0.prod κN)) h1).measurable

include hA in
lemma Num_bd (y : Y) : |∫ p, ∫ p', A p.1 p'.1 * (Ψ (xx p.1) (xx p'.1) (h p.1 p.2 y) (h p'.1 p'.2 y) *
    (w (θ p.1) (xx p.1) (h p.1 p.2 y) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 y))) ∂(κ0.prod κN) ∂(κ0.prod κN)| ≤ B ^ 2 := by
  have h1 : ∀ p : S0 × N, ‖∫ p', A p.1 p'.1 * (Ψ (xx p.1) (xx p'.1) (h p.1 p.2 y) (h p'.1 p'.2 y) *
      (w (θ p.1) (xx p.1) (h p.1 p.2 y) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 y))) ∂(κ0.prod κN)‖ ≤ B ^ 2 := fun p => by
    have := norm_integral_le_of_norm_le_const (μ := κ0.prod κN) (C := B ^ 2) (f := fun p' : S0 × N => A p.1 p'.1 *
      (Ψ (xx p.1) (xx p'.1) (h p.1 p.2 y) (h p'.1 p'.2 y) *
      (w (θ p.1) (xx p.1) (h p.1 p.2 y) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 y)))) (Eventually.of_forall fun p' => G_bd hW θ xx hA y p p')
    simpa using this
  have := norm_integral_le_of_norm_le_const (μ := κ0.prod κN) (Eventually.of_forall h1)
  simpa using this

include hA in
/-- Monomials: an average over `n + 2` replicas of a function of the covariances. -/
lemma TT_pow (n : ℕ) : TT Ψ w κ0 κN Q h θ xx A (fun X => X ^ n) =
    ∫ s : Fin (n + 2) → S0, A (s 0) (s 1) * FF Ψ w n (fun i => xx (s i)) (fun i => θ (s i)) (BM S Sd s)
      ∂(Measure.pi fun _ => κ0) := by
  set ν := κ0.prod κN
  -- the integrand on replicas
  set J : (Fin (n + 2) → S0) → (Fin (n + 2) → N) → Y → ℝ := fun s u y =>
    A (s 0) (s 1) * Fi Ψ w n (fun i => xx (s i)) (fun i => θ (s i)) fun a => h (s a.1) (u a.1) y a.2
  have hJm : Measurable fun q : (Fin (n + 2) → S0) × (Fin (n + 2) → N) × Y => J q.1 q.2.1 q.2.2 := by
    refine measurable_from_prod_countable_right fun s => ?_
    have a1 : Measurable fun (q : (Fin (n + 2) → N) × Y) (a : Fin (n + 2) × D) => h (s a.1) (q.1 a.1) q.2 a.2 :=
      measurable_pi_iff.2 fun a => (measurable_pi_apply a.2).comp ((hh.meas (s a.1)).comp
        (f := fun q : (Fin (n + 2) → N) × Y => (q.1 a.1, q.2)) (by fun_prop))
    exact (((Fi_cont hW n fun i => xx (s i)).comp (f := fun η : Fin (n + 2) × D → ℝ => (fun i => θ (s i), η))
      (by fun_prop)).measurable.comp a1).const_mul (A (s 0) (s 1))
  have hJb : ∀ s u y, |J s u y| ≤ B ^ (n + 2) := fun s u y => by
    simp only [J]; rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hA _ _)).trans (Fi_bd hW _ _ _ _)
  have mpA := measurePreserving_arrowProdEquivProdArrow S0 N (Fin (n + 2)) (fun _ => κ0) (fun _ => κN)
  -- for fixed `y`
  have e1 : ∀ y, (∫ p, ∫ p', A p.1 p'.1 * (Ψ (xx p.1) (xx p'.1) (h p.1 p.2 y) (h p'.1 p'.2 y) *
      (w (θ p.1) (xx p.1) (h p.1 p.2 y) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 y))) ∂ν ∂ν) *
      (∫ p, w (θ p.1) (xx p.1) (h p.1 p.2 y) ∂ν) ^ n =
      ∫ q : (Fin (n + 2) → S0) × (Fin (n + 2) → N), J q.1 q.2 y ∂((Measure.pi fun _ => κ0).prod (Measure.pi fun _ => κN)) := by
    intro y
    have hG := (G_jm (A := A) hW κN Q hh θ xx).comp (f := fun q : (S0 × N) × (S0 × N) => (q, y)) (by fun_prop)
    rw [← rep_split ν (G := fun p p' : S0 × N => A p.1 p'.1 * (Ψ (xx p.1) (xx p'.1) (h p.1 p.2 y) (h p'.1 p'.2 y) *
      (w (θ p.1) (xx p.1) (h p.1 p.2 y) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 y)))) hG (G_bd hW θ xx hA y)
      (f := fun p : S0 × N => w (θ p.1) (xx p.1) (h p.1 p.2 y)) ((w_jm hW κN Q hh θ xx).comp measurable_prodMk_right)
      (fun p => hW.wabs _ _ _) n, ← mpA.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hz1 : ∀ i, (MeasurableEquiv.arrowProdEquivProdArrow S0 N (Fin (n + 2)) z).1 i = (z i).1 := fun i => rfl
    have hz2 : ∀ i, (MeasurableEquiv.arrowProdEquivProdArrow S0 N (Fin (n + 2)) z).2 i = (z i).2 := fun i => rfl
    simp only [J, Fi, hz1, hz2]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.succ_zero_eq_one]
    ring
  unfold TT
  refine (integral_congr_ae (Eventually.of_forall e1)).trans ?_
  have hi : Integrable (fun q : Y × ((Fin (n + 2) → S0) × (Fin (n + 2) → N)) => J q.2.1 q.2.2 q.1)
      (Q.prod ((Measure.pi fun _ => κ0).prod (Measure.pi fun _ => κN))) :=
    (integrable_const (B ^ (n + 2))).mono' (hJm.comp (f := fun q : Y × ((Fin (n + 2) → S0) × (Fin (n + 2) → N)) =>
      (q.2.1, q.2.2, q.1)) (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun q => hJb _ _ _)
  rw [integral_integral_swap (f := fun y (q : (Fin (n + 2) → S0) × (Fin (n + 2) → N)) => J q.1 q.2 y) hi]
  rw [integral_prod (f := fun q : (Fin (n + 2) → S0) × (Fin (n + 2) → N) => ∫ y, J q.1 q.2 y ∂Q) hi.integral_prod_right]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  have hi2 : Integrable (fun q : (Fin (n + 2) → N) × Y => J s q.1 q.2) ((Measure.pi fun _ => κN).prod Q) :=
    (integrable_const (B ^ (n + 2))).mono' (hJm.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun q => hJb _ _ _)
  rw [← integral_prod (f := fun q : (Fin (n + 2) → N) × Y => J s q.1 q.2) hi2]
  simp only [J]
  rw [integral_const_mul]
  congr 1
  unfold FF
  have hm : Measurable fun (z : (Fin (n + 2) → N) × Y) (a : Fin (n + 2) × D) => h (s a.1) (z.1 a.1) z.2 a.2 :=
    measurable_pi_iff.2 fun a => (measurable_pi_apply a.2).comp ((hh.meas (s a.1)).comp
      (f := fun q : (Fin (n + 2) → N) × Y => (q.1 a.1, q.2)) (by fun_prop))
  rw [← hh.law s, integral_map hm.aemeasurable]
  exact ((Fi_cont hW n fun i => xx (s i)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

end Main

/-! ### The comparison -/

section Cmp

variable {D X E' : Type} [Fintype D] [DecidableEq D] [Fintype E'] [Finite X]
  {Ψ : X → X → (D → ℝ) → (D → ℝ) → ℝ} {w : (E' → ℝ) → X → (D → ℝ) → ℝ} {b B : ℝ}

/-- `Σ_{ab}|A_ab − B_ab|`. -/
def eD {I : Type} [Fintype I] (A B : Matrix I I ℝ) : ℝ := ∑ a, ∑ b, |A a b - B a b|

omit [DecidableEq D] in
lemma eD_nonneg (A B : Matrix D D ℝ) : 0 ≤ eD A B := by unfold eD; positivity

/-- The averaged distance between two systems of parameters and covariances. -/
def dsys {S0 : Type} [MeasurableSpace S0] (κ0 : Measure S0) (S S' : S0 → S0 → Matrix D D ℝ) (Sd Sd' : S0 → Matrix D D ℝ)
    (θ θ' : S0 → E' → ℝ) : ℝ :=
  ∫ s, ∫ s', eD (S s s') (S' s s') ∂κ0 ∂κ0 + ∫ s, (eD (Sd s) (Sd' s) + ∑ e, |θ s e - θ' s e|) ∂κ0

lemma eD_BM {S0 : Type} (S S' : S0 → S0 → Matrix D D ℝ) (Sd Sd' : S0 → Matrix D D ℝ) {q : ℕ} (s : Fin q → S0) :
    eD (BM S Sd s) (BM S' Sd' s) = ∑ i, ∑ j, if i = j then eD (Sd (s i)) (Sd' (s i)) else eD (S (s i) (s j)) (S' (s i) (s j)) := by
  unfold eD
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [BM]
  · simp [BM, hij]

/-- **Averages over a Gibbs measure of functions of fresh Gaussian fields depend continuously on the covariances.** The
constant `K` depends only on the weight, the test functions, the bound `R` on the limiting covariances and `ε`. -/
theorem mm (hW : WOK Ψ w b B) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc b B)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {S0 N Y N' Y' : Type} [MeasurableSpace S0] [MeasurableSpace N] [MeasurableSpace Y] [MeasurableSpace N']
      [MeasurableSpace Y'] [Countable S0] [MeasurableSingletonClass S0] (κ0 : Measure S0) [IsProbabilityMeasure κ0]
      (κN : Measure N) [IsProbabilityMeasure κN] (Q : Measure Y) [IsProbabilityMeasure Q]
      (κN' : Measure N') [IsProbabilityMeasure κN'] (Q' : Measure Y') [IsProbabilityMeasure Q']
      {h : S0 → N → Y → D → ℝ} {S : S0 → S0 → Matrix D D ℝ} {Sd : S0 → Matrix D D ℝ} (_ : FldOK κN Q h S Sd)
      {h' : S0 → N' → Y' → D → ℝ} {S' : S0 → S0 → Matrix D D ℝ} {Sd' : S0 → Matrix D D ℝ} (_ : FldOK κN' Q' h' S' Sd')
      (θ θ' : S0 → E' → ℝ) (xx : S0 → X) {A : S0 → S0 → ℝ} (_ : ∀ s s', |A s s'| ≤ 1)
      (_ : ∀ s e, |θ' s e| ≤ R) (_ : ∀ s s' a b, |S' s s' a b| ≤ R) (_ : ∀ s a b, |Sd' s a b| ≤ R)
      (_ : ∃ R₁, (∀ s e, |θ s e| ≤ R₁) ∧ (∀ s s' a b, |S s s' a b| ≤ R₁) ∧ ∀ s a b, |Sd s a b| ≤ R₁),
      |TT Ψ w κ0 κN Q h θ xx A g - TT Ψ w κ0 κN' Q' h' θ' xx A g| ≤ ε + K * dsys κ0 S S' Sd Sd' θ θ' := by
  have hB1 := hW.B1
  have hB0 : 0 < B := by linarith
  set ε₁ := ε / (3 * B ^ 2)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn b B g hg ε₁ hε₁
  set m := P.natDegree
  set c := ∑ n ∈ range (m + 1), |P.coeff n| + 1
  have hc : 0 < c := by have : 0 ≤ ∑ n ∈ range (m + 1), |P.coeff n| := Finset.sum_nonneg fun _ _ => abs_nonneg _; positivity
  have hmod := fun n => FF_modulus hW n R (show 0 < ε / (3 * c) by positivity)
  choose K hK0 hK using hmod
  refine ⟨∑ n ∈ range (m + 1), |P.coeff n| * (K n * ((n + 2 : ℕ) : ℝ) ^ 2),
    Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hK0 n) (by positivity)), ?_⟩
  intro S0 N Y N' Y' _ _ _ _ _ _ _ κ0 _ κN _ Q _ κN' _ Q' _ h S Sd hh h' S' Sd' hh' θ θ' xx A hA hR1 hR2 hR3 hR'
  obtain ⟨R₁, hb1, hb2, hb3⟩ := hR'
  -- the polynomial approximation
  have hpoly : ∀ {N Y : Type} [MeasurableSpace N] [MeasurableSpace Y] (κN : Measure N) [IsProbabilityMeasure κN]
      (Q : Measure Y) [IsProbabilityMeasure Q] {h : S0 → N → Y → D → ℝ} {S : S0 → S0 → Matrix D D ℝ} {Sd : S0 → Matrix D D ℝ}
      (hh : FldOK κN Q h S Sd) (θ : S0 → E' → ℝ),
      |TT Ψ w κ0 κN Q h θ xx A g - ∑ n ∈ range (m + 1), P.coeff n * TT Ψ w κ0 κN Q h θ xx A fun X => X ^ n| ≤ ε / 3 := by
    intro N Y _ _ κN _ Q _ h S Sd hh θ
    set Nm : Y → ℝ := fun y => ∫ p, ∫ p', A p.1 p'.1 * (Ψ (xx p.1) (xx p'.1) (h p.1 p.2 y) (h p'.1 p'.2 y) *
      (w (θ p.1) (xx p.1) (h p.1 p.2 y) * w (θ p'.1) (xx p'.1) (h p'.1 p'.2 y))) ∂(κ0.prod κN) ∂(κ0.prod κN)
    set X : Y → ℝ := fun y => ∫ p, w (θ p.1) (xx p.1) (h p.1 p.2 y) ∂(κ0.prod κN)
    have hNm : Measurable Nm := Num_meas hW κ0 κN Q hh θ xx
    have hNb : ∀ y, |Nm y| ≤ B ^ 2 := Num_bd hW κ0 κN Q hh θ xx hA
    have hX : ∀ y, X y ∈ Set.Icc b B := X_mem hW κ0 κN Q hh θ xx
    have hXm : Measurable X := X_meas hW κ0 κN Q hh θ xx
    have hXb : ∀ y, |X y| ≤ B := fun y => by
      rw [abs_of_nonneg (hW.b0.le.trans (hX y).1)]; exact (hX y).2
    have i1 : ∀ n, Integrable (fun y => Nm y * X y ^ n) Q := fun n =>
      (integrable_const (B ^ 2 * B ^ n)).mono' (hNm.mul (hXm.pow_const n)).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact mul_le_mul (hNb y) (pow_le_pow_left₀ (abs_nonneg _) (hXb y) n) (by positivity) (by positivity))
    have hgm : Measurable fun y => g (X y) := by
      have h1 : Measurable ((Set.Icc b B).restrict g) := (continuousOn_iff_continuous_restrict.1 hg).measurable
      exact h1.comp (g := (Set.Icc b B).restrict g) (f := fun y => (⟨X y, hX y⟩ : Set.Icc b B)) (hXm.subtype_mk)
    obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have i2 : Integrable (fun y => Nm y * g (X y)) Q :=
      (integrable_const (B ^ 2 * Cg)).mono' (hNm.mul hgm).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hNb y) (hCg _ (hX y)) (abs_nonneg _) (by positivity))
    have e1 : ∑ n ∈ range (m + 1), P.coeff n * TT Ψ w κ0 κN Q h θ xx A (fun X => X ^ n) = ∫ y, Nm y * P.eval (X y) ∂Q := by
      have : ∀ y, Nm y * P.eval (X y) = ∑ n ∈ range (m + 1), P.coeff n * (Nm y * X y ^ n) := fun y => by
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      simp_rw [this]
      rw [integral_finsetSum _ fun n _ => (i1 n).const_mul _]
      exact Finset.sum_congr rfl fun n _ => by rw [integral_const_mul]; rfl
    have i3 : Integrable (fun y => Nm y * P.eval (X y)) Q := by
      have : ∀ y, Nm y * P.eval (X y) = ∑ n ∈ range (m + 1), P.coeff n * (Nm y * X y ^ n) := fun y => by
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      simp_rw [this]
      exact integrable_finsetSum _ fun n _ => (i1 n).const_mul _
    rw [e1]
    show |∫ y, Nm y * g (X y) ∂Q - _| ≤ _
    rw [← integral_sub i2 i3]
    have := norm_integral_le_of_norm_le_const (μ := Q) (f := fun y => Nm y * g (X y) - Nm y * P.eval (X y)) (C := B ^ 2 * ε₁)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sub_comm]
        exact mul_le_mul (hNb y) (hP _ (hX y)).le (abs_nonneg _) (by positivity))
    simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    simp only [ε₁]; field_simp
  -- monomials
  set d := dsys κ0 S S' Sd Sd' θ θ'
  have mono : ∀ n, |TT Ψ w κ0 κN Q h θ xx A (fun X => X ^ n) - TT Ψ w κ0 κN' Q' h' θ' xx A (fun X => X ^ n)| ≤
      ε / (3 * c) + K n * ((n + 2 : ℕ) : ℝ) ^ 2 * d := by
    intro n
    rw [TT_pow hW κ0 κN Q hh θ xx hA, TT_pow hW κ0 κN' Q' hh' θ' xx hA]
    set μq := Measure.pi fun _ : Fin (n + 2) => κ0
    have mm' : ∀ f : (Fin (n + 2) → S0) → ℝ, Measurable f := fun f => measurable_of_countable f
    have bi : ∀ (f : (Fin (n + 2) → S0) → ℝ) (C : ℝ), (∀ s, |f s| ≤ C) → Integrable f μq := fun f C hC =>
      (integrable_const C).mono' (mm' f).aestronglyMeasurable (Eventually.of_forall hC)
    have b1 : ∀ s : Fin (n + 2) → S0, |A (s 0) (s 1) * FF Ψ w n (fun i => xx (s i)) (fun i => θ (s i)) (BM S Sd s)| ≤ B ^ (n + 2) :=
      fun s => by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hA _ _)).trans (FF_bd hW _ _ _ _)
    have b2 : ∀ s : Fin (n + 2) → S0, |A (s 0) (s 1) * FF Ψ w n (fun i => xx (s i)) (fun i => θ' (s i)) (BM S' Sd' s)| ≤ B ^ (n + 2) :=
      fun s => by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hA _ _)).trans (FF_bd hW _ _ _ _)
    rw [← integral_sub (bi _ _ b1) (bi _ _ b2)]
    -- the distance functions
    set f1 : S0 → ℝ := fun s => ∑ e, |θ s e - θ' s e|
    set f2 : S0 → ℝ := fun s => eD (Sd s) (Sd' s)
    set f3 : S0 → S0 → ℝ := fun s s' => eD (S s s') (S' s s')
    have hu : ∀ {u v : ℝ}, |u| ≤ R₁ → |v| ≤ R → |u - v| ≤ R₁ + R := fun a b => (abs_sub _ _).trans (add_le_add a b)
    have c1 : ∀ s, |f1 s| ≤ ∑ _e : E', (R₁ + R) := fun s => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      exact Finset.sum_le_sum fun e _ => hu (hb1 s e) (hR1 s e)
    have c2 : ∀ s, |f2 s| ≤ ∑ _a : D, ∑ _b : D, (R₁ + R) := fun s => by
      rw [abs_of_nonneg (eD_nonneg _ _)]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hu (hb3 s a b) (hR3 s a b)
    have c3 : ∀ s s', |f3 s s'| ≤ ∑ _a : D, ∑ _b : D, (R₁ + R) := fun s s' => by
      rw [abs_of_nonneg (eD_nonneg _ _)]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hu (hb2 s s' a b) (hR2 s s' a b)
    have g1 : ∀ i, ∫ s : Fin (n + 2) → S0, f1 (s i) ∂μq = ∫ s, f1 s ∂κ0 := fun i =>
      mp_int (measurePreserving_eval (fun _ : Fin (n + 2) => κ0) i)
        (measurable_of_countable f1).aestronglyMeasurable
    have g2 : ∀ i, ∫ s : Fin (n + 2) → S0, f2 (s i) ∂μq = ∫ s, f2 s ∂κ0 := fun i =>
      mp_int (measurePreserving_eval (fun _ : Fin (n + 2) => κ0) i)
        (measurable_of_countable f2).aestronglyMeasurable
    have i3 : Integrable (fun q : S0 × S0 => f3 q.1 q.2) (κ0.prod κ0) :=
      (integrable_const _).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun q => c3 q.1 q.2)
    have g3 : ∀ i j, i ≠ j → ∫ s : Fin (n + 2) → S0, f3 (s i) (s j) ∂μq = ∫ s, ∫ s', f3 s s' ∂κ0 ∂κ0 := fun i j hij => by
      rw [← integral_prod (fun q : S0 × S0 => f3 q.1 q.2) i3]
      exact mp_int (pair_map κ0 hij) (g := fun q : S0 × S0 => f3 q.1 q.2)
        (measurable_of_countable _).aestronglyMeasurable
    set I1 := ∫ s, f1 s ∂κ0
    set I2 := ∫ s, f2 s ∂κ0
    set I3 := ∫ s, ∫ s', f3 s s' ∂κ0 ∂κ0
    have I10 : 0 ≤ I1 := integral_nonneg fun s => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have I20 : 0 ≤ I2 := integral_nonneg fun s => eD_nonneg _ _
    have I30 : 0 ≤ I3 := integral_nonneg fun s => integral_nonneg fun s' => eD_nonneg _ _
    have hd : d = I3 + (I2 + I1) := by
      simp only [d, dsys]
      congr 1
      exact integral_add ((integrable_const _).mono' (measurable_of_countable f2).aestronglyMeasurable (Eventually.of_forall c2))
        ((integrable_const _).mono' (measurable_of_countable f1).aestronglyMeasurable (Eventually.of_forall c1))
    set dd : (Fin (n + 2) → S0) → ℝ := fun s => ∑ i, f1 (s i) + ∑ i, ∑ j, if i = j then f2 (s i) else f3 (s i) (s j)
    have j1 : ∀ i, Integrable (fun s : Fin (n + 2) → S0 => f1 (s i)) μq := fun i => bi _ _ fun s => c1 _
    have j2 : ∀ i j, Integrable (fun s : Fin (n + 2) → S0 => if i = j then f2 (s i) else f3 (s i) (s j)) μq := fun i j => by
      by_cases hij : i = j
      · simp only [hij, if_true]; exact bi _ _ fun s => c2 _
      · simp only [hij, if_false]; exact bi _ _ fun s => c3 _ _
    have idd : Integrable dd μq :=
      (integrable_finsetSum _ fun i _ => j1 i).add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => j2 i j)
    have edd : ∫ s, dd s ∂μq ≤ ((n + 2 : ℕ) : ℝ) ^ 2 * d := by
      simp only [dd]
      rw [integral_add (integrable_finsetSum _ fun i _ => j1 i)
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => j2 i j),
        integral_finsetSum _ fun i _ => j1 i, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => j2 i j]
      simp_rw [integral_finsetSum _ fun j _ => j2 _ j, g1]
      have k1 : ∀ i j : Fin (n + 2), ∫ s : Fin (n + 2) → S0, (if i = j then f2 (s i) else f3 (s i) (s j)) ∂μq ≤
          I3 + if i = j then I2 else 0 := fun i j => by
        by_cases hij : i = j
        · simp only [hij, if_true, g2]; linarith
        · simp only [hij, if_false, g3 i j hij]; linarith
      have k2 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (n + 2)))) =>
        Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (n + 2)))) => k1 i j
      have k3 : ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (I3 + if i = j then I2 else 0) =
          ((n + 2 : ℕ) : ℝ) ^ 2 * I3 + ((n + 2 : ℕ) : ℝ) * I2 := by
        simp [Finset.sum_add_distrib, pow_two, mul_assoc]
      rw [k3] at k2
      have k4 : ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
        nlinarith
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hd]
      nlinarith [mul_le_mul_of_nonneg_right k4 I10, mul_le_mul_of_nonneg_right k4 I20]
    calc _ ≤ ∫ s, (ε / (3 * c) + K n * dd s) ∂μq := by
          refine (abs_integral_le_integral_abs).trans (integral_mono ((bi _ _ b1).sub (bi _ _ b2)).abs
            ((integrable_const _).add (idd.const_mul _)) fun s => ?_)
          have key := hK n (fun i => xx (s i)) (fun i => θ (s i)) (fun i => θ' (s i)) (BM S Sd s) (BM S' Sd' s) (hh.psd s)
            ⟨fun i e => hR1 _ _, hh'.psd s, fun a b => by
              simp only [BM, Matrix.of_apply]; split_ifs
              · exact hR3 _ _ _
              · exact hR2 _ _ _ _⟩
          have e2 : dd s = ∑ i, ∑ e, |θ (s i) e - θ' (s i) e| + ∑ a, ∑ b, |BM S Sd s a b - BM S' Sd' s a b| := by
            have := eD_BM S S' Sd Sd' s
            simp only [dd, f1, f2, f3]; rw [← this]; rfl
          dsimp only
          rw [← mul_sub, abs_mul, e2]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hA _ _)).trans key
      _ = ε / (3 * c) + K n * ∫ s, dd s ∂μq := by
          rw [integral_add (integrable_const _) (idd.const_mul _), integral_const_mul]; simp
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left edd (hK0 n)
          linarith
  have h1 := hpoly κN Q hh θ
  have h2 := hpoly κN' Q' hh' θ'
  have h3 : |∑ n ∈ range (m + 1), P.coeff n * TT Ψ w κ0 κN Q h θ xx A (fun X => X ^ n) -
      ∑ n ∈ range (m + 1), P.coeff n * TT Ψ w κ0 κN' Q' h' θ' xx A (fun X => X ^ n)| ≤
      ε / 3 + (∑ n ∈ range (m + 1), |P.coeff n| * (K n * ((n + 2 : ℕ) : ℝ) ^ 2)) * d := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ n ∈ range (m + 1), |P.coeff n| * (ε / (3 * c) + K n * ((n + 2 : ℕ) : ℝ) ^ 2 * d) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left (mono n) (abs_nonneg _)
      _ = (∑ n ∈ range (m + 1), |P.coeff n|) * (ε / (3 * c)) +
          (∑ n ∈ range (m + 1), |P.coeff n| * (K n * ((n + 2 : ℕ) : ℝ) ^ 2)) * d := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ _ := by
          refine add_le_add_left ?_ _
          calc _ ≤ c * (ε / (3 * c)) := mul_le_mul_of_nonneg_right (by simp only [c]; linarith) (by positivity)
            _ = ε / 3 := by field_simp
  have h4 := abs_add_three (TT Ψ w κ0 κN Q h θ xx A g - ∑ n ∈ range (m + 1), P.coeff n * TT Ψ w κ0 κN Q h θ xx A fun X => X ^ n)
    (∑ n ∈ range (m + 1), P.coeff n * TT Ψ w κ0 κN Q h θ xx A (fun X => X ^ n) -
      ∑ n ∈ range (m + 1), P.coeff n * TT Ψ w κ0 κN' Q' h' θ' xx A (fun X => X ^ n))
    (∑ n ∈ range (m + 1), P.coeff n * TT Ψ w κ0 κN' Q' h' θ' xx A (fun X => X ^ n) - TT Ψ w κ0 κN' Q' h' θ' xx A g)
  rw [abs_sub_comm (∑ n ∈ range (m + 1), P.coeff n * TT Ψ w κ0 κN' Q' h' θ' xx A fun X => X ^ n)] at h4
  refine le_trans (le_of_eq ?_) (h4.trans (by linarith))
  congr 1; ring

end Cmp

end GaussianComparison.Cascade.Cav
