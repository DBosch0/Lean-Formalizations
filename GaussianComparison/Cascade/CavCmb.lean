/-
Paper V, `app:cavity`, `lem:cavinc`: the exact increment and the limit system.

`inc_step` combines `inc_cmp` (the exponent may be expanded) with `step_c` (the fresh field may be replaced by a cascade field).

Everything here is proved.
-/
import GaussianComparison.Cascade.CavInc
import GaussianComparison.Cascade.CavRowC

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

instance GX_zp {n : ℕ} {S X Ω₀ I : Type} [Fintype I] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Ω₀] {π₀ : Measure S} [IsProbabilityMeasure π₀] {πX : Measure X} [IsProbabilityMeasure πX] {h₀ : Ω₀ → S → ℝ}
    {φ₀ : S → ℕ → I → ℝ} (ω : Ω₀ × TX I) : IsZeroOrProbabilityMeasure (GX n π₀ πX h₀ φ₀ ω) := by
  unfold GX
  rcases eq_zero_or_isProbabilityMeasure (GS (r := n) π₀ (h₀ ω.1) φ₀ ω.2) with h | h
  · rw [h, Measure.zero_prod]; infer_instance
  · infer_instance

variable {K : ℕ} {X : Type} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] {v : X → (Fin K → ℝ) → ℝ} {cL : NNReal} {V0 : ℝ}
  (hv : VOK v cL V0) {Ψ₁ Ψ₂ : X → ℝ} (h₁ : ∀ x, |Ψ₁ x| ≤ 1) (h₂ : ∀ x, |Ψ₂ x| ≤ 1)

include hv h₁ h₂

/-- **The increment in the limit.** -/
theorem inc_step (C₁ R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {k r : ℕ} {I S Ω₀ J₁ J₂ : Type} [Fintype I] [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω₀] [Countable J₁] [Countable J₂] (hr : 1 ≤ r) {π₀ : Measure S} [IsProbabilityMeasure π₀]
    {πX : Measure X} [IsProbabilityMeasure πX] {h₀ : Ω₀ → S → ℝ} (hh₀ : ∀ s, Measurable fun x => h₀ x s) (φ₀ : S → ℕ → I → ℝ) {Q₀ : Measure Ω₀}
    [IsProbabilityMeasure Q₀] {lam e : ℝ} {u : (Fin k → ℝ) → ℝ} {G : (Fin k → ℝ) → Fin k → ℝ} {Hs : (Fin k → ℝ) → KM k} {L : ℝ} {n : Ω₀ → ℕ}
    {y : Ω₀ → S → ℕ → Fin k → ℝ} {D : S × X → Fin k → J₁ →₀ ℝ} {X₀ : Ω₀ → S × X → ℝ} {χ : (Leaf r × S) × X → J₂ →₀ ℝ} {Θ₀ : Ω₀ → ℝ} {V₀ C D₂ : ℝ}
    (h : IncOK lam e u G Hs L Q₀ n y D X₀ χ Θ₀ V₀ C D₂)
    {θ : Ω₀ × TX I → (Leaf r × S) × X → ℝ} {φ : Ω₀ × TX I → Leaf r × S → Fin K → ((ℕ × J₁) ⊕ J₂) →₀ ℝ} {Θ V : Ω₀ × TX I → ℝ}
    (hW : ∀ q s, Wa lam G Hs n y D X₀ χ q s = Wt' v (θ q.1) (fun s => φ q.1 s.1) (Sum.elim q.2.1 q.2.2) s)
    (hT : TrueOK cL V0 Q₀ θ (fun ω s => φ ω s.1) Θ V C₁) (iΘ : Integrable Θ (Q₀.prod (treeLaw (Pg I)))) (iV : Integrable V (Q₀.prod (treeLaw (Pg I))))
    (mc : ∀ c c' a a', Measurable fun ω => lc (φ ω c a) (φ ω c' a'))
    {f : X → ℝ} {b : ℕ → KM K} {bd : KM K} (hL : LimOK r R f b bd) {Dt : ℝ}
    (hD : ∫ ω, DD (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) πX (θ ω) (φ ω) f b bd ∂Q₀.prod (treeLaw (Pg I)) ≤ Dt) {t : ℝ} (ht : 0 < t),
    Integrable (fun q => log (XX (GX r π₀ πX h₀ φ₀ q.1) (We lam u n y D X₀ χ q))) ((Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂)) ∧
    |∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (We lam u n y D X₀ χ q)) ∂(Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂) - FV r πX v f b bd| ≤
      (t / 2 * D₂ + 8 * C / t) + (ε + K₀ * Dt) ∧
    ∀ A : ℕ → S → S → ℝ, (∀ l c c', |A l c c'| ≤ 1) →
      |∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (We lam u n y D X₀ χ q) (fun s s' => A (meet s.1.1 s'.1.1) s.1.2 s'.1.2 * (Ψ₁ s.2 * Ψ₂ s'.2)) ∂(Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂) -
        ∫ ω, av2 (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) (fun c c' => A (meet c.1 c'.1) c.2 c'.2 * FL r πX v f b bd (fun x _ => Ψ₁ x) (fun x _ => Ψ₂ x) (meet c.1 c'.1))
          ∂Q₀.prod (treeLaw (Pg I))| ≤ 4 * (t / 2 * D₂ + 8 * C / t) + (ε + K₀ * Dt) := by
  obtain ⟨K₀, hK₀, key⟩ := step_c hv (Ψ₁ := fun x _ => Ψ₁ x) (Ψ₂ := fun x _ => Ψ₂ x) (fun _ => continuous_const) (fun _ => continuous_const) (fun x _ => h₁ x) (fun x _ => h₂ x) C₁ R hε
  refine ⟨K₀, hK₀, ?_⟩
  intro k r I S Ω₀ J₁ J₂ _ _ _ _ _ _ _ hr π₀ _ πX _ h₀ hh₀ φ₀ Q₀ _ lam e u G Hs L n y D X₀ χ Θ₀ V₀ C D₂ h θ φ Θ V hW hT iΘ iV mc f b bd hL Dt hD t ht
  obtain ⟨a1, a2, a3⟩ := inc_cmp h hr (π₀ := π₀) (πX := πX) hh₀ φ₀ ht
  obtain ⟨b1, b2, b3⟩ := key hr (π₀ := π₀) (πX := πX) hh₀ φ₀ hT iΘ iV mc hL hD
  have mp : MeasurePreserving (fun q : (Ω₀ × TX I) × YY J₁ J₂ => (q.1, (Sum.elim q.2.1 q.2.2 : (ℕ × J₁) ⊕ J₂ → ℝ)))
      ((Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂)) ((Q₀.prod (treeLaw (Pg I))).prod (gInf ((ℕ × J₁) ⊕ J₂))) :=
    (MeasurePreserving.id _).prod gInf_elim
  have eW : ∀ q : (Ω₀ × TX I) × YY J₁ J₂, Wa lam G Hs n y D X₀ χ q = Wt' v (θ q.1) (fun s => φ q.1 s.1) (Sum.elim q.2.1 q.2.2) := fun q => funext (hW q)
  have e1 : ∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wa lam G Hs n y D X₀ χ q)) ∂(Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂) =
      ∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2)) ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf ((ℕ × J₁) ⊕ J₂)) := by
    simp only [eW]
    exact mp_int mp b1.aestronglyMeasurable
  refine ⟨a1, ?_, fun A hA => ?_⟩
  · rw [e1] at a2
    have := abs_add_le (∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (We lam u n y D X₀ χ q)) ∂(Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂) -
      ∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2)) ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf ((ℕ × J₁) ⊕ J₂)))
      (∫ q, log (XX (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2)) ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf ((ℕ × J₁) ⊕ J₂)) - FV r πX v f b bd)
    rw [sub_add_sub_cancel] at this
    linarith
  · have hφ : ∀ s s' : (Leaf r × S) × X, |A (meet s.1.1 s'.1.1) s.1.2 s'.1.2 * (Ψ₁ s.2 * Ψ₂ s'.2)| ≤ 1 := fun s s' => by
      rw [abs_mul, abs_mul]
      exact mul_le_one₀ (hA _ _ _) (by positivity) (mul_le_one₀ (h₁ _) (abs_nonneg _) (h₂ _))
    have c3 := a3 _ hφ
    have d3 := b3 (fun _ l c c' => A l c c') (fun _ _ _ => measurable_const) fun _ l c c' => hA l c c'
    have mW : ∀ s, Measurable fun q : (Ω₀ × TX I) × (((ℕ × J₁) ⊕ J₂) → ℝ) => Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2 s := fun s => by
      have m1 : Measurable fun q : (Ω₀ × TX I) × (((ℕ × J₁) ⊕ J₂) → ℝ) => fun a => lc q.2 (φ q.1 s.1 a) := measurable_pi_iff.2 fun a => hT.mφ s a
      exact ((hT.mθ s).comp measurable_fst).sub ((hv.lip s.2).continuous.measurable.comp m1)
    have mG : Measurable fun q : (Ω₀ × TX I) × (((ℕ × J₁) ⊕ J₂) → ℝ) => GX r π₀ πX h₀ φ₀ q.1 := by
      have : Measurable fun ω : Ω₀ × TX I => GX r π₀ πX h₀ φ₀ ω := by
        unfold GX
        have hf : Measurable fun x : Leaf r × S => Measure.map (Prod.mk x) πX := measurable_of_countable _
        have e : ∀ ω : Ω₀ × TX I, (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2).prod πX = Measure.bind (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) fun x => Measure.map (Prod.mk x) πX := fun ω => Measure.prod_eq_of_sfinite _ _
        simp only [e]
        exact (Measure.measurable_bind' hf).comp (meas_GSx (r := r) (π₀ := π₀) hh₀ φ₀)
      exact this.comp measurable_fst
    have : ∀ q : (Ω₀ × TX I) × (((ℕ × J₁) ⊕ J₂) → ℝ), IsZeroOrProbabilityMeasure (GX r π₀ πX h₀ φ₀ q.1) := fun q => GX_zp _
    have mR : Measurable fun q : (Ω₀ × TX I) × (((ℕ × J₁) ⊕ J₂) → ℝ) => RA (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2)
        (fun s s' => A (meet s.1.1 s'.1.1) s.1.2 s'.1.2 * (Ψ₁ s.2 * Ψ₂ s'.2)) := meas_RA' mG mW fun _ _ => measurable_const
    have e2 : ∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (Wa lam G Hs n y D X₀ χ q) (fun s s' => A (meet s.1.1 s'.1.1) s.1.2 s'.1.2 * (Ψ₁ s.2 * Ψ₂ s'.2)) ∂(Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂) =
        ∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2) (fun s s' => A (meet s.1.1 s'.1.1) s.1.2 s'.1.2 * (Ψ₁ s.2 * Ψ₂ s'.2))
          ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf ((ℕ × J₁) ⊕ J₂)) := by
      simp only [eW]
      exact mp_int mp mR.aestronglyMeasurable
    rw [e2] at c3
    have := abs_add_le (∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (We lam u n y D X₀ χ q) (fun s s' => A (meet s.1.1 s'.1.1) s.1.2 s'.1.2 * (Ψ₁ s.2 * Ψ₂ s'.2)) ∂(Q₀.prod (treeLaw (Pg I))).prod (QY J₁ J₂) -
      ∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2) (fun s s' => A (meet s.1.1 s'.1.1) s.1.2 s'.1.2 * (Ψ₁ s.2 * Ψ₂ s'.2))
          ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf ((ℕ × J₁) ⊕ J₂)))
      (∫ q, RA (GX r π₀ πX h₀ φ₀ q.1) (Wt' v (θ q.1) (fun s => φ q.1 s.1) q.2) (fun s s' => A (meet s.1.1 s'.1.1) s.1.2 s'.1.2 * (Ψ₁ s.2 * Ψ₂ s'.2))
          ∂(Q₀.prod (treeLaw (Pg I))).prod (gInf ((ℕ × J₁) ⊕ J₂)) -
        ∫ ω, av2 (GS (r := r) π₀ (h₀ ω.1) φ₀ ω.2) (fun c c' => A (meet c.1 c'.1) c.2 c'.2 * FL r πX v f b bd (fun x _ => Ψ₁ x) (fun x _ => Ψ₂ x) (meet c.1 c'.1))
          ∂Q₀.prod (treeLaw (Pg I)))
    rw [sub_add_sub_cancel] at this
    exact this.trans (add_le_add c3 d3)

end GaussianComparison.Cascade.Cav
