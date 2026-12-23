/-
Paper IV, `app:lbk`: `lem:offshell-u`, the off-shell matrix Gordon inequality of Paper II (`thm:offshell`,
`Static/OffShell.lean`) with outer variables that do not meet the Gaussian matrix.

**Status: proved, no `sorry`.** Like `thm_offshell`, it assumes Panchenko's synchronization theorem (`SyncFact`).
Proof: `u` is stored in extra rows of `R`, scaled by a small `η` (`EmbedU.lean`). This changes the two processes by `O(η n)`
and turns the modulus of `f` into `ϖ(d_L + A d_R)` with `A = O(1/η)`. `thm_offshell_aniso` has a constant uniform in `A`.

Formulation. The outer variable is a pair `(R, u)` in a compact set `SRu ⊆ ℝ^{p×k} × ℝ^{m}`, with `m ≤ C n` and
`|u| ≤ C√n`. The landscape `f(L, R, u)` is continuous with modulus `ϖ` in the distance `d(L,L',R,R') + |u − u'|/√n`
(`ModContU`). The variable `u` enters neither `tr(LᵀXR)` nor `Ψ_Gor`. The conclusion has the form of `thm_offshell`.
The paper normalises by `N`; here by `n`, which changes only the constant `C` since `n/p → α > 0`. The paper's
"in particular" (exact inner shells) is not stated separately.
-/
import FrozenCGMT.Static.OffShell
import FrozenCGMT.Attention.EmbedU

open Finset Real MeasureTheory Matrix Filter Topology
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Attention

open FrozenCGMT.Static FrozenCGMT.Gauss

/-- The landscape condition with an extra outer variable `u`:
`|f(L,R,u) − f(L',R',u')| ≤ n ϖ(d(L,L',R,R') + |u − u'|/√n)`. -/
def ModContU {n p k m : ℕ} (ϖ : ℝ → ℝ) (SL : Set (Mat n k)) (SRu : Set (Mat p k × (Fin m → ℝ)))
    (f : Mat n k → Mat p k × (Fin m → ℝ) → ℝ) : Prop :=
  ∀ L ∈ SL, ∀ L' ∈ SL, ∀ Ru ∈ SRu, ∀ Ru' ∈ SRu,
    |f L Ru - f L' Ru'| ≤ n * ϖ (dLR L L' Ru.1 Ru'.1 + √(∑ i, (Ru.2 i - Ru'.2 i) ^ 2) / √(n : ℝ))

/-- `E V₁ = E min_{(R,u)} max_L [tr(LᵀXR) + f(L,R,u)]`. -/
def EV1u {n p k m : ℕ} (SL : Set (Mat n k)) (SRu : Set (Mat p k × (Fin m → ℝ)))
    (f : Mat n k → Mat p k × (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ ω, mmSet SL SRu (fun L Ru => Zc L Ru.1 ω + f L Ru) ∂(gaussV 1)

/-- `E V_aux^{Q,δ} = E min_{(R,u)} max_{L ∈ I_L^{Q,δ}} [Ψ_Gor(L,R) + f(L,R,u)]`. -/
def EVauxu {n p k m : ℕ} (SL : Set (Mat n k)) (SRu : Set (Mat p k × (Fin m → ℝ)))
    (f : Mat n k → Mat p k × (Fin m → ℝ) → ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ) : ℝ :=
  ∫ ω, mmSet (sliceL SL Q δ) SRu (fun L Ru => PsiGor L Ru.1 ω + f L Ru) ∂(gaussV 1)

/-- One size: comparison of the values with those of the embedded problem. -/
lemma embed_compare {n p q m k : ℕ} (hn : 0 < n) (hp : 0 < p) (hmq : m ≤ q) (c0 : Fin k) {c η a lam0 Λ Cp Cm Mf : ℝ}
    (hlam0 : 0 < lam0) (hΛ : 0 ≤ Λ) (hc0 : 0 < c) (hc : c ^ 2 = ((p + q : ℕ) : ℝ) / p) (hη : 0 < η) (hη1 : η ≤ 1)
    (ha : ((p + q : ℕ) : ℝ) ≤ a * n) (hnp : (n : ℝ) ≤ Cp * ((p + q : ℕ) : ℝ)) (hCm : 0 ≤ Cm)
    {Cq : ℝ} (hCq1 : (k : ℝ) / (2 * √lam0) ≤ Cq) (hCq2 : Cm * √Cp ≤ Cq) (hCq0 : 0 < Cq) {T : ℝ} (hT1 : 1 ≤ T) (hT : Cm ^ 2 * Cp ≤ T)
    {SL : Set (Mat n k)} {SRu : Set (Mat p k × (Fin m → ℝ))} (hSL : SL.Nonempty) (hSR : SRu.Nonempty)
    (hu : ∀ Ru ∈ SRu, √(∑ i, Ru.2 i ^ 2) ≤ Cm * √(n : ℝ))
    (hGL : ∀ L ∈ SL, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ∧ w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hGR : ∀ Ru ∈ SRu, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (p : ℝ) Ru.1 Ru.1 *ᵥ w) ∧ w ⬝ᵥ (cg (p : ℝ) Ru.1 Ru.1 *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hGL' : ∀ L ∈ SL, (cg (n : ℝ) L L).PosDef) (hGR' : ∀ Ru ∈ SRu, (cg (p : ℝ) Ru.1 Ru.1).PosDef)
    {f : Mat n k → Mat p k × (Fin m → ℝ) → ℝ} (hf : ∀ L ∈ SL, ∀ R ∈ SRu, |f L R| ≤ Mf)
    (Q : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ) (hne : (sliceL SL Q δ).Nonempty) :
    let SR' : Set (Mat (p + q) k) := (fun Ru => EmbU.emb c0 q c η Ru.1 Ru.2) '' SRu
    let f' : Mat n k → Mat (p + q) k → ℝ := fun L R' => f L (EmbU.dec c0 hmq c η R')
    EV1 SL SR' f' - Cz0 k a Cq (Λ + T) * (T * η) * n ≤ EV1u SL SRu f ∧
      EVauxu SL SRu f Q δ ≤ EVaux SL SR' f' Q δ + Cz0 k a Cq (Λ + T) * (T * η) * n := by
  intro SR' f'
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp' : 0 < p + q := by omega
  have hqr : (0 : ℝ) < ((p + q : ℕ) : ℝ) := Nat.cast_pos.2 hp'
  have hCp : 0 < Cp := by by_contra h; nlinarith [not_lt.1 h]
  have hTp : 0 < T := by linarith
  have hΛT : 0 ≤ Λ + T := by linarith
  have hww0 : ∀ w : Fin k → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hδ : 0 < T * η := by positivity
  set e : Mat p k × (Fin m → ℝ) → Mat (p + q) k := fun Ru => EmbU.emb c0 q c η Ru.1 Ru.2 with he
  set b : Mat p k × (Fin m → ℝ) → Mat (p + q) k := fun Ru => EmbU.emb c0 q c η Ru.1 (0 : Fin m → ℝ) with hb
  have hfe : ∀ L Ru, f' L (e Ru) = f L Ru := fun L Ru => by
    simp only [f', he, EmbU.dec_emb c0 hmq hc0.ne' hη.ne' Ru]
  have husq : ∀ Ru ∈ SRu, ∑ i, Ru.2 i ^ 2 ≤ Cm ^ 2 * n := fun Ru hRu => by
    have h := hu Ru hRu
    have h1 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (Ru.2 i))
    have h2 := Real.sq_sqrt hnr.le
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [h1, mul_pow, h2] at h3; exact h3
  -- the extra Gram entry
  have ht : ∀ Ru ∈ SRu, 0 ≤ η ^ 2 * (∑ i, Ru.2 i ^ 2) / ((p + q : ℕ) : ℝ) ∧ η ^ 2 * (∑ i, Ru.2 i ^ 2) / ((p + q : ℕ) : ℝ) ≤ T * η := fun Ru hRu => by
    have h0 : 0 ≤ ∑ i, Ru.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hqr]
    calc η ^ 2 * ∑ i, Ru.2 i ^ 2 ≤ η * (Cm ^ 2 * n) := by
          have : η ^ 2 ≤ η := by nlinarith
          exact mul_le_mul this (husq Ru hRu) h0 hη.le
      _ ≤ η * (Cm ^ 2 * (Cp * ((p + q : ℕ) : ℝ))) := by gcongr
      _ = Cm ^ 2 * Cp * η * ((p + q : ℕ) : ℝ) := by ring
      _ ≤ T * η * ((p + q : ℕ) : ℝ) := by gcongr
  have hcgb : ∀ Ru, cg ((p + q : ℕ) : ℝ) (b Ru) (b Ru) = cg (p : ℝ) Ru.1 Ru.1 := fun Ru => by
    simp only [hb]; rw [EmbU.cg_emb c0 hmq hp hc]; simp
  have hquad : ∀ Ru w, w ⬝ᵥ (cg ((p + q : ℕ) : ℝ) (e Ru) (e Ru) *ᵥ w) = w ⬝ᵥ (cg (p : ℝ) Ru.1 Ru.1 *ᵥ w) +
      η ^ 2 * (∑ i, Ru.2 i ^ 2) / ((p + q : ℕ) : ℝ) * w c0 ^ 2 := fun Ru w => by
    simp only [he]; rw [EmbU.cg_emb c0 hmq hp hc, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, EmbU.E00_quad, smul_eq_mul]
  have hwc : ∀ w : Fin k → ℝ, w c0 ^ 2 ≤ w ⬝ᵥ w := fun w => by
    rw [sq]; exact Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _) (mem_univ c0)
  have hTη : T * η ≤ T := by nlinarith
  have hGe : ∀ Ru ∈ SRu, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg ((p + q : ℕ) : ℝ) (e Ru) (e Ru) *ᵥ w) ∧
      w ⬝ᵥ (cg ((p + q : ℕ) : ℝ) (e Ru) (e Ru) *ᵥ w) ≤ (Λ + T) * (w ⬝ᵥ w) := fun Ru hRu w => by
    rw [hquad]
    have h1 := hGR Ru hRu w
    have h2 := ht Ru hRu
    have h3 := mul_le_mul (h2.2.trans hTη) (hwc w) (sq_nonneg _) hTp.le
    have h4 := mul_nonneg h2.1 (sq_nonneg (w c0))
    constructor <;> linarith
  have hGLt : ∀ L ∈ SL, ∀ w, w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ≤ (Λ + T) * (w ⬝ᵥ w) := fun L hL w => by
    have := (hGL L hL w).2; nlinarith [hww0 w]
  have hGLt2 : ∀ L ∈ SL, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ∧ w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ≤ (Λ + T) * (w ⬝ᵥ w) :=
    fun L hL w => ⟨(hGL L hL w).1, hGLt L hL w⟩
  have hGRt : ∀ Ru ∈ SRu, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (cg (p : ℝ) Ru.1 Ru.1 *ᵥ w) ∧ w ⬝ᵥ (cg (p : ℝ) Ru.1 Ru.1 *ᵥ w) ≤ (Λ + T) * (w ⬝ᵥ w) := fun R hR w => by
    have := hGR R hR w; exact ⟨this.1, by nlinarith [hww0 w]⟩
  have hshL : ∀ L : Mat n k, OnShell (n : ℝ) (cg (n : ℝ) L L) L := fun L => by
    unfold OnShell cg; rw [smul_smul, mul_inv_cancel₀ hnr.ne', one_smul]
  have hshR : ∀ Ru, OnShell ((p + q : ℕ) : ℝ) (cg (p : ℝ) Ru.1 Ru.1) (b Ru) := fun Ru => by
    rw [← hcgb]; unfold OnShell cg; rw [smul_smul, mul_inv_cancel₀ hqr.ne', one_smul]
  have hLd0 : ∀ L : Mat n k, √(frob (L - L) (L - L)) ≤ Cq * (T * η) * √(n : ℝ) := fun L => by
    have : frob (L - L) (L - L) = 0 := by simp [frob]
    rw [this, Real.sqrt_zero]; positivity
  have hRd : ∀ Ru ∈ SRu, √(frob (e Ru - b Ru) (e Ru - b Ru)) ≤ Cq * (T * η) * √((p + q : ℕ) : ℝ) := fun Ru hRu => by
    simp only [he, hb]; rw [EmbU.frob_emb c0 hmq]
    have h0 : frob (Ru.1 - Ru.1) (Ru.1 - Ru.1) = 0 := by simp [frob]
    simp only [h0, mul_zero, zero_add, Pi.zero_apply, sub_zero]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη.le]
    have h1 : √(n : ℝ) ≤ √Cp * √((p + q : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul hCp.le]; exact Real.sqrt_le_sqrt hnp
    calc η * √(∑ i, Ru.2 i ^ 2) ≤ η * (Cm * (√Cp * √((p + q : ℕ) : ℝ))) := by
          gcongr; exact (hu Ru hRu).trans (by gcongr)
      _ = Cm * √Cp * η * √((p + q : ℕ) : ℝ) := by ring
      _ ≤ Cq * (T * η) * √((p + q : ℕ) : ℝ) := by
          have : η ≤ T * η := by nlinarith
          gcongr
  -- the pointwise comparisons
  have hZ : ∀ (ω : Noise n (p + q) k → ℝ), ∀ L ∈ SL, ∀ Ru ∈ SRu,
      |Zc L (e Ru) ω - Zc L Ru.1 (fun x => ω (EmbU.sel n p q k x))| ≤ nz Cq (Λ + T) (T * η) ω := fun ω L hL Ru hRu => by
    have h := offshell_pert_Z hn hp' hΛT hCq0 hδ hδ (Q := cg (n : ℝ) L L) (hGLt L hL) (L := L) (L' := L)
      (fun w => (hGe Ru hRu w).2) (hshL L) (hLd0 L) (hRd Ru hRu) ω
    rwa [show Zc L (b Ru) ω = _ from EmbU.Zc_base c0 hp hc0.le hc L Ru.1 ω] at h
  have hP : ∀ (ω : Noise n (p + q) k → ℝ), ∀ L ∈ SL, ∀ Ru ∈ SRu,
      |PsiGor L (e Ru) ω - PsiGor L Ru.1 (fun x => ω (EmbU.sel n p q k x))| ≤ nz Cq (Λ + T) (T * η) ω := fun ω L hL Ru hRu => by
    have h := offshell_pert_Psi hn hp' hlam0 hΛT hCq1 hδ hδ (hGL' L hL) (hGR' Ru hRu) (hGLt2 L hL) (hGRt Ru hRu) (L := L) (L' := L)
      (hGLt2 L hL) (hGe Ru hRu) (fun w => by simp only [sub_self, zero_mulVec, dotProduct_zero, abs_zero]; have := hww0 w; positivity)
      (fun w => by
        rw [sub_mulVec, dotProduct_sub, hquad, add_sub_cancel_left, abs_of_nonneg (mul_nonneg (ht Ru hRu).1 (sq_nonneg _))]
        exact mul_le_mul (ht Ru hRu).2 (hwc w) (sq_nonneg _) hδ.le)
      (hshL L) (hshR Ru) (hLd0 L) (hRd Ru hRu) ω
    rwa [show PsiC _ _ L (b Ru) ω = _ from EmbU.PsiC_base c0 hp hc0.le hc _ _ L Ru.1 ω, ← EmbU.PsiGor_eq] at h
  obtain ⟨hni, hnb⟩ := nz_int (k := k) hn hp' (a := a) (Λ := Λ + T) hCq0.le hδ.le ha
  have hSR' : SR'.Nonempty := hSR.image _
  have hf' : ∀ L ∈ SL, ∀ R ∈ SR', |f' L R| ≤ Mf := by
    rintro L hL _ ⟨Ru, hRu, rfl⟩; exact (congrArg _ (hfe L Ru)).trans_le (hf L hL Ru hRu)
  have hG' : ∀ R ∈ SR', ∀ w, w ⬝ᵥ (cg ((p + q : ℕ) : ℝ) R R *ᵥ w) ≤ (Λ + T) * (w ⬝ᵥ w) := by
    rintro _ ⟨Ru, hRu, rfl⟩ w; exact (hGe Ru hRu w).2
  have hslsub : sliceL SL Q δ ⊆ SL := fun L hL => hL.1
  have hmp := EmbU.mp_sel (n := n) (p := p) (q := q) (k := k)
  constructor
  · have i1 := mm_int_Z (ρ := id) hn hp' hΛT hSL hSR' hGLt hG' hf'
    have i2 := mm_int_Z (ρ := Prod.fst) hn hp hΛT hSL hSR hGLt (fun R hR w => (hGRt R hR w).2) hf
    have key : ∀ ω : Noise n (p + q) k → ℝ, mmSet SL SR' (fun L R => Zc L R ω + f' L R) - nz Cq (Λ + T) (T * η) ω ≤
        mmSet SL SRu (fun L Ru => Zc L Ru.1 (fun x => ω (EmbU.sel n p q k x)) + f L Ru) := fun ω => by
      obtain ⟨M, hM⟩ := i2.1 (fun x => ω (EmbU.sel n p q k x))
      have h := abs_mmSet_image_le id e hSL hSR (H' := fun L R => Zc L R ω + f' L R) hM (Δ := nz Cq (Λ + T) (T * η) ω) (fun L hL Ru hRu => by
        have h1 := hZ ω L hL Ru hRu
        rw [abs_sub_comm] at h1
        simp only [id, hfe]; rw [add_sub_add_right_eq_sub]; exact h1)
      rw [Set.image_id] at h
      have := (abs_le.1 h).1
      change _ ≤ _ - mmSet SL SR' _ at this
      linarith
    have hcomp := hmp.integrable_comp_of_integrable i2.2
    have h3 := integral_mono (i1.2.sub hni) hcomp key
    have h4 : ∫ ω : Noise n (p + q) k → ℝ, mmSet SL SRu (fun L Ru => Zc L Ru.1 (fun x => ω (EmbU.sel n p q k x)) + f L Ru) ∂(gaussV 1) = EV1u SL SRu f := by
      unfold EV1u
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact i2.2.aestronglyMeasurable)]
    have h5 : ∫ ω, (mmSet SL SR' (fun L R => Zc L R ω + f' L R) - nz Cq (Λ + T) (T * η) ω) ∂(gaussV 1) = EV1 SL SR' f' - ∫ ω : Noise n (p + q) k → ℝ, nz Cq (Λ + T) (T * η) ω ∂(gaussV 1) :=
      integral_sub i1.2 hni
    have h6 : EV1 SL SR' f' - ∫ ω : Noise n (p + q) k → ℝ, nz Cq (Λ + T) (T * η) ω ∂(gaussV 1) ≤ EV1u SL SRu f := by
      rw [← h5, ← h4]; exact h3
    linarith
  · have i1 := mm_int_P (ρ := id) hn hp' hΛT hne hSR' (fun L hL => hGLt L (hslsub hL)) hG' (fun L hL => hf' L (hslsub hL))
    have i2 := mm_int_P (ρ := Prod.fst) hn hp hΛT hne hSR (fun L hL => hGLt L (hslsub hL)) (fun R hR w => (hGRt R hR w).2) (fun L hL => hf L (hslsub hL))
    have key : ∀ ω : Noise n (p + q) k → ℝ, mmSet (sliceL SL Q δ) SRu (fun L Ru => PsiGor L Ru.1 (fun x => ω (EmbU.sel n p q k x)) + f L Ru) ≤
        mmSet (sliceL SL Q δ) SR' (fun L R => PsiGor L R ω + f' L R) + nz Cq (Λ + T) (T * η) ω := fun ω => by
      obtain ⟨M, hM⟩ := i2.1 (fun x => ω (EmbU.sel n p q k x))
      have h := abs_mmSet_image_le id e hne hSR (H' := fun L R => PsiGor L R ω + f' L R) hM (Δ := nz Cq (Λ + T) (T * η) ω) (fun L hL Ru hRu => by
        have h1 := hP ω L (hslsub hL) Ru hRu
        rw [abs_sub_comm] at h1
        simp only [id, hfe]; rw [add_sub_add_right_eq_sub]; exact h1)
      rw [Set.image_id] at h
      have := (abs_le.1 h).2
      change _ - mmSet (sliceL SL Q δ) SR' _ ≤ _ at this
      linarith
    have hcomp := hmp.integrable_comp_of_integrable i2.2
    have h3 := integral_mono hcomp (i1.2.add hni) key
    have h4 : ∫ ω : Noise n (p + q) k → ℝ, mmSet (sliceL SL Q δ) SRu (fun L Ru => PsiGor L Ru.1 (fun x => ω (EmbU.sel n p q k x)) + f L Ru) ∂(gaussV 1) = EVauxu SL SRu f Q δ := by
      unfold EVauxu
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact i2.2.aestronglyMeasurable)]
    have h5 : ∫ ω, (mmSet (sliceL SL Q δ) SR' (fun L R => PsiGor L R ω + f' L R) + nz Cq (Λ + T) (T * η) ω) ∂(gaussV 1) = EVaux SL SR' f' Q δ + ∫ ω : Noise n (p + q) k → ℝ, nz Cq (Λ + T) (T * η) ω ∂(gaussV 1) :=
      integral_add i1.2 hni
    have h6 : EVauxu SL SRu f Q δ ≤ EVaux SL SR' f' Q δ + ∫ ω : Noise n (p + q) k → ℝ, nz Cq (Λ + T) (T * η) ω ∂(gaussV 1) := by
      rw [← h5, ← h4]; exact h3
    linarith

lemma final_arith {x y w z ε n : ℝ} (hn : 0 < n) (hz : z ≤ ε / 4) (h : w - ε / 2 ≤ (x - y) / n) :
    w - ε ≤ (x - z * n - (y + z * n)) / n := by
  rw [le_div_iff₀ hn] at h ⊢
  nlinarith

/-- The modulus of the embedded landscape. -/
lemma embed_mod {n p q m k : ℕ} (hn : 0 < n) (hp : 0 < p) (hmq : m ≤ q) (c0 : Fin k) {c η a : ℝ}
    (hc0 : 0 < c) (hc : c ^ 2 = ((p + q : ℕ) : ℝ) / p) (hη : 0 < η) (ha : ((p + q : ℕ) : ℝ) ≤ a * n)
    {SL : Set (Mat n k)} {SRu : Set (Mat p k × (Fin m → ℝ))} {f : Mat n k → Mat p k × (Fin m → ℝ) → ℝ}
    {ϖ : ℝ → ℝ} (hϖ : Monotone ϖ) (hf : ModContU ϖ SL SRu f) :
    ModContA ϖ (1 + √a / η) SL ((fun Ru => EmbU.emb c0 q c η Ru.1 Ru.2) '' SRu) (fun L R' => f L (EmbU.dec c0 hmq c η R')) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hqr : (0 : ℝ) < ((p + q : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have ha0 : 0 < a := by by_contra h; nlinarith [not_lt.1 h]
  rintro L hL L' hL' _ ⟨Ru, hRu, rfl⟩ _ ⟨Ru', hRu', rfl⟩
  simp only [EmbU.dec_emb c0 hmq hc0.ne' hη.ne' Ru, EmbU.dec_emb c0 hmq hc0.ne' hη.ne' Ru']
  refine (hf L hL L' hL' Ru hRu Ru' hRu').trans (mul_le_mul_of_nonneg_left (hϖ ?_) hnr.le)
  simp only [dLR, dLRA]
  rw [EmbU.frob_emb c0 hmq]
  have hF : 0 ≤ frob (Ru.1 - Ru'.1) (Ru.1 - Ru'.1) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hU : 0 ≤ ∑ i, (Ru.2 i - Ru'.2 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  generalize frob (Ru.1 - Ru'.1) (Ru.1 - Ru'.1) = F at *
  generalize ∑ i, (Ru.2 i - Ru'.2 i) ^ 2 = U at *
  set D := √(c ^ 2 * F + η ^ 2 * U)
  have h1 : √F / √(p : ℝ) ≤ D / √((p + q : ℕ) : ℝ) := by
    rw [← Real.sqrt_div hF, ← Real.sqrt_div (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hc, div_le_div_iff₀ hpr hqr]
    have : 0 ≤ η ^ 2 * U * p := by positivity
    have e : (((p + q : ℕ) : ℝ) / p * F + η ^ 2 * U) * p = ((p + q : ℕ) : ℝ) * F + η ^ 2 * U * p := by field_simp
    rw [e]; linarith
  have h2 : η * √U ≤ D := by
    rw [← Real.sqrt_sq hη.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg c) hF])
  have h3 : √((p + q : ℕ) : ℝ) ≤ √a * √(n : ℝ) := by rw [← Real.sqrt_mul ha0.le]; exact Real.sqrt_le_sqrt ha
  have h4 : √U / √(n : ℝ) ≤ √a / η * (D / √((p + q : ℕ) : ℝ)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (Real.sqrt_pos.2 hnr) (mul_pos hη (Real.sqrt_pos.2 hqr))]
    calc √U * (η * √((p + q : ℕ) : ℝ)) = (η * √U) * √((p + q : ℕ) : ℝ) := by ring
      _ ≤ D * (√a * √(n : ℝ)) := by gcongr
      _ = √a * D * √(n : ℝ) := by ring
  linarith

lemma ModContU.bdd {n p k m : ℕ} (hn : 0 < n) (hp : 0 < p) {Λ : ℝ} {SL : Set (Mat n k)} {SRu : Set (Mat p k × (Fin m → ℝ))}
    (hSL : SL.Nonempty) (hSR : SRu.Nonempty) (hcL : IsCompact (X := Matrix (Fin n) (Fin k) ℝ) SL)
    (hcR : IsCompact (X := Matrix (Fin p) (Fin k) ℝ × (Fin m → ℝ)) SRu) {ϖ : ℝ → ℝ} (hϖ : Monotone ϖ)
    {f : Mat n k → Mat p k × (Fin m → ℝ) → ℝ} (hf : ModContU ϖ SL SRu f) : ∃ Mf, ∀ L ∈ SL, ∀ R ∈ SRu, |f L R| ≤ Mf := by
  obtain ⟨L0, hL0⟩ := hSL
  obtain ⟨R0, hR0⟩ := hSR
  have c1 : Continuous fun L : Matrix (Fin n) (Fin k) ℝ => √(frob (L - L0) (L - L0)) / √(n : ℝ) := by
    unfold frob; simp only [Matrix.sub_apply]; fun_prop
  have c2 : Continuous fun R : Matrix (Fin p) (Fin k) ℝ × (Fin m → ℝ) => √(frob (R.1 - R0.1) (R.1 - R0.1)) / √(p : ℝ) + √(∑ i, (R.2 i - R0.2 i) ^ 2) / √(n : ℝ) := by
    unfold frob; simp only [Matrix.sub_apply]; fun_prop
  obtain ⟨B1, hB1⟩ := (hcL.image c1).bddAbove
  obtain ⟨B2, hB2⟩ := (hcR.image c2).bddAbove
  refine ⟨|f L0 R0| + n * ϖ (B1 + B2), fun L hL R hR => ?_⟩
  have h1 := hB1 ⟨L, hL, rfl⟩
  have h2 := hB2 ⟨R, hR, rfl⟩
  have h3 := (hf L hL L0 hL0 R hR R0 hR0).trans (mul_le_mul_of_nonneg_left (hϖ (b := B1 + B2) (by
    simp only [dLR]; simp only at h1 h2; linarith)) (Nat.cast_nonneg _))
  have := abs_sub_abs_le_abs_sub (f L R) (f L0 R0)
  linarith

/-- **`lem:offshell-u`** (outer variables that do not meet `X`). The conclusion of `thm:offshell` holds when the outer
variable is a pair `(R, u)` ranging over a compact set, with `m ≤ C n`, `|u| ≤ C√n`, `Γ_R ∈ 𝒦_R`, and `f`
continuous in the distance `d + |Δu|/√n`. -/
theorem lem_offshell_u (hsync : SyncFact) {k : ℕ} {α : ℝ} (hα : 0 < α) {n p m : ℕ → ℕ}
    (hpos : ∀ j, 0 < n j ∧ 0 < p j) (hn : Tendsto n atTop atTop)
    (hnp : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α))
    {KL KR : Set (Matrix (Fin k) (Fin k) ℝ)} (hKL : IsCompact KL) (hKR : IsCompact KR)
    (hKLpd : ∀ Q ∈ KL, Q.PosDef) (hKRpd : ∀ Q ∈ KR, Q.PosDef)
    {SL : ∀ j, Set (Mat (n j) k)} {SRu : ∀ j, Set (Mat (p j) k × (Fin (m j) → ℝ))}
    (hcL : ∀ j, IsCompact (X := Matrix (Fin (n j)) (Fin k) ℝ) (SL j))
    (hcR : ∀ j, IsCompact (X := Matrix (Fin (p j)) (Fin k) ℝ × (Fin (m j) → ℝ)) (SRu j))
    (hL0 : ∀ j, (SL j).Nonempty) (hR0 : ∀ j, (SRu j).Nonempty)
    (hGL : ∀ j, ∀ L ∈ SL j, cg (n j : ℝ) L L ∈ KL) (hGR : ∀ j, ∀ Ru ∈ SRu j, cg (p j : ℝ) Ru.1 Ru.1 ∈ KR)
    {Cm : ℝ} (hm : ∀ j, (m j : ℝ) ≤ Cm * n j) (hu : ∀ j, ∀ Ru ∈ SRu j, √(∑ i, Ru.2 i ^ 2) ≤ Cm * √(n j : ℝ))
    {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ) {f : ∀ j, Mat (n j) k → Mat (p j) k × (Fin (m j) → ℝ) → ℝ}
    (hf : ∀ j, ModContU ϖ (SL j) (SRu j) (f j)) :
    ∃ C > 0, ∀ δ > 0, ∀ ε > 0, ∀ᶠ j in atTop, ∀ Q ∈ KL, (sliceL (SL j) Q δ).Nonempty →
      -(C * (δ + ϖ (C * δ))) - ε ≤ (EV1u (SL j) (SRu j) (f j) - EVauxu (SL j) (SRu j) (f j) Q δ) / n j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, one_pos, fun δ hδ ε hε => Filter.Eventually.of_forall fun j Q hQ hne => ?_⟩
    have hsl : sliceL (SL j) Q δ = SL j := by
      ext L; simp only [sliceL, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _ w; simp [dotProduct]
    have hZ : ∀ (L : Mat (n j) 0) (R : Mat (p j) 0) (ω : Noise (n j) (p j) 0 → ℝ), Zc L R ω = 0 :=
      fun L R ω => by simp [Zc, trace]
    have hP : ∀ (L : Mat (n j) 0) (R : Mat (p j) 0) (ω : Noise (n j) (p j) 0 → ℝ), PsiGor L R ω = 0 :=
      fun L R ω => by simp [PsiGor, PsiQ]
    have heq : EV1u (SL j) (SRu j) (f j) = EVauxu (SL j) (SRu j) (f j) Q δ := by
      simp only [EV1u, EVauxu, hsl, hZ, hP]
    rw [heq, sub_self, zero_div]
    linarith [hϖ.nonneg (1 * δ)]
  let c0 : Fin k := ⟨0, hk⟩
  have hKLne : KL.Nonempty := by obtain ⟨L, hL⟩ := hL0 0; exact ⟨_, hGL 0 L hL⟩
  have hKRne : KR.Nonempty := by obtain ⟨R, hR⟩ := hR0 0; exact ⟨_, hGR 0 R hR⟩
  obtain ⟨lamL, hlamL, ΛL, hΛL, hKLb⟩ := compact_posDef_bounds hk hKL hKLne hKLpd
  obtain ⟨lamR, hlamR, ΛR, hΛR, hKRb⟩ := compact_posDef_bounds hk hKR hKRne hKRpd
  set lam0 := min lamL lamR
  set Λ := max ΛL ΛR
  have hlam0 : 0 < lam0 := lt_min hlamL hlamR
  have hΛ : 0 ≤ Λ := by have := hΛL.trans (le_max_left ΛL ΛR); linarith
  have hww0 : ∀ w : Fin k → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hKLb' : ∀ Q ∈ KL, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w) ∧ w ⬝ᵥ (Q *ᵥ w) ≤ Λ * (w ⬝ᵥ w) := fun Q hQ w =>
    ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (hww0 w)).trans (hKLb Q hQ w).1,
     (hKLb Q hQ w).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hww0 w))⟩
  have hKRb' : ∀ Q ∈ KR, ∀ w, lam0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w) ∧ w ⬝ᵥ (Q *ᵥ w) ≤ Λ * (w ⬝ᵥ w) := fun Q hQ w =>
    ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (hww0 w)).trans (hKRb Q hQ w).1,
     (hKRb Q hQ w).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hww0 w))⟩
  -- the sizes
  have hnr : ∀ j, (0 : ℝ) < n j := fun j => Nat.cast_pos.2 (hpos j).1
  have hpr : ∀ j, (0 : ℝ) < p j := fun j => Nat.cast_pos.2 (hpos j).2
  have hpn : Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 α⁻¹) := by
    simpa [inv_div] using hnp.inv₀ hα.ne'
  obtain ⟨B1, hB1⟩ := hnp.bddAbove_range
  obtain ⟨B2, hB2⟩ := hpn.bddAbove_range
  have hB1' : ∀ j, (n j : ℝ) ≤ B1 * p j := fun j => (div_le_iff₀ (hpr j)).1 (hB1 ⟨j, rfl⟩)
  have hB2' : ∀ j, (p j : ℝ) ≤ B2 * n j := fun j => (div_le_iff₀ (hnr j)).1 (hB2 ⟨j, rfl⟩)
  set Cu := max Cm 0
  have hCu : 0 ≤ Cu := le_max_right _ _
  have hCmu : Cm ≤ Cu := le_max_left _ _
  let q : ℕ → ℕ := fun j => ⌈Cu * (n j : ℝ)⌉₊
  have hmq : ∀ j, m j ≤ q j := fun j => by
    have : (m j : ℝ) ≤ (q j : ℝ) := (hm j).trans ((mul_le_mul_of_nonneg_right hCmu (hnr j).le).trans (Nat.le_ceil _))
    exact_mod_cast this
  have hn1 : ∀ j, (1 : ℝ) ≤ n j := fun j => by exact_mod_cast (hpos j).1
  set a := B2 + Cu + 1
  have ha : ∀ j, ((p j + q j : ℕ) : ℝ) ≤ a * n j := fun j => by
    have := (Nat.ceil_lt_add_one (mul_nonneg hCu (hnr j).le)).le
    push_cast
    have h2 := hB2' j
    have h3 := hn1 j
    simp only [q, a]; nlinarith
  have hnpq : ∀ j, (n j : ℝ) ≤ B1 * ((p j + q j : ℕ) : ℝ) := fun j => by
    have hB1p : 0 ≤ B1 := by by_contra h; nlinarith [hB1' j, hnr j, hpr j, not_le.1 h]
    push_cast; nlinarith [hB1' j, mul_nonneg hB1p (Nat.cast_nonneg (α := ℝ) (q j))]
  have hα' : 0 < α⁻¹ + Cu := by positivity
  have hnr_top : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlim : Tendsto (fun j => (n j : ℝ) / ((p j + q j : ℕ) : ℝ)) atTop (𝓝 (α⁻¹ + Cu)⁻¹) := by
    have h1 : Tendsto (fun j => (q j : ℝ) / n j) atTop (𝓝 Cu) := (tendsto_nat_ceil_mul_div_atTop hCu).comp hnr_top
    refine ((hpn.add h1).inv₀ hα'.ne').congr fun j => ?_
    push_cast; rw [← add_div, inv_div]
  set T := max 1 (Cu ^ 2 * B1)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT2 : Cu ^ 2 * B1 ≤ T := le_max_right _ _
  -- the compact set of Gram matrices of the embedded outer variables
  let KR' : Set (Matrix (Fin k) (Fin k) ℝ) := (fun x : Matrix (Fin k) (Fin k) ℝ × ℝ => x.1 + x.2 • EmbU.E00 c0) '' (KR ×ˢ Set.Icc 0 T)
  have hKR' : IsCompact KR' := (hKR.prod isCompact_Icc).image (by fun_prop)
  have hKRpd' : ∀ Q ∈ KR', Q.PosDef := by
    rintro _ ⟨⟨Q, t⟩, ⟨hQ, ht⟩, rfl⟩
    exact (hKRpd Q hQ).add_posSemidef ((EmbU.E00_psd c0).smul ht.1)
  obtain ⟨C, hC, hmain⟩ := thm_offshell_aniso hsync (inv_pos.2 hα') hKL hKR' hKLpd hKRpd'
  refine ⟨C, hC, fun δ hδ ε hε => ?_⟩
  set Cq := max (max ((k : ℝ) / (2 * √lam0)) (Cu * √B1)) 1
  have hCq1 : (k : ℝ) / (2 * √lam0) ≤ Cq := (le_max_left _ _).trans (le_max_left _ _)
  have hCq2 : Cu * √B1 ≤ Cq := (le_max_right _ _).trans (le_max_left _ _)
  have hCq0 : 0 < Cq := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Z := Cz0 k a Cq (Λ + T) * T
  have hZ0 : 0 ≤ Z := by unfold Z Cz0; positivity
  set η := min 1 (ε / (4 * (Z + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hZη : Z * η ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * (Z + 1)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Z + 1))).1 h1
    nlinarith
  let c : ℕ → ℝ := fun j => √(((p j + q j : ℕ) : ℝ) / p j)
  have hpq0 : ∀ j, (0 : ℝ) < ((p j + q j : ℕ) : ℝ) := fun j => Nat.cast_pos.2 (by have := (hpos j).2; omega)
  have hc0 : ∀ j, 0 < c j := fun j => Real.sqrt_pos.2 (div_pos (hpq0 j) (hpr j))
  have hc : ∀ j, c j ^ 2 = ((p j + q j : ℕ) : ℝ) / p j := fun j => Real.sq_sqrt (div_pos (hpq0 j) (hpr j)).le
  have hu' : ∀ j, ∀ Ru ∈ SRu j, √(∑ i, Ru.2 i ^ 2) ≤ Cu * √(n j : ℝ) := fun j Ru hRu =>
    (hu j Ru hRu).trans (mul_le_mul_of_nonneg_right hCmu (Real.sqrt_nonneg _))
  have hGR'' : ∀ j, ∀ R ∈ (fun Ru => EmbU.emb c0 (q j) (c j) η Ru.1 Ru.2) '' SRu j, cg ((p j + q j : ℕ) : ℝ) R R ∈ KR' := by
    rintro j _ ⟨Ru, hRu, rfl⟩
    refine ⟨(cg (p j : ℝ) Ru.1 Ru.1, η ^ 2 * (∑ i, Ru.2 i ^ 2) / ((p j + q j : ℕ) : ℝ)), ⟨hGR j Ru hRu, ?_, ?_⟩, (EmbU.cg_emb c0 (hmq j) (hpos j).2 (hc j) Ru.1 Ru.2).symm⟩
    · have : 0 ≤ ∑ i, Ru.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have := hpq0 j
      positivity
    · have h0 : 0 ≤ ∑ i, Ru.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hu' j Ru hRu) 2
      rw [Real.sq_sqrt h0, mul_pow, Real.sq_sqrt (hnr j).le] at h3
      have h4 : η ^ 2 ≤ 1 := by nlinarith
      show η ^ 2 * (∑ i, Ru.2 i ^ 2) / ((p j + q j : ℕ) : ℝ) ≤ T
      rw [div_le_iff₀ (hpq0 j)]
      calc η ^ 2 * ∑ i, Ru.2 i ^ 2 ≤ 1 * (Cu ^ 2 * n j) := mul_le_mul h4 h3 h0 zero_le_one
        _ ≤ Cu ^ 2 * (B1 * ((p j + q j : ℕ) : ℝ)) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hnpq j) (sq_nonneg _)
        _ = Cu ^ 2 * B1 * ((p j + q j : ℕ) : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hT2 (hpq0 j).le
  have hev := hmain (p := fun j => p j + q j) (fun j => ⟨(hpos j).1, by have := (hpos j).2; omega⟩) hn hlim hcL
    (fun j => (hcR j).image (EmbU.continuous_emb c0 (c j) η)) hL0 (fun j => (hR0 j).image _) hGL hGR'' hϖ
    (A := 1 + √a / η) (by have : 0 ≤ √a / η := by positivity
                          linarith)
    (fun j => embed_mod (hpos j).1 (hpos j).2 (hmq j) c0 (hc0 j) (hc j) hη (ha j) hϖ.mono (hf j)) δ hδ (ε / 2) (by positivity)
  filter_upwards [hev] with j hj Q hQ hne
  have hjQ := hj Q hQ hne
  obtain ⟨Mf, hMf⟩ := (hf j).bdd (Λ := Λ) (hpos j).1 (hpos j).2 (hL0 j) (hR0 j) (hcL j) (hcR j) hϖ.mono
  obtain ⟨h1, h2⟩ := embed_compare (hpos j).1 (hpos j).2 (hmq j) c0 hlam0 hΛ (hc0 j) (hc j) hη hη1 (ha j) (hnpq j) hCu hCq1 hCq2 hCq0 hT1 hT2
    (hL0 j) (hR0 j) (hu' j) (fun L hL w => hKLb' _ (hGL j L hL) w) (fun R hR w => hKRb' _ (hGR j R hR) w)
    (fun L hL => hKLpd _ (hGL j L hL)) (fun R hR => hKRpd _ (hGR j R hR)) hMf Q δ hne
  refine le_trans ?_ (div_le_div_of_nonneg_right (sub_le_sub h1 h2) (hnr j).le)
  have e : Cz0 k a Cq (Λ + T) * (T * η) = Z * η := by unfold Z; ring
  rw [e]
  exact final_arith (hnr j) hZη hjQ

end FrozenCGMT.Attention
