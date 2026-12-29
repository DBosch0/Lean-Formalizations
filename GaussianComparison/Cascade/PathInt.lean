/-
Paper V: the interpolating free energy along paths of states (tools for `lem:sumrule`; no claim of the paper).

* `Sys.Good.casc_tendsto`: `E log 𝒵` is a continuous function of the state.
* `Sys.Good.mvt`: the mean value theorem along a segment of states whose increments are positive definite. It gives a
  Lipschitz bound that does not depend on how small the increments are (`Sys.Good.casc_lip`).
* `Sys.Good.integral_path`: along Lipschitz paths, `E log 𝒵` at the end minus at the start is the integral of
  `Sys.dval`. The paths are first moved to `a + ε(l+1)I`, `b + ε(l+1)I`, and then `ε → 0`.
* `Sys.Good.F_cost`: `0 ≤ F(t;a,b) − F(t;a+e,b) ≤ (λ/2)⟨e_r,Q_R⟩` at every `t ∈ [0,1]`.

Everything here is proved.
-/
import GaussianComparison.Cascade.StateDer

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ} {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

/-- `E log 𝒵` at a state. -/
def Sys.CC (S : Sys n p k) (r : ℕ) (s : State k) : ℝ := casc (r := r) (mkL n p k) (lfE S.π₀ (S.H s))

/-- The derivative of `E log 𝒵` at the state `s` for the velocity `(τ', A, B)`. -/
def Sys.dval (S : Sys n p k) (r : ℕ) (QR : KM k) (s : State k) (τ' : ℝ) (A B : ℕ → KM k) : ℝ :=
  S.lam ^ 2 * n / 2 * (frob (A r) QR - dl r * ∑ l ∈ range (r + 1), (frob (A l) (S.rho r s l) +
    frob (B l) (S.ell r s l) - τ' * S.lev r s l fun x y => frob (S.ovLL s x y) (ovRR x y)))

/-! ### Continuity -/

lemma Sys.Good.casc_tendsto (h : S.Good QL QR SR) {A : Type*} {F : Filter A} [F.IsCountablyGenerated] {s : A → State k}
    {s₀ : State k} (hs : Tendsto s F (𝓝 s₀)) (hm : ∀ᶠ x in F, IsState r (s x)) (h₀ : IsState r s₀) :
    Tendsto (fun x => S.CC r (s x)) F (𝓝 (S.CC r s₀)) := by
  have := h.prob
  have hP := expMom_mkL n p k
  obtain ⟨CR, hCR0, hCR⟩ := h.outer.bdd
  obtain ⟨CΦ, hC0, hC⟩ := h.land.lip
  obtain ⟨C0, hΦ0⟩ := h.land.bdd0
  set K := lipH S r CΦ CR s₀ + 1
  have hK0 := lipH_nonneg (S := S) (r := r) h.hlam.le hC0 hCR0 s₀
  have hK : 0 ≤ K := by positivity
  have hOK : ∀ᶠ x in F, HOK (r := r) (S.Hn SR (s x)) K (|S.lam * C0|) := by
    filter_upwards [hm, (lipH_tendsto (S := S) hs hm h₀ CΦ CR).eventually (gt_mem_nhds (lt_add_one _))] with x h1 h2
    exact h.HnOK_of hK (fun R hR => (Cascade.H_lip h.hlam.le hC0 hC hCR h1.1 hR).mono h2.le) hΦ0
  have hOK₀ : HOK (r := r) (S.Hn SR s₀) K (|S.lam * C0|) :=
    h.HnOK_of hK (fun R hR => (Cascade.H_lip h.hlam.le hC0 hC hCR h₀.1 hR).mono (lt_add_one _).le) hΦ0
  have hL : ∀ᶠ x in F, LipB K (lfE S.π₀ (S.H (r := r) (s x))) := hOK.mono fun x hx => by
    rw [lfE_congr (h.Hn_ae (s x))]; exact hx.lfE_lip h.outer.nz
  have hL₀ : LipB K (lfE S.π₀ (S.H (r := r) s₀)) := by
    rw [lfE_congr (h.Hn_ae s₀)]; exact hOK₀.lfE_lip h.outer.nz
  have hlim : ∀ ω, Tendsto (fun x => lfE S.π₀ (S.H (r := r) (s x)) ω) F (𝓝 (lfE S.π₀ (S.H s₀) ω)) := fun ω => by
    refine (av_tendsto h.outer.nz (B := |S.lam * C0| + K * ∑ i, ‖ω i‖) (C := 0) (g := fun _ _ => 0) (g₀ := fun _ => 0)
      (Eventually.of_forall fun x => (measurable_H_R h.land.meas (s x) ω).aestronglyMeasurable)
      (measurable_H_R h.land.meas s₀ ω).aestronglyMeasurable
      (hOK.mono fun x hx => (h.Hn_ae (s x)).mono fun R hR => by rw [hR ω]; exact hx.abs_le ω R)
      ((h.Hn_ae s₀).mono fun R hR => by rw [hR ω]; exact hOK₀.abs_le ω R)
      (h.outer.ae_mem.mono fun R hR => H_tendsto hs hm h₀ ω (h.land.smooth R hR).continuous)
      (Eventually.of_forall fun x => aestronglyMeasurable_const) (Eventually.of_forall fun x =>
        Eventually.of_forall fun _ => by simp) (Eventually.of_forall fun _ => tendsto_const_nhds)).1
  have hX := xrec_tendsto hK hP hL hL₀ hlim r le_rfl
  unfold Sys.CC casc
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => |Xrec (mkL n p k) (lfE S.π₀ (S.H (r := r) s₀)) r 0| + 1 + K * ∑ i, ‖ω i‖) ?_ ?_ ?_
    (Eventually.of_forall hX)
  · exact hL.mono fun x hx => (hx.xrec hK hP r le_rfl).continuous.aestronglyMeasurable
  · filter_upwards [hL, eventually_abs_le (hX 0)] with x hx h0
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    exact ((hx.xrec hK hP r le_rfl).abs_le ω).trans (by linarith)
  · have hi : LipB K fun ω : Branch (Noise n p k → ℝ) r => K * ∑ i, ‖ω i‖ := fun ω ω' => by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
        have := norm_add_le (ω' i) (ω i - ω' i); rwa [add_sub_cancel] at this) hK
    have := brLaw_prob (r := r) hP
    exact (integrable_const _).add (hi.integrable hP)

/-- `E⟨⟨Γ_L¹², Γ_R¹²⟩⟩_l`. -/
def Sys.LR (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) : ℝ := S.lev r s l fun x y => frob (S.ovLL s x y) (ovRR x y)

/-- `∇Φ_R(Y)Rᵀ`, as a single column. -/
def Sys.GRc (S : Sys n p k) (SR : Set (Mat p k)) (s : State k) (x : Rep n p k r) : Mat (n * p) 1 :=
  Matrix.of fun u _ => (S.Gn SR s x * (Rn SR x)ᵀ) (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2

lemma Sys.Good.LR_eq (h : S.Good QL QR SR) (s : State k) (l : ℕ) :
    S.LR r s l = Cascade.lev (r := r) (mkL n p k) S.π₀ (S.H s) l fun x y =>
      ((n : ℝ) * p)⁻¹ * ∑ u, S.GRc SR s x u 0 * S.GRc SR s y u 0 := by
  refine lev_congr (Eventually.of_forall fun _ _ => rfl) h.outer.ae_mem (fun x y hx hy => ?_) l
  rw [S.GLn_eq s hx hy, GRn_eq hx hy, Sys.GLn, GRn, cg, cg, frob_smul_left, frob_smul_right, frob_gram_swap, ← mul_assoc,
    ← mul_inv, frob_eq_sum_prod]
  congr 1
  exact (Equiv.sum_comp (finProdFinEquiv (m := n) (n := p)).symm fun q => (S.Gn SR s x * (Rn SR x)ᵀ) q.1 q.2 *
    (S.Gn SR s y * (Rn SR y)ᵀ) q.1 q.2).symm

lemma Sys.Good.GRc_nice (h : S.Good QL QR SR) :
    ∃ C, ∀ s : State k, IsState r s → ∀ u i, Nice (r := r) S.π₀ (S.H s) C fun x => S.GRc SR s x u i := by
  have := h.prob
  obtain ⟨C, hC⟩ := h.Gn_OB (r := r)
  obtain ⟨D, hD⟩ := h.Rn_OB (r := r)
  refine ⟨∑ _c : Fin k, C * D, fun s hs u i => ?_⟩
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs.1
  have h1 : OB (∑ _c : Fin k, C * D) fun x : Rep n p k r => S.GRc SR s x u i := by
    simp only [Sys.GRc, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact OB.sum univ fun c _ => (hC s _ c).mul (hD _ c)
  have h2 := h1.nice (π₀ := S.π₀) hH
  exact ⟨h2.sm, h2.bd, by
    have := h2.meas
    rwa [← av_congr (h.Hn_ae s) (Eventually.of_forall fun _ _ => rfl)] at this⟩

lemma Sys.Good.LR_tendsto (h : S.Good QL QR SR) {A : Type*} {F : Filter A} [F.IsCountablyGenerated] {s : A → State k}
    {s₀ : State k} (hs : Tendsto s F (𝓝 s₀)) (hm : ∀ᶠ x in F, IsState r (s x)) (h₀ : IsState r s₀) {l : ℕ} (hl : l ≤ r) :
    Tendsto (fun x => S.LR r (s x) l) F (𝓝 (S.LR r s₀ l)) := by
  obtain ⟨C, hC⟩ := h.GRc_nice (r := r)
  simp only [h.LR_eq]
  refine h.lev_tendsto hs hm h₀ ((n : ℝ) * p) (f := fun s x => S.GRc SR s x) hC (fun u i ω R hR => ?_) hl 0 0
  simp only [Sys.GRc, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine tendsto_finsetSum _ fun c _ => Tendsto.mul_const _ ?_
  simp only [Sys.Gn, hR, ite_true]
  have hc : Continuous fun Y => fderiv ℝ (S.Φ R) Y (Matrix.single (finProdFinEquiv.symm u).1 c 1) :=
    ((h.land.smooth R hR).continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact (hc.tendsto _).comp (Yst_tendsto hs hm h₀ ω R)

lemma frob_tendsto {X : Type*} {F : Filter X} (M : KM k) {f : X → KM k} {f₀ : KM k} (hf : Tendsto f F (𝓝 f₀)) :
    Tendsto (fun x => frob M (f x)) F (𝓝 (frob M f₀)) := by
  have hc : Continuous fun G : KM k => frob M G := by
    unfold Static.frob
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
  exact (hc.tendsto f₀).comp hf

lemma Sys.dval_eq (s : State k) (τ' : ℝ) (A B : ℕ → KM k) : S.dval r QR s τ' A B =
    S.lam ^ 2 * n / 2 * (frob (A r) QR - dl r * ∑ l ∈ range (r + 1), (frob (A l) (S.rho r s l) +
      frob (B l) (S.ell r s l) - τ' * S.LR r s l)) := rfl

lemma Sys.Good.dval_tendsto (h : S.Good QL QR SR) (hr : 1 ≤ r) {X : Type*} {F : Filter X} [F.IsCountablyGenerated]
    {s : X → State k} {s₀ : State k} (hs : Tendsto s F (𝓝 s₀)) (hm : ∀ᶠ x in F, IsState r (s x)) (h₀ : IsState r s₀)
    (τ' : ℝ) (A B : ℕ → KM k) :
    Tendsto (fun x => S.dval r QR (s x) τ' A B) F (𝓝 (S.dval r QR s₀ τ' A B)) := by
  have hw : Tendsto s F (𝓝[{s | IsState r s}] s₀) := tendsto_nhdsWithin_iff.2 ⟨hs, hm⟩
  have key : ∀ l ∈ range (r + 1), Tendsto (fun x => frob (A l) (S.rho r (s x) l) + frob (B l) (S.ell r (s x) l) -
      τ' * S.LR r (s x) l) F (𝓝 (frob (A l) (S.rho r s₀ l) + frob (B l) (S.ell r s₀ l) - τ' * S.LR r s₀ l)) := fun l hl => by
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
    have h1 : Tendsto (fun x => S.rho r (s x) l) F (𝓝 (S.rho r s₀ l)) := ((lem_cascade_iv h hr hlr).1 s₀ h₀).tendsto.comp hw
    have h2 : Tendsto (fun x => S.ell r (s x) l) F (𝓝 (S.ell r s₀ l)) := ((lem_cascade_iv h hr hlr).2 s₀ h₀).tendsto.comp hw
    exact ((frob_tendsto _ h1).add (frob_tendsto _ h2)).sub ((h.LR_tendsto hs hm h₀ hlr).const_mul _)
  simp only [Sys.dval_eq]
  exact (tendsto_const_nhds.sub ((tendsto_finsetSum _ key).const_mul _)).const_mul _

/-! ### The mean value theorem -/

/-- All increments of a tuple are positive definite. -/
def PDT (r : ℕ) (a : ℕ → KM k) : Prop := ∀ l ≤ r, (a l - prevM a l).PosDef

lemma prevM_add (a b : ℕ → KM k) (l : ℕ) : prevM (a + b) l = prevM a l + prevM b l := by
  unfold prevM; split_ifs <;> simp

lemma prevM_smul (c : ℝ) (a : ℕ → KM k) (l : ℕ) : prevM (c • a) l = c • prevM a l := by
  unfold prevM; split_ifs <;> simp

lemma monoT_iff {a : ℕ → KM k} : MonoT r a ↔ ∀ l ≤ r, (a l - prevM a l).PosSemidef := by
  refine ⟨fun h l hl => h.incr_psd hl, fun h => ⟨by simpa [prevM] using h 0 (Nat.zero_le _), fun l hl => by
    simpa [prevM] using h (l + 1) hl⟩⟩

lemma PDT.mono {a : ℕ → KM k} (h : PDT r a) : MonoT r a := monoT_iff.2 fun l hl => (h l hl).posSemidef

lemma MonoT.add {a b : ℕ → KM k} (ha : MonoT r a) (hb : MonoT r b) : MonoT r (a + b) := monoT_iff.2 fun l hl => by
  have e : (a + b) l - prevM (a + b) l = (a l - prevM a l) + (b l - prevM b l) := by
    rw [prevM_add, Pi.add_apply]; abel
  rw [e]; exact (ha.incr_psd hl).add (hb.incr_psd hl)

lemma MonoT.smul {a : ℕ → KM k} (ha : MonoT r a) {c : ℝ} (hc : 0 ≤ c) : MonoT r (c • a) := monoT_iff.2 fun l hl => by
  rw [prevM_smul, Pi.smul_apply, ← smul_sub]; exact (ha.incr_psd hl).smul hc

lemma PDT.add {a b : ℕ → KM k} (ha : MonoT r a) (hb : PDT r b) : PDT r (a + b) := fun l hl => by
  have e : (a + b) l - prevM (a + b) l = (a l - prevM a l) + (b l - prevM b l) := by
    rw [prevM_add, Pi.add_apply]; abel
  rw [e]; exact Matrix.PosDef.posSemidef_add (ha.incr_psd hl) (hb l hl)

lemma PDT.smul {a : ℕ → KM k} (ha : PDT r a) {c : ℝ} (hc : 0 < c) : PDT r (c • a) := fun l hl => by
  rw [prevM_smul, Pi.smul_apply, ← smul_sub]; exact (ha l hl).smul hc

/-- The segment between two tuples. -/
lemma PDT.segment {a b : ℕ → KM k} (ha : PDT r a) (hb : PDT r b) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    PDT r (a + θ • (b - a)) := by
  have e : a + θ • (b - a) = (1 - θ) • a + θ • b := by
    funext l; ext i j; simp; ring
  rw [e]
  rcases h0.eq_or_lt with rfl | h0
  · simpa using ha
  · exact PDT.add (ha.mono.smul (by linarith)) (hb.smul h0)

/-- **Mean value theorem** along a segment of states with positive definite increments: the intermediate state lies on
the segment. -/
theorem Sys.Good.mvt' (h : S.Good QL QR SR) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    {a₀ a₁ b₀ b₁ : ℕ → KM k} (ha₀ : PDT r a₀) (ha₁ : PDT r a₁) (hb₀ : PDT r b₀) (hb₁ : PDT r b₁)
    (hlast : b₁ r - b₀ r = (t₁ - t₀) • QR) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, IsState r ((t₀ + θ * (t₁ - t₀), a₀ + θ • (a₁ - a₀), b₀ + θ • (b₁ - b₀)) : State k) ∧
      S.CC r (t₁, a₁, b₁) - S.CC r (t₀, a₀, b₀) =
        S.dval r QR (t₀ + θ * (t₁ - t₀), a₀ + θ • (a₁ - a₀), b₀ + θ • (b₁ - b₀)) (t₁ - t₀) (a₁ - a₀) (b₁ - b₀) := by
  set s : ℝ → State k := fun θ => (t₀ + θ * (t₁ - t₀), a₀ + θ • (a₁ - a₀), b₀ + θ • (b₁ - b₀)) with hs
  have hst : ∀ θ ∈ Set.Icc (0 : ℝ) 1, IsState r (s θ) := fun θ hθ => by
    refine ⟨⟨?_, ?_⟩, (ha₀.segment ha₁ hθ.1 hθ.2).mono, (hb₀.segment hb₁ hθ.1 hθ.2).mono⟩
    · have := mul_nonneg hθ.1 ht₁.1; have := mul_nonneg (sub_nonneg.2 hθ.2) ht₀.1; simp only [s]; linarith
    · have := mul_le_mul_of_nonneg_left ht₁.2 hθ.1; have := mul_le_mul_of_nonneg_left ht₀.2 (sub_nonneg.2 hθ.2)
      simp only [s]; linarith
  have hcs : Continuous s := by
    refine (continuous_const.add (continuous_id.mul continuous_const)).prodMk ((?_ : Continuous _).prodMk (?_ : Continuous _))
    · exact continuous_pi fun l => continuous_const.add (continuous_id.smul continuous_const)
    · exact continuous_pi fun l => continuous_const.add (continuous_id.smul continuous_const)
  have hcont : ContinuousOn (fun θ => S.CC r (s θ)) (Set.Icc 0 1) := fun θ hθ =>
    h.casc_tendsto ((hcs.tendsto θ).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall hst) (hst θ hθ)
  have hder : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun θ => S.CC r (s θ))
      (S.dval r QR (s θ) (t₁ - t₀) (a₁ - a₀) (b₁ - b₀)) θ := fun θ hθ => by
    have hlin : ∀ (a d : ℕ → KM k) (l : ℕ), HasDerivAt (fun θ : ℝ => (a + θ • d) l) (d l) θ := fun a d l => by
      refine hasDerivAt_mat fun i j => ?_
      have := ((hasDerivAt_id θ).mul_const (d l i j)).const_add (a l i j)
      simpa using this
    have hτ : HasDerivAt (fun θ : ℝ => t₀ + θ * (t₁ - t₀)) (t₁ - t₀) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (t₁ - t₀)).const_add t₀
    have hσ : ∃ σ', HasDerivAt (fun θ => √(1 - (s θ).1)) σ' θ ∧ 2 * (σ' * √(1 - (s θ).1)) = -(t₁ - t₀) := by
      by_cases hpos : 0 < 1 - (s θ).1
      · refine ⟨-(t₁ - t₀) / (2 * √(1 - (s θ).1)), (hτ.const_sub 1).sqrt hpos.ne', ?_⟩
        have := Real.sqrt_pos.2 hpos
        field_simp
      · have h1 : t₀ = 1 ∧ t₁ = 1 := by
          simp only [s] at hpos
          have hθ1 := hθ.1; have hθ2 := hθ.2
          have h2 : 0 ≤ (1 - θ) * (1 - t₀) := mul_nonneg (by linarith) (by linarith [ht₀.2])
          have h3 : 0 ≤ θ * (1 - t₁) := mul_nonneg hθ1.le (by linarith [ht₁.2])
          have h4 : (1 - θ) * (1 - t₀) = 0 := by nlinarith
          have h5 : θ * (1 - t₁) = 0 := by nlinarith
          rcases mul_eq_zero.1 h4 with h | h <;> rcases mul_eq_zero.1 h5 with h' | h' <;> constructor <;> linarith
        obtain ⟨rfl, rfl⟩ := h1
        refine ⟨0, ?_, by simp⟩
        simpa [s] using hasDerivAt_const θ √(1 - (1 : ℝ))
    obtain ⟨σ', h1, h2⟩ := hσ
    refine h.hasDerivAt_casc (r := r) (s := s) (τ' := t₁ - t₀) (σ' := σ') ⟨?_, h1, h2, fun l _ => hlin _ _ l,
      fun l _ => hlin _ _ l, ha₀.segment ha₁ hθ.1.le hθ.2.le, hb₀.segment hb₁ hθ.1.le hθ.2.le, hlast⟩
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with θ' hθ' using hst θ' ⟨hθ'.1.le, hθ'.2.le⟩
  obtain ⟨θ, hθ, e⟩ := exists_hasDerivAt_eq_slope (fun θ => S.CC r (s θ)) _ zero_lt_one hcont hder
  refine ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, hst θ ⟨hθ.1.le, hθ.2.le⟩, ?_⟩
  have e2 : S.dval r QR (t₀ + θ * (t₁ - t₀), a₀ + θ • (a₁ - a₀), b₀ + θ • (b₁ - b₀)) (t₁ - t₀) (a₁ - a₀) (b₁ - b₀) =
      S.dval r QR (s θ) (t₁ - t₀) (a₁ - a₀) (b₁ - b₀) := rfl
  rw [e2, e]
  have e0 : s 0 = (t₀, a₀, b₀) := by simp [s]
  have e1 : s 1 = (t₁, a₁, b₁) := by simp [s]
  rw [e0, e1]; simp

/-- `mvt'` without the position of the intermediate state. -/
theorem Sys.Good.mvt (h : S.Good QL QR SR) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    {a₀ a₁ b₀ b₁ : ℕ → KM k} (ha₀ : PDT r a₀) (ha₁ : PDT r a₁) (hb₀ : PDT r b₀) (hb₁ : PDT r b₁)
    (hlast : b₁ r - b₀ r = (t₁ - t₀) • QR) :
    ∃ s, IsState r s ∧ S.CC r (t₁, a₁, b₁) - S.CC r (t₀, a₀, b₀) = S.dval r QR s (t₁ - t₀) (a₁ - a₀) (b₁ - b₀) := by
  obtain ⟨θ, -, h1, h2⟩ := h.mvt' ht₀ ht₁ ha₀ ha₁ hb₀ hb₁ hlast
  exact ⟨_, h1, h2⟩

/-! ### Removing the regularisation -/

/-- The tuple `(l+1) I`. -/
def etaT (k : ℕ) (l : ℕ) : KM k := ((l : ℝ) + 1) • (1 : KM k)

lemma etaT_PDT : PDT r (etaT k) := fun l _ => by
  have : etaT k l - prevM (etaT k) l = 1 := by
    rcases l with _ | l
    · simp [prevM, etaT]
    · simp only [prevM, etaT, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ← sub_smul]
      push_cast; simp
  rw [this]; exact Matrix.PosDef.one

/-- `a + ε(l+1)I`. -/
def rg (ε : ℝ) (a : ℕ → KM k) : ℕ → KM k := a + ε • etaT k

lemma rg_PDT {a : ℕ → KM k} (ha : MonoT r a) {ε : ℝ} (hε : 0 < ε) : PDT r (rg ε a) := PDT.add ha (etaT_PDT.smul hε)

/-- `1/(N+1)`. -/
def ep (N : ℕ) : ℝ := ((N : ℝ) + 1)⁻¹

lemma ep_pos (N : ℕ) : 0 < ep N := by unfold ep; positivity

lemma ep_tendsto : Tendsto ep atTop (𝓝 0) := by
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun N => one_div _

lemma rg_tendsto (a : ℕ → KM k) : Tendsto (fun N => rg (ep N) a) atTop (𝓝 a) := by
  have h1 : Tendsto (fun N => ep N • etaT k) atTop (𝓝 ((0 : ℝ) • etaT k)) := ep_tendsto.smul_const _
  have h2 := h1.const_add a
  simpa only [rg, zero_smul, add_zero] using h2

lemma rg_state {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → KM k} (ha : MonoT r a) (hb : MonoT r b) (N : ℕ) :
    IsState r (t, rg (ep N) a, rg (ep N) b) := ⟨ht, (rg_PDT ha (ep_pos N)).mono, (rg_PDT hb (ep_pos N)).mono⟩

lemma rg_state_tendsto (t : ℝ) (a b : ℕ → KM k) :
    Tendsto (fun N => ((t, rg (ep N) a, rg (ep N) b) : State k)) atTop (𝓝 (t, a, b)) :=
  tendsto_const_nhds.prodMk_nhds ((rg_tendsto a).prodMk_nhds (rg_tendsto b))

lemma Sys.Good.casc_rg (h : S.Good QL QR SR) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → KM k} (ha : MonoT r a)
    (hb : MonoT r b) : Tendsto (fun N => S.CC r (t, rg (ep N) a, rg (ep N) b)) atTop (𝓝 (S.CC r (t, a, b))) :=
  h.casc_tendsto (rg_state_tendsto t a b) (Eventually.of_forall fun N => rg_state ht ha hb N) ⟨ht, ha, hb⟩

lemma frob_loewner {A B C D : KM k} (hA : A.PosSemidef) (hAB : (B - A).PosSemidef) (hC : C.PosSemidef)
    (hCD : (D - C).PosSemidef) : 0 ≤ frob A C ∧ frob A C ≤ frob B D := by
  refine ⟨frob_psd_nonneg hA hC, ?_⟩
  have h1 := frob_psd_nonneg hAB hC
  have h2 := frob_psd_nonneg (by simpa using hA.add hAB) hCD
  rw [frob_sub_left] at h1
  rw [frob_sub_right] at h2
  linarith

/-- A monotone tuple is bounded by its last entry. -/
lemma MonoT.le_last {a : ℕ → KM k} (h : MonoT r a) {l : ℕ} (hl : l ≤ r) : (a r - a l).PosSemidef := by
  induction r, hl using Nat.le_induction with
  | base => simpa using Matrix.PosSemidef.zero
  | succ r hl ih =>
    have h1 := ih ⟨h.zero, fun i hi => h.step i (by omega)⟩
    have h2 := (h.step r (by omega)).add h1
    simpa using h2

/-- **The cost of an outer field** (`lem:sumrule` (b), at every `t`): `0 ≤ F(t;a,b) − F(t;a+e,b) ≤ (λ/2)⟨e_r,Q_R⟩`. -/
theorem Sys.Good.F_cost (h : S.Good QL QR SR) (hr : 1 ≤ r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b e : ℕ → KM k}
    (ha : MonoT r a) (hb : MonoT r b) (he : MonoT r e) :
    0 ≤ S.F r (t, a, b) - S.F r (t, a + e, b) ∧ S.F r (t, a, b) - S.F r (t, a + e, b) ≤ S.lam / 2 * frob (e r) QR := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hd := dl_pos r
  have hd1 : dl r * ((r : ℝ) + 1) = 1 := by unfold dl; field_simp
  have key : ∀ N, 0 ≤ S.CC r (t, rg (ep N) (a + e), rg (ep N) b) - S.CC r (t, rg (ep N) a, rg (ep N) b) ∧
      S.CC r (t, rg (ep N) (a + e), rg (ep N) b) - S.CC r (t, rg (ep N) a, rg (ep N) b) ≤
        S.lam ^ 2 * n / 2 * frob (e r) QR := fun N => by
    obtain ⟨s, hs, e1⟩ := h.mvt (r := r) ht ht (rg_PDT ha (ep_pos N)) (rg_PDT (ha.add he) (ep_pos N)) (rg_PDT hb (ep_pos N))
      (rg_PDT hb (ep_pos N)) (by simp)
    have e2 : rg (ep N) (a + e) - rg (ep N) a = e := by simp only [rg]; abel
    rw [e1, e2, sub_self, sub_self, Sys.dval_eq]
    have hρ := (lem_cascade_iii h hr hs).2.1
    have hb1 : ∀ l ∈ range (r + 1), 0 ≤ frob (e l) (S.rho r s l) ∧ frob (e l) (S.rho r s l) ≤ frob (e r) QR := fun l hl => by
      have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
      have h3 : (QR - S.rho r s l).PosSemidef := by
        have := hρ.2.add (hρ.1.le_last hlr); simpa using this
      exact frob_loewner (he.psd l hlr) (he.le_last hlr) (hρ.1.psd l hlr) h3
    have e3 : ∑ l ∈ range (r + 1), (frob (e l) (S.rho r s l) + frob ((0 : ℕ → KM k) l) (S.ell r s l) - 0 * S.LR r s l) =
        ∑ l ∈ range (r + 1), frob (e l) (S.rho r s l) := Finset.sum_congr rfl fun l _ => by simp [frob]
    rw [e3]
    have h4 : 0 ≤ dl r * ∑ l ∈ range (r + 1), frob (e l) (S.rho r s l) :=
      mul_nonneg hd.le (Finset.sum_nonneg fun l hl => (hb1 l hl).1)
    have h5 : dl r * ∑ l ∈ range (r + 1), frob (e l) (S.rho r s l) ≤ frob (e r) QR := by
      calc _ ≤ dl r * ∑ _l ∈ range (r + 1), frob (e r) QR :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => (hb1 l hl).2) hd.le
        _ = dl r * ((r : ℝ) + 1) * frob (e r) QR := by simp; ring
        _ = _ := by rw [hd1, one_mul]
    have hc : 0 ≤ S.lam ^ 2 * n / 2 := by positivity
    exact ⟨mul_nonneg hc (by linarith), mul_le_mul_of_nonneg_left (by linarith) hc⟩
  have hlim := (h.casc_rg ht (ha.add he) hb).sub (h.casc_rg ht ha hb)
  have l1 := ge_of_tendsto' hlim fun N => (key N).1
  have l2 := le_of_tendsto' hlim fun N => (key N).2
  have e4 : S.F r (t, a, b) - S.F r (t, a + e, b) = (S.lam * n)⁻¹ * (S.CC r (t, a + e, b) - S.CC r (t, a, b)) := by
    simp only [Sys.F, Sys.CC]; ring
  have hln : 0 < (S.lam * n)⁻¹ := inv_pos.2 (mul_pos h.hlam hn)
  rw [e4]
  refine ⟨mul_nonneg hln.le l1, (mul_le_mul_of_nonneg_left l2 hln.le).trans (le_of_eq ?_)⟩
  have := h.hlam.ne'
  field_simp

/-! ### The Lipschitz bound -/

lemma abs_frob_le_entry {A G : KM k} {c D : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, |A i j| ≤ c) (hG : ∀ i j, |G i j| ≤ D) :
    |frob A G| ≤ c * (k * k * D) := by
  unfold Static.frob
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j, A i j * G i j| ≤ ∑ _i : Fin k, ∑ _j : Fin k, c * D := Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (hA i j) (hG i j) (abs_nonneg _) hc)
    _ = _ := by simp; ring

/-- `|dval| ≤ M c` if all entries of the velocity are at most `c`, with `M` independent of the state. -/
lemma Sys.Good.dval_bd (h : S.Good QL QR SR) : ∃ M, 0 ≤ M ∧ ∀ (s : State k), s.1 ∈ Set.Icc (0 : ℝ) 1 → ∀ (τ' c : ℝ)
    (A B : ℕ → KM k), 0 ≤ c → |τ'| ≤ c → (∀ l ≤ r, ∀ i j, |A l i j| ≤ c) → (∀ l ≤ r, ∀ i j, |B l i j| ≤ c) →
      |S.dval r QR s τ' A B| ≤ M * c := by
  have := h.prob
  have hP := expMom_mkL n p k
  obtain ⟨C, hC⟩ := h.GLn_PB (r := r)
  obtain ⟨D, hD⟩ := h.GRn_PB (r := r)
  have hlev : ∀ {s : State k}, s.1 ∈ Set.Icc (0 : ℝ) 1 → ∀ {l}, l ≤ r → ∀ {E : ℝ} {F : Rep n p k r → Rep n p k r → ℝ}, PB E F →
      |Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR s) l F| ≤ E := fun {s} hs {l} hl {E F} hF => by
    obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs
    refine _root_.abs_le.2 ⟨?_, ?_⟩
    · rw [← hH.lev_const hP h.outer.nz hl (-E)]
      exact hH.lev_mono hP h.outer.nz hl (PB.const _) hF fun x y => (_root_.abs_le.1 (hF.2 x y)).1
    · rw [← hH.lev_const hP h.outer.nz hl E]
      exact hH.lev_mono hP h.outer.nz hl hF (PB.const _) fun x y => (_root_.abs_le.1 (hF.2 x y)).2
  set Q := ∑ i, ∑ j, |QR i j|
  have hQ : ∀ i j, |QR i j| ≤ Q := fun i j => (Finset.single_le_sum (f := fun j => |QR i j|) (fun _ _ => abs_nonneg _)
    (mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |QR i j|) (fun _ _ => Finset.sum_nonneg
      fun _ _ => abs_nonneg _) (mem_univ i))
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set E := ∑ _i : Fin k, ∑ _j : Fin k, C * D
  have hc2 : 0 ≤ S.lam ^ 2 * n / 2 := by positivity
  have hd := dl_pos r
  -- absolute values, so that no sign condition on `C`, `D`, `E` is needed
  refine ⟨S.lam ^ 2 * n / 2 * (k * k * Q + dl r * ∑ _l ∈ range (r + 1), (k * k * |D| + k * k * |C| + |E|)), by positivity,
    fun s hs τ' c A B hc hτ hA hB => ?_⟩
  rw [Sys.dval_eq, abs_mul, abs_of_nonneg hc2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc2
  have a1 : |frob (A r) QR| ≤ c * (k * k * Q) := abs_frob_le_entry hc (hA r le_rfl) hQ
  have a2 : ∀ l ∈ range (r + 1), |frob (A l) (S.rho r s l) + frob (B l) (S.ell r s l) - τ' * S.LR r s l| ≤
      c * (k * k * |D| + k * k * |C| + |E|) := fun l hl => by
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
    have b1 : |frob (A l) (S.rho r s l)| ≤ c * (k * k * |D|) := abs_frob_le_entry hc (hA l hlr) fun i j => by
      rw [h.rho_n]; exact (hlev hs hlr (hD i j)).trans (le_abs_self _)
    have b2 : |frob (B l) (S.ell r s l)| ≤ c * (k * k * |C|) := abs_frob_le_entry hc (hB l hlr) fun i j => by
      rw [h.ell_n]; exact (hlev hs hlr (hC s i j)).trans (le_abs_self _)
    have b3 : |S.LR r s l| ≤ |E| := by
      rw [Sys.LR, h.lev_n s l (F' := fun x y => frob (S.GLn SR s x y) (GRn SR x y)) fun x y hx hy => by
        rw [GRn_eq hx hy, S.GLn_eq s hx hy]]
      exact (hlev hs hlr (PB.frob (hC s) hD)).trans (le_abs_self _)
    have b4 : |τ' * S.LR r s l| ≤ c * |E| := by rw [abs_mul]; exact mul_le_mul hτ b3 (abs_nonneg _) hc
    have := abs_sub (frob (A l) (S.rho r s l) + frob (B l) (S.ell r s l)) (τ' * S.LR r s l)
    have := abs_add_le (frob (A l) (S.rho r s l)) (frob (B l) (S.ell r s l))
    linarith
  have a3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum a2)
  have a4 := mul_le_mul_of_nonneg_left a3 hd.le
  rw [← Finset.mul_sum] at a4
  have a5 := abs_sub (frob (A r) QR) (dl r * ∑ l ∈ range (r + 1), (frob (A l) (S.rho r s l) + frob (B l) (S.ell r s l) -
    τ' * S.LR r s l))
  rw [abs_mul (dl r), abs_of_pos hd] at a5
  refine a5.trans ((add_le_add a1 a4).trans (le_of_eq ?_))
  ring

/-! ### Integration along Lipschitz paths -/

/-- A Lipschitz path of tuples on `[0,1]` with derivative `A` at almost every time. -/
structure LipPath (r : ℕ) (a : ℝ → ℕ → KM k) (A : ℝ → ℕ → KM k) : Prop where
  lip : ∃ K, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l ≤ r, ∀ i j,
    |a s l i j - a t l i j| ≤ K * |s - t|
  deriv : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ l ≤ r, ∀ i j,
    HasDerivAt (fun s => a s l i j) (A t l i j) t
  mono : ∀ t ∈ Set.Icc (0 : ℝ) 1, MonoT r (a t)

section Path

variable {a b A B : ℝ → ℕ → KM k}

/-- The points where a Lipschitz path is differentiable, with the bound on the derivative. -/
lemma LipPath.good (ha : LipPath r a A) : ∃ L, 0 ≤ L ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l ≤ r, ∀ i j,
      |a s l i j - a t l i j| ≤ L * |s - t|) ∧
    ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ l ≤ r, ∀ i j,
      HasDerivAt (fun s => a s l i j) (A t l i j) t ∧ |A t l i j| ≤ L := by
  obtain ⟨K, hK⟩ := ha.lip
  have hlip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l ≤ r, ∀ i j,
      |a s l i j - a t l i j| ≤ |K| * |s - t| := fun s hs t ht l hl i j =>
    (hK s hs t ht l hl i j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  refine ⟨|K|, abs_nonneg _, hlip, ?_⟩
  have h1 : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), t ≠ 1 :=
    ae_restrict_of_ae (((Set.countable_singleton (1 : ℝ)).ae_notMem volume).mono fun t ht => by simpa using ht)
  have h2 := ae_mono (Measure.restrict_mono_set volume Set.Ioc_subset_Icc_self) ha.deriv
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨h3.1, lt_of_le_of_ne h3.2 h1⟩
  refine ⟨ht, fun l hl i j => ⟨h2 l hl i j, ?_⟩⟩
  refine (h2 l hl i j).le_of_lip' (abs_nonneg K) ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact hlip s ⟨hs.1.le, hs.2.le⟩ t ⟨ht.1.le, ht.2.le⟩ l hl i j

/-- **Integration along Lipschitz paths** with `ḃ_r = Q_R`. -/
theorem Sys.Good.integral_path (h : S.Good QL QR SR) (hr : 1 ≤ r) (ha : LipPath r a A) (hb : LipPath r b B)
    (hbr : ∀ t ∈ Set.Icc (0 : ℝ) 1, b t r = b 0 r + t • QR) :
    IntegrableOn (fun t => S.dval r QR (t, a t, b t) 1 (A t) (B t)) (Set.Ioc 0 1) ∧
      S.CC r (1, a 1, b 1) - S.CC r (0, a 0, b 0) = ∫ t in (0 : ℝ)..1, S.dval r QR (t, a t, b t) 1 (A t) (B t) := by
  obtain ⟨La, hLa, la, da⟩ := ha.good
  obtain ⟨Lb, hLb, lb, db⟩ := hb.good
  obtain ⟨M, hM, hbd⟩ := h.dval_bd (r := r)
  set L := 1 + La + Lb
  have hL : 0 ≤ L := by positivity
  set f : ℕ → ℝ → ℝ := fun N t => S.CC r (t, rg (ep N) (a t), rg (ep N) (b t))
  have h01 : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 := fun ht => ⟨ht.1.le, ht.2.le⟩
  -- the regularised free energy is Lipschitz
  have hlip : ∀ N, LipschitzOnWith (M * L).toNNReal (f N) (Set.uIcc 0 1) := fun N => by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht hs
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    obtain ⟨u, hu, e⟩ := h.mvt (r := r) hs ht (rg_PDT (ha.mono s hs) (ep_pos N)) (rg_PDT (ha.mono t ht) (ep_pos N))
      (rg_PDT (hb.mono s hs) (ep_pos N)) (rg_PDT (hb.mono t ht) (ep_pos N)) (by
        simp only [rg, Pi.add_apply]; rw [hbr t ht, hbr s hs, sub_smul]; abel)
    have hrg : ∀ (x y : ℕ → KM k), rg (ep N) x - rg (ep N) y = x - y := fun x y => by simp only [rg]; abel
    have hle : ∀ {c : ℝ}, 0 ≤ c → c ≤ L → c * |t - s| ≤ L * |t - s| := fun _ hc =>
      mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    simp only [f]
    rw [e, hrg, hrg, mul_assoc]
    refine hbd u hu.1 _ (L * |t - s|) _ _ (by positivity) ?_ (fun l hl i j => ?_) fun l hl i j => ?_
    · simpa using hle (c := 1) zero_le_one (by simp only [L]; linarith)
    · exact (la t ht s hs l hl i j).trans (hle hLa (by simp only [L]; linarith))
    · exact (lb t ht s hs l hl i j).trans (hle hLb (by simp only [L]; linarith))
  -- its derivative
  have hder : ∀ N, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      deriv (f N) t = S.dval r QR (t, rg (ep N) (a t), rg (ep N) (b t)) 1 (A t) (B t) := fun N => by
    filter_upwards [da, db] with t hta htb
    have ht := hta.1
    have hpos : 0 < 1 - t := by linarith [ht.2]
    have hd : ∀ (x : ℝ → ℕ → KM k) (X : ℕ → KM k), (∀ l ≤ r, ∀ i j, HasDerivAt (fun s => x s l i j) (X l i j) t) →
        ∀ l ≤ r, HasDerivAt (fun s => rg (ep N) (x s) l) (X l) t := fun x X hx l hl =>
      hasDerivAt_mat fun i j => (hx l hl i j).add_const _
    refine (h.hasDerivAt_casc (r := r) (s := fun t => (t, rg (ep N) (a t), rg (ep N) (b t))) (τ' := 1)
      (σ' := -1 / (2 * √(1 - t))) ⟨?_, ?_, ?_, hd a (A t) fun l hl i j => (hta.2 l hl i j).1,
        hd b (B t) fun l hl i j => (htb.2 l hl i j).1, rg_PDT (ha.mono t (h01 ht)) (ep_pos N),
        rg_PDT (hb.mono t (h01 ht)) (ep_pos N), ?_⟩).deriv
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact rg_state (h01 hs) (ha.mono s (h01 hs)) (hb.mono s (h01 hs)) N
    · exact ((hasDerivAt_id t).const_sub 1).sqrt hpos.ne'
    · have := Real.sqrt_pos.2 hpos
      field_simp
    · ext i j
      have h1 : HasDerivAt (fun s => b s r i j) (QR i j) t := by
        have h2 : HasDerivAt (fun s : ℝ => b 0 r i j + s * QR i j) (QR i j) t := by
          simpa using ((hasDerivAt_id t).mul_const (QR i j)).const_add (b 0 r i j)
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [hbr s (h01 hs)]; rfl
      rw [one_smul]
      exact (htb.2 r le_rfl i j).1.unique h1
  have hftc : ∀ N, ∫ t in (0 : ℝ)..1, S.dval r QR (t, rg (ep N) (a t), rg (ep N) (b t)) 1 (A t) (B t) = f N 1 - f N 0 :=
    fun N => by
      rw [← (hlip N).absolutelyContinuousOnInterval.integral_deriv_eq_sub]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact integral_congr_ae ((hder N).mono fun t ht => ht.symm)
  have hmeas : ∀ N, AEStronglyMeasurable (fun t => S.dval r QR (t, rg (ep N) (a t), rg (ep N) (b t)) 1 (A t) (B t))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun N =>
    (measurable_deriv (f N)).aestronglyMeasurable.congr (hder N)
  have hb1 : ∀ {t : ℝ}, (∀ l ≤ r, ∀ i j, HasDerivAt (fun s => a s l i j) (A t l i j) t ∧ |A t l i j| ≤ La) →
      (∀ l ≤ r, ∀ i j, HasDerivAt (fun s => b s l i j) (B t l i j) t ∧ |B t l i j| ≤ Lb) → ∀ s : State k,
      s.1 ∈ Set.Icc (0 : ℝ) 1 → ‖S.dval r QR s 1 (A t) (B t)‖ ≤ M * L := fun {t} h1 h2 s hs => by
    refine hbd s hs 1 L _ _ hL ?_ (fun l hl i j => ((h1 l hl i j).2).trans ?_) fun l hl i j => ((h2 l hl i j).2).trans ?_
    · rw [abs_one]; simp only [L]; linarith
    · simp only [L]; linarith
    · simp only [L]; linarith
  have hlimae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), Tendsto (fun N =>
      S.dval r QR (t, rg (ep N) (a t), rg (ep N) (b t)) 1 (A t) (B t)) atTop
        (𝓝 (S.dval r QR (t, a t, b t) 1 (A t) (B t))) := by
    filter_upwards [da] with t ht
    have ht' := h01 ht.1
    exact h.dval_tendsto hr (rg_state_tendsto t (a t) (b t)) (Eventually.of_forall fun N =>
      rg_state ht' (ha.mono t ht') (hb.mono t ht') N) ⟨ht', ha.mono t ht', hb.mono t ht'⟩ 1 _ _
  constructor
  · refine (integrable_const (M * L)).mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlimae) ?_
    filter_upwards [da, db] with t h1 h2 using hb1 h1.2 h2.2 _ (h01 h1.1)
  · have l1 : Tendsto (fun N => ∫ t in (0 : ℝ)..1, S.dval r QR (t, rg (ep N) (a t), rg (ep N) (b t)) 1 (A t) (B t)) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, S.dval r QR (t, a t, b t) 1 (A t) (B t))) := by
      simp only [intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
      refine tendsto_integral_of_dominated_convergence (fun _ => M * L) hmeas (integrable_const _) (fun N => ?_) hlimae
      filter_upwards [da, db] with t h1 h2 using hb1 h1.2 h2.2 _ (h01 h1.1)
    simp only [hftc] at l1
    have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact tendsto_nhds_unique ((h.casc_rg i1 (ha.mono 1 i1) (hb.mono 1 i1)).sub (h.casc_rg i0 (ha.mono 0 i0) (hb.mono 0 i0)))
      l1

/-- The velocities of a Lipschitz path have integrable products. -/
lemma LipPath.aem (ha : LipPath r a A) {l : ℕ} (hl : l ≤ r) (i j : Fin k) :
    AEStronglyMeasurable (fun t => A t l i j) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  obtain ⟨L, -, -, h1⟩ := ha.good
  exact (measurable_deriv fun s => a s l i j).aestronglyMeasurable.congr (h1.mono fun t ht => (ht.2 l hl i j).1.deriv)

lemma Bfun_integrable (ha : LipPath r a A) (hb : LipPath r b B) (lam : ℝ) (QR : KM k) :
    IntegrableOn (fun t => Bfun lam r QR (A t) (B t)) (Set.Ioc 0 1) := by
  obtain ⟨La, hLa, -, h1⟩ := ha.good
  obtain ⟨Lb, hLb, -, h2⟩ := hb.good
  have i1 : ∀ i j, Integrable (fun t => A t r i j * QR i j) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun i j =>
    ((integrable_const La).mono' (ha.aem le_rfl i j) (h1.mono fun t ht => (ht.2 r le_rfl i j).2)).mul_const _
  have i2 : ∀ l ∈ range (r + 1), ∀ i j, Integrable (fun t => A t l i j * B t l i j) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun l hl i j => by
      have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
      refine (integrable_const (La * Lb)).mono' ((ha.aem hlr i j).mul (hb.aem hlr i j)) ?_
      filter_upwards [h1, h2] with t ht ht'
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (ht.2 l hlr i j).2 (ht'.2 l hlr i j).2 (abs_nonneg _) hLa
  unfold Bfun Static.frob
  exact ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j).sub
    ((integrable_finsetSum _ fun l hl => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      i2 l hl i j).const_mul _)).const_mul _

end Path

/-! ### The state `(0; 0, 0)` -/

/-- A leaf that depends on the root mark only is not changed by the recursion. -/
lemma xrec_root {M : Type*} [MeasurableSpace M] {P : ℕ → Measure M} (hP : ∀ l, IsProbabilityMeasure (P l)) {L : Branch M r → ℝ}
    (hL : ∀ ω ω' : Branch M r, ω 0 = ω' 0 → L ω = L ω') : ∀ m ≤ r, ∀ ω, Xrec P L m ω = L ω
  | 0, _, ω => rfl
  | m + 1, hm, ω => by
      have ih := xrec_root hP hL m (by omega)
      have := hP (r - m)
      have hζ : gridZ r (r - m) ≠ 0 := (zt_pos (by omega)).ne'
      simp only [Xrec, ih]
      have e : ∀ z, L (Function.update ω ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ z) = L ω := fun z => by
        refine hL _ _ (Function.update_of_ne ?_ _ _)
        intro h0; have := congrArg Fin.val h0; simp at this; omega
      simp only [e]
      simp [hζ]

/-- `F(0;0,0) = 𝔽_n(λ)`, for any landscape whose leaf is Lipschitz in the marks. -/
lemma Sys.F_zero_of_lip (S : Sys n p k) (hS : ∃ K, 0 ≤ K ∧ LipB (r := r) K (lfE S.π₀ (S.H (0, 0, 0)))) :
    S.F r (0, 0, 0) = S.FF := by
  have hP := expMom_mkL n p k
  have := hP.prob
  have hz : ∀ l, msq ((0 : ℕ → KM k) l - prevM 0 l) = 0 := fun l => by
    have : (0 : ℕ → KM k) l - prevM 0 l = 0 := by unfold prevM; split_ifs <;> simp
    rw [this]; exact CFC.sqrt_zero
  have hH : ∀ (ω : Branch (Noise n p k → ℝ) r) R, S.H (0, 0, 0) ω R = -S.lam * S.Φ R (Xc (ω 0) * R) := fun ω R => by
    have h1 : hF (0 : ℕ → KM k) ω = 0 := by
      unfold hF; exact Finset.sum_eq_zero fun l _ => by rw [hz, Matrix.mul_zero]
    have h2 : gF (0 : ℕ → KM k) ω = 0 := by
      unfold gF; exact Finset.sum_eq_zero fun l _ => by rw [hz, Matrix.mul_zero]
    simp only [Sys.H, Yst, h1, h2]; simp
  have hL : ∀ ω : Branch (Noise n p k → ℝ) r, lfE S.π₀ (S.H (0, 0, 0)) ω =
      log (∫ R, exp (-S.lam * S.Φ R (Xc (ω 0) * R)) ∂S.π₀) := fun ω => by simp only [lfE, hH]
  simp only [Sys.F, Sys.FF]
  congr 1
  unfold casc
  rw [integral_congr_ae (Eventually.of_forall fun ω => xrec_root hP.prob (L := lfE S.π₀ (S.H (0, 0, 0)))
    (fun ω ω' h0 => by rw [hL, hL, h0]) r le_rfl ω)]
  simp only [hL]
  have hev : MeasurePreserving (Function.eval (0 : Fin (r + 1))) (brLaw (mkL n p k) r) (gam n p k) :=
    measurePreserving_eval (fun l : Fin (r + 1) => mkL n p k l) 0
  obtain ⟨K, hK, hLip⟩ := hS
  have hc : Continuous fun z : Noise n p k → ℝ => log (∫ R, exp (-S.lam * S.Φ R (Xc z * R)) ∂S.π₀) := by
    have h1 := hLip.continuous.comp (continuous_pi fun _ : Fin (r + 1) => continuous_id (X := Noise n p k → ℝ))
    refine h1.congr fun z => ?_
    simp only [Function.comp_def, hL, id]
  rw [← hev.map_eq, integral_map hev.measurable.aemeasurable hc.aestronglyMeasurable]

/-- `F(0;0,0) = 𝔽_n(λ)`. -/
lemma Sys.Good.F_zero (h : S.Good QL QR SR) : S.F r (0, 0, 0) = S.FF :=
  S.F_zero_of_lip (h.lfE_lip (r := r) (s := (0, 0, 0)) ⟨le_rfl, zero_le_one⟩)

end GaussianComparison.Cascade
