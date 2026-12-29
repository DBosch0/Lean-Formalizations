/-
Paper V: the derivative of the interpolating free energy along a curve of states (tools for `lem:sumrule`; no claim of
the paper).

* `msq_hasDerivAt`: the square root of a differentiable curve of matrices is differentiable where the curve is positive
  definite, and `Ṡ S + S Ṡ = Ḋ`.
* `Sys.Good.hasDerivAt_casc`: along a curve `(τ(t), a(t), b(t))` with positive definite increments and `ḃ_r = τ̇ Q_R`,

  `d/dt E log 𝒵 = (λ²n/2) [⟨ȧ_r, Q_R⟩ − δ Σ_l (⟨ȧ_l, ρ_l⟩ + ⟨ḃ_l, ℓ_l⟩ − τ̇ E⟨⟨Γ_L¹², Γ_R¹²⟩⟩_l)]`.

Everything here is proved.
-/
import GaussianComparison.Cascade.GaussDer
import GaussianComparison.Cascade.StatePair
import GaussianComparison.Gaussian.GordonRow

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open GaussianComparison.Gauss (SymMat symMatCLM matSqrtSym contDiffAt_matSqrtSym)
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### The square root along a curve -/

lemma msq_transpose (A : KM k) : (msq A)ᵀ = msq A := by
  have := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma msq_mul_self {A : KM k} (h : A.PosSemidef) : msq A * msq A = A := CFC.sqrt_mul_sqrt_self A h.nonneg

lemma hasDerivAt_mat {m l : ℕ} {f : ℝ → Mat m l} {f' : Mat m l} {t₀ : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) t₀) : HasDerivAt f f' t₀ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j

lemma hasDerivAt_entry {m l : ℕ} {f : ℝ → Mat m l} {f' : Mat m l} {t₀ : ℝ} (h : HasDerivAt f f' t₀) (i : Fin m)
    (j : Fin l) : HasDerivAt (fun t => f t i j) (f' i j) t₀ := hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j

/-- The square root is differentiable along a curve of positive semi-definite matrices, at a positive definite one. -/
lemma msq_hasDerivAt {D : ℝ → KM k} {D' : KM k} {t₀ : ℝ} (hD : HasDerivAt D D' t₀)
    (hpsd : ∀ᶠ t in 𝓝 t₀, (D t).PosSemidef) (hpd : (D t₀).PosDef) :
    ∃ S' : KM k, HasDerivAt (fun t => msq (D t)) S' t₀ ∧ S'ᵀ = S' ∧ S' * msq (D t₀) + msq (D t₀) * S' = D' := by
  have hsym : ∀ {A : KM k}, A.PosSemidef → ((symMatCLM (Matrix.of.symm A) : SymMat (Fin k)) : Fin k → Fin k → ℝ) = A :=
    fun {A} hA => by
      ext i j
      change (1 / 2 : ℝ) * (A i j + A j i) = A i j
      rw [KM.symm_apply hA j i]; ring
  let γ : ℝ → SymMat (Fin k) := fun t => symMatCLM (Matrix.of.symm (D t))
  have hγ : HasDerivAt γ (symMatCLM (Matrix.of.symm D')) t₀ :=
    (symMatCLM (K := Fin k)).hasFDerivAt.comp_hasDerivAt t₀ hD
  have hpd' : (Matrix.of (γ t₀).1).PosDef := by
    have : Matrix.of (γ t₀).1 = D t₀ := hsym hpd.posSemidef
    rw [this]; exact hpd
  have h1 := ((contDiffAt_matSqrtSym hpd').differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀ hγ
  set E := fderiv ℝ matSqrtSym (γ t₀) (symMatCLM (Matrix.of.symm D'))
  have h2 : HasDerivAt (fun t => ((matSqrtSym (γ t) : SymMat (Fin k)) : Fin k → Fin k → ℝ)) (E : Fin k → Fin k → ℝ) t₀ :=
    (SymMat (Fin k)).subtypeL.hasFDerivAt.comp_hasDerivAt t₀ h1
  have h3 : HasDerivAt (fun t => msq (D t)) (Matrix.of (E : Fin k → Fin k → ℝ)) t₀ := by
    refine HasDerivAt.congr_of_eventuallyEq (f := fun t => ((matSqrtSym (γ t) : SymMat (Fin k)) : Fin k → Fin k → ℝ))
      h2 ?_
    filter_upwards [hpsd] with t ht
    have e : Matrix.of (γ t).1 = D t := hsym ht
    change CFC.sqrt (D t) = CFC.sqrt (Matrix.of (γ t).1)
    rw [e]
  refine ⟨Matrix.of (E : Fin k → Fin k → ℝ), h3, E.2, ?_⟩
  -- differentiate `S² = D`
  ext i j
  have h4 : HasDerivAt (fun t => ∑ c, msq (D t) i c * msq (D t) c j)
      (∑ c, ((Matrix.of (E : Fin k → Fin k → ℝ)) i c * msq (D t₀) c j +
        msq (D t₀) i c * (Matrix.of (E : Fin k → Fin k → ℝ)) c j)) t₀ :=
    HasDerivAt.fun_sum fun c _ => (hasDerivAt_entry h3 i c).mul (hasDerivAt_entry h3 c j)
  have h5 : HasDerivAt (fun t => ∑ c, msq (D t) i c * msq (D t) c j) (D' i j) t₀ := by
    refine (hasDerivAt_entry hD i j).congr_of_eventuallyEq ?_
    filter_upwards [hpsd] with t ht
    rw [← Matrix.mul_apply, msq_mul_self ht]
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h4.unique h5

/-- `⟨Ṡ S, G⟩ = ½⟨Ḋ, G⟩` for symmetric `G`. -/
lemma frob_half {S S' D' G : KM k} (hS : Sᵀ = S) (hS' : S'ᵀ = S') (h : S' * S + S * S' = D') (hG : Gᵀ = G) :
    frob (S'ᵀ * S) G = 1 / 2 * frob D' G := by
  have h1 : frob (S * S') G = frob (S' * S) G := by
    rw [← frob_transpose (S * S') G, Matrix.transpose_mul, hS, hS', hG]
  rw [hS', ← h, frob_add_left, h1]; ring

/-! ### The coefficients -/

open Classical in
/-- `R` on the outer set, `0` elsewhere. -/
def Rz (SR : Set (Mat p k)) (R : Mat p k) : Mat p k := if R ∈ SR then R else 0

open Classical in
/-- `Φ_R` on the outer set, `0` elsewhere. -/
def Phn (SR : Set (Mat p k)) (Φ : Mat p k → Mat n k → ℝ) (R : Mat p k) (Y : Mat n k) : ℝ := if R ∈ SR then Φ R Y else 0

/-- Coefficients of the inner field `Y`, for given `σ = √(1−t)` and square roots `Q_l = (b_l − b_{l−1})^{1/2}`. -/
def yG (SR : Set (Mat p k)) (σ : ℝ) (Q : Fin (r + 1) → KM k) (l : Fin (r + 1)) (e : Noise n p k) (R : Mat p k) : Mat n k :=
  match e with
  | Sum.inl q => Matrix.of fun i c => if i = q.1 ∧ l = 0 then σ * (√(p : ℝ))⁻¹ * Rz SR R q.2 c else 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr q) => Matrix.of fun i c => if i = q.1 then Q l q.2 c else 0

/-- Coefficients of the outer field. -/
def gG (SR : Set (Mat p k)) (Q : Fin (r + 1) → KM k) (l : Fin (r + 1)) (e : Noise n p k) (R : Mat p k) : ℝ :=
  match e with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl q) => √((n : ℝ) / p) * ∑ c, Q l q.2 c * Rz SR R q.1 c
  | Sum.inr (Sum.inr _) => 0

/-- The square roots of the increments. -/
def rts (a : ℕ → KM k) (l : Fin (r + 1)) : KM k := msq (a l - prevM a l)

section Coef

variable {SR : Set (Mat p k)}

lemma linS_yG (s : State k) (ω : Branch (Noise n p k → ℝ) r) (R : Mat p k) :
    linS (fun l e => yG SR √(1 - s.1) (rts s.2.2) l e R) ω = Yst s ω (Rz SR R) := by
  ext i c
  simp only [linS, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type, yG, Yst, hF,
    Matrix.add_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.of_apply,
    Finset.sum_add_distrib, Fintype.sum_prod_type, mul_ite]
  congr 1
  · rw [Finset.sum_eq_single 0 (fun l _ hl => by simp [hl]) (by simp),
      Finset.sum_eq_single i (fun i' _ hi => by simp [Ne.symm hi]) (by simp)]
    simp only [and_self, ite_true, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Xc (ω 0)) i j = (√(p : ℝ))⁻¹ * ω 0 (Sum.inl (i, j)) := rfl
    rw [this]; ring
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single i (fun i' _ hi => by simp [Ne.symm hi]) (by simp)]
    simp only [ite_true, Matrix.mul_apply]
    rfl

lemma linS_gG (a : ℕ → KM k) (ω : Branch (Noise n p k → ℝ) r) (R : Mat p k) :
    linS (fun l e => gG (n := n) SR (rts a) l e R) ω = √((n : ℝ) / p) * trace ((gF a ω)ᵀ * Rz SR R) := by
  rw [← frob_eq_trace]
  simp only [linS, smul_eq_mul, Fintype.sum_sum_type, gG, mul_zero, Finset.sum_const_zero, zero_add, add_zero, frob, gF,
    Fintype.sum_prod_type, Matrix.sum_apply, Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
  simp only [Finset.sum_comm (s := (univ : Finset (Fin (r + 1))))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [rts, gc, Xof, Matrix.of_apply]; ring

/-- The truncated exponent has the form of `GaussDer.lean`. -/
lemma Hn_eq (S : Sys n p k) (s : State k) :
    S.Hn (r := r) SR s = gH S.lam (Phn SR S.Φ) (yG SR √(1 - s.1) (rts s.2.2)) (gG SR (rts s.2.1)) := by
  funext ω R
  rw [gH, linS_yG, linS_gG]
  by_cases hR : R ∈ SR
  · simp only [Sys.Hn, Sys.H, hR, ite_true, Phn, Rz]
  · simp only [Sys.Hn, hR, ite_false, Phn, Rz]; simp

lemma yG_sub (σ σ' : ℝ) (Q Q' : Fin (r + 1) → KM k) (l : Fin (r + 1)) (e : Noise n p k) (R : Mat p k) :
    yG SR σ Q l e R - yG SR σ' Q' l e R = yG SR (σ - σ') (fun l => Q l - Q' l) l e R := by
  rcases e with q | q | q <;> ext i c <;> simp only [yG, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply, sub_zero]
  · split_ifs <;> ring
  · split_ifs <;> simp

lemma gG_sub (Q Q' : Fin (r + 1) → KM k) (l : Fin (r + 1)) (e : Noise n p k) (R : Mat p k) :
    gG SR Q l e R - gG SR Q' l e R = gG SR (fun l => Q l - Q' l) l e R := by
  rcases e with q | q | q <;> simp only [gG, sub_zero]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by rw [Matrix.sub_apply]; ring

lemma yG_le (hp : 0 < p) {C c σ : ℝ} (hC : 0 ≤ C) (hR : ∀ R, ‖Rz SR R‖ ≤ C) (hc : 0 ≤ c) (hσ : |σ| ≤ c)
    {Q : Fin (r + 1) → KM k} (hQ : ∀ l, ‖Q l‖ ≤ c) (l : Fin (r + 1)) (e : Noise n p k) (R : Mat p k) :
    ‖yG SR σ Q l e R‖ ≤ c * (C + 1 + √((n : ℝ) / p) * k * C) := by
  have h0 : 0 ≤ √((n : ℝ) / p) * k * C := by positivity
  have hp1 : (√(p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hp))
  have hb : 0 ≤ c * (C + 1 + √((n : ℝ) / p) * k * C) := by positivity
  refine (Matrix.norm_le_iff hb).2 fun i a => ?_
  rcases e with q | q | q <;> simp only [yG, Matrix.of_apply, Matrix.zero_apply, norm_zero]
  · split_ifs
    · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (√(p : ℝ))⁻¹)]
      have h1 := (Matrix.norm_apply_le_norm (Rz SR R) (i := q.2) (j := a)).trans (hR R)
      calc |σ| * (√(p : ℝ))⁻¹ * ‖Rz SR R q.2 a‖ ≤ c * 1 * C := by gcongr
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hc
    · simpa using hb
  · exact hb
  · split_ifs
    · refine ((Matrix.norm_apply_le_norm (Q l)).trans (hQ l)).trans ?_
      nlinarith
    · simpa using hb

lemma gG_le {C c : ℝ} (hC : 0 ≤ C) (hR : ∀ R, ‖Rz SR R‖ ≤ C) (hc : 0 ≤ c)
    {Q : Fin (r + 1) → KM k} (hQ : ∀ l, ‖Q l‖ ≤ c) (l : Fin (r + 1)) (e : Noise n p k) (R : Mat p k) :
    ‖gG SR Q l e R‖ ≤ c * (C + 1 + √((n : ℝ) / p) * k * C) := by
  have hb : 0 ≤ c * (C + 1 + √((n : ℝ) / p) * k * C) := by positivity
  rcases e with q | q | q <;> simp only [gG, norm_zero]
  · exact hb
  · rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : ‖∑ a, Q l q.2 a * Rz SR R q.1 a‖ ≤ k * (c * C) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ a, ‖Q l q.2 a * Rz SR R q.1 a‖ ≤ ∑ _a : Fin k, c * C := Finset.sum_le_sum fun a _ => by
            rw [norm_mul]
            exact mul_le_mul ((Matrix.norm_apply_le_norm (Q l)).trans (hQ l))
              ((Matrix.norm_apply_le_norm (Rz SR R)).trans (hR R)) (norm_nonneg _) hc
        _ = _ := by simp
    calc √((n : ℝ) / p) * ‖∑ a, Q l q.2 a * Rz SR R q.1 a‖ ≤ √((n : ℝ) / p) * (k * (c * C)) := by gcongr
      _ = c * (√((n : ℝ) / p) * k * C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc
  · exact hb

lemma measurable_Rz (hS : MeasurableSet SR) : Measurable (Rz SR) := Measurable.ite hS measurable_id measurable_const

lemma yG_meas (hS : MeasurableSet SR) (σ : ℝ) (Q : Fin (r + 1) → KM k) (l : Fin (r + 1)) (e : Noise n p k) :
    Measurable (yG SR σ Q l e) := by
  refine measurable_mat fun i a => ?_
  rcases e with q | q | q <;> simp only [yG, Matrix.of_apply, Matrix.zero_apply]
  · split_ifs
    · exact ((measurable_pi_apply a).comp ((measurable_pi_apply q.2).comp (measurable_Rz hS))).const_mul _
    · exact measurable_const
  · exact measurable_const
  · exact measurable_const

lemma gG_meas (hS : MeasurableSet SR) (Q : Fin (r + 1) → KM k) (l : Fin (r + 1)) (e : Noise n p k) :
    Measurable (gG SR Q l e) := by
  rcases e with q | q | q
  · exact measurable_const
  · exact (Finset.measurable_fun_sum _ fun a _ =>
      ((measurable_pi_apply a).comp ((measurable_pi_apply q.1).comp (measurable_Rz hS))).const_mul _).const_mul _
  · exact measurable_const

end Coef

lemma norm_fderiv2_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Y : V) :
    ‖fderiv ℝ (fderiv ℝ fun _ : V => (0 : ℝ)) Y‖ = 0 := by
  have e : fderiv ℝ (fun _ : V => (0 : ℝ)) = fun _ => 0 := by funext Z; simp
  have e2 : fderiv ℝ (fun _ : V => (0 : V →L[ℝ] ℝ)) Y = 0 := by simp
  rw [e, e2]; exact ContinuousLinearMap.opNorm_zero

/-- The truncated landscape is admissible. -/
lemma Sys.Good.PhiOK {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) :
    ∃ C₀ C₁ C₂, PhiOK (Phn SR S.Φ) C₀ C₁ C₂ := by
  classical
  obtain ⟨C, hC⟩ := h.land.bdd
  obtain ⟨C0, hC0⟩ := h.land.bdd0
  have hm : MeasurableSet SR := h.outer.cpt.isClosed.measurableSet
  have hz : ∀ R ∉ SR, Phn SR S.Φ R = fun _ => 0 := fun R hR => by funext Y; simp only [Phn, hR, ite_false]
  have hz' : ∀ R ∈ SR, Phn SR S.Φ R = S.Φ R := fun R hR => by funext Y; simp only [Phn, hR, ite_true]
  refine ⟨max C0 0, max C 0, max C 0, ⟨?_, fun R => ?_, fun R => ?_, le_max_right _ _, le_max_right _ _, fun R Y => ?_,
    fun R Y => ?_⟩⟩
  · exact Measurable.ite (hm.preimage measurable_fst) h.land.meas measurable_const
  · by_cases hR : R ∈ SR
    · rw [hz' R hR]; exact h.land.smooth R hR
    · rw [hz R hR]; exact contDiff_const
  · by_cases hR : R ∈ SR
    · rw [hz' R hR]; exact (hC0 R hR).trans (le_max_left _ _)
    · rw [hz R hR, abs_zero]; exact le_max_right _ _
  · by_cases hR : R ∈ SR
    · rw [hz' R hR, ← norm_iteratedFDeriv_one]; exact ((hC R hR Y).1).trans (le_max_left _ _)
    · rw [hz R hR]; simp
  · by_cases hR : R ∈ SR
    · rw [hz' R hR, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact ((hC R hR Y).2).trans (le_max_left _ _)
    · rw [hz R hR]; exact (norm_fderiv2_zero Y).le.trans (le_max_right _ _)

/-! ### Contractions -/

section Contract

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma clm_eq_frob (f : Mat n k →L[ℝ] ℝ) (M : Mat n k) : f M = frob (Matrix.of fun i a => f (Matrix.single i a 1)) M := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, frob, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  have : Matrix.single i a (M i a) = M i a • Matrix.single i a (1 : ℝ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- The first-order observables are contractions with the truncated gradient. -/
lemma gO_eq (s : State k) (w : Mat p k → Mat n k) (c : Mat p k → ℝ) (x : Rep n p k r) :
    gO (Phn SR S.Φ) (yG SR √(1 - s.1) (rts s.2.2)) w c x = frob (S.Gn SR s x) (w x.2) + c x.2 := by
  classical
  rw [gO, linS_yG]
  congr 1
  by_cases hx : x.2 ∈ SR
  · have e : Phn SR S.Φ x.2 = S.Φ x.2 := by funext Y; simp only [Phn, hx, ite_true]
    rw [e]
    simp only [Sys.Gn, hx, ite_true, Rz]
    exact clm_eq_frob _ _
  · have e : Phn SR S.Φ x.2 = fun _ => 0 := by funext Y; simp only [Phn, hx, ite_false]
    rw [e]
    simp only [Sys.Gn, hx, ite_false]
    simp [frob]

/-- Contraction of the first-order observables over the coordinates of one mark. -/
lemma sum_gO (hp : 0 < p) (hn : 0 < n) (s : State k) (σ σ' : ℝ) (Qa Qa' Qb Qb' : Fin (r + 1) → KM k) (l : Fin (r + 1))
    (x x' : Rep n p k r) :
    ∑ e, (frob (S.Gn SR s x) (yG SR σ' Qb' l e x.2) + gG SR Qa' l e x.2) *
        (frob (S.Gn SR s x') (yG SR σ Qb l e x'.2) + gG SR Qa l e x'.2) =
      n * ((if l = 0 then σ' * σ * frob (S.GLn SR s x x') (GRn SR x x') else 0) +
        frob ((Qa' l)ᵀ * Qa l) (GRn SR x x') + frob ((Qb' l)ᵀ * Qb l) (S.GLn SR s x x')) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set G := S.Gn SR s x
  set G' := S.Gn SR s x'
  have hRn : ∀ x : Rep n p k r, Rn SR x = Rz SR x.2 := fun x => rfl
  set R := Rz SR x.2
  set R' := Rz SR x'.2
  have h1 : ∀ (G : Mat n k) (σ : ℝ) (Q : Fin (r + 1) → KM k) (R : Mat p k) (q : Fin n × Fin p),
      frob G (yG SR σ Q l (Sum.inl q) R) = if l = 0 then σ * (√(p : ℝ))⁻¹ * (G * (Rz SR R)ᵀ) q.1 q.2 else 0 := by
    intro G σ Q R q
    simp only [frob, yG, Matrix.of_apply]
    rw [Finset.sum_eq_single q.1 (fun i _ hi => by simp [hi]) (by simp)]
    by_cases hl : l = 0
    · simp only [hl, and_self, ite_true, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    · simp [hl]
  have h2 : ∀ (G : Mat n k) (σ : ℝ) (Q : Fin (r + 1) → KM k) (R : Mat p k) (q : Fin n × Fin k),
      frob G (yG SR σ Q l (Sum.inr (Sum.inr q)) R) = (G * (Q l)ᵀ) q.1 q.2 := by
    intro G σ Q R q
    simp only [frob, yG, Matrix.of_apply]
    rw [Finset.sum_eq_single q.1 (fun i _ hi => by simp [hi]) (by simp)]
    simp [Matrix.mul_apply]
  have h3 : ∀ (Q : Fin (r + 1) → KM k) (R : Mat p k) (q : Fin p × Fin k),
      gG (n := n) SR Q l (Sum.inr (Sum.inl q)) R = √((n : ℝ) / p) * (Rz SR R * (Q l)ᵀ) q.1 q.2 := by
    intro Q R q
    simp only [gG, Matrix.mul_apply, Matrix.transpose_apply]
    congr 1
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have h4 : ∀ (G : Mat n k) (σ : ℝ) (Q : Fin (r + 1) → KM k) (R : Mat p k) (q : Fin p × Fin k),
      frob G (yG SR σ Q l (Sum.inr (Sum.inl q)) R) = 0 := by
    intro G σ Q R q; simp [frob, yG]
  have h5 : ∀ (Q : Fin (r + 1) → KM k) (R : Mat p k) q, gG (n := n) SR Q l (Sum.inl q) R = 0 := fun _ _ _ => rfl
  have h6 : ∀ (Q : Fin (r + 1) → KM k) (R : Mat p k) q, gG (n := n) SR Q l (Sum.inr (Sum.inr q)) R = 0 :=
    fun _ _ _ => rfl
  simp only [Fintype.sum_sum_type, h1, h2, h3, h4, h5, h6, add_zero, zero_add]
  have e1 : ∑ q : Fin n × Fin p, (if l = 0 then σ' * (√(p : ℝ))⁻¹ * (G * Rᵀ) q.1 q.2 else 0) *
      (if l = 0 then σ * (√(p : ℝ))⁻¹ * (G' * R'ᵀ) q.1 q.2 else 0) =
      n * (if l = 0 then σ' * σ * frob (S.GLn SR s x x') (GRn SR x x') else 0) := by
    split_ifs
    · have e : frob (S.GLn SR s x x') (GRn SR x x') = (n : ℝ)⁻¹ * ((p : ℝ)⁻¹ * frob (G * Rᵀ) (G' * R'ᵀ)) := by
        rw [Sys.GLn, GRn, cg, cg, frob_smul_left, frob_smul_right, frob_gram_swap]
        rfl
      rw [e, frob_eq_sum_prod, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hs : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hp'.le]
      calc _ = σ' * σ * ((√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹) * ((G * Rᵀ) q.1 q.2 * (G' * R'ᵀ) q.1 q.2) := by ring
        _ = _ := by rw [hs]; field_simp
    · simp
  have e2 : ∑ q : Fin p × Fin k, √((n : ℝ) / p) * (R * (Qa' l)ᵀ) q.1 q.2 * (√((n : ℝ) / p) * (R' * (Qa l)ᵀ) q.1 q.2) =
      n * frob ((Qa' l)ᵀ * Qa l) (GRn SR x x') := by
    have e : frob ((Qa' l)ᵀ * Qa l) (GRn SR x x') = (p : ℝ)⁻¹ * frob (R * (Qa' l)ᵀ) (R' * (Qa l)ᵀ) := by
      rw [GRn, cg, frob_smul_right, frob_comm, frob_gram_swap]; rfl
    have hs : √((n : ℝ) / p) * √((n : ℝ) / p) = n / p := Real.mul_self_sqrt (by positivity)
    rw [e, frob_eq_sum_prod, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    calc _ = (√((n : ℝ) / p) * √((n : ℝ) / p)) * ((R * (Qa' l)ᵀ) q.1 q.2 * (R' * (Qa l)ᵀ) q.1 q.2) := by ring
      _ = _ := by rw [hs]; ring
  have e3 : ∑ q : Fin n × Fin k, (G * (Qb' l)ᵀ) q.1 q.2 * (G' * (Qb l)ᵀ) q.1 q.2 =
      n * frob ((Qb' l)ᵀ * Qb l) (S.GLn SR s x x') := by
    rw [Sys.GLn, cg, frob_smul_right, frob_comm, frob_gram_swap, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul,
      frob_eq_sum_prod]
  rw [e1, e2, e3]; ring

/-- The Hessian of the truncated landscape, contracted over the rows: `Σ_i D²Φ_R(Y)[e_i⊗e_a, e_i⊗e_b]`. -/
def Hss (S : Sys n p k) (SR : Set (Mat p k)) (s : State k) (x : Rep n p k r) : KM k :=
  Matrix.of fun a b => ∑ i, fderiv ℝ (fderiv ℝ (Phn SR S.Φ x.2)) (Yst s x.1 (Rz SR x.2)) (Matrix.single i a 1)
    (Matrix.single i b 1)

/-- A matrix with one non-zero row. -/
def rowM (i : Fin n) (v : Fin k → ℝ) : Mat n k := Matrix.of fun i' c => if i' = i then v c else 0

lemma rowM_eq (i : Fin n) (v : Fin k → ℝ) : rowM i v = ∑ a, v a • Matrix.single i a (1 : ℝ) := by
  ext i' c
  simp only [rowM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases h : i' = i
  · subst h; simp
  · simp [h, Ne.symm h]

lemma rowM_bilin (T : Mat n k →L[ℝ] Mat n k →L[ℝ] ℝ) (i : Fin n) (v w : Fin k → ℝ) :
    T (rowM i v) (rowM i w) = ∑ a, ∑ b, v a * w b * T (Matrix.single i a 1) (Matrix.single i b 1) := by
  rw [rowM_eq i v, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, _root_.smul_apply, rowM_eq i w, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]; ring

lemma rowM_bilin_smul (T : Mat n k →L[ℝ] Mat n k →L[ℝ] ℝ) (i : Fin n) (v w : Fin k → ℝ) (c c' : ℝ) :
    T (c • rowM i v) (c' • rowM i w) =
      c * c' * ∑ a, ∑ b, v a * w b * T (Matrix.single i a 1) (Matrix.single i b 1) := by
  rw [← rowM_bilin, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]; ring

lemma sum_contract {J : Type*} [Fintype J] (v w : J → Fin k → ℝ) (T : Fin n → Fin k → Fin k → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, v j a * w j b * T i a b = ∑ a, ∑ b, (∑ j, v j a * w j b) * ∑ i, T i a b := by
  simp only [Finset.sum_mul_sum]
  calc _ = ∑ i, ∑ a, ∑ j, ∑ b, v j a * w j b * T i a b := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, v j a * w j b * T i a b := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, v j a * w j b * T i a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, v j a * w j b * T i a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- Contraction of the second-order observables over the coordinates of one mark. -/
lemma sum_gO2 (hp : 0 < p) (s : State k) (σ' : ℝ) (Qb' : Fin (r + 1) → KM k) (l : Fin (r + 1)) (x : Rep n p k r) :
    ∑ e, gO2 (Phn SR S.Φ) (yG SR √(1 - s.1) (rts s.2.2)) (yG SR √(1 - s.1) (rts s.2.2) l e) (yG SR σ' Qb' l e) x =
      (if l = 0 then σ' * √(1 - s.1) * frob (GRn SR x x) (Hss S SR s x) else 0) +
        frob ((rts s.2.2 l)ᵀ * Qb' l) (Hss S SR s x) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  simp only [gO2, linS_yG, Hss]
  set T := fderiv ℝ (fderiv ℝ (Phn SR S.Φ x.2)) (Yst s x.1 (Rz SR x.2))
  set R := Rz SR x.2
  have h1 : ∀ (σ : ℝ) (Q : Fin (r + 1) → KM k) (q : Fin n × Fin p), yG SR σ Q l (Sum.inl q) x.2 =
      (if l = 0 then σ * (√(p : ℝ))⁻¹ else 0) • rowM q.1 (R q.2) := fun σ Q q => by
    ext i c
    simp only [yG, rowM, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hl : l = 0 <;> by_cases hi : i = q.1 <;> simp [hl, hi, R]
  have h2 : ∀ (σ : ℝ) (Q : Fin (r + 1) → KM k) (q : Fin n × Fin k), yG SR σ Q l (Sum.inr (Sum.inr q)) x.2 =
      rowM q.1 (Q l q.2) := fun σ Q q => rfl
  have h3 : ∀ (σ : ℝ) (Q : Fin (r + 1) → KM k) (q : Fin p × Fin k), yG (n := n) SR σ Q l (Sum.inr (Sum.inl q)) x.2 = 0 :=
    fun σ Q q => rfl
  have hs : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hp'.le]
  have e1 : ∑ q : Fin n × Fin p, T (yG SR √(1 - s.1) (rts s.2.2) l (Sum.inl q) x.2) (yG SR σ' Qb' l (Sum.inl q) x.2) =
      if l = 0 then σ' * √(1 - s.1) * frob (GRn SR x x) (Matrix.of fun a b => ∑ i, T (Matrix.single i a 1)
        (Matrix.single i b 1)) else 0 := by
    simp only [h1, rowM_bilin_smul]
    rw [← Finset.mul_sum, Fintype.sum_prod_type, sum_contract (fun j => R j) (fun j => R j)
      fun i a b => T (Matrix.single i a 1) (Matrix.single i b 1)]
    split_ifs
    · have e3 : ∀ a b, GRn SR x x a b = (p : ℝ)⁻¹ * ∑ j, R j a * R j b := fun a b => by
        rw [GRn, cg_apply]; rfl
      simp only [frob, e3, Matrix.of_apply, mul_assoc]
      simp only [← Finset.mul_sum]
      rw [← hs]; ring
    · simp
  have e2 : ∑ q : Fin n × Fin k, T (yG SR √(1 - s.1) (rts s.2.2) l (Sum.inr (Sum.inr q)) x.2)
      (yG SR σ' Qb' l (Sum.inr (Sum.inr q)) x.2) = frob ((rts s.2.2 l)ᵀ * Qb' l) (Matrix.of fun a b =>
        ∑ i, T (Matrix.single i a 1) (Matrix.single i b 1)) := by
    simp only [h2, rowM_bilin]
    rw [Fintype.sum_prod_type, sum_contract (fun j => rts s.2.2 l j) (fun j => Qb' l j)
      fun i a b => T (Matrix.single i a 1) (Matrix.single i b 1)]
    rfl
  have e3 : ∑ q : Fin p × Fin k, T (yG SR √(1 - s.1) (rts s.2.2) l (Sum.inr (Sum.inl q)) x.2)
      (yG SR σ' Qb' l (Sum.inr (Sum.inl q)) x.2) = 0 := by simp only [h3, map_zero, Finset.sum_const_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) e1 ((congrArg₂ (· + ·) e3 e2).trans (zero_add _))

/-- The contracted Hessian is symmetric. -/
lemma Hss_symm (hΦ : ∀ R, ContDiff ℝ 2 (Phn SR S.Φ R)) (s : State k) (x : Rep n p k r) : (Hss S SR s x)ᵀ = Hss S SR s x := by
  ext a b
  simp only [Hss, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ((hΦ x.2).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

end Contract

/-! ### The derivative -/

/-- A real function that is differentiable at `t₀` is Lipschitz at `t₀`. -/
lemma ev_lip {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → W} {f' : W} {t₀ c : ℝ} (h : HasDerivAt f f' t₀)
    (hc : ‖f'‖ < c) : ∀ᶠ t in 𝓝 t₀, ‖f t - f t₀‖ ≤ |t - t₀| * c := by
  have h1 := ((hasDerivAt_iff_tendsto_slope.1 h).norm.eventually (gt_mem_nhds hc))
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with t ht
  by_cases h0 : t = t₀
  · subst h0; simp
  · have h2 := ht h0
    have h3 : 0 < |t - t₀| := abs_pos.2 (sub_ne_zero.2 h0)
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_lt_iff₀ h3] at h2
    exact h2.le

/-- A curve of states through `s t₀`, with velocity `(τ', A, B)`, along which the increments of `a` and `b` are positive
definite at `t₀` and `ḃ_r = τ̇ Q_R`. The number `σ'` is the derivative of `√(1−τ)`. -/
structure Curve (r : ℕ) (QR : KM k) (s : ℝ → State k) (t₀ τ' σ' : ℝ) (A B : ℕ → KM k) : Prop where
  state : ∀ᶠ t in 𝓝 t₀, IsState r (s t)
  dσ : HasDerivAt (fun t => √(1 - (s t).1)) σ' t₀
  hσ : 2 * (σ' * √(1 - (s t₀).1)) = -τ'
  da : ∀ l ≤ r, HasDerivAt (fun t => (s t).2.1 l) (A l) t₀
  db : ∀ l ≤ r, HasDerivAt (fun t => (s t).2.2 l) (B l) t₀
  pa : ∀ l ≤ r, ((s t₀).2.1 l - prevM (s t₀).2.1 l).PosDef
  pb : ∀ l ≤ r, ((s t₀).2.2 l - prevM (s t₀).2.2 l).PosDef
  last : B r = τ' • QR

lemma hasDerivAt_prevM {a : ℝ → ℕ → KM k} {A : ℕ → KM k} {t₀ : ℝ} {l : ℕ}
    (h : ∀ i ≤ l, HasDerivAt (fun t => a t i) (A i) t₀) :
    HasDerivAt (fun t => a t l - prevM (a t) l) (A l - prevM A l) t₀ := by
  refine (h l le_rfl).sub ?_
  rcases l with _ | l
  · have e : (fun t => prevM (a t) 0) = fun _ => 0 := funext fun t => rfl
    have e' : prevM A 0 = 0 := rfl
    rw [e, e']; exact hasDerivAt_const t₀ (0 : KM k)
  · exact h l (by omega)

/-- The square roots of the increments along a curve. -/
lemma rts_hasDerivAt {a : ℝ → ℕ → KM k} {A : ℕ → KM k} {t₀ : ℝ} (h : ∀ l ≤ r, HasDerivAt (fun t => a t l) (A l) t₀)
    (hm : ∀ᶠ t in 𝓝 t₀, MonoT r (a t)) (hpd : ∀ l ≤ r, (a t₀ l - prevM (a t₀) l).PosDef) :
    ∃ Q' : Fin (r + 1) → KM k, (∀ l, HasDerivAt (fun t => rts (a t) l) (Q' l) t₀) ∧
      ∀ (l : Fin (r + 1)) (G : KM k), Gᵀ = G → frob ((Q' l)ᵀ * rts (a t₀) l) G = 1 / 2 * frob (A l - prevM A l) G ∧
        frob ((rts (a t₀) l)ᵀ * Q' l) G = 1 / 2 * frob (A l - prevM A l) G := by
  have hl : ∀ l : Fin (r + 1), (l : ℕ) ≤ r := fun l => by have := l.2; omega
  have key : ∀ l : Fin (r + 1), ∃ S' : KM k, HasDerivAt (fun t => rts (a t) l) S' t₀ ∧ S'ᵀ = S' ∧
      S' * rts (a t₀) l + rts (a t₀) l * S' = A l - prevM A l := fun l =>
    msq_hasDerivAt (hasDerivAt_prevM fun i hi => h i (hi.trans (hl l))) (hm.mono fun t ht => ht.incr_psd (hl l))
      (hpd l (hl l))
  choose Q' h1 h2 h3 using key
  refine ⟨Q', h1, fun l G hG => ?_⟩
  have h4 : frob ((Q' l)ᵀ * rts (a t₀) l) G = _ := frob_half (msq_transpose _) (h2 l) (h3 l) hG
  refine ⟨h4, ?_⟩
  rw [← h4, ← frob_transpose _ G, hG, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `Σ_{l ≤ i} (A_l − A_{l−1}) = A_i`. -/
lemma sum_incr (A : ℕ → KM k) (G : KM k) {i : ℕ} (hi : i ≤ r) :
    ∑ l ∈ univ.filter (fun l : Fin (r + 1) => (l : ℕ) ≤ i), frob (A l - prevM A l) G = frob (A i) G := by
  have h1 : ∀ i, ∑ l ∈ range (i + 1), frob (A l - prevM A l) G = frob (A i) G := fun i => by
    induction i with
    | zero => simp [prevM]
    | succ i ih => rw [Finset.sum_range_succ, ih, ← frob_add_left]; simp [prevM]
  rw [← h1 i]
  refine Finset.sum_bij (fun l _ => (l : ℕ)) (fun l hl => ?_) (fun a _ b _ h => Fin.ext h) (fun l hl => ?_) fun _ _ => rfl
  · have := (Finset.mem_filter.1 hl).2; exact Finset.mem_range.2 (by omega)
  · have := Finset.mem_range.1 hl
    exact ⟨⟨l, by omega⟩, Finset.mem_filter.2 ⟨mem_univ _, by simp only; omega⟩, rfl⟩

section Value

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma yG_deriv {σ : ℝ → ℝ} {Q : ℝ → Fin (r + 1) → KM k} {σ' t₀ : ℝ} {Q' : Fin (r + 1) → KM k}
    (h1 : HasDerivAt σ σ' t₀) (h2 : ∀ l, HasDerivAt (fun t => Q t l) (Q' l) t₀) (l : Fin (r + 1)) (e : Noise n p k)
    (R : Mat p k) : HasDerivAt (fun t => yG SR (σ t) (Q t) l e R) (yG SR σ' Q' l e R) t₀ := by
  refine hasDerivAt_mat fun i c => ?_
  rcases e with q | q | q <;> simp only [yG, Matrix.of_apply, Matrix.zero_apply]
  · split_ifs
    · exact (h1.mul_const _).mul_const _
    · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · split_ifs
    · exact hasDerivAt_entry (h2 l) _ _
    · exact hasDerivAt_const _ _

lemma gG_deriv {Q : ℝ → Fin (r + 1) → KM k} {t₀ : ℝ} {Q' : Fin (r + 1) → KM k}
    (h2 : ∀ l, HasDerivAt (fun t => Q t l) (Q' l) t₀) (l : Fin (r + 1)) (e : Noise n p k)
    (R : Mat p k) : HasDerivAt (fun t => gG SR (Q t) l e R) (gG SR Q' l e R) t₀ := by
  rcases e with q | q | q <;> simp only [gG]
  · exact hasDerivAt_const _ _
  · exact (HasDerivAt.fun_sum fun c _ => (hasDerivAt_entry (h2 l) _ _).mul_const _).const_mul _
  · exact hasDerivAt_const _ _

/-- `Ẽ⟨·⟩` is linear on bounded observables. -/
lemma HOK.tlt_av_sum {M T : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace T] {P : ℕ → Measure M} {H : Branch M r → T → ℝ} {K C₀ : ℝ} {π₀ : Measure T} [IsFiniteMeasure π₀]
    (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {ι : Type*} (I : Finset ι) {f : ι → Branch M r × T → ℝ} {C : ι → ℝ}
    (hf : ∀ i ∈ I, OB (C i) (f i)) :
    tlt P (lfE π₀ H) (av π₀ H fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, tlt P (lfE π₀ H) (av π₀ H (f i)) := by
  rw [← h.tlt_sum hP hπ₀ I fun i hi => (hf i hi).av h hπ₀]
  congr 1; funext ω
  have : NeZero π₀ := ⟨hπ₀⟩
  have := isProbabilityMeasure_tilted (h.int (π₀ := π₀) ω)
  exact integral_finsetSum _ fun i hi =>
    OB.integrable (C := C i) ⟨(hf i hi).1.comp measurable_prodMk_left, fun R => (hf i hi).2 _⟩ _

lemma GRn_transpose (x y : Rep n p k r) : (GRn SR x y)ᵀ = GRn SR y x := by
  simp only [GRn, cg, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma Sys.GLn_transpose (s : State k) (x y : Rep n p k r) : (S.GLn SR s x y)ᵀ = S.GLn SR s y x := by
  simp only [Sys.GLn, cg, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma Sys.Good.rho_symm (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) {l : ℕ} (hl : l ≤ r) :
    (S.rho r s l)ᵀ = S.rho r s l := by
  have := h.prob
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs
  obtain ⟨D, hD⟩ := h.GRn_PB (r := r)
  ext a b
  rw [Matrix.transpose_apply, h.rho_n, h.rho_n, ← hH.lev_swap (expMom_mkL n p k) h.outer.nz hl (hD a b)]
  congr 1; funext x y
  rw [← GRn_transpose x y, Matrix.transpose_apply]

lemma Sys.Good.ell_symm (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) {l : ℕ} (hl : l ≤ r) :
    (S.ell r s l)ᵀ = S.ell r s l := by
  have := h.prob
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs
  obtain ⟨D, hD⟩ := h.GLn_PB (r := r)
  ext a b
  rw [Matrix.transpose_apply, h.ell_n, h.ell_n, ← hH.lev_swap (expMom_mkL n p k) h.outer.nz hl (hD s a b)]
  congr 1; funext x y
  rw [← S.GLn_transpose s x y, Matrix.transpose_apply]

/-- `Σ_l Σ_{i ≥ l} X l i = Σ_i Σ_{l ≤ i} X l i`. -/
lemma sum_levels (X : Fin (r + 1) → ℕ → ℝ) :
    ∑ l : Fin (r + 1), ∑ i ∈ Icc (l : ℕ) r, X l i = ∑ i ∈ range (r + 1), ∑ l ∈ univ.filter (fun l : Fin (r + 1) => (l : ℕ) ≤ i), X l i := by
  refine Finset.sum_comm' (s := univ) (t := fun l : Fin (r + 1) => Icc (l : ℕ) r) (t' := range (r + 1))
    (s' := fun i => univ.filter fun l : Fin (r + 1) => (l : ℕ) ≤ i) fun l i => ?_
  simp only [mem_univ, true_and, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
  omega

/-- The two-replica terms at depth `l`, averaged at level `i`. -/
lemma Sys.Good.lev_contract (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) {i : ℕ} (hi : i ≤ r)
    (c : ℝ) (P Q : KM k) :
    Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR s) i (fun x y => c * frob (S.GLn SR s x y) (GRn SR x y) +
      frob P (GRn SR x y) + frob Q (S.GLn SR s x y)) =
      c * (S.lev r s i fun x y => frob (S.ovLL s x y) (ovRR x y)) + frob P (S.rho r s i) + frob Q (S.ell r s i) := by
  have := h.prob
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs
  obtain ⟨C, hC⟩ := h.GLn_PB (r := r)
  obtain ⟨D, hD⟩ := h.GRn_PB (r := r)
  have hP := expMom_mkL n p k
  have h1 := PB.frob (hC s) hD
  have hcst : ∀ Q : KM k, ∀ i j, PB (∑ i, ∑ j, |Q i j|) fun _ _ : Rep n p k r => Q i j := fun Q i j =>
    ⟨measurable_const, fun _ _ => (Finset.single_le_sum (f := fun j => |Q i j|) (fun _ _ => abs_nonneg _)
      (mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |Q i j|) (fun _ _ => Finset.sum_nonneg
        fun _ _ => abs_nonneg _) (mem_univ i))⟩
  have h2 := PB.frob (F := fun _ _ => P) (hcst P) hD
  have h3 := PB.frob (F := fun _ _ => Q) (hcst Q) (hC s)
  rw [hH.lev_add hP h.outer.nz hi ((h1.const_mul c).add h2) h3, hH.lev_add hP h.outer.nz hi (h1.const_mul c) h2,
    hH.lev_const_mul hP h.outer.nz hi h1, h.lev_n s i (F' := fun x y => frob (S.GLn SR s x y) (GRn SR x y))
      fun x y hx hy => by rw [GRn_eq hx hy, S.GLn_eq s hx hy]]
  simp only [frob_comm P, frob_comm Q]
  rw [hH.lev_frob_const hP h.outer.nz hi hD, hH.lev_frob_const hP h.outer.nz hi (hC s), ← h.rho_eq, ← h.ell_eq]

/-- The one-replica terms: they reduce to `(n/2)⟨A_r, Q_R⟩`, whatever the replica. -/
lemma Sys.Good.diag_contract (h : S.Good QL QR SR) {s : State k} {τ' σ' : ℝ} {A B : ℕ → KM k}
    {Qa' Qb' : Fin (r + 1) → KM k} (hσ : 2 * (σ' * √(1 - s.1)) = -τ') (hB : B r = τ' • QR)
    (hQa : ∀ (l : Fin (r + 1)) (G : KM k), Gᵀ = G → frob ((Qa' l)ᵀ * rts s.2.1 l) G = 1 / 2 * frob (A l - prevM A l) G ∧
        frob ((rts s.2.1 l)ᵀ * Qa' l) G = 1 / 2 * frob (A l - prevM A l) G)
    (hQb : ∀ (l : Fin (r + 1)) (G : KM k), Gᵀ = G → frob ((Qb' l)ᵀ * rts s.2.2 l) G = 1 / 2 * frob (B l - prevM B l) G ∧
        frob ((rts s.2.2 l)ᵀ * Qb' l) G = 1 / 2 * frob (B l - prevM B l) G)
    (hΦ : ∀ R, ContDiff ℝ 2 (Phn SR S.Φ R)) (x : Rep n p k r) (hx : x.2 ∈ SR) :
    ∑ l, ∑ e, (gO2 (Phn SR S.Φ) (yG SR √(1 - s.1) (rts s.2.2)) (yG SR √(1 - s.1) (rts s.2.2) l e) (yG SR σ' Qb' l e) x +
      gO (Phn SR S.Φ) (yG SR √(1 - s.1) (rts s.2.2)) (yG SR σ' Qb' l e) (gG SR Qa' l e) x *
        (-S.lam * gO (Phn SR S.Φ) (yG SR √(1 - s.1) (rts s.2.2)) (yG SR √(1 - s.1) (rts s.2.2) l e)
          (gG SR (rts s.2.1) l e) x)) = -S.lam * (n / 2 * frob (A r) QR) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast h.hp
  have hGR : GRn SR x x = QR := by
    rw [← GRn_eq hx hx, ovRR, cg, show x.2ᵀ * x.2 = (p : ℝ) • QR from h.outer.shell _ hx, smul_smul,
      inv_mul_cancel₀ hp'.ne', one_smul]
  have hall : univ.filter (fun l : Fin (r + 1) => (l : ℕ) ≤ r) = univ :=
    Finset.filter_true_of_mem fun l _ => by have := l.2; omega
  have tel : ∀ (A : ℕ → KM k) (G : KM k), ∑ l : Fin (r + 1), frob (A l - prevM A l) G = frob (A r) G := fun A G => by
    have := sum_incr A G (le_refl r); rwa [hall] at this
  have e1 : ∀ l : Fin (r + 1), ∑ e, (gO2 (Phn SR S.Φ) (yG SR √(1 - s.1) (rts s.2.2)) (yG SR √(1 - s.1) (rts s.2.2) l e)
        (yG SR σ' Qb' l e) x +
      gO (Phn SR S.Φ) (yG SR √(1 - s.1) (rts s.2.2)) (yG SR σ' Qb' l e) (gG SR Qa' l e) x *
        (-S.lam * gO (Phn SR S.Φ) (yG SR √(1 - s.1) (rts s.2.2)) (yG SR √(1 - s.1) (rts s.2.2) l e)
          (gG SR (rts s.2.1) l e) x)) =
      ((if l = 0 then σ' * √(1 - s.1) * frob QR (Hss S SR s x) else 0) + 1 / 2 * frob (B l - prevM B l) (Hss S SR s x)) +
      -S.lam * (n * ((if l = 0 then σ' * √(1 - s.1) * frob (S.GLn SR s x x) QR else 0) +
        1 / 2 * frob (A l - prevM A l) QR + 1 / 2 * frob (B l - prevM B l) (S.GLn SR s x x))) := fun l => by
    have a1 := sum_gO2 (S := S) (SR := SR) h.hp s σ' Qb' l x
    have a2 := sum_gO (S := S) (SR := SR) h.hp h.hn s √(1 - s.1) σ' (rts s.2.1) Qa' (rts s.2.2) Qb' l x x
    rw [hGR, (hQb l _ (Hss_symm hΦ s x)).2] at a1
    rw [hGR, (hQa l _ (by rw [← hGR]; exact GRn_transpose x x)).1, (hQb l _ (S.GLn_transpose s x x)).1] at a2
    rw [Finset.sum_add_distrib, a1, ← a2, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [gO_eq, gO_eq]; ring
  simp only [e1]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, tel, hB, Finset.sum_ite_eq', mem_univ, ite_true, frob_smul_left]
  rw [frob_comm (S.GLn SR s x x) QR]
  have hσ2 : σ' * √(1 - s.1) = -(1 / 2) * τ' := by linarith
  rw [hσ2]; ring

/-- The Borel structure of `ℝ^{n×k}`, for the topology of the elementwise norm. -/
instance matBorel : @BorelSpace (Mat n k) (UniformSpace.toTopologicalSpace (self := PseudoMetricSpace.toUniformSpace)) _ :=
  inferInstanceAs (BorelSpace (Fin n → Fin k → ℝ))

instance matSecond : @SecondCountableTopology (Mat n k)
    (UniformSpace.toTopologicalSpace (self := PseudoMetricSpace.toUniformSpace)) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin k → ℝ))

/-- **Derivative of the interpolating free energy along a curve of states.** -/
theorem Sys.Good.hasDerivAt_casc (h : S.Good QL QR SR) {s : ℝ → State k} {t₀ τ' σ' : ℝ} {A B : ℕ → KM k}
    (hc : Curve r QR s t₀ τ' σ' A B) :
    HasDerivAt (fun t => casc (r := r) (mkL n p k) (lfE S.π₀ (S.H (s t))))
      (S.lam ^ 2 * n / 2 * (frob (A r) QR - dl r * ∑ l ∈ range (r + 1), (frob (A l) (S.rho r (s t₀) l) +
        frob (B l) (S.ell r (s t₀) l) - τ' * S.lev r (s t₀) l fun x y => frob (S.ovLL (s t₀) x y) (ovRR x y)))) t₀ := by
  have := h.prob
  have hm : MeasurableSet SR := h.outer.cpt.isClosed.measurableSet
  obtain ⟨C₀, C₁, C₂, hΦ⟩ := h.PhiOK
  obtain ⟨CR, hCR0, hCR⟩ := h.outer.bdd
  have hRz : ∀ R, ‖Rz SR R‖ ≤ CR := fun R => by
    by_cases hR : R ∈ SR
    · simp only [Rz, hR, ite_true]; exact hCR R hR
    · simp only [Rz, hR, ite_false, norm_zero]; exact hCR0
  have hst := hc.state.self_of_nhds
  obtain ⟨Qa', ha1, ha2⟩ := rts_hasDerivAt (r := r) (a := fun t => (s t).2.1) hc.da (hc.state.mono fun t ht => ht.2.1) hc.pa
  obtain ⟨Qb', hb1, hb2⟩ := rts_hasDerivAt (r := r) (a := fun t => (s t).2.2) hc.db (hc.state.mono fun t ht => ht.2.2) hc.pb
  -- a common bound
  set c : ℝ := 1 + |√(1 - (s t₀).1)| + |σ'| + ∑ l : Fin (r + 1), (‖rts (s t₀).2.1 l‖ + ‖Qa' l‖ + ‖rts (s t₀).2.2 l‖ + ‖Qb' l‖)
    with hcdef
  have hterm : ∀ l : Fin (r + 1), ‖rts (s t₀).2.1 l‖ + ‖Qa' l‖ + ‖rts (s t₀).2.2 l‖ + ‖Qb' l‖ ≤
      ∑ l : Fin (r + 1), (‖rts (s t₀).2.1 l‖ + ‖Qa' l‖ + ‖rts (s t₀).2.2 l‖ + ‖Qb' l‖) := fun l =>
    Finset.single_le_sum (f := fun l : Fin (r + 1) => ‖rts (s t₀).2.1 l‖ + ‖Qa' l‖ + ‖rts (s t₀).2.2 l‖ + ‖Qb' l‖)
      (fun _ _ => by positivity) (mem_univ l)
  have hsum0 : 0 ≤ ∑ l : Fin (r + 1), (‖rts (s t₀).2.1 l‖ + ‖Qa' l‖ + ‖rts (s t₀).2.2 l‖ + ‖Qb' l‖) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have p1 := abs_nonneg √(1 - (s t₀).1)
  have p2 := abs_nonneg σ'
  have hc0 : 0 ≤ c := by linarith
  have q1 : |√(1 - (s t₀).1)| < c := by linarith
  have q2 : |σ'| < c := by linarith
  have q3 : ∀ l, ‖rts (s t₀).2.1 l‖ < c ∧ ‖Qa' l‖ < c ∧ ‖rts (s t₀).2.2 l‖ < c ∧ ‖Qb' l‖ < c := fun l => by
    have := hterm l
    have := norm_nonneg (rts (s t₀).2.1 l); have := norm_nonneg (Qa' l)
    have := norm_nonneg (rts (s t₀).2.2 l); have := norm_nonneg (Qb' l)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  set D : ℝ := CR + 1 + √((n : ℝ) / p) * k * CR
  have hB : 0 ≤ c * D := by positivity
  -- bounds near `t₀`
  have b1 : ∀ᶠ t in 𝓝 t₀, |√(1 - (s t).1)| ≤ c :=
    (hc.dσ.continuousAt.abs.eventually (gt_mem_nhds q1)).mono fun t ht => ht.le
  have b2 : ∀ᶠ t in 𝓝 t₀, ∀ l, ‖rts (s t).2.1 l‖ ≤ c := eventually_all.2 fun l =>
    ((ha1 l).continuousAt.norm.eventually (gt_mem_nhds (q3 l).1)).mono fun t ht => ht.le
  have b3 : ∀ᶠ t in 𝓝 t₀, ∀ l, ‖rts (s t).2.2 l‖ ≤ c := eventually_all.2 fun l =>
    ((hb1 l).continuousAt.norm.eventually (gt_mem_nhds (q3 l).2.2.1)).mono fun t ht => ht.le
  have d1 := ev_lip hc.dσ (c := c) (by rwa [Real.norm_eq_abs])
  have d2 : ∀ᶠ t in 𝓝 t₀, ∀ l, ‖rts (s t).2.1 l - rts (s t₀).2.1 l‖ ≤ |t - t₀| * c := eventually_all.2 fun l =>
    ev_lip (ha1 l) (q3 l).2.1
  have d3 : ∀ᶠ t in 𝓝 t₀, ∀ l, ‖rts (s t).2.2 l - rts (s t₀).2.2 l‖ ≤ |t - t₀| * c := eventually_all.2 fun l =>
    ev_lip (hb1 l) (q3 l).2.2.2
  have key := hasDerivAt_gauss (r := r) h.outer.nz hΦ (y := fun t => yG SR √(1 - (s t).1) (rts (s t).2.2))
    (g := fun t => gG SR (rts (s t).2.1)) (y' := yG SR σ' Qb') (g' := gG SR Qa') (B := c * D) (t₀ := t₀) hB S.lam
    (by filter_upwards [b1, b3] with t h1 h3 l e using ⟨yG_meas hm _ _ l e, yG_le h.hp hCR0 hRz hc0 h1 h3 l e⟩)
    (by filter_upwards [b2] with t h2 l e using ⟨gG_meas hm _ l e, gG_le hCR0 hRz hc0 h2 l e⟩)
    (fun l e => ⟨yG_meas hm _ _ l e, yG_le h.hp hCR0 hRz hc0 q2.le (fun l => (q3 l).2.2.2.le) l e⟩)
    (fun l e => ⟨gG_meas hm _ l e, gG_le hCR0 hRz hc0 (fun l => (q3 l).2.1.le) l e⟩)
    (by
      filter_upwards [d1, d3] with t h1 h3 l e R
      rw [yG_sub, ← mul_assoc]
      exact yG_le h.hp hCR0 hRz (by positivity) h1 h3 l e R)
    (by
      filter_upwards [d2] with t h2 l e R
      rw [gG_sub, ← mul_assoc]
      exact gG_le hCR0 hRz (by positivity) h2 l e R)
    (fun l e R => yG_deriv hc.dσ hb1 l e R) (fun l e R => gG_deriv ha1 l e R)
  have hfun : (fun t => casc (r := r) (mkL n p k) (lfE S.π₀ (S.H (s t)))) = fun t =>
      casc (r := r) (fun _ => gaussV (E := Noise n p k) 1) (lfE S.π₀ (gH S.lam (Phn SR S.Φ)
        (yG SR √(1 - (s t).1) (rts (s t).2.2)) (gG SR (rts (s t).2.1)))) := by
    funext t
    rw [lfE_congr (h.Hn_ae (s t)), Hn_eq]
  rw [hfun]
  refine key.congr_deriv ?_
  -- the value
  obtain ⟨K, C, hH⟩ := h.HnOK (r := r) hst.1
  have hP := expMom_mkL n p k
  rw [← Hn_eq]
  have hy₀ : ∀ l e, VB (c * D) (yG (n := n) SR √(1 - (s t₀).1) (rts (s t₀).2.2) l e) := fun l e =>
    ⟨yG_meas hm _ _ l e, yG_le h.hp hCR0 hRz hc0 q1.le (fun l => (q3 l).2.2.1.le) l e⟩
  have hg₀ : ∀ l e, VB (c * D) (gG (n := n) SR (rts (s t₀).2.1) l e) := fun l e =>
    ⟨gG_meas hm _ l e, gG_le hCR0 hRz hc0 (fun l => (q3 l).1.le) l e⟩
  have hy' : ∀ l e, VB (c * D) (yG (n := n) SR σ' Qb' l e) := fun l e =>
    ⟨yG_meas hm _ _ l e, yG_le h.hp hCR0 hRz hc0 q2.le (fun l => (q3 l).2.2.2.le) l e⟩
  have hg' : ∀ l e, VB (c * D) (gG (n := n) SR Qa' l e) := fun l e =>
    ⟨gG_meas hm _ l e, gG_le hCR0 hRz hc0 (fun l => (q3 l).2.1.le) l e⟩
  have oU := fun l e => gO_OB (r := r) hΦ hy₀ (hy' l e) (hg' l e)
  have oV := fun l e => (gO_OB (r := r) hΦ hy₀ (hy₀ l e) (hg₀ l e)).const_mul (-S.lam)
  have oW := fun l e => gO2_OB (r := r) hΦ hy₀ (hy₀ l e) (hy' l e)
  -- one replica
  have s1 : ∑ l : Fin (r + 1), ∑ e, tlt (r := r) (mkL n p k) (lfE S.π₀ (S.Hn SR (s t₀))) (av S.π₀ (S.Hn SR (s t₀)) fun x =>
      gO2 (Phn SR S.Φ) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2)) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2) l e)
        (yG SR σ' Qb' l e) x +
      gO (Phn SR S.Φ) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2)) (yG SR σ' Qb' l e) (gG SR Qa' l e) x *
        (-S.lam * gO (Phn SR S.Φ) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2)) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2) l e)
          (gG SR (rts (s t₀).2.1) l e) x)) = -S.lam * (n / 2 * frob (A r) QR) := by
    have a1 := fun l e => (oW l e).add ((oU l e).mul (oV l e))
    rw [Finset.sum_congr rfl fun l _ => (hH.tlt_av_sum hP h.outer.nz univ fun e _ => a1 l e).symm,
      ← hH.tlt_av_sum hP h.outer.nz univ fun l _ => OB.sum univ fun e _ => a1 l e]
    have a2 : av (r := r) S.π₀ (S.Hn SR (s t₀)) (fun x => ∑ l : Fin (r + 1), ∑ e,
        (gO2 (Phn SR S.Φ) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2)) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2) l e)
          (yG SR σ' Qb' l e) x +
        gO (Phn SR S.Φ) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2)) (yG SR σ' Qb' l e) (gG SR Qa' l e) x *
          (-S.lam * gO (Phn SR S.Φ) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2)) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2) l e)
            (gG SR (rts (s t₀).2.1) l e) x))) =
        av S.π₀ (S.Hn SR (s t₀)) fun _ => -S.lam * (n / 2 * frob (A r) QR) :=
      av_congr (Eventually.of_forall fun _ _ => rfl) (h.outer.ae_mem.mono fun R hR ω =>
        h.diag_contract hc.hσ hc.last ha2 hb2 hΦ.smooth (ω, R) hR)
    rw [a2]
    have a3 : av S.π₀ (S.Hn (r := r) SR (s t₀)) (fun _ => -S.lam * (n / 2 * frob (A r) QR)) =
        fun _ => -S.lam * (n / 2 * frob (A r) QR) := by
      funext ω
      have : NeZero S.π₀ := ⟨h.outer.nz⟩
      have := isProbabilityMeasure_tilted (hH.int (π₀ := S.π₀) ω)
      simp [av]
    rw [a3, hH.tlt_const hP h.outer.nz]
  -- two replicas
  have s2 : ∀ (l : Fin (r + 1)), ∀ i ∈ Icc (l : ℕ) r, ∑ e, Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR (s t₀)) i (fun x x' =>
      gO (Phn SR S.Φ) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2)) (yG SR σ' Qb' l e) (gG SR Qa' l e) x *
        (-S.lam * gO (Phn SR S.Φ) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2)) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2) l e)
          (gG SR (rts (s t₀).2.1) l e) x')) = -S.lam * n * ((if l = 0 then σ' * √(1 - (s t₀).1) *
            S.lev r (s t₀) i fun x y => frob (S.ovLL (s t₀) x y) (ovRR x y) else 0) +
          1 / 2 * frob (A l - prevM A l) (S.rho r (s t₀) i) + 1 / 2 * frob (B l - prevM B l) (S.ell r (s t₀) i)) := by
    intro l i hi
    have hir := (Finset.mem_Icc.1 hi).2
    rw [← hH.lev_sum hP h.outer.nz hir univ fun e _ => (oU l e).pair (oV l e)]
    have a1 := h.lev_contract (r := r) hst.1 hir (if l = 0 then σ' * √(1 - (s t₀).1) else 0) ((Qa' l)ᵀ * rts (s t₀).2.1 l)
      ((Qb' l)ᵀ * rts (s t₀).2.2 l)
    rw [(ha2 l _ (h.rho_symm hst.1 hir)).1, (hb2 l _ (h.ell_symm hst.1 hir)).1, ite_mul, zero_mul] at a1
    rw [← a1]
    obtain ⟨C, hC⟩ := h.GLn_PB (r := r)
    obtain ⟨D, hD⟩ := h.GRn_PB (r := r)
    have hcst : ∀ Q : KM k, ∀ i j, PB (∑ i, ∑ j, |Q i j|) fun _ _ : Rep n p k r => Q i j := fun Q i j =>
      ⟨measurable_const, fun _ _ => (Finset.single_le_sum (f := fun j => |Q i j|) (fun _ _ => abs_nonneg _)
        (mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |Q i j|) (fun _ _ => Finset.sum_nonneg
          fun _ _ => abs_nonneg _) (mem_univ i))⟩
    rw [← hH.lev_const_mul hP h.outer.nz hir ((((PB.frob (hC (s t₀)) hD).const_mul _).add
      (PB.frob (F := fun _ _ => (Qa' l)ᵀ * rts (s t₀).2.1 l) (hcst _) hD)).add
      (PB.frob (F := fun _ _ => (Qb' l)ᵀ * rts (s t₀).2.2 l) (hcst _) (hC (s t₀))))]
    congr 1; funext x x'
    have a2 := sum_gO (S := S) (SR := SR) h.hp h.hn (s t₀) √(1 - (s t₀).1) σ' (rts (s t₀).2.1) Qa' (rts (s t₀).2.2) Qb' l x x'
    rw [ite_mul, zero_mul, mul_assoc, ← a2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [gO_eq, gO_eq]; ring
  simp only [Finset.sum_sub_distrib]
  rw [s1]
  have s3 : ∀ l : Fin (r + 1), ∑ e, dl r * ∑ i ∈ Icc (l : ℕ) r, Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR (s t₀)) i (fun x x' =>
      gO (Phn SR S.Φ) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2)) (yG SR σ' Qb' l e) (gG SR Qa' l e) x *
        (-S.lam * gO (Phn SR S.Φ) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2)) (yG SR √(1 - (s t₀).1) (rts (s t₀).2.2) l e)
          (gG SR (rts (s t₀).2.1) l e) x')) = dl r * ∑ i ∈ Icc (l : ℕ) r, -S.lam * n * ((if l = 0 then
            σ' * √(1 - (s t₀).1) * S.lev r (s t₀) i fun x y => frob (S.ovLL (s t₀) x y) (ovRR x y) else 0) +
          1 / 2 * frob (A l - prevM A l) (S.rho r (s t₀) i) + 1 / 2 * frob (B l - prevM B l) (S.ell r (s t₀) i)) := by
    intro l
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => s2 l i hi)
  rw [Finset.sum_congr rfl fun l _ => s3 l, ← Finset.mul_sum, sum_levels]
  have s4 : ∀ i ∈ range (r + 1), ∑ l ∈ univ.filter (fun l : Fin (r + 1) => (l : ℕ) ≤ i), -S.lam * n * ((if l = 0 then
        σ' * √(1 - (s t₀).1) * S.lev r (s t₀) i fun x y => frob (S.ovLL (s t₀) x y) (ovRR x y) else 0) +
          1 / 2 * frob (A l - prevM A l) (S.rho r (s t₀) i) + 1 / 2 * frob (B l - prevM B l) (S.ell r (s t₀) i)) =
      -S.lam * n / 2 * (frob (A i) (S.rho r (s t₀) i) + frob (B i) (S.ell r (s t₀) i) -
        τ' * S.lev r (s t₀) i fun x y => frob (S.ovLL (s t₀) x y) (ovRR x y)) := fun i hi => by
    have hir : i ≤ r := by have := Finset.mem_range.1 hi; omega
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_incr A _ hir, sum_incr B _ hir, Finset.sum_ite_eq' _ (0 : Fin (r + 1))]
    rw [ite_eq_left_iff.2 fun hn => absurd (Finset.mem_filter.2 ⟨mem_univ _, by simp⟩) hn]
    have hσ2 : σ' * √(1 - (s t₀).1) = -(1 / 2) * τ' := by linarith [hc.hσ]
    rw [hσ2]; ring
  rw [Finset.sum_congr rfl s4, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

end Value

end GaussianComparison.Cascade
