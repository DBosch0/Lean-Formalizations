/-
Paper III, `sec:firstmoment`: random spherical codes and first moments (`prop:code`, `prop:fm`, `prop:rotinv`,
`lem:radial`, `prop:remclass`).

**Status: partial.** `prop:fm` (`prop_fm_finite`, `prop_fm`) and `prop:rotinv` (`prop_rotinv_finite`, `prop_rotinv`)
are proved; `prop_code`, `lem_radial`, and `prop_remclass` remain stubs (`sorry`).

Formulation.
* *Uniform points on a sphere.* `shellUnif p` is the law of `√p g/|g|` for `g` standard Gaussian in `ℝ^{p×1}`: the
  uniform law on the sphere of radius `√p` (`k = 1`). A random code with `M` codewords has law `codeMeas p M`.
* *The pure random code* (`sec:example`): `k = 1`, `Q_L = Q_R = 1`, `f = 0`, `I_L = 𝕊_L` (the whole sphere),
  `M = ⌈e^{γp}⌉` i.i.d. uniform codewords. The probability space is `(ω, code)` with law `gam ⊗ codeMeas`.
* *Rotation-invariant landscapes* (`sec:rotinv`): a law `ν` on functions `Φ : ℝ^{n×k} → ℝ` of the form
  `Φ(y) = sup_{L ∈ I_L} [tr(Lᵀy) + f(L)]` with `I_L ⊆ 𝕊_L` and `|f| ≤ C_f n`, invariant under `y ↦ Oy` for
  `O ∈ O(n)` (`eq:invariance`, `InvLaw`). The model space is `(ω, (R_i), (Φ_i))` with product law.
* *Angular rates* (`sec:remclass`) take values in `EReal`; `−(1/p) log 0 = +∞` (`negLogRate`).
* `λ_min(Q_R)` in `prop:rotinv` is replaced by any `λ > 0` with `Q_R ⪰ λI`, as in Paper II.
-/
import FrozenCGMT.Limit.MP
import FrozenCGMT.Gaussian.Conc

open Finset Real MeasureTheory Matrix Filter Topology Set
open FrozenCGMT.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Limit

/-- `|M|²_F`. -/
def sqn {m l : ℕ} (A : Matrix (Fin m) (Fin l) ℝ) : ℝ := frob A A

/-- The uniform law on the sphere of radius `√p` in `ℝ^{p×1}`. -/
def shellUnif (p : ℕ) : Measure (Mat p 1) :=
  (gaussV (E := Fin p × Fin 1) 1).map fun g => (√(p : ℝ) / √(sqn (Xof g))) • Xof g

/-- `M` i.i.d. uniform codewords. -/
def codeMeas (p M : ℕ) : Measure (Fin M → Mat p 1) := Measure.pi fun _ => shellUnif p

/-- `M = ⌈e^{γp}⌉`. -/
def Mcode (γ : ℝ) (p : ℕ) : ℕ := ⌈exp (γ * p)⌉₊

/-- The `1 × 1` identity (`Q_L = Q_R = 1`). -/
abbrev one1 : Matrix (Fin 1) (Fin 1) ℝ := 1

/-! ### The pure random code -/

namespace PureCode

variable (γ : ℝ) (n p : ℕ → ℕ)

/-- The probability space of the `j`-th problem: noise and code. -/
abbrev Ω (j : ℕ) := (Noise (n j) (p j) 1 → ℝ) × (Fin (Mcode γ (p j)) → Mat (p j) 1)

/-- Its law. -/
def μ (j : ℕ) : Measure (Ω γ n p j) := (gam (n j) (p j) 1).prod (codeMeas (p j) (Mcode γ (p j)))

/-- `V₁ = min_i max_{|L|² = n} ⟨L, XR_i⟩`. -/
def v1 (j : ℕ) (x : Ω γ n p j) : ℝ := V1 (shell (n j) one1) (range x.2) 0 x.1

/-- `V₀^a` (tilt `a ≥ 0`, factor `√a`). -/
def v0 (a : ℝ) (j : ℕ) (x : Ω γ n p j) : ℝ := V0 (√a • one1) one1 (shell (n j) one1) (range x.2) 0 x.1

end PureCode

open PureCode in
/-- **`prop:code`** (random spherical codes; `α > 1`, `γ > 0`).
(i) `liminf E V₁/n ≥ √s_γ` and `P(V₁/n ≤ √s) → 0` for `s < s_γ`;
(ii) if `s_γ > 1 − α^{-1/2}`, `V₁/n → √s_γ` in probability and in `L¹`;
(iii) `E V₀^a/n → 1 − √(a c_γ/α)` for every `a ≥ 0`;
(iv) if `1 − e^{−2γ} ≥ γ`, then `√s_γ > 1 − √(c_γ/α)`;
(v) under the hypotheses of (ii) and (iv), `a_eff ∈ (0,1)` and `(E V₁ − E V₀^a)/n → 0` exactly for `a = a_eff`;
(vi) `a_eff → ½` as `γ → 0`. -/
theorem prop_code {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) :
    LiminfGe (fun j => (∫ x, v1 γ n p j x ∂μ γ n p j) / n j) (√(sgam α γ)) ∧
    (∀ s < sgam α γ, ProbTo0 (μ γ n p) fun j => {x | v1 γ n p j x / n j ≤ √s}) ∧
    (1 - α ^ (-(1 / 2 : ℝ)) < sgam α γ →
      ConvProb (μ γ n p) (fun j x => v1 γ n p j x / n j) (√(sgam α γ)) ∧
      ConvL1 (μ γ n p) (fun j x => v1 γ n p j x / n j) (√(sgam α γ))) ∧
    (∀ a ≥ 0, Tendsto (fun j => (∫ x, v0 γ n p a j x ∂μ γ n p j) / n j) atTop
      (𝓝 (1 - √(a * cgam γ / α)))) ∧
    (γ ≤ cgam γ → 1 - √(cgam γ / α) < √(sgam α γ)) ∧
    (1 - α ^ (-(1 / 2 : ℝ)) < sgam α γ → γ ≤ cgam γ →
      aeff α γ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ a ≥ 0, (Tendsto (fun j => ((∫ x, v1 γ n p j x ∂μ γ n p j) - ∫ x, v0 γ n p a j x ∂μ γ n p j) / n j)
        atTop (𝓝 0) ↔ a = aeff α γ)) ∧
    Tendsto (fun γ' => aeff α γ') (𝓝[>] 0) (𝓝 (1 / 2)) := by
  sorry

/-! ### The shared first moment -/

/-- **`prop:fm`**, finite part. For a finite outer set on the shell and deterministic `f`,
`P(V₁ ≤ x) ≤ N_n(x)` and `P(V₀⁰ ≤ x) ≤ N_n(x)`, with `N_n(x) = Σ_R P(Φ_R(hQ_R^{1/2}) ≤ x)`. -/
theorem prop_fm_finite {n p k M : ℕ} (hp : 0 < p) (hM : 0 < M) {QR Bh : Matrix (Fin k) (Fin k) ℝ}
    (hBh : Bh * Bhᵀ = QR) (SL : Set (Mat n k)) (hSL : SL.Nonempty)
    (Rf : Fin M → Mat p k) (hR : ∀ i, Rf i ∈ shell p QR) (f : Mat n k → Mat p k → ℝ)
    (hbddL : ∀ (i : Fin M) (y : Mat n k), BddAbove ((fun L => trace (Lᵀ * y) + f L (Rf i)) '' SL))
    (x : ℝ) :
    (gam n p k).real {ω | V1 SL (range Rf) f ω ≤ x} ≤ NnAux Bh SL Rf f x ∧
      (gam n p k).real {ω | V0 0 Bh SL (range Rf) f ω ≤ x} ≤ NnAux Bh SL Rf f x := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hlaw : ∀ R ∈ shell p QR,
      (gam n p k).map (fun ω => Xc ω * R) = (gam n p k).map (fun ω => hc ω * Bhᵀ) := by
    have hV1_empty : V1 ({0} : Set (Mat n k)) (∅ : Set (Mat p k)) (fun _ _ => 0) = fun _ => 0 := by
      ext ω; simp [V1, Vt, mmSet]
    have hV0_empty : V0 0 Bh ({0} : Set (Mat n k)) (∅ : Set (Mat p k)) (fun _ _ => 0) = fun _ => 0 := by
      ext ω; simp [V0, Vt, mmSet]
    have hlem := lem_process (n := n) (p := p) (k := k) hp QR Bh hBh ({0} : Set (Mat n k)) ∅ (fun _ _ => 0)
      (Set.singleton_nonempty 0) (fun _ h => absurd h (Set.notMem_empty _))
      (fun _ => ⟨by simp, by simp⟩)
      ⟨by rw [hV1_empty]; exact integrable_const (0 : ℝ),
       by rw [hV0_empty]; exact integrable_const (0 : ℝ)⟩
      (fun _ h => absurd h (Set.notMem_empty _))
    exact hlem.2.2.2.1
  have hV1_eq : ∀ ω, V1 SL (range Rf) f ω =
      sInf (range fun i : Fin M => PhiR SL f (Rf i) (Xc ω * Rf i)) := fun ω => by
    simp only [V1, Vt, mmSet]
    congr 1
    rw [← Set.range_comp]
    congr 1
    funext i
    simp only [Function.comp_def, supSet, Hc, sub_self, sqrt_zero, zero_mul, add_zero, sqrt_one, one_mul, PhiR]
    congr 1
    refine Set.image_congr fun L _ => ?_
    simp only [Zc, Xc, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have hV0_eq : ∀ ω, V0 0 Bh SL (range Rf) f ω =
      sInf (range fun i : Fin M => PhiR SL f (Rf i) (hc ω * Bhᵀ)) := fun ω => by
    simp only [V0, Vt, mmSet]
    congr 1
    rw [← Set.range_comp]
    congr 1
    funext i
    simp only [Function.comp_def, supSet, Hc, sqrt_zero, zero_mul, zero_add, sub_zero, sqrt_one, one_mul, PhiR]
    congr 1
    refine Set.image_congr fun L _ => ?_
    congr 1
    simp only [PsiC, PsiQ, hc, Matrix.zero_apply, mul_zero, sum_const_zero, zero_add,
      Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply,
      Matrix.transpose_apply, Xof, Matrix.of_apply, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact Finset.sum_congr rfl fun a _ => by ring
  have hmin_le : ∀ (g : Fin M → ℝ), sInf (range g) ≤ x → ∃ i : Fin M, g i ≤ x := by
    intro g hg
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    refine ⟨i, le_trans ?_ hg⟩
    exact le_csInf (Set.range_nonempty g) (by rintro _ ⟨j, rfl⟩; exact hi j (Finset.mem_univ j))
  have hPhi_meas : ∀ i : Fin M, Measurable (PhiR SL f (Rf i)) := fun i => by
    have hPhi_lsc : LowerSemicontinuous (PhiR SL f (Rf i)) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro a
      have hpre : PhiR SL f (Rf i) ⁻¹' Set.Ioi a =
          ⋃ L ∈ SL, {y : Mat n k | a < trace (Lᵀ * y) + f L (Rf i)} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, PhiR]
        rw [lt_csSup_iff (hbddL i y) (hSL.image _)]
        constructor
        · rintro ⟨_, ⟨L, hL, rfl⟩, ha⟩; exact ⟨L, hL, ha⟩
        · rintro ⟨L, hL, ha⟩; exact ⟨trace (Lᵀ * y) + f L (Rf i), ⟨L, hL, rfl⟩, ha⟩
      rw [hpre]
      refine isOpen_biUnion fun L _ => ?_
      have hcont : Continuous (fun y : Mat n k => trace (Lᵀ * y) + f L (Rf i)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        fun_prop
      exact isOpen_lt continuous_const hcont
    exact hPhi_lsc.measurable
  have hc1 : ∀ i : Fin M, Continuous (fun ω : Noise n p k → ℝ => Xc ω * Rf i) := fun i => by
    refine continuous_pi fun r => continuous_pi fun a => ?_
    simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
    fun_prop
  have hc2 : Continuous (fun ω : Noise n p k → ℝ => hc ω * Bhᵀ) := by
    refine continuous_pi fun r => continuous_pi fun a => ?_
    simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]
    fun_prop
  constructor
  · have hsub : {ω | V1 SL (range Rf) f ω ≤ x} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin M)), {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, hV1_eq] at hω
      obtain ⟨i, hi⟩ := hmin_le _ hω
      exact Set.mem_biUnion (Finset.mem_univ i) hi
    calc (gam n p k).real {ω | V1 SL (range Rf) f ω ≤ x}
        ≤ (gam n p k).real (⋃ i ∈ (Finset.univ : Finset (Fin M)),
            {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x}) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ i : Fin M, (gam n p k).real {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x} :=
          measureReal_biUnion_finset_le _ _
      _ = NnAux Bh SL Rf f x := by
          rw [NnAux]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hms : MeasurableSet {y : Mat n k | PhiR SL f (Rf i) y ≤ x} :=
            measurableSet_le (hPhi_meas i) measurable_const
          have h1 : (gam n p k).real {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x} =
              ((gam n p k).map (fun ω => Xc ω * Rf i)).real {y | PhiR SL f (Rf i) y ≤ x} := by
            rw [Measure.real, Measure.real, Measure.map_apply (hc1 i).measurable hms]; rfl
          have h2 : (gam n p k).real {ω | PhiR SL f (Rf i) (hc ω * Bhᵀ) ≤ x} =
              ((gam n p k).map (fun ω => hc ω * Bhᵀ)).real {y | PhiR SL f (Rf i) y ≤ x} := by
            rw [Measure.real, Measure.real, Measure.map_apply hc2.measurable hms]; rfl
          rw [h1, h2]
          exact congrArg (fun μ : Measure (Mat n k) => μ.real {y | PhiR SL f (Rf i) y ≤ x}) (hlaw (Rf i) (hR i))
  · have hsub : {ω | V0 0 Bh SL (range Rf) f ω ≤ x} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin M)), {ω | PhiR SL f (Rf i) (hc ω * Bhᵀ) ≤ x} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, hV0_eq] at hω
      obtain ⟨i, hi⟩ := hmin_le _ hω
      exact Set.mem_biUnion (Finset.mem_univ i) hi
    calc (gam n p k).real {ω | V0 0 Bh SL (range Rf) f ω ≤ x}
        ≤ (gam n p k).real (⋃ i ∈ (Finset.univ : Finset (Fin M)),
            {ω | PhiR SL f (Rf i) (hc ω * Bhᵀ) ≤ x}) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ i : Fin M, (gam n p k).real {ω | PhiR SL f (Rf i) (hc ω * Bhᵀ) ≤ x} :=
          measureReal_biUnion_finset_le _ _
      _ = NnAux Bh SL Rf f x := rfl

/-! ### Lipschitz bounds for `V₁` and `V₀⁰` on shells -/

lemma trace_nonneg_of_shell {n k : ℕ} (hn : 0 < n) {Q : Matrix (Fin k) (Fin k) ℝ}
    {A : Mat n k} (hA : A ∈ shell n Q) : 0 ≤ trace Q := by
  have h1 : 0 ≤ frob A A := frob_self_nonneg A
  have h2 : frob A A = (n : ℝ) * trace Q := by
    rw [frob_eq_trace, show Aᵀ * A = (n : ℝ) • Q from hA, trace_smul, smul_eq_mul]
  rw [h2] at h1
  exact nonneg_of_mul_nonneg_right h1 (Nat.cast_pos.2 hn)

lemma frob_eq_trace_of_shell {n k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    {A : Mat n k} (hA : A ∈ shell n Q) : frob A A = (n : ℝ) * trace Q := by
  rw [frob_eq_trace, show Aᵀ * A = (n : ℝ) • Q from hA, trace_smul, smul_eq_mul]

lemma bddAbove_inner_shell {n p k : ℕ} {QL : Matrix (Fin k) (Fin k) ℝ}
    {SL : Set (Mat n k)} (hSL_sub : SL ⊆ shell n QL) {f : Mat n k → Mat p k → ℝ}
    {R : Mat p k} {C : ℝ} (hf : ∀ L ∈ SL, |f L R| ≤ C) (y : Mat n k) :
    BddAbove ((fun L => trace (Lᵀ * y) + f L R) '' SL) := by
  refine ⟨√((n : ℝ) * trace QL) * √(frob y y) + C, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  have htr : trace (Lᵀ * y) ≤ √((n : ℝ) * trace QL) * √(frob y y) := by
    rw [← frob_eq_trace]
    refine (le_abs_self _).trans ((abs_frob_le L y).trans (le_of_eq ?_))
    rw [frob_eq_trace_of_shell (hSL_sub hL)]
  linarith [(abs_le.1 (hf L hL)).2]

/-- `V₁` is `√(tr Q_L · tr Q_R · n)`-Lipschitz in the Gaussian noise `ω`. -/
theorem V1_lipschitz {n p k M : ℕ} (hn : 0 < n) (hp : 0 < p) (hM : 0 < M)
    {QL QR : Matrix (Fin k) (Fin k) ℝ} {SL : Set (Mat n k)} (hSL : SL.Nonempty)
    (hSL_sub : SL ⊆ shell n QL) {Rf : Fin M → Mat p k} (hR : ∀ i, Rf i ∈ shell p QR)
    {f : Mat n k → Mat p k → ℝ} (hbdd : ∃ C, ∀ L ∈ SL, ∀ i, |f L (Rf i)| ≤ C) :
    0 ≤ trace QL * trace QR ∧
    ∀ ω₁ ω₂ : Noise n p k → ℝ,
      |V1 SL (range Rf) f ω₁ - V1 SL (range Rf) f ω₂| ≤
        √(trace QL * trace QR * n) * √(∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have ⟨L₀, hL₀⟩ := hSL
  have hQL0 : 0 ≤ trace QL := trace_nonneg_of_shell hn (hSL_sub hL₀)
  have hQR0 : 0 ≤ trace QR := trace_nonneg_of_shell hp (hR ⟨0, hM⟩)
  have hc0 : 0 ≤ trace QL * trace QR := mul_nonneg hQL0 hQR0
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨hc0, fun ω₁ ω₂ => ?_⟩
  set K := √(trace QL * trace QR * n)
  set D := √(∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2)
  have hlip_pt : ∀ L ∈ SL, ∀ i : Fin M,
      |(trace (Lᵀ * (Xc ω₁ * Rf i)) + f L (Rf i)) - (trace (Lᵀ * (Xc ω₂ * Rf i)) + f L (Rf i))| ≤ K * D := by
    intro L hL i
    have hdiff : (trace (Lᵀ * (Xc ω₁ * Rf i)) + f L (Rf i)) - (trace (Lᵀ * (Xc ω₂ * Rf i)) + f L (Rf i)) =
        (√(p : ℝ))⁻¹ * frob (L * (Rf i)ᵀ) (Xof fun e => ω₁ (Sum.inl e) - ω₂ (Sum.inl e)) := by
      have heq : ∀ ω : Noise n p k → ℝ, trace (Lᵀ * (Xc ω * Rf i)) =
          (√(p : ℝ))⁻¹ * frob (L * (Rf i)ᵀ) (Xof fun e => ω (Sum.inl e)) := fun ω => by
        simp only [Xc, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
        congr 1
        simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Xof, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [add_sub_add_right_eq_sub, heq ω₁, heq ω₂, ← mul_sub, ← frob_sub_right]
      congr 2
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.2 (sqrt_nonneg _))]
    have hLR : frob (L * (Rf i)ᵀ) (L * (Rf i)ᵀ) ≤ (n : ℝ) * trace QL * ((p : ℝ) * trace QR) := by
      calc frob (L * (Rf i)ᵀ) (L * (Rf i)ᵀ) ≤ frob L L * frob (Rf i) (Rf i) := frob_mul_transpose_le L (Rf i)
        _ = (n : ℝ) * trace QL * ((p : ℝ) * trace QR) := by
            rw [frob_eq_trace_of_shell (hSL_sub hL), frob_eq_trace_of_shell (hR i)]
    have hX : frob (Xof fun e : Fin n × Fin p => ω₁ (Sum.inl e) - ω₂ (Sum.inl e))
        (Xof fun e => ω₁ (Sum.inl e) - ω₂ (Sum.inl e)) ≤ ∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2 := by
      rw [frob_eq_sum_prod, Fintype.sum_sum_type]
      simp only [Xof, Matrix.of_apply, ← pow_two]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc (√(p : ℝ))⁻¹ * |frob (L * (Rf i)ᵀ) (Xof fun e => ω₁ (Sum.inl e) - ω₂ (Sum.inl e))|
        ≤ (√(p : ℝ))⁻¹ * (√(frob (L * (Rf i)ᵀ) (L * (Rf i)ᵀ)) *
            √(frob (Xof fun e => ω₁ (Sum.inl e) - ω₂ (Sum.inl e))
              (Xof fun e => ω₁ (Sum.inl e) - ω₂ (Sum.inl e)))) :=
          mul_le_mul_of_nonneg_left (abs_frob_le _ _) (inv_nonneg.2 (sqrt_nonneg _))
      _ ≤ (√(p : ℝ))⁻¹ * (√((n : ℝ) * trace QL * ((p : ℝ) * trace QR)) * D) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (sqrt_le_sqrt hLR) (sqrt_le_sqrt hX) (sqrt_nonneg _) (sqrt_nonneg _))
            (inv_nonneg.2 (sqrt_nonneg _))
      _ = K * D := by
          rw [← mul_assoc]
          congr 1
          have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
          have h1 : (n : ℝ) * trace QL * ((p : ℝ) * trace QR) = (p : ℝ) * (trace QL * trace QR * n) := by ring
          rw [h1, sqrt_mul hp0.le, inv_mul_cancel_left₀ (sqrt_pos.2 hp0).ne']
  have hPhi_lip : ∀ i : Fin M,
      |PhiR SL f (Rf i) (Xc ω₁ * Rf i) - PhiR SL f (Rf i) (Xc ω₂ * Rf i)| ≤ K * D := fun i => by
    have hb1 := bddAbove_inner_shell hSL_sub (fun L hL => hC L hL i) (Xc ω₁ * Rf i)
    have hb2 := bddAbove_inner_shell hSL_sub (fun L hL => hC L hL i) (Xc ω₂ * Rf i)
    refine abs_le.2 ⟨?_, ?_⟩
    · have hle : PhiR SL f (Rf i) (Xc ω₂ * Rf i) ≤ PhiR SL f (Rf i) (Xc ω₁ * Rf i) + K * D := by
        refine csSup_le (hSL.image _) ?_
        rintro _ ⟨L, hL, rfl⟩
        have h1 := (abs_le.1 (hlip_pt L hL i)).1
        have h2 : trace (Lᵀ * (Xc ω₁ * Rf i)) + f L (Rf i) ≤ PhiR SL f (Rf i) (Xc ω₁ * Rf i) :=
          le_csSup hb1 ⟨L, hL, rfl⟩
        linarith
      linarith
    · have hle : PhiR SL f (Rf i) (Xc ω₁ * Rf i) ≤ PhiR SL f (Rf i) (Xc ω₂ * Rf i) + K * D := by
        refine csSup_le (hSL.image _) ?_
        rintro _ ⟨L, hL, rfl⟩
        have h1 := (abs_le.1 (hlip_pt L hL i)).2
        have h2 : trace (Lᵀ * (Xc ω₂ * Rf i)) + f L (Rf i) ≤ PhiR SL f (Rf i) (Xc ω₂ * Rf i) :=
          le_csSup hb2 ⟨L, hL, rfl⟩
        linarith
      linarith
  have hV1_eq : ∀ ω, V1 SL (range Rf) f ω =
      sInf (range fun i : Fin M => PhiR SL f (Rf i) (Xc ω * Rf i)) := fun ω => by
    simp only [V1, Vt, mmSet]
    congr 1
    rw [← Set.range_comp]
    congr 1; funext i
    simp only [Function.comp_def, supSet, Hc, sub_self, sqrt_zero, zero_mul, add_zero, sqrt_one, one_mul, PhiR]
    congr 1
    refine Set.image_congr fun L _ => ?_
    simp only [Zc, Xc, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  rw [hV1_eq ω₁, hV1_eq ω₂]
  have hbdd_inf : ∀ ω : Noise n p k → ℝ, BddBelow (range fun i : Fin M => PhiR SL f (Rf i) (Xc ω * Rf i)) := fun ω =>
    (Set.finite_range _).bddBelow
  refine abs_le.2 ⟨?_, ?_⟩
  · have hle : sInf (range fun i : Fin M => PhiR SL f (Rf i) (Xc ω₂ * Rf i)) ≤
        sInf (range fun i : Fin M => PhiR SL f (Rf i) (Xc ω₁ * Rf i)) + K * D := by
      obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i : Fin M => PhiR SL f (Rf i) (Xc ω₁ * Rf i))
        Finset.univ_nonempty
      have hmin : PhiR SL f (Rf i) (Xc ω₁ * Rf i) =
          sInf (range fun j : Fin M => PhiR SL f (Rf j) (Xc ω₁ * Rf j)) :=
        le_antisymm (le_csInf (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hi j (Finset.mem_univ j)))
          (csInf_le (hbdd_inf ω₁) ⟨i, rfl⟩)
      have h1 := csInf_le (hbdd_inf ω₂) ⟨i, rfl⟩
      have h2 := (abs_le.1 (hPhi_lip i)).1
      linarith
    linarith
  · have hle : sInf (range fun i : Fin M => PhiR SL f (Rf i) (Xc ω₁ * Rf i)) ≤
        sInf (range fun i : Fin M => PhiR SL f (Rf i) (Xc ω₂ * Rf i)) + K * D := by
      obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i : Fin M => PhiR SL f (Rf i) (Xc ω₂ * Rf i))
        Finset.univ_nonempty
      have hmin : PhiR SL f (Rf i) (Xc ω₂ * Rf i) =
          sInf (range fun j : Fin M => PhiR SL f (Rf j) (Xc ω₂ * Rf j)) :=
        le_antisymm (le_csInf (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hi j (Finset.mem_univ j)))
          (csInf_le (hbdd_inf ω₂) ⟨i, rfl⟩)
      have h1 := csInf_le (hbdd_inf ω₁) ⟨i, rfl⟩
      have h2 := (abs_le.1 (hPhi_lip i)).2
      linarith
    linarith

/-- `V₀⁰` is `√(tr Q_L · tr Q_R · n)`-Lipschitz in the Gaussian noise `ω`. -/
theorem V0_zero_lipschitz {n p k M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {QL QR Bh : Matrix (Fin k) (Fin k) ℝ} (hBh : Bh * Bhᵀ = QR) {SL : Set (Mat n k)} (hSL : SL.Nonempty)
    (hSL_sub : SL ⊆ shell n QL) {Rf : Fin M → Mat p k}
    {f : Mat n k → Mat p k → ℝ} (hbdd : ∃ C, ∀ L ∈ SL, ∀ i, |f L (Rf i)| ≤ C) :
    ∀ ω₁ ω₂ : Noise n p k → ℝ,
      |V0 0 Bh SL (range Rf) f ω₁ - V0 0 Bh SL (range Rf) f ω₂| ≤
        √(trace QL * trace QR * n) * √(∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨C, hC⟩ := hbdd
  intro ω₁ ω₂
  set K := √(trace QL * trace QR * n)
  set D := √(∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2)
  have hBh_frob : frob Bhᵀ Bhᵀ = trace QR := by
    rw [frob_transpose, frob_eq_trace, ← Matrix.trace_mul_comm, hBh]
  have hlip_pt : ∀ L ∈ SL, ∀ i : Fin M,
      |(trace (Lᵀ * (hc ω₁ * Bhᵀ)) + f L (Rf i)) - (trace (Lᵀ * (hc ω₂ * Bhᵀ)) + f L (Rf i))| ≤ K * D := by
    intro L hL i
    have hdiff : (trace (Lᵀ * (hc ω₁ * Bhᵀ)) + f L (Rf i)) - (trace (Lᵀ * (hc ω₂ * Bhᵀ)) + f L (Rf i)) =
        frob (L * Bh) (hc ω₁ - hc ω₂) := by
      have heq : ∀ ω : Noise n p k → ℝ, trace (Lᵀ * (hc ω * Bhᵀ)) = frob (L * Bh) (hc ω) := fun ω => by
        simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [add_sub_add_right_eq_sub, heq ω₁, heq ω₂, ← frob_sub_right]
    rw [hdiff]
    have hLB : frob (L * Bh) (L * Bh) ≤ trace QL * trace QR * n := by
      have h1 : L * Bh = L * (Bhᵀ)ᵀ := by rw [Matrix.transpose_transpose]
      rw [h1]
      calc frob (L * (Bhᵀ)ᵀ) (L * (Bhᵀ)ᵀ) ≤ frob L L * frob Bhᵀ Bhᵀ := frob_mul_transpose_le L Bhᵀ
        _ = (n : ℝ) * trace QL * trace QR := by rw [frob_eq_trace_of_shell (hSL_sub hL), hBh_frob]
        _ = trace QL * trace QR * n := by ring
    have hH : frob (hc ω₁ - hc ω₂) (hc ω₁ - hc ω₂) ≤ ∑ e : Noise n p k, (ω₁ e - ω₂ e) ^ 2 := by
      rw [frob_eq_sum_prod, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [hc, Matrix.sub_apply, Xof, Matrix.of_apply, ← pow_two]
      have hnn1 : 0 ≤ ∑ x : Fin n × Fin p, (ω₁ (Sum.inl x) - ω₂ (Sum.inl x)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ x : Fin p × Fin k, (ω₁ (Sum.inr (Sum.inl x)) - ω₂ (Sum.inr (Sum.inl x))) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    calc |frob (L * Bh) (hc ω₁ - hc ω₂)|
        ≤ √(frob (L * Bh) (L * Bh)) * √(frob (hc ω₁ - hc ω₂) (hc ω₁ - hc ω₂)) := abs_frob_le _ _
      _ ≤ K * D := mul_le_mul (sqrt_le_sqrt hLB) (sqrt_le_sqrt hH) (sqrt_nonneg _) (sqrt_nonneg _)
  have hPhi_lip : ∀ i : Fin M,
      |PhiR SL f (Rf i) (hc ω₁ * Bhᵀ) - PhiR SL f (Rf i) (hc ω₂ * Bhᵀ)| ≤ K * D := fun i => by
    have hb1 := bddAbove_inner_shell hSL_sub (fun L hL => hC L hL i) (hc ω₁ * Bhᵀ)
    have hb2 := bddAbove_inner_shell hSL_sub (fun L hL => hC L hL i) (hc ω₂ * Bhᵀ)
    refine abs_le.2 ⟨?_, ?_⟩
    · have hle : PhiR SL f (Rf i) (hc ω₂ * Bhᵀ) ≤ PhiR SL f (Rf i) (hc ω₁ * Bhᵀ) + K * D := by
        refine csSup_le (hSL.image _) ?_
        rintro _ ⟨L, hL, rfl⟩
        have h1 := (abs_le.1 (hlip_pt L hL i)).1
        have h2 : trace (Lᵀ * (hc ω₁ * Bhᵀ)) + f L (Rf i) ≤ PhiR SL f (Rf i) (hc ω₁ * Bhᵀ) :=
          le_csSup hb1 ⟨L, hL, rfl⟩
        linarith
      linarith
    · have hle : PhiR SL f (Rf i) (hc ω₁ * Bhᵀ) ≤ PhiR SL f (Rf i) (hc ω₂ * Bhᵀ) + K * D := by
        refine csSup_le (hSL.image _) ?_
        rintro _ ⟨L, hL, rfl⟩
        have h1 := (abs_le.1 (hlip_pt L hL i)).2
        have h2 : trace (Lᵀ * (hc ω₂ * Bhᵀ)) + f L (Rf i) ≤ PhiR SL f (Rf i) (hc ω₂ * Bhᵀ) :=
          le_csSup hb2 ⟨L, hL, rfl⟩
        linarith
      linarith
  have hV0_eq : ∀ ω, V0 0 Bh SL (range Rf) f ω =
      sInf (range fun i : Fin M => PhiR SL f (Rf i) (hc ω * Bhᵀ)) := fun ω => by
    simp only [V0, Vt, mmSet]
    congr 1
    rw [← Set.range_comp]
    congr 1; funext i
    simp only [Function.comp_def, supSet, Hc, sqrt_zero, zero_mul, zero_add, sub_zero, sqrt_one, one_mul, PhiR]
    congr 1
    refine Set.image_congr fun L _ => ?_
    congr 1
    simp only [PsiC, PsiQ, hc, Matrix.zero_apply, mul_zero, sum_const_zero, zero_add,
      Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply,
      Matrix.transpose_apply, Xof, Matrix.of_apply, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  rw [hV0_eq ω₁, hV0_eq ω₂]
  have hbdd_inf : ∀ ω : Noise n p k → ℝ, BddBelow (range fun i : Fin M => PhiR SL f (Rf i) (hc ω * Bhᵀ)) := fun ω =>
    (Set.finite_range _).bddBelow
  refine abs_le.2 ⟨?_, ?_⟩
  · have hle : sInf (range fun i : Fin M => PhiR SL f (Rf i) (hc ω₂ * Bhᵀ)) ≤
        sInf (range fun i : Fin M => PhiR SL f (Rf i) (hc ω₁ * Bhᵀ)) + K * D := by
      obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i : Fin M => PhiR SL f (Rf i) (hc ω₁ * Bhᵀ))
        Finset.univ_nonempty
      have hmin : PhiR SL f (Rf i) (hc ω₁ * Bhᵀ) =
          sInf (range fun j : Fin M => PhiR SL f (Rf j) (hc ω₁ * Bhᵀ)) :=
        le_antisymm (le_csInf (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hi j (Finset.mem_univ j)))
          (csInf_le (hbdd_inf ω₁) ⟨i, rfl⟩)
      have h1 := csInf_le (hbdd_inf ω₂) ⟨i, rfl⟩
      have h2 := (abs_le.1 (hPhi_lip i)).1
      linarith
    linarith
  · have hle : sInf (range fun i : Fin M => PhiR SL f (Rf i) (hc ω₁ * Bhᵀ)) ≤
        sInf (range fun i : Fin M => PhiR SL f (Rf i) (hc ω₂ * Bhᵀ)) + K * D := by
      obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i : Fin M => PhiR SL f (Rf i) (hc ω₂ * Bhᵀ))
        Finset.univ_nonempty
      have hmin : PhiR SL f (Rf i) (hc ω₂ * Bhᵀ) =
          sInf (range fun j : Fin M => PhiR SL f (Rf j) (hc ω₂ * Bhᵀ)) :=
        le_antisymm (le_csInf (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hi j (Finset.mem_univ j)))
          (csInf_le (hbdd_inf ω₂) ⟨i, rfl⟩)
      have h1 := csInf_le (hbdd_inf ω₁) ⟨i, rfl⟩
      have h2 := (abs_le.1 (hPhi_lip i)).2
      linarith
    linarith

/-- **`prop:fm`**, asymptotic part. Along a sequence with `SL_j ⊆ 𝕊_L` and `max |f| ≤ C_f n`, if `V₁/n → v` in
probability and `N_n((v − η)n) → 0` for every `η > 0`, then `E V₁/n → v`, `liminf E V₀⁰/n ≥ v`, and
`limsup (E V₁ − E V₀⁰)/n ≤ 0`. -/
theorem prop_fm {k : ℕ} {α Cf v : ℝ} {n p M : ℕ → ℕ} (hs : Sizes α n p) {QL QR Bh : Matrix (Fin k) (Fin k) ℝ}
    (hBh : Bh * Bhᵀ = QR) (SL : ∀ j, Set (Mat (n j) k)) (hSL : ∀ j, (SL j).Nonempty)
    (hSL_sub : ∀ j, SL j ⊆ shell (n j) QL)
    (Rf : ∀ j, Fin (M j) → Mat (p j) k) (hM : ∀ j, 0 < M j) (hR : ∀ j i, Rf j i ∈ shell (p j) QR)
    (f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ)
    (hf : ∀ j, ∀ L ∈ SL j, ∀ i, |f j L (Rf j i)| ≤ Cf * n j)
    (h1 : ConvProb (fun j => gam (n j) (p j) k) (fun j ω => V1 (SL j) (range (Rf j)) (f j) ω / n j) v)
    (h2 : ∀ η > 0, Tendsto (fun j => NnAux Bh (SL j) (Rf j) (f j) ((v - η) * n j)) atTop (𝓝 0)) :
    Tendsto (fun j => (∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j) atTop (𝓝 v) ∧
      LiminfGe (fun j => (∫ ω, V0 0 Bh (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j) v ∧
      LimsupLe (fun j => ((∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) -
        ∫ ω, V0 0 Bh (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j) 0 := by
  set c := trace QL * trace QR
  have hc0 : 0 ≤ c :=
    (V1_lipschitz (hs.pos 0).1 (hs.pos 0).2 (hM 0) (hSL 0) (hSL_sub 0) (hR 0) ⟨Cf * n 0, hf 0⟩).1
  set Vbd := 4 * c * exp (1 / 2)
  have hVbd0 : 0 ≤ Vbd := by positivity
  -- Helper: ∫_A |g| ≤ p / (2 t) + (t / 2) * ∫ g² for any t > 0
  have hset_abs : ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {g : Ω → ℝ} {A : Set Ω} (hA : MeasurableSet A) (hg : Integrable g μ)
      (hg2 : Integrable (fun x => g x ^ 2) μ) {t : ℝ} (ht : 0 < t),
      ∫ x in A, |g x| ∂μ ≤ μ.real A / (2 * t) + (t / 2) * ∫ x, g x ^ 2 ∂μ := by
    intro Ω _ μ _ g A hA hg hg2 t ht
    have hpt : ∀ x, |g x| ≤ 1 / (2 * t) + (t / 2) * g x ^ 2 := fun x => by
      have hsq : 0 ≤ (t * |g x| - 1) ^ 2 := sq_nonneg _
      have h1 : 2 * t * |g x| ≤ 1 + t ^ 2 * g x ^ 2 := by nlinarith [sq_abs (g x)]
      rw [show 1 / (2 * t) + (t / 2) * g x ^ 2 = (1 + t ^ 2 * g x ^ 2) / (2 * t) by field_simp]
      exact (le_div_iff₀ (by positivity)).2 (by linarith)
    have hsum_int : Integrable (fun x => 1 / (2 * t) + (t / 2) * g x ^ 2) (μ.restrict A) :=
      (integrable_const (1 / (2 * t))).integrableOn.add (hg2.const_mul (t / 2)).integrableOn
    calc ∫ x in A, |g x| ∂μ
        ≤ ∫ x in A, (1 / (2 * t) + (t / 2) * g x ^ 2) ∂μ :=
          integral_mono hg.abs.integrableOn hsum_int hpt
      _ = (∫ _x in A, (1 / (2 * t)) ∂μ) + ∫ x in A, (t / 2) * g x ^ 2 ∂μ :=
          integral_add (integrable_const (1 / (2 * t))).integrableOn (hg2.const_mul (t / 2)).integrableOn
      _ = μ.real A / (2 * t) + (t / 2) * ∫ x in A, g x ^ 2 ∂μ := by
          rw [setIntegral_const, smul_eq_mul, integral_const_mul]; ring
      _ ≤ μ.real A / (2 * t) + (t / 2) * ∫ x, g x ^ 2 ∂μ := by
          have hle := setIntegral_le_integral (s := A) hg2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          linarith [mul_le_mul_of_nonneg_left hle (half_pos ht).le]
  -- Lipschitz + variance bounds for Y1 = V1 / n and Y0 = V0 / n
  have hY1_lip : ∀ j ω₁ ω₂,
      |V1 (SL j) (range (Rf j)) (f j) ω₁ / n j - V1 (SL j) (range (Rf j)) (f j) ω₂ / n j| ≤
        √c * √(∑ e : Noise (n j) (p j) k, (ω₁ e - ω₂ e) ^ 2) := fun j ω₁ ω₂ => by
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    have hn1 : (1 : ℝ) ≤ n j := by exact_mod_cast (hs.pos j).1
    have hlip := (V1_lipschitz (hs.pos j).1 (hs.pos j).2 (hM j) (hSL j) (hSL_sub j) (hR j) ⟨Cf * n j, hf j⟩).2 ω₁ ω₂
    rw [← sub_div, abs_div, abs_of_pos hn0]
    calc |V1 (SL j) (range (Rf j)) (f j) ω₁ - V1 (SL j) (range (Rf j)) (f j) ω₂| / n j
        ≤ (√(c * n j) * √(∑ e, (ω₁ e - ω₂ e) ^ 2)) / n j := div_le_div_of_nonneg_right hlip hn0.le
      _ = (√(c * n j) / n j) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by ring
      _ ≤ √c * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by
          gcongr
          rw [div_le_iff₀ hn0, sqrt_mul hc0]
          have hsn : √(n j : ℝ) ≤ n j := by
            calc √(n j : ℝ) ≤ √((n j : ℝ) ^ 2) := sqrt_le_sqrt (by nlinarith)
              _ = n j := sqrt_sq hn0.le
          exact mul_le_mul_of_nonneg_left hsn (sqrt_nonneg c)
  have hY0_lip : ∀ j ω₁ ω₂,
      |V0 0 Bh (SL j) (range (Rf j)) (f j) ω₁ / n j - V0 0 Bh (SL j) (range (Rf j)) (f j) ω₂ / n j| ≤
        √c * √(∑ e : Noise (n j) (p j) k, (ω₁ e - ω₂ e) ^ 2) := fun j ω₁ ω₂ => by
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    have hn1 : (1 : ℝ) ≤ n j := by exact_mod_cast (hs.pos j).1
    have hlip := V0_zero_lipschitz (hs.pos j).1 (hM j) hBh (hSL j) (hSL_sub j) ⟨Cf * n j, hf j⟩ ω₁ ω₂
    rw [← sub_div, abs_div, abs_of_pos hn0]
    calc |V0 0 Bh (SL j) (range (Rf j)) (f j) ω₁ - V0 0 Bh (SL j) (range (Rf j)) (f j) ω₂| / n j
        ≤ (√(c * n j) * √(∑ e, (ω₁ e - ω₂ e) ^ 2)) / n j := div_le_div_of_nonneg_right hlip hn0.le
      _ = (√(c * n j) / n j) * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by ring
      _ ≤ √c * √(∑ e, (ω₁ e - ω₂ e) ^ 2) := by
          gcongr
          rw [div_le_iff₀ hn0, sqrt_mul hc0]
          have hsn : √(n j : ℝ) ≤ n j := by
            calc √(n j : ℝ) ≤ √((n j : ℝ) ^ 2) := sqrt_le_sqrt (by nlinarith)
              _ = n j := sqrt_sq hn0.le
          exact mul_le_mul_of_nonneg_left hsn (sqrt_nonneg c)
  -- Part 1: E V₁ / n → v
  have hpart1 : Tendsto (fun j => (∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j) atTop (𝓝 v) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η := ε / 6
    have hη : 0 < η := by positivity
    set t := η / (Vbd + 1)
    have ht : 0 < t := by positivity
    have hprob := h1 η hη
    rw [Metric.tendsto_atTop] at hprob
    obtain ⟨N, hN⟩ := hprob (min (1 / 2) (2 * t * η)) (lt_min (by norm_num) (by positivity))
    refine ⟨N, fun j hj => ?_⟩
    set γ := gam (n j) (p j) k
    set Y : (Noise (n j) (p j) k → ℝ) → ℝ := fun ω => V1 (SL j) (range (Rf j)) (f j) ω / n j
    have hconc := FrozenCGMT.Gauss.gaussian_conc_tail_gaussV (sqrt_nonneg c) (hY1_lip j)
    have hvar := FrozenCGMT.Gauss.gaussian_var_le_gaussV (sqrt_nonneg c) (hY1_lip j)
    have hYc : Continuous Y := hconc.1
    have hYi : Integrable Y γ := hconc.2.1
    have hvar_bd : ∫ ω, (Y ω - ∫ ω', Y ω' ∂γ) ^ 2 ∂γ ≤ Vbd := by
      simpa [Vbd, sq_sqrt hc0] using hvar.2
    have hE_eq : (∫ ω, V1 (SL j) (range (Rf j)) (f j) ω ∂γ) / n j = ∫ ω, Y ω ∂γ :=
      (integral_div _ _).symm
    rw [hE_eq, Real.dist_eq]
    set m := ∫ ω, Y ω ∂γ
    set A := {ω | η < |Y ω - v|}
    have hAm : MeasurableSet A := measurableSet_lt measurable_const (hYc.sub continuous_const).abs.measurable
    have hp_lt : γ.real A < min (1 / 2) (2 * t * η) := by
      have h := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
      exact h
    have hp1 : γ.real A ≤ 1 / 2 := (lt_of_lt_of_le hp_lt (min_le_left _ _)).le
    have hp2 : γ.real A / (2 * t) ≤ η := (div_le_iff₀ (by positivity)).2 (by linarith [lt_of_lt_of_le hp_lt (min_le_right _ _)])
    have hsplit : |m - v| ≤ η + γ.real A * |m - v| + ∫ ω in A, |Y ω - m| ∂γ := by
      have h1' : |m - v| ≤ ∫ ω, |Y ω - v| ∂γ := by
        have : m - v = ∫ ω, (Y ω - v) ∂γ := by rw [integral_sub hYi (integrable_const v)]; simp [m]
        rw [this]; exact abs_integral_le_integral_abs
      have h2' : ∫ ω, |Y ω - v| ∂γ = (∫ ω in Aᶜ, |Y ω - v| ∂γ) + ∫ ω in A, |Y ω - v| ∂γ := by
        rw [add_comm]
        exact (integral_add_compl hAm (f := fun ω => |Y ω - v|) (hYi.sub (integrable_const v)).abs).symm
      have hAc : ∫ ω in Aᶜ, |Y ω - v| ∂γ ≤ η := by
        calc ∫ ω in Aᶜ, |Y ω - v| ∂γ ≤ ∫ _ω in Aᶜ, η ∂γ :=
              setIntegral_mono_on (hYi.sub (integrable_const v)).abs.integrableOn (integrable_const η).integrableOn
                hAm.compl fun ω (hω : ¬ η < |Y ω - v|) => le_of_not_gt hω
          _ = γ.real Aᶜ * η := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ 1 * η := mul_le_mul_of_nonneg_right measureReal_le_one hη.le
          _ = η := one_mul η
      have hA_le : ∫ ω in A, |Y ω - v| ∂γ ≤ γ.real A * |m - v| + ∫ ω in A, |Y ω - m| ∂γ := by
        have htri : ∀ ω, |Y ω - v| ≤ |m - v| + |Y ω - m| := fun ω => by
          have : Y ω - v = (m - v) + (Y ω - m) := by ring
          rw [this]; exact abs_add_le _ _
        have hadd_int : Integrable (fun ω => |m - v| + |Y ω - m|) (γ.restrict A) :=
          (integrable_const |m - v|).integrableOn.add (hYi.sub (integrable_const m)).abs.integrableOn
        calc ∫ ω in A, |Y ω - v| ∂γ
            ≤ ∫ ω in A, (|m - v| + |Y ω - m|) ∂γ :=
              integral_mono (hYi.sub (integrable_const v)).abs.integrableOn hadd_int htri
          _ = (∫ _ω in A, |m - v| ∂γ) + ∫ ω in A, |Y ω - m| ∂γ :=
              integral_add (integrable_const |m - v|).integrableOn (hYi.sub (integrable_const m)).abs.integrableOn
          _ = γ.real A * |m - v| + ∫ ω in A, |Y ω - m| ∂γ := by rw [setIntegral_const, smul_eq_mul]
      linarith
    have htail : ∫ ω in A, |Y ω - m| ∂γ ≤ γ.real A / (2 * t) + (t / 2) * Vbd := by
      have h1' := hset_abs (μ := γ) (g := fun ω => Y ω - m) hAm (hYi.sub (integrable_const m)) hvar.1 ht
      linarith [mul_le_mul_of_nonneg_left hvar_bd (half_pos ht).le]
    have htV : (t / 2) * Vbd ≤ η / 2 := by
      have : Vbd / (Vbd + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have heq : (t / 2) * Vbd = (η / 2) * (Vbd / (Vbd + 1)) := by simp only [t]; ring
      rw [heq]; nlinarith
    have hcomb : (1 - γ.real A) * |m - v| ≤ 5 * η / 2 := by linarith
    have hhalf : (1 / 2 : ℝ) * |m - v| ≤ (1 - γ.real A) * |m - v| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hη_eq : η = ε / 6 := rfl
    linarith
  -- Part 2: liminf E V₀⁰ / n ≥ v
  have hpart2 : LiminfGe (fun j => (∫ ω, V0 0 Bh (SL j) (range (Rf j)) (f j) ω ∂gam (n j) (p j) k) / n j) v := by
    intro ε hε
    set η := ε / 4
    have hη : 0 < η := by positivity
    set t := η / (Vbd + 1)
    have ht : 0 < t := by positivity
    have hprob := h2 η hη
    rw [Metric.tendsto_atTop] at hprob
    obtain ⟨N, hN⟩ := hprob (min (1 / 2) (2 * t * η)) (lt_min (by norm_num) (by positivity))
    rw [Filter.eventually_atTop]
    refine ⟨N, fun j hj => ?_⟩
    set γ := gam (n j) (p j) k
    set Y : (Noise (n j) (p j) k → ℝ) → ℝ := fun ω => V0 0 Bh (SL j) (range (Rf j)) (f j) ω / n j
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    have hconc := FrozenCGMT.Gauss.gaussian_conc_tail_gaussV (sqrt_nonneg c) (hY0_lip j)
    have hvar := FrozenCGMT.Gauss.gaussian_var_le_gaussV (sqrt_nonneg c) (hY0_lip j)
    have hYc : Continuous Y := hconc.1
    have hYi : Integrable Y γ := hconc.2.1
    have hvar_bd : ∫ ω, (Y ω - ∫ ω', Y ω' ∂γ) ^ 2 ∂γ ≤ Vbd := by
      simpa [Vbd, sq_sqrt hc0] using hvar.2
    have hE_eq : (∫ ω, V0 0 Bh (SL j) (range (Rf j)) (f j) ω ∂γ) / n j = ∫ ω, Y ω ∂γ :=
      (integral_div _ _).symm
    dsimp only
    rw [hE_eq]
    set m := ∫ ω, Y ω ∂γ
    set A := {ω | Y ω ≤ v - η}
    have hAm : MeasurableSet A := measurableSet_le hYc.measurable measurable_const
    have hA_eq : A = {ω | V0 0 Bh (SL j) (range (Rf j)) (f j) ω ≤ (v - η) * n j} := by
      ext ω; simp only [A, Y, Set.mem_ofPred_eq, div_le_iff₀ hn0]
    have hp_le_N : γ.real A ≤ NnAux Bh (SL j) (Rf j) (f j) ((v - η) * n j) := by
      rw [hA_eq]
      exact (prop_fm_finite (hs.pos j).2 (hM j) hBh (SL j) (hSL j) (Rf j) (hR j) (f j)
        (fun i y => bddAbove_inner_shell (hSL_sub j) (fun L hL => hf j L hL i) y) ((v - η) * n j)).2
    have hp_lt : γ.real A < min (1 / 2) (2 * t * η) := by
      have h := hN j hj
      rw [Real.dist_eq, sub_zero] at h
      have hNn0 : 0 ≤ NnAux Bh (SL j) (Rf j) (f j) ((v - η) * n j) :=
        Finset.sum_nonneg fun _ _ => measureReal_nonneg
      rw [abs_of_nonneg hNn0] at h
      exact hp_le_N.trans_lt h
    have hp1 : γ.real A ≤ 1 / 2 := (lt_of_lt_of_le hp_lt (min_le_left _ _)).le
    have hp2 : γ.real A / (2 * t) ≤ η := (div_le_iff₀ (by positivity)).2 (by linarith [lt_of_lt_of_le hp_lt (min_le_right _ _)])
    have hsplit : (v - η) - m ≤ γ.real A * ((v - η) - m) + ∫ ω in A, |Y ω - m| ∂γ := by
      have h1' : (v - η) - m = ∫ ω, ((v - η) - Y ω) ∂γ := by
        rw [integral_sub (integrable_const _) hYi]; simp [m]
      have h2' : ∫ ω, ((v - η) - Y ω) ∂γ =
          (∫ ω in A, ((v - η) - Y ω) ∂γ) + ∫ ω in Aᶜ, ((v - η) - Y ω) ∂γ :=
        (integral_add_compl hAm (f := fun ω => (v - η) - Y ω) ((integrable_const _).sub hYi)).symm
      have hAc : ∫ ω in Aᶜ, ((v - η) - Y ω) ∂γ ≤ 0 := by
        calc ∫ ω in Aᶜ, ((v - η) - Y ω) ∂γ ≤ ∫ _ω in Aᶜ, (0 : ℝ) ∂γ :=
              setIntegral_mono_on ((integrable_const _).sub hYi).integrableOn (integrable_const 0).integrableOn
                hAm.compl fun ω (hω : ¬ Y ω ≤ v - η) => by linarith [not_le.1 hω]
          _ = 0 := by simp
      have hA_le : ∫ ω in A, ((v - η) - Y ω) ∂γ ≤ γ.real A * ((v - η) - m) + ∫ ω in A, |Y ω - m| ∂γ := by
        have htri : ∀ ω, (v - η) - Y ω ≤ ((v - η) - m) + |Y ω - m| := fun ω => by
          linarith [neg_abs_le (Y ω - m)]
        have hadd_int : Integrable (fun ω => ((v - η) - m) + |Y ω - m|) (γ.restrict A) :=
          (integrable_const _).integrableOn.add (hYi.sub (integrable_const m)).abs.integrableOn
        calc ∫ ω in A, ((v - η) - Y ω) ∂γ
            ≤ ∫ ω in A, (((v - η) - m) + |Y ω - m|) ∂γ :=
              integral_mono ((integrable_const _).sub hYi).integrableOn hadd_int htri
          _ = (∫ _ω in A, ((v - η) - m) ∂γ) + ∫ ω in A, |Y ω - m| ∂γ :=
              integral_add (integrable_const _).integrableOn (hYi.sub (integrable_const m)).abs.integrableOn
          _ = γ.real A * ((v - η) - m) + ∫ ω in A, |Y ω - m| ∂γ := by rw [setIntegral_const, smul_eq_mul]
      linarith
    have htail : ∫ ω in A, |Y ω - m| ∂γ ≤ γ.real A / (2 * t) + (t / 2) * Vbd := by
      have h1' := hset_abs (μ := γ) (g := fun ω => Y ω - m) hAm (hYi.sub (integrable_const m)) hvar.1 ht
      linarith [mul_le_mul_of_nonneg_left hvar_bd (half_pos ht).le]
    have htV : (t / 2) * Vbd ≤ η / 2 := by
      have : Vbd / (Vbd + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have heq : (t / 2) * Vbd = (η / 2) * (Vbd / (Vbd + 1)) := by simp only [t]; ring
      rw [heq]; nlinarith
    have hcomb : (1 - γ.real A) * ((v - η) - m) ≤ 3 * η / 2 := by linarith
    have hη_eq : η = ε / 4 := rfl
    by_cases hvm : (v - η) - m ≤ 0
    · linarith
    · push Not at hvm
      have hhalf : (1 / 2 : ℝ) * ((v - η) - m) ≤ (1 - γ.real A) * ((v - η) - m) :=
        mul_le_mul_of_nonneg_right (by linarith) hvm.le
      linarith
  -- Part 3: limsup (E V₁ - E V₀⁰) / n ≤ 0
  refine ⟨hpart1, hpart2, fun ε hε => ?_⟩
  have h1' := (Metric.tendsto_atTop.1 hpart1 (ε / 2) (by positivity))
  have h2' := hpart2 (ε / 2) (by positivity)
  rw [Filter.eventually_atTop] at h2' ⊢
  obtain ⟨N1, hN1⟩ := h1'
  obtain ⟨N2, hN2⟩ := h2'
  refine ⟨max N1 N2, fun j hj => ?_⟩
  have ha := hN1 j (le_trans (le_max_left _ _) hj)
  have hb := hN2 j (le_trans (le_max_right _ _) hj)
  rw [Real.dist_eq] at ha
  have ha' := (abs_lt.1 ha).2
  dsimp only at hb ⊢
  rw [sub_div]
  linarith

/-! ### Random codes with rotation-invariant landscapes -/

/-- A rotation-invariant law of inner landscapes (`sec:rotinv`, `eq:invariance`). -/
structure InvLaw (n k : ℕ) (QL : Matrix (Fin k) (Fin k) ℝ) (Cf : ℝ) (ν : Measure (Mat n k → ℝ)) : Prop where
  prob : IsProbabilityMeasure ν
  form : ∀ᵐ Φ ∂ν, ∃ S ⊆ shell n QL (m := n), S.Nonempty ∧ ∃ fL : Mat n k → ℝ, (∀ L, |fL L| ≤ Cf * n) ∧
    ∀ y, Φ y = sSup ((fun L => trace (Lᵀ * y) + fL L) '' S)
  inv : ∀ (y : Mat n k) (O : Matrix (Fin n) (Fin n) ℝ), O ∈ orthogonalGroup (Fin n) ℝ →
    ν.map (fun Φ => Φ (O * y)) = ν.map (fun Φ => Φ y)

namespace RotModel

variable {n p k M : ℕ}

/-- The model space: noise, codewords `R_i`, landscapes `Φ_i`. -/
abbrev Ω (n p k M : ℕ) := (Noise n p k → ℝ) × (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ))

/-- Its law: i.i.d. codewords with law `ρ`, i.i.d. landscapes with law `ν`, all independent. -/
def μ (ρ : Measure (Mat p k)) (ν : Measure (Mat n k → ℝ)) : Measure (Ω n p k M) :=
  (gam n p k).prod ((Measure.pi fun _ : Fin M => ρ).prod (Measure.pi fun _ : Fin M => ν))

/-- `V₁ = min_i Φ_i(XR_i)`. -/
def v1 (hM : 0 < M) (x : Ω n p k M) : ℝ :=
  univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) fun i => x.2.2 i (Xc x.1 * x.2.1 i)

/-- `V₀⁰ = min_i Φ_i(hB̂ᵀ)` (`B̂` a factor of `Q_R`). -/
def v0 (hM : 0 < M) (Bh : Matrix (Fin k) (Fin k) ℝ) (x : Ω n p k M) : ℝ :=
  univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) fun i => x.2.2 i (hc x.1 * Bhᵀ)

end RotModel

/-! #### Helpers for `prop:rotinv` -/

private lemma rotinv_lip_of_form {n k : ℕ} (hn : 0 < n) {QL : Matrix (Fin k) (Fin k) ℝ} {Cf : ℝ}
    {Φ : Mat n k → ℝ}
    (hΦ : ∃ S ⊆ shell n QL (m := n), S.Nonempty ∧ ∃ fL : Mat n k → ℝ, (∀ L, |fL L| ≤ Cf * n) ∧
      ∀ y, Φ y = sSup ((fun L => trace (Lᵀ * y) + fL L) '' S)) :
    0 ≤ trace QL ∧
    (∀ y₁ y₂ : Mat n k, |Φ y₁ - Φ y₂| ≤ √((n : ℝ) * trace QL) * √(sqn (y₁ - y₂))) ∧
    (∀ y : Mat n k, |Φ y| ≤ √((n : ℝ) * trace QL) * √(sqn y) + Cf * n) := by
  obtain ⟨S, hS_sub, hS_ne, fL, hfL, hΦ_eq⟩ := hΦ
  obtain ⟨L0, hL0⟩ := hS_ne
  have htr0 : 0 ≤ trace QL := trace_nonneg_of_shell hn (hS_sub hL0)
  have hbdd : ∀ y : Mat n k, BddAbove ((fun L => trace (Lᵀ * y) + fL L) '' S) := fun y =>
    bddAbove_inner_shell (p := 1) (f := fun L _ => fL L) (R := 0) hS_sub (fun L _ => hfL L) y
  have htr_le : ∀ L ∈ S, ∀ z : Mat n k, |trace (Lᵀ * z)| ≤ √((n : ℝ) * trace QL) * √(sqn z) := by
    intro L hL z
    rw [← frob_eq_trace]
    refine (abs_frob_le L z).trans (le_of_eq ?_)
    rw [frob_eq_trace_of_shell (hS_sub hL)]; rfl
  have hlip1 : ∀ y₁ y₂ : Mat n k, Φ y₁ - Φ y₂ ≤ √((n : ℝ) * trace QL) * √(sqn (y₁ - y₂)) := by
    intro y₁ y₂
    rw [hΦ_eq y₁, hΦ_eq y₂, sub_le_iff_le_add]
    refine csSup_le ⟨_, L0, hL0, rfl⟩ ?_
    rintro _ ⟨L, hL, rfl⟩
    have hL2 : trace (Lᵀ * y₂) + fL L ≤ sSup ((fun L => trace (Lᵀ * y₂) + fL L) '' S) :=
      le_csSup (hbdd y₂) ⟨L, hL, rfl⟩
    have hdiff : trace (Lᵀ * y₁) - trace (Lᵀ * y₂) = trace (Lᵀ * (y₁ - y₂)) := by
      rw [Matrix.mul_sub, trace_sub]
    have hle := (le_abs_self _).trans (htr_le L hL (y₁ - y₂))
    linarith
  have hlip : ∀ y₁ y₂ : Mat n k, |Φ y₁ - Φ y₂| ≤ √((n : ℝ) * trace QL) * √(sqn (y₁ - y₂)) := by
    intro y₁ y₂
    rw [abs_le]
    refine ⟨?_, hlip1 y₁ y₂⟩
    have h := hlip1 y₂ y₁
    have hsym : sqn (y₂ - y₁) = sqn (y₁ - y₂) := by
      simp only [sqn, frob, Matrix.sub_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsym] at h
    linarith
  have hbd : ∀ y : Mat n k, |Φ y| ≤ √((n : ℝ) * trace QL) * √(sqn y) + Cf * n := by
    intro y
    rw [hΦ_eq y, abs_le]
    constructor
    · have h1 : trace (L0ᵀ * y) + fL L0 ≤ sSup ((fun L => trace (Lᵀ * y) + fL L) '' S) :=
        le_csSup (hbdd y) ⟨L0, hL0, rfl⟩
      have h2 := (abs_le.1 (htr_le L0 hL0 y)).1
      have h3 := (abs_le.1 (hfL L0)).1
      linarith
    · refine csSup_le ⟨_, L0, hL0, rfl⟩ ?_
      rintro _ ⟨L, hL, rfl⟩
      have h2 := (abs_le.1 (htr_le L hL y)).2
      have h3 := (abs_le.1 (hfL L)).2
      linarith
  exact ⟨htr0, hlip, hbd⟩

private lemma dotProduct_mulVec_abs_le_frob {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ √(sqn M) * (v ⬝ᵥ v) := by
  have h1 : |v ⬝ᵥ (M *ᵥ v)| = |∑ p : Fin k × Fin k, M p.1 p.2 * (v p.1 * v p.2)| := by
    congr 1
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin k × Fin k))
    (fun p => |M p.1 p.2|) (fun p => |v p.1 * v p.2|)
  have habs : |∑ p : Fin k × Fin k, M p.1 p.2 * (v p.1 * v p.2)| ≤
      ∑ p : Fin k × Fin k, |M p.1 p.2| * |v p.1 * v p.2| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun p _ => abs_mul _ _
  have hM : ∑ p : Fin k × Fin k, |M p.1 p.2| ^ 2 = sqn M := by
    simp only [sq_abs, sqn, frob, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => pow_two (M i j)
  have hv : ∑ p : Fin k × Fin k, |v p.1 * v p.2| ^ 2 = (v ⬝ᵥ v) ^ 2 := by
    simp only [sq_abs, Fintype.sum_prod_type, dotProduct]
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hvv0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  calc |∑ p : Fin k × Fin k, M p.1 p.2 * (v p.1 * v p.2)|
      ≤ ∑ p : Fin k × Fin k, |M p.1 p.2| * |v p.1 * v p.2| := habs
    _ ≤ √(∑ p : Fin k × Fin k, |M p.1 p.2| ^ 2) * √(∑ p : Fin k × Fin k, |v p.1 * v p.2| ^ 2) := hcs
    _ = √(sqn M) * (v ⬝ᵥ v) := by rw [hM, hv, Real.sqrt_sq hvv0]

private lemma sqn_orth_mul_left {n k : ℕ} (O : Matrix (Fin n) (Fin n) ℝ)
    (hO : Oᵀ * O = 1) (A : Mat n k) : sqn (O * A) = sqn A := by
  simp only [sqn, frob_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Oᵀ O A, hO, Matrix.one_mul]

private lemma sqn_orth_mul_right {n k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ : Q * Qᵀ = 1) (A : Mat n k) : sqn (A * Q) = sqn A := by
  simp only [sqn, frob_eq_trace, Matrix.transpose_mul]
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc A Q Qᵀ, hQ, Matrix.mul_one, Matrix.trace_mul_comm]

private lemma exists_orth_map_orthonormal_cols {n k : ℕ} (hn : 0 < n) (U U' : Mat n k)
    (hU : Uᵀ * U = 1) (hU' : U'ᵀ * U' = 1) :
    ∃ O : Matrix (Fin n) (Fin n) ℝ, O ∈ orthogonalGroup (Fin n) ℝ ∧ O * U = U' := by
  let toE : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun v => WithLp.toLp 2 v
  let u : Fin k → EuclideanSpace ℝ (Fin n) := fun j => toE (fun r => U r j)
  let u' : Fin k → EuclideanSpace ℝ (Fin n) := fun j => toE (fun r => U' r j)
  have horth : ∀ (W : Mat n k), Wᵀ * W = 1 →
      Orthonormal ℝ (fun j : Fin k => toE (fun r => W r j)) := by
    intro W hW
    rw [orthonormal_iff_ite]
    intro i j
    have hij := congrFun (congrFun hW i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, toE]
    have hcomm : ∑ x : Fin n, W x j * W x i = ∑ x : Fin n, W x i * W x j :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcomm, hij]
  have hu : Orthonormal ℝ u := horth U hU
  have hu' : Orthonormal ℝ u' := horth U' hU'
  -- Extend an orthonormal family `w : Fin k → E` to an orthonormal basis of `E`
  have hext : ∀ (w : Fin k → EuclideanSpace ℝ (Fin n)), Orthonormal ℝ w →
      ∃ (m : ℕ) (b : OrthonormalBasis (Fin k ⊕ Fin m) ℝ (EuclideanSpace ℝ (Fin n))),
        (∀ j, b (Sum.inl j) = w j) ∧ k + m = n := by
    intro w hw
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range w)
    let m : ℕ := Module.finrank ℝ Sᗮ
    let bP : OrthonormalBasis (Fin m) ℝ Sᗮ := stdOrthonormalBasis ℝ Sᗮ
    let v : Fin k ⊕ Fin m → EuclideanSpace ℝ (Fin n) :=
      Sum.elim w (fun l => (bP l : EuclideanSpace ℝ (Fin n)))
    have hv : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      rintro (i | i) (j | j)
      · simp only [v, Sum.elim_inl, Sum.inl.injEq]
        exact (orthonormal_iff_ite.1 hw) i j
      · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        have hi : w i ∈ S := Submodule.subset_span ⟨i, rfl⟩
        exact Submodule.inner_right_of_mem_orthogonal hi (bP j).2
      · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        have hj : w j ∈ S := Submodule.subset_span ⟨j, rfl⟩
        exact Submodule.inner_left_of_mem_orthogonal hj (bP i).2
      · simp only [v, Sum.elim_inr, Sum.inr.injEq]
        exact (orthonormal_iff_ite.1 bP.orthonormal) i j
    have hfinS : Module.finrank ℝ S = k := by
      have hli : LinearIndependent ℝ w := hw.linearIndependent
      have := finrank_span_eq_card hli
      simpa only [S, Fintype.card_fin] using this
    have hsum : k + m = n := by
      have h := Submodule.finrank_add_finrank_orthogonal S
      rw [hfinS, finrank_euclideanSpace_fin] at h
      exact h
    have hne : Nonempty (Fin k ⊕ Fin m) := by
      by_cases hk : 0 < k
      · exact ⟨Sum.inl ⟨0, hk⟩⟩
      · exact ⟨Sum.inr ⟨0, by omega⟩⟩
    have hcard : Fintype.card (Fin k ⊕ Fin m) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin, hsum]
    let b0 := basisOfOrthonormalOfCardEqFinrank hv hcard
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
      have h1 : Submodule.span ℝ (Set.range b0) = ⊤ := b0.span_eq
      have h2 : Set.range b0 = Set.range v := by
        ext x; simp [b0]
      rw [← h2, h1]
    let b : OrthonormalBasis (Fin k ⊕ Fin m) ℝ (EuclideanSpace ℝ (Fin n)) :=
      OrthonormalBasis.mk hv hsp
    refine ⟨m, b, fun j => ?_, hsum⟩
    simp [b, v]
  obtain ⟨m, b1, hb1, hm1⟩ := hext u hu
  obtain ⟨m', b2, hb2, hm2⟩ := hext u' hu'
  have hmm : m = m' := by omega
  let eIdx : Fin k ⊕ Fin m ≃ Fin k ⊕ Fin m' := Equiv.sumCongr (Equiv.refl _) (finCongr hmm)
  let b2' : OrthonormalBasis (Fin k ⊕ Fin m) ℝ (EuclideanSpace ℝ (Fin n)) := b2.reindex eIdx.symm
  have hb2' : ∀ j, b2' (Sum.inl j) = u' j := fun j => by
    simp [b2', eIdx, hb2]
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    b1.repr.trans b2'.repr.symm
  have hLu : ∀ j, L (u j) = u' j := fun j => by
    simp [L, ← hb1 j, hb2' j]
  let eb := EuclideanSpace.basisFun (Fin n) ℝ
  let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c => (L (eb c)).ofLp r
  have hO_mulVec : ∀ v : EuclideanSpace ℝ (Fin n), O *ᵥ v.ofLp = (L v).ofLp := by
    intro v
    have hv : v = ∑ c : Fin n, v.ofLp c • eb c := by
      conv_lhs => rw [← eb.sum_repr v]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [eb]
    ext r
    conv_rhs => rw [hv, map_sum]
    have hsum_apply : ∀ (s : Finset (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin n)),
        (∑ c ∈ s, f c).ofLp r = ∑ c ∈ s, (f c).ofLp r := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp
    rw [hsum_apply]
    simp only [Matrix.mulVec, dotProduct, O, Matrix.of_apply, map_smul]
    exact Finset.sum_congr rfl fun c _ => by change (L (eb c)).ofLp r * v.ofLp c = v.ofLp c * (L (eb c)).ofLp r; ring
  have hO_orth : O ∈ orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, O, Matrix.of_apply]
    have hinner : inner ℝ (L (eb i)) (L (eb j)) = inner ℝ (eb i) (eb j) := L.inner_map_map _ _
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [star_trivial, dotProduct] at hinner
    have hcomm : ∑ x : Fin n, (L (eb i)).ofLp x * (L (eb j)).ofLp x =
        ∑ x : Fin n, (L (eb j)).ofLp x * (L (eb i)).ofLp x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcomm, hinner]
    have heb : inner ℝ (eb i) (eb j) = if i = j then 1 else 0 := (orthonormal_iff_ite.1 eb.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at heb
    simpa only [star_trivial, dotProduct] using heb
  refine ⟨O, hO_orth, ?_⟩
  ext r j
  have hcol := congrFun (hO_mulVec (u j)) r
  rw [hLu j] at hcol
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, u, u', toE, WithLp.ofLp_toLp] using hcol

private lemma sqn_sqrt_diff_le {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (QA QB Asq Bsq A B : Matrix (Fin k) (Fin k) ℝ) (a b : Fin k → ℝ)
    (hQA1 : QAᵀ * QA = 1) (hQA2 : QA * QAᵀ = 1)
    (hQB1 : QBᵀ * QB = 1) (hQB2 : QB * QBᵀ = 1)
    (hAsq : Asq = QA * Matrix.diagonal a * QAᵀ)
    (hBsq : Bsq = QB * Matrix.diagonal b * QBᵀ)
    (hAsq_sq : Asq * Asq = A) (hBsq_sq : Bsq * Bsq = B)
    (ha : ∀ i, √(lam / 2) ≤ a i) (hb : ∀ j, √(lam / 2) ≤ b j) :
    2 * lam * sqn (Asq - Bsq) ≤ sqn (A - B) := by
  have hAB_D : A - B = Asq * (Asq - Bsq) + (Asq - Bsq) * Bsq := by
    rw [← hAsq_sq, ← hBsq_sq, Matrix.mul_sub, Matrix.sub_mul]; abel
  have h1 : QAᵀ * Asq = Matrix.diagonal a * QAᵀ := by
    rw [hAsq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQA1, Matrix.one_mul]
  have h2 : Bsq * QB = QB * Matrix.diagonal b := by
    rw [hBsq, Matrix.mul_assoc, Matrix.mul_assoc, hQB1, Matrix.mul_one]
  have hmat : QAᵀ * (A - B) * QB =
      Matrix.diagonal a * (QAᵀ * (Asq - Bsq) * QB) +
      (QAᵀ * (Asq - Bsq) * QB) * Matrix.diagonal b := by
    rw [hAB_D, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · calc QAᵀ * (Asq * (Asq - Bsq)) * QB = (QAᵀ * Asq) * (Asq - Bsq) * QB := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal a * (QAᵀ * (Asq - Bsq) * QB) := by rw [h1]; simp [Matrix.mul_assoc]
    · calc QAᵀ * ((Asq - Bsq) * Bsq) * QB = QAᵀ * (Asq - Bsq) * (Bsq * QB) := by simp [Matrix.mul_assoc]
        _ = (QAᵀ * (Asq - Bsq) * QB) * Matrix.diagonal b := by rw [h2]; simp [Matrix.mul_assoc]
  have hn1 : sqn (QAᵀ * (A - B) * QB) = sqn (A - B) := by
    rw [sqn_orth_mul_right QB hQB2, sqn_orth_mul_left QAᵀ (by simpa using hQA2)]
  have hn2 : sqn (QAᵀ * (Asq - Bsq) * QB) = sqn (Asq - Bsq) := by
    rw [sqn_orth_mul_right QB hQB2, sqn_orth_mul_left QAᵀ (by simpa using hQA2)]
  rw [← hn1, ← hn2]
  simp only [sqn, frob, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hentry : (QAᵀ * (A - B) * QB) i j = (a i + b j) * (QAᵀ * (Asq - Bsq) * QB) i j := by
    rw [hmat, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  rw [hentry]
  have hsq_ge : 2 * lam ≤ (a i + b j) ^ 2 := by
    have hsum_ge : 2 * √(lam / 2) ≤ a i + b j := by linarith [ha i, hb j]
    have h0 : 0 ≤ 2 * √(lam / 2) := by positivity
    have hsq1 : (2 * √(lam / 2)) ^ 2 = 2 * lam := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith
  have hsqd : 0 ≤ (QAᵀ * (Asq - Bsq) * QB) i j * (QAᵀ * (Asq - Bsq) * QB) i j := mul_self_nonneg _
  nlinarith

private lemma rotinv_align {n k : ℕ} (hn : 0 < n) {QR : Matrix (Fin k) (Fin k) ℝ} {lam δ : ℝ}
    (hlam : 0 < lam) (hQR : ∀ v : Fin k → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (QR *ᵥ v))
    (hδ : δ ∈ Ioc 0 (lam / 2)) {y y' : Mat n k}
    (hy : √(sqn ((n : ℝ)⁻¹ • (yᵀ * y) - QR)) ≤ δ)
    (hy' : √(sqn ((n : ℝ)⁻¹ • (y'ᵀ * y') - QR)) ≤ δ) :
    ∃ O : Matrix (Fin n) (Fin n) ℝ, O ∈ orthogonalGroup (Fin n) ℝ ∧
      √(sqn (O * y - y')) ≤ δ * √(2 * (n : ℝ) / lam) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let A : Matrix (Fin k) (Fin k) ℝ := (n : ℝ)⁻¹ • (yᵀ * y)
  let B : Matrix (Fin k) (Fin k) ℝ := (n : ℝ)⁻¹ • (y'ᵀ * y')
  have hAh : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [A, Matrix.transpose_smul, Matrix.transpose_mul]
  have hBh : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [B, Matrix.transpose_smul, Matrix.transpose_mul]
  have hev_ge : ∀ (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.IsHermitian),
      √(sqn (M - QR)) ≤ δ → ∀ i : Fin k, lam / 2 ≤ hM.eigenvalues i := by
    intro M hM hMδ i
    let v : Fin k → ℝ := (hM.eigenvectorBasis i).ofLp
    have hnorm : v ⬝ᵥ v = 1 := by
      have h1 : inner ℝ (hM.eigenvectorBasis i) (hM.eigenvectorBasis i) = 1 := by
        simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa only [star_trivial, v] using h1
    have hMv : M *ᵥ v = hM.eigenvalues i • v := by
      simpa [v] using hM.mulVec_eigenvectorBasis i
    have hdot : v ⬝ᵥ (M *ᵥ v) = hM.eigenvalues i := by
      rw [hMv, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
    have hdiff : v ⬝ᵥ (M *ᵥ v) - v ⬝ᵥ (QR *ᵥ v) = v ⬝ᵥ ((M - QR) *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    have habs : |v ⬝ᵥ ((M - QR) *ᵥ v)| ≤ δ := by
      have h1 := dotProduct_mulVec_abs_le_frob (M - QR) v
      rw [hnorm, mul_one] at h1
      exact h1.trans hMδ
    have hqr := hQR v
    rw [hnorm, mul_one] at hqr
    linarith [(abs_le.1 habs).1, hδ.2]
  have hevA : ∀ i, lam / 2 ≤ hAh.eigenvalues i := hev_ge A hAh hy
  have hevB : ∀ i, lam / 2 ≤ hBh.eigenvalues i := hev_ge B hBh hy'
  let QA : Matrix (Fin k) (Fin k) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let QB : Matrix (Fin k) (Fin k) ℝ := (hBh.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hQA_orth1 : QAᵀ * QA = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.1 hAh.eigenvectorUnitary.2
    simpa [QA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQA_orth2 : QA * QAᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.1 hAh.eigenvectorUnitary.2
    simpa [QA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQB_orth1 : QBᵀ * QB = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.1 hBh.eigenvectorUnitary.2
    simpa [QB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQB_orth2 : QB * QBᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.1 hBh.eigenvectorUnitary.2
    simpa [QB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hA_spec : A = QA * Matrix.diagonal hAh.eigenvalues * QAᵀ := by
    have h := hAh.spectral_theorem
    simpa [QA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hB_spec : B = QB * Matrix.diagonal hBh.eigenvalues * QBᵀ := by
    have h := hBh.spectral_theorem
    simpa [QB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let Asq : Matrix (Fin k) (Fin k) ℝ := QA * Matrix.diagonal (fun i => √(hAh.eigenvalues i)) * QAᵀ
  let Bsq : Matrix (Fin k) (Fin k) ℝ := QB * Matrix.diagonal (fun i => √(hBh.eigenvalues i)) * QBᵀ
  let Asq_inv : Matrix (Fin k) (Fin k) ℝ := QA * Matrix.diagonal (fun i => (√(hAh.eigenvalues i))⁻¹) * QAᵀ
  let Bsq_inv : Matrix (Fin k) (Fin k) ℝ := QB * Matrix.diagonal (fun i => (√(hBh.eigenvalues i))⁻¹) * QBᵀ
  have hAsq_sym : Asqᵀ = Asq := by
    simp [Asq, Matrix.transpose_mul, Matrix.mul_assoc]
  have hBsq_sym : Bsqᵀ = Bsq := by
    simp [Bsq, Matrix.transpose_mul, Matrix.mul_assoc]
  have hAsq_inv_sym : Asq_invᵀ = Asq_inv := by
    simp [Asq_inv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hBsq_inv_sym : Bsq_invᵀ = Bsq_inv := by
    simp [Bsq_inv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hAsq_sq : Asq * Asq = A := by
    rw [hA_spec]
    calc Asq * Asq
        = QA * Matrix.diagonal (fun i => √(hAh.eigenvalues i)) * (QAᵀ * QA) *
            Matrix.diagonal (fun i => √(hAh.eigenvalues i)) * QAᵀ := by simp [Asq, Matrix.mul_assoc]
      _ = QA * (Matrix.diagonal (fun i => √(hAh.eigenvalues i)) *
            Matrix.diagonal (fun i => √(hAh.eigenvalues i))) * QAᵀ := by
          rw [hQA_orth1, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = QA * Matrix.diagonal hAh.eigenvalues * QAᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i; exact Real.mul_self_sqrt (by linarith [hevA i])
  have hBsq_sq : Bsq * Bsq = B := by
    rw [hB_spec]
    calc Bsq * Bsq
        = QB * Matrix.diagonal (fun i => √(hBh.eigenvalues i)) * (QBᵀ * QB) *
            Matrix.diagonal (fun i => √(hBh.eigenvalues i)) * QBᵀ := by simp [Bsq, Matrix.mul_assoc]
      _ = QB * (Matrix.diagonal (fun i => √(hBh.eigenvalues i)) *
            Matrix.diagonal (fun i => √(hBh.eigenvalues i))) * QBᵀ := by
          rw [hQB_orth1, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = QB * Matrix.diagonal hBh.eigenvalues * QBᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i; exact Real.mul_self_sqrt (by linarith [hevB i])
  have hAsq_mul_inv : Asq_inv * Asq = 1 := by
    calc Asq_inv * Asq
        = QA * Matrix.diagonal (fun i => (√(hAh.eigenvalues i))⁻¹) * (QAᵀ * QA) *
            Matrix.diagonal (fun i => √(hAh.eigenvalues i)) * QAᵀ := by
          simp [Asq, Asq_inv, Matrix.mul_assoc]
      _ = QA * (Matrix.diagonal (fun i => (√(hAh.eigenvalues i))⁻¹) *
            Matrix.diagonal (fun i => √(hAh.eigenvalues i))) * QAᵀ := by
          rw [hQA_orth1, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = QA * 1 * QAᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; ext i
          exact inv_mul_cancel₀ (Real.sqrt_pos.2 (by linarith [hevA i])).ne'
      _ = 1 := by rw [Matrix.mul_one, hQA_orth2]
  have hBsq_mul_inv : Bsq_inv * Bsq = 1 := by
    calc Bsq_inv * Bsq
        = QB * Matrix.diagonal (fun i => (√(hBh.eigenvalues i))⁻¹) * (QBᵀ * QB) *
            Matrix.diagonal (fun i => √(hBh.eigenvalues i)) * QBᵀ := by
          simp [Bsq, Bsq_inv, Matrix.mul_assoc]
      _ = QB * (Matrix.diagonal (fun i => (√(hBh.eigenvalues i))⁻¹) *
            Matrix.diagonal (fun i => √(hBh.eigenvalues i))) * QBᵀ := by
          rw [hQB_orth1, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = QB * 1 * QBᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; ext i
          exact inv_mul_cancel₀ (Real.sqrt_pos.2 (by linarith [hevB i])).ne'
      _ = 1 := by rw [Matrix.mul_one, hQB_orth2]
  let U : Mat n k := (√(n : ℝ))⁻¹ • (y * Asq_inv)
  let U' : Mat n k := (√(n : ℝ))⁻¹ • (y' * Bsq_inv)
  have hU_orth : Uᵀ * U = 1 := by
    have hsn : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hn0.le]
    calc Uᵀ * U
        = ((√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹) • (Asq_invᵀ * (yᵀ * y) * Asq_inv) := by
          simp only [U, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = Asq_inv * A * Asq_inv := by
          rw [hsn, hAsq_inv_sym]; simp [A, Matrix.mul_assoc]
      _ = (Asq_inv * Asq) * (Asq * Asq_inv) := by
          rw [← hAsq_sq]; simp [Matrix.mul_assoc]
      _ = 1 := by
          have hright : Asq * Asq_inv = 1 := by
            have := congrArg Matrix.transpose hAsq_mul_inv
            simpa [Matrix.transpose_mul, hAsq_sym, hAsq_inv_sym] using this
          rw [hAsq_mul_inv, hright, Matrix.mul_one]
  have hU'_orth : U'ᵀ * U' = 1 := by
    have hsn : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hn0.le]
    calc U'ᵀ * U'
        = ((√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹) • (Bsq_invᵀ * (y'ᵀ * y') * Bsq_inv) := by
          simp only [U', Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = Bsq_inv * B * Bsq_inv := by
          rw [hsn, hBsq_inv_sym]; simp [B, Matrix.mul_assoc]
      _ = (Bsq_inv * Bsq) * (Bsq * Bsq_inv) := by
          rw [← hBsq_sq]; simp [Matrix.mul_assoc]
      _ = 1 := by
          have hright : Bsq * Bsq_inv = 1 := by
            have := congrArg Matrix.transpose hBsq_mul_inv
            simpa [Matrix.transpose_mul, hBsq_sym, hBsq_inv_sym] using this
          rw [hBsq_mul_inv, hright, Matrix.mul_one]
  have hy_eq : U * (√(n : ℝ) • Asq) = y := by
    simp only [U, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.2 hn0).ne', one_smul, Matrix.mul_assoc, hAsq_mul_inv, Matrix.mul_one]
  have hy'_eq : U' * (√(n : ℝ) • Bsq) = y' := by
    simp only [U', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.2 hn0).ne', one_smul, Matrix.mul_assoc, hBsq_mul_inv, Matrix.mul_one]
  obtain ⟨O, hO_orth, hOU⟩ := exists_orth_map_orthonormal_cols hn U U' hU_orth hU'_orth
  refine ⟨O, hO_orth, ?_⟩
  have hdiff_eq : O * y - y' = √(n : ℝ) • (U' * (Asq - Bsq)) := by
    conv_lhs => rw [← hy_eq, ← hy'_eq]
    rw [← Matrix.mul_assoc, hOU, Matrix.mul_smul, Matrix.mul_smul, ← smul_sub, ← Matrix.mul_sub]
  have hsq_diff : sqn (O * y - y') = (n : ℝ) * sqn (Asq - Bsq) := by
    rw [hdiff_eq]
    simp only [sqn, frob_eq_trace, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hn0.le, trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_assoc (Asq - Bsq)ᵀ U'ᵀ, ← Matrix.mul_assoc U'ᵀ U', hU'_orth, Matrix.one_mul]
  have hsq_D : 2 * lam * sqn (Asq - Bsq) ≤ sqn (A - B) :=
    sqn_sqrt_diff_le hlam QA QB Asq Bsq A B (fun i => √(hAh.eigenvalues i)) (fun i => √(hBh.eigenvalues i))
      hQA_orth1 hQA_orth2 hQB_orth1 hQB_orth2 rfl rfl hAsq_sq hBsq_sq
      (fun i => Real.sqrt_le_sqrt (hevA i)) (fun j => Real.sqrt_le_sqrt (hevB j))
  have hAB_le : √(sqn (A - B)) ≤ 2 * δ := by
    have htri : √(sqn (A - B)) ≤ √(sqn (A - QR)) + √(sqn (B - QR)) := by
      have hsub : A - B = (A - QR) - (B - QR) := by abel
      rw [hsub]
      have hsq : sqn ((A - QR) - (B - QR)) =
          sqn (A - QR) - 2 * frob (A - QR) (B - QR) + sqn (B - QR) := by
        simp only [sqn, frob, Matrix.sub_apply]
        calc ∑ i, ∑ j, ((A i j - QR i j) - (B i j - QR i j)) * ((A i j - QR i j) - (B i j - QR i j))
            = ∑ i, ∑ j, ((A i j - QR i j) * (A i j - QR i j) -
                2 * ((A i j - QR i j) * (B i j - QR i j)) + (B i j - QR i j) * (B i j - QR i j)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hcs := abs_frob_le (A - QR) (B - QR)
      have hneg := (abs_le.1 hcs).1
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hnnA : 0 ≤ sqn (A - QR) := frob_self_nonneg (A - QR)
      have hnnB : 0 ≤ sqn (B - QR) := frob_self_nonneg (B - QR)
      rw [add_sq, Real.sq_sqrt hnnA, Real.sq_sqrt hnnB, hsq]
      change sqn (A - QR) - 2 * frob (A - QR) (B - QR) + sqn (B - QR) ≤
        sqn (A - QR) + 2 * √(frob (A - QR) (A - QR)) * √(frob (B - QR) (B - QR)) + sqn (B - QR)
      linarith
    linarith
  have hAB_sq : sqn (A - B) ≤ 4 * δ ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg (sqn (A - B))) hAB_le 2
    have hnn : 0 ≤ sqn (A - B) := frob_self_nonneg (A - B)
    rw [Real.sq_sqrt hnn] at h
    linarith
  have hD_sq : sqn (Asq - Bsq) ≤ 2 * δ ^ 2 / lam := by
    rw [le_div_iff₀ hlam]
    linarith
  have hδ0 : 0 ≤ δ := hδ.1.le
  rw [hsq_diff, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hnn2 : 0 ≤ 2 * (n : ℝ) / lam := by positivity
  rw [mul_pow, Real.sq_sqrt hnn2]
  have h1 : (n : ℝ) * sqn (Asq - Bsq) ≤ (n : ℝ) * (2 * δ ^ 2 / lam) :=
    mul_le_mul_of_nonneg_left hD_sq hn0.le
  have h2 : (n : ℝ) * (2 * δ ^ 2 / lam) = δ ^ 2 * (2 * (n : ℝ) / lam) := by ring
  linarith

private lemma measureReal_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

private def rotGridCode {n k : ℕ} (m : ℕ) (y : Mat n k) : Fin n × Fin k → ℤ :=
  fun rc => ⌊(2 : ℝ) ^ m * y rc.1 rc.2⌋

private def rotGridVal {n k : ℕ} (m : ℕ) (z : Fin n × Fin k → ℤ) : Mat n k :=
  fun r c => (z (r, c) : ℝ) / (2 : ℝ) ^ m

private lemma rotinv_eval_aemeasurable {α : Type*} [MeasurableSpace α] {μA : Measure α}
    [SFinite μA] {n k : ℕ} (hn : 0 < n) {QL : Matrix (Fin k) (Fin k) ℝ} {Cf : ℝ}
    {ν : Measure (Mat n k → ℝ)} (hν : InvLaw n k QL Cf ν)
    {Y : α → Mat n k} (hY : Measurable Y) :
    AEMeasurable (fun p : α × (Mat n k → ℝ) => p.2 (Y p.1)) (μA.prod ν) := by
  have : IsProbabilityMeasure ν := hν.prob
  let f : ℕ → α × (Mat n k → ℝ) → ℝ := fun m p => p.2 (rotGridVal m (rotGridCode m (Y p.1)))
  have hf_meas : ∀ m, Measurable (f m) := by
    intro m s hs
    have hpre : f m ⁻¹' s =
        ⋃ z : Fin n × Fin k → ℤ,
          ((rotGridCode m ∘ Y) ⁻¹' {z}) ×ˢ ((fun Φ : Mat n k → ℝ => Φ (rotGridVal m z)) ⁻¹' s) := by
      ext ⟨a, Φ⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
        Function.comp_apply, f]
      exact ⟨fun h => ⟨rotGridCode m (Y a), rfl, h⟩, fun ⟨z, hz, h⟩ => hz ▸ h⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun z => MeasurableSet.prod ?_ ((measurable_pi_apply (rotGridVal m z)) hs)
    have hcode : (rotGridCode m ∘ Y) ⁻¹' {z} =
        ⋂ rc : Fin n × Fin k, {a | ⌊(2 : ℝ) ^ m * (Y a) rc.1 rc.2⌋ = z rc} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, Set.mem_iInter,
        Set.mem_ofPred_eq, funext_iff, rotGridCode]
    rw [hcode]
    refine MeasurableSet.iInter fun rc => ?_
    have h1 : Measurable (fun a => ⌊(2 : ℝ) ^ m * (Y a) rc.1 rc.2⌋) :=
      Int.measurable_floor.comp (measurable_const.mul
        ((measurable_pi_apply rc.2).comp ((measurable_pi_apply rc.1).comp hY)))
    exact h1 (MeasurableSet.singleton (z rc))
  have hae : ∀ᵐ p ∂(μA.prod ν), Tendsto (fun m => f m p) atTop (𝓝 (p.2 (Y p.1))) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hν.form] with p hform
    obtain ⟨htr0, hlip, _⟩ := rotinv_lip_of_form hn hform
    have hbound : ∀ m, |f m p - p.2 (Y p.1)| ≤ √((n : ℝ) * trace QL) * (√((n * k : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
      intro m
      refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      have hsq : sqn (rotGridVal m (rotGridCode m (Y p.1)) - Y p.1) ≤
          ((n * k : ℕ) : ℝ) / ((2 : ℝ) ^ m) ^ 2 := by
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hent : ∀ r c, |rotGridVal m (rotGridCode m (Y p.1)) r c - Y p.1 r c| ≤ 1 / (2 : ℝ) ^ m := by
          intro r c
          simp only [rotGridVal, rotGridCode]
          have h1 : (⌊(2 : ℝ) ^ m * Y p.1 r c⌋ : ℝ) ≤ (2 : ℝ) ^ m * Y p.1 r c := Int.floor_le _
          have h2 : (2 : ℝ) ^ m * Y p.1 r c - 1 < (⌊(2 : ℝ) ^ m * Y p.1 r c⌋ : ℝ) := Int.sub_one_lt_floor _
          have h3 : (⌊(2 : ℝ) ^ m * Y p.1 r c⌋ : ℝ) / (2 : ℝ) ^ m ≤ Y p.1 r c :=
            (div_le_iff₀ h2m).2 (by linarith)
          have h4 : Y p.1 r c - 1 / (2 : ℝ) ^ m ≤ (⌊(2 : ℝ) ^ m * Y p.1 r c⌋ : ℝ) / (2 : ℝ) ^ m := by
            rw [le_div_iff₀ h2m, sub_mul, div_mul_cancel₀ _ h2m.ne']
            linarith
          rw [abs_le]
          constructor <;> linarith
        simp only [sqn, frob, Matrix.sub_apply]
        calc ∑ r : Fin n, ∑ c : Fin k,
              (rotGridVal m (rotGridCode m (Y p.1)) r c - Y p.1 r c) *
              (rotGridVal m (rotGridCode m (Y p.1)) r c - Y p.1 r c)
            ≤ ∑ _r : Fin n, ∑ _c : Fin k, (1 / (2 : ℝ) ^ m) ^ 2 := by
              refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
              have h := hent r c
              have hsq1 : (rotGridVal m (rotGridCode m (Y p.1)) r c - Y p.1 r c) *
                  (rotGridVal m (rotGridCode m (Y p.1)) r c - Y p.1 r c) =
                  |rotGridVal m (rotGridCode m (Y p.1)) r c - Y p.1 r c| ^ 2 := by
                rw [sq_abs, pow_two]
              rw [hsq1]
              exact pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = ((n * k : ℕ) : ℝ) / ((2 : ℝ) ^ m) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
              ring
      refine (Real.sqrt_le_sqrt hsq).trans (le_of_eq ?_)
      rw [Real.sqrt_div (Nat.cast_nonneg (n * k)), Real.sqrt_sq (by positivity)]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend0 : Tendsto (fun m : ℕ => √((n : ℝ) * trace QL) * (√((n * k : ℕ) : ℝ) / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 : Tendsto (fun m : ℕ => (√((n : ℝ) * trace QL) * √((n * k : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using hpow.const_mul (√((n : ℝ) * trace QL) * √((n * k : ℕ) : ℝ))
      refine h1.congr fun m => by rw [div_pow, one_pow]; ring
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend0 ε hε)
    refine ⟨N, fun m hm => ?_⟩
    have hNm := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNm
    rw [Real.dist_eq]
    exact (hbound m).trans_lt hNm
  exact aemeasurable_of_tendsto_metrizable_ae atTop (fun m => (hf_meas m).aemeasurable) hae

private def rotPsi {n k : ℕ} (ν : Measure (Mat n k → ℝ)) (c : ℝ) (y : Mat n k) : ℝ :=
  ν.real {Φ | Φ y ≤ c}

private lemma rotPsi_aemeasurable {α : Type*} [MeasurableSpace α] {μA : Measure α}
    [SFinite μA] {n k : ℕ} (hn : 0 < n) {QL : Matrix (Fin k) (Fin k) ℝ} {Cf : ℝ}
    {ν : Measure (Mat n k → ℝ)} (hν : InvLaw n k QL Cf ν)
    {Y : α → Mat n k} (hY : Measurable Y) (c : ℝ) :
    AEMeasurable (fun a => rotPsi ν c (Y a)) μA := by
  have : IsProbabilityMeasure ν := hν.prob
  have hev := rotinv_eval_aemeasurable (μA := μA) hn hν hY
  have hs : NullMeasurableSet {p : α × (Mat n k → ℝ) | p.2 (Y p.1) ≤ c} (μA.prod ν) :=
    hev.nullMeasurable measurableSet_Iic
  have hind : AEMeasurable ({p : α × (Mat n k → ℝ) | p.2 (Y p.1) ≤ c}.indicator (fun _ => (1 : ENNReal))) (μA.prod ν) :=
    aemeasurable_const.indicator₀ hs
  have hlin : AEMeasurable (fun a => ∫⁻ Φ, ({p : α × (Mat n k → ℝ) | p.2 (Y p.1) ≤ c}.indicator (fun _ => (1 : ENNReal))) (a, Φ) ∂ν) μA :=
    hind.lintegral_prod_right'
  have heq : (fun a => (∫⁻ Φ, ({p : α × (Mat n k → ℝ) | p.2 (Y p.1) ≤ c}.indicator (fun _ => (1 : ENNReal))) (a, Φ) ∂ν).toReal) =
      fun a => rotPsi ν c (Y a) := by
    funext a
    simp only [rotPsi, Measure.real]
    congr 1
    have hmeas : MeasurableSet {Φ : Mat n k → ℝ | Φ (Y a) ≤ c} :=
      measurableSet_le (measurable_pi_apply (Y a)) measurable_const
    rw [← MeasureTheory.lintegral_indicator_one hmeas]
    refine lintegral_congr fun Φ => ?_
    by_cases h : Φ (Y a) ≤ c <;> simp [Set.indicator, h]
  rw [← heq]
  exact ENNReal.measurable_toReal.comp_aemeasurable hlin

private lemma rotPsi_compl_ennreal {n k : ℕ} (ν : Measure (Mat n k → ℝ)) [IsProbabilityMeasure ν]
    (c : ℝ) (y : Mat n k) :
    ν {φ | c < φ y} = ENNReal.ofReal (1 - rotPsi ν c y) := by
  have hms : MeasurableSet {φ : Mat n k → ℝ | φ y ≤ c} :=
    measurableSet_le (measurable_pi_apply y) measurable_const
  have hcompl : {φ : Mat n k → ℝ | c < φ y} = {φ | φ y ≤ c}ᶜ := by
    ext φ; simp [not_le]
  rw [hcompl, prob_compl_eq_one_sub hms]
  have hne : ν {φ | φ y ≤ c} ≠ ⊤ := measure_ne_top _ _
  rw [rotPsi, Measure.real, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hne]

private lemma lintegral_fin_prod_eq_prod {α : Type*} [MeasurableSpace α] {M : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] (f : Fin M → α → ENNReal)
    (hfm : ∀ i, AEMeasurable (f i) μ) :
    ∫⁻ x : Fin M → α, (∏ i : Fin M, f i (x i)) ∂(Measure.pi fun _ => μ) =
      ∏ i : Fin M, ∫⁻ a, f i a ∂μ := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (0 : Fin (m + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (0 : Fin (m + 1))
    have hpull : ∫⁻ x : Fin (m + 1) → α, (∏ i : Fin (m + 1), f i (x i)) ∂(Measure.pi fun _ => μ) =
        ∫⁻ q : α × (Fin m → α), (f 0 q.1 * ∏ j : Fin m, f j.succ (q.2 j)) ∂(μ.prod (Measure.pi fun _ => μ)) := by
      have h1 := hmp.lintegral_comp_emb e.measurableEmbedding
        (fun q : α × (Fin m → α) => f 0 q.1 * ∏ j : Fin m, f j.succ (q.2 j))
      rw [← h1]
      refine lintegral_congr fun x => ?_
      simp [Fin.prod_univ_succ, Fin.tail_def]
    rw [hpull]
    have ha1 : AEMeasurable (fun q : α × (Fin m → α) => f 0 q.1) (μ.prod (Measure.pi fun _ => μ)) :=
      (hfm 0).comp_quasiMeasurePreserving MeasureTheory.measurePreserving_fst.quasiMeasurePreserving
    have hprod_m : AEMeasurable (fun y : Fin m → α => ∏ j : Fin m, f j.succ (y j)) (Measure.pi fun _ => μ) :=
      Finset.aemeasurable_fun_prod Finset.univ fun j _ =>
        (hfm j.succ).comp_quasiMeasurePreserving
          (measurePreserving_eval (fun _ : Fin m => μ) j).quasiMeasurePreserving
    have ha2 : AEMeasurable (fun q : α × (Fin m → α) => ∏ j : Fin m, f j.succ (q.2 j))
        (μ.prod (Measure.pi fun _ => μ)) :=
      hprod_m.comp_quasiMeasurePreserving MeasureTheory.measurePreserving_snd.quasiMeasurePreserving
    have ha12 : AEMeasurable (fun q : α × (Fin m → α) => f 0 q.1 * ∏ j : Fin m, f j.succ (q.2 j))
        (μ.prod (Measure.pi fun _ => μ)) := ha1.mul ha2
    rw [MeasureTheory.lintegral_prod _ ha12]
    simp_rw [lintegral_const_mul'' _ hprod_m]
    rw [ih (fun j => f j.succ) (fun j => hfm j.succ), lintegral_mul_const'' _ (hfm 0), Fin.prod_univ_succ]

private lemma measurable_Xc_mul_right {n p k : ℕ} (ω : Noise n p k → ℝ) :
    Measurable (fun R1 : Mat p k => Xc ω * R1) := by
  refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun b _ =>
    measurable_const.mul ((measurable_pi_apply a).comp (measurable_pi_apply b))

private lemma rotinv_tail_v1 {n p k M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {QL : Matrix (Fin k) (Fin k) ℝ} {Cf : ℝ}
    (ρ : Measure (Mat p k)) [IsProbabilityMeasure ρ]
    (ν : Measure (Mat n k → ℝ)) (hν : InvLaw n k QL Cf ν) (c : ℝ) :
    (RotModel.μ (M := M) ρ ν).real {y | c < RotModel.v1 hM y} =
      ∫ ω, (∫ R1, (1 - rotPsi ν c (Xc ω * R1)) ∂ρ) ^ M ∂(gam n p k) := by
  have : IsProbabilityMeasure ν := hν.prob
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let μR : Measure (Fin M → Mat p k) := Measure.pi fun _ => ρ
  let μΦ : Measure (Fin M → (Mat n k → ℝ)) := Measure.pi fun _ => ν
  have hμ_eq : RotModel.μ (M := M) ρ ν = (gam n p k).prod (μR.prod μΦ) := rfl
  have hXc_meas : Measurable (fun q : (Noise n p k → ℝ) × Mat p k => Xc q.1 * q.2) := by
    refine Continuous.measurable ?_
    refine continuous_pi fun r => continuous_pi fun a => ?_
    simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
    fun_prop
  -- Each coordinate `y ↦ y.2.2 i (Xc y.1 * y.2.1 i)` is AEMeasurable
  have hcoord_aem : ∀ i : Fin M,
      AEMeasurable (fun y : RotModel.Ω n p k M => y.2.2 i (Xc y.1 * y.2.1 i)) (RotModel.μ (M := M) ρ ν) := by
    intro i
    let proj : RotModel.Ω n p k M → ((Noise n p k → ℝ) × Mat p k) × (Mat n k → ℝ) :=
      fun y => ((y.1, y.2.1 i), y.2.2 i)
    have hmp : MeasurePreserving proj (RotModel.μ (M := M) ρ ν) (((gam n p k).prod ρ).prod ν) := by
      have hmpR : MeasurePreserving (fun R : Fin M → Mat p k => R i) μR ρ :=
        measurePreserving_eval (fun _ : Fin M => ρ) i
      have hmpΦ : MeasurePreserving (fun Φ : Fin M → (Mat n k → ℝ) => Φ i) μΦ ν :=
        measurePreserving_eval (fun _ : Fin M => ν) i
      have h1 : MeasurePreserving (fun y : RotModel.Ω n p k M => (y.1, (y.2.1 i, y.2.2 i)))
          (RotModel.μ (M := M) ρ ν) ((gam n p k).prod (ρ.prod ν)) :=
        (MeasurePreserving.id (gam n p k)).prod (hmpR.prod hmpΦ)
      have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Noise n p k → ℝ) (β := Mat p k) (γ := Mat n k → ℝ)).symm
          ((gam n p k).prod (ρ.prod ν)) (((gam n p k).prod ρ).prod ν) :=
        (MeasureTheory.measurePreserving_prodAssoc (gam n p k) ρ ν).symm
      exact h2.comp h1
    exact (rotinv_eval_aemeasurable (μA := (gam n p k).prod ρ) hn hν hXc_meas).comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving
  have hset_eq : {y : RotModel.Ω n p k M | c < RotModel.v1 hM y} =
      ⋂ i : Fin M, {y | c < y.2.2 i (Xc y.1 * y.2.1 i)} := by
    ext y
    simp only [RotModel.v1, Set.mem_ofPred_eq, Set.mem_iInter, Finset.lt_inf'_iff, Finset.mem_univ,
      forall_const]
  have hnull : NullMeasurableSet {y : RotModel.Ω n p k M | c < RotModel.v1 hM y} (RotModel.μ (M := M) ρ ν) := by
    rw [hset_eq]
    exact NullMeasurableSet.iInter fun i => (hcoord_aem i).nullMeasurable measurableSet_Ioi
  let ind : RotModel.Ω n p k M → ENNReal :=
    {y | c < RotModel.v1 hM y}.indicator (fun _ => (1 : ENNReal))
  have hind_aem : AEMeasurable ind (RotModel.μ (M := M) ρ ν) :=
    aemeasurable_const.indicator₀ hnull
  have hind_prod : ∀ ω R Φ,
      ind (ω, R, Φ) = ∏ i : Fin M, ({φ : Mat n k → ℝ | c < φ (Xc ω * R i)}.indicator (fun _ => (1 : ENNReal))) (Φ i) := by
    intro ω R Φ
    by_cases h : ∀ i : Fin M, c < Φ i (Xc ω * R i)
    · have hm : (ω, R, Φ) ∈ {y : RotModel.Ω n p k M | c < RotModel.v1 hM y} := by
        rw [hset_eq]; exact Set.mem_iInter.2 h
      simp only [ind, Set.indicator_of_mem hm]
      symm; refine Finset.prod_eq_one fun i _ => ?_
      have hi : Φ i ∈ {φ : Mat n k → ℝ | c < φ (Xc ω * R i)} := h i
      simp [Set.indicator_of_mem hi]
    · have hm : (ω, R, Φ) ∉ {y : RotModel.Ω n p k M | c < RotModel.v1 hM y} := by
        rw [hset_eq]; exact fun h' => h (Set.mem_iInter.1 h')
      simp only [ind, Set.indicator_of_notMem hm]
      push Not at h
      obtain ⟨i, hi⟩ := h
      symm; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hi' : Φ i ∉ {φ : Mat n k → ℝ | c < φ (Xc ω * R i)} := not_lt.2 hi
      simp [Set.indicator_of_notMem hi']
  have hω_aem_all : ∀ ω : Noise n p k → ℝ,
      AEMeasurable (fun q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) => ind (ω, q.1, q.2)) (μR.prod μΦ) := by
    intro ω
    have hY : Measurable (fun R1 : Mat p k => Xc ω * R1) :=
      measurable_Xc_mul_right ω
    have hci : ∀ i : Fin M,
        AEMeasurable (fun q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) => q.2 i (Xc ω * q.1 i)) (μR.prod μΦ) := by
      intro i
      have hmp : MeasurePreserving (fun q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) => (q.1 i, q.2 i))
          (μR.prod μΦ) (ρ.prod ν) :=
        (measurePreserving_eval (fun _ : Fin M => ρ) i).prod (measurePreserving_eval (fun _ : Fin M => ν) i)
      exact (rotinv_eval_aemeasurable (μA := ρ) hn hν hY).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    have hns : NullMeasurableSet {q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) |
        ∀ i : Fin M, c < q.2 i (Xc ω * q.1 i)} (μR.prod μΦ) := by
      have heq : {q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) | ∀ i : Fin M, c < q.2 i (Xc ω * q.1 i)} =
          ⋂ i : Fin M, {q | c < q.2 i (Xc ω * q.1 i)} := by
        ext q; simp
      rw [heq]
      exact NullMeasurableSet.iInter fun i => (hci i).nullMeasurable measurableSet_Ioi
    have heq_f : (fun q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) => ind (ω, q.1, q.2)) =
        {q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) | ∀ i : Fin M, c < q.2 i (Xc ω * q.1 i)}.indicator
          (fun _ => (1 : ENNReal)) := by
      funext ⟨R, Φ⟩
      by_cases h : ∀ i : Fin M, c < Φ i (Xc ω * R i)
      · have h1 : (ω, R, Φ) ∈ {y : RotModel.Ω n p k M | c < RotModel.v1 hM y} := by
          rw [hset_eq]; exact Set.mem_iInter.2 h
        have h2 : (R, Φ) ∈ {q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) | ∀ i : Fin M, c < q.2 i (Xc ω * q.1 i)} := h
        simp [ind, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : (ω, R, Φ) ∉ {y : RotModel.Ω n p k M | c < RotModel.v1 hM y} := by
          rw [hset_eq]; exact fun h' => h (Set.mem_iInter.1 h')
        have h2 : (R, Φ) ∉ {q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) | ∀ i : Fin M, c < q.2 i (Xc ω * q.1 i)} := h
        simp [ind, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [heq_f]
    exact aemeasurable_const.indicator₀ hns
  have hinner_eval : ∀ (ω : Noise n p k → ℝ),
      ∫⁻ q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)), ind (ω, q.1, q.2) ∂(μR.prod μΦ) =
        (∫⁻ R1 : Mat p k, ν {φ | c < φ (Xc ω * R1)} ∂ρ) ^ M := by
    intro ω
    rw [MeasureTheory.lintegral_prod _ (hω_aem_all ω)]
    have hinner : ∀ R : Fin M → Mat p k,
        ∫⁻ Φ, ind (ω, R, Φ) ∂μΦ = ∏ i : Fin M, ν {φ | c < φ (Xc ω * R i)} := by
      intro R
      simp_rw [hind_prod ω R]
      rw [lintegral_fin_prod_eq_prod ν (fun i φ => ({φ : Mat n k → ℝ | c < φ (Xc ω * R i)}.indicator (fun _ => (1 : ENNReal))) φ)
        (fun i => (measurable_const.indicator (measurableSet_lt measurable_const (measurable_pi_apply _))).aemeasurable)]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact MeasureTheory.lintegral_indicator_one (measurableSet_lt measurable_const (measurable_pi_apply _))
    simp_rw [hinner]
    have hY : Measurable (fun R1 : Mat p k => Xc ω * R1) := measurable_Xc_mul_right ω
    have hf_aem : AEMeasurable (fun R1 : Mat p k => ENNReal.ofReal (1 - rotPsi ν c (Xc ω * R1))) ρ :=
      (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).comp_aemeasurable
        (rotPsi_aemeasurable (μA := ρ) hn hν hY c)
    simp_rw [rotPsi_compl_ennreal ν c]
    rw [lintegral_fin_prod_eq_prod ρ (fun _ R1 => ENNReal.ofReal (1 - rotPsi ν c (Xc ω * R1))) (fun _ => hf_aem)]
    simp [Finset.prod_const, Finset.card_univ]
  have hlin_eq : ∫⁻ y, ind y ∂(RotModel.μ (M := M) ρ ν) =
      ∫⁻ ω, (∫⁻ R1, ν {φ | c < φ (Xc ω * R1)} ∂ρ) ^ M ∂(gam n p k) := by
    rw [hμ_eq, MeasureTheory.lintegral_prod _ hind_aem]
    exact lintegral_congr hinner_eval
  have hreal : (RotModel.μ (M := M) ρ ν).real {y | c < RotModel.v1 hM y} =
      (∫⁻ y, ind y ∂(RotModel.μ (M := M) ρ ν)).toReal := by
    rw [Measure.real, ← MeasureTheory.lintegral_indicator_one₀ hnull]
    rfl
  rw [hreal, hlin_eq]
  have hinner_eq : ∀ ω : Noise n p k → ℝ, ((∫⁻ R1, ν {φ | c < φ (Xc ω * R1)} ∂ρ) ^ M).toReal =
      (∫ R1, (1 - rotPsi ν c (Xc ω * R1)) ∂ρ) ^ M := by
    intro ω
    rw [ENNReal.toReal_pow]
    congr 1
    simp_rw [rotPsi_compl_ennreal ν c]
    have hnn : ∀ R1 : Mat p k, 0 ≤ 1 - rotPsi ν c (Xc ω * R1) := fun R1 => by
      have : rotPsi ν c (Xc ω * R1) ≤ 1 := measureReal_le_one _
      linarith
    have hY : Measurable (fun R1 : Mat p k => Xc ω * R1) := measurable_Xc_mul_right ω
    have hint : Integrable (fun R1 => 1 - rotPsi ν c (Xc ω * R1)) ρ := by
      have hae : AEMeasurable (fun R1 : Mat p k => 1 - rotPsi ν c (Xc ω * R1)) ρ :=
        (measurable_const.sub measurable_id).comp_aemeasurable (rotPsi_aemeasurable (μA := ρ) hn hν hY c)
      refine Integrable.of_bound hae.aestronglyMeasurable 1 (ae_of_all _ fun R1 => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn R1)]
      linarith [show 0 ≤ rotPsi ν c (Xc ω * R1) from measureReal_nonneg]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]
  have houter_aem : AEMeasurable (fun ω => (∫⁻ R1, ν {φ | c < φ (Xc ω * R1)} ∂ρ) ^ M) (gam n p k) :=
    hind_aem.lintegral_prod_right'.congr (ae_of_all _ hinner_eval)
  have houter_lt : ∀ ω : Noise n p k → ℝ, (∫⁻ R1, ν {φ | c < φ (Xc ω * R1)} ∂ρ) ^ M < ⊤ := fun ω => by
    refine ENNReal.pow_lt_top ?_
    calc ∫⁻ R1, ν {φ | c < φ (Xc ω * R1)} ∂ρ ≤ ∫⁻ _R1, (1 : ENNReal) ∂ρ :=
          lintegral_mono fun _ => prob_le_one
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  rw [← MeasureTheory.integral_toReal houter_aem (ae_of_all _ houter_lt)]
  exact integral_congr_ae (ae_of_all _ hinner_eq)

private lemma rotinv_tail_v0 {n p k M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {QL Bh : Matrix (Fin k) (Fin k) ℝ} {Cf : ℝ}
    (ρ : Measure (Mat p k)) [IsProbabilityMeasure ρ]
    (ν : Measure (Mat n k → ℝ)) (hν : InvLaw n k QL Cf ν) (x : ℝ) :
    (RotModel.μ (M := M) ρ ν).real {y | x < RotModel.v0 hM Bh y} =
      ∫ ω, (1 - rotPsi ν x (hc ω * Bhᵀ)) ^ M ∂(gam n p k) := by
  have : IsProbabilityMeasure ν := hν.prob
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let μR : Measure (Fin M → Mat p k) := Measure.pi fun _ => ρ
  let μΦ : Measure (Fin M → (Mat n k → ℝ)) := Measure.pi fun _ => ν
  have hμ_eq : RotModel.μ (M := M) ρ ν = (gam n p k).prod (μR.prod μΦ) := rfl
  have hhc_meas : Measurable (fun ω : Noise n p k → ℝ => hc ω * Bhᵀ) := by
    refine Continuous.measurable ?_
    refine continuous_pi fun r => continuous_pi fun a => ?_
    simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]
    fun_prop
  have hcoord_aem : ∀ i : Fin M,
      AEMeasurable (fun y : RotModel.Ω n p k M => y.2.2 i (hc y.1 * Bhᵀ)) (RotModel.μ (M := M) ρ ν) := by
    intro i
    let proj : RotModel.Ω n p k M → (Noise n p k → ℝ) × (Mat n k → ℝ) := fun y => (y.1, y.2.2 i)
    have hmp : MeasurePreserving proj (RotModel.μ (M := M) ρ ν) ((gam n p k).prod ν) := by
      have hmpΦ : MeasurePreserving (fun Φ : Fin M → (Mat n k → ℝ) => Φ i) μΦ ν :=
        measurePreserving_eval (fun _ : Fin M => ν) i
      exact (MeasurePreserving.id (gam n p k)).prod (hmpΦ.comp MeasureTheory.measurePreserving_snd)
    exact (rotinv_eval_aemeasurable (μA := gam n p k) hn hν hhc_meas).comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving
  have hset_eq : {y : RotModel.Ω n p k M | x < RotModel.v0 hM Bh y} =
      ⋂ i : Fin M, {y | x < y.2.2 i (hc y.1 * Bhᵀ)} := by
    ext y
    simp only [RotModel.v0, Set.mem_ofPred_eq, Set.mem_iInter, Finset.lt_inf'_iff, Finset.mem_univ,
      forall_const]
  have hnull : NullMeasurableSet {y : RotModel.Ω n p k M | x < RotModel.v0 hM Bh y} (RotModel.μ (M := M) ρ ν) := by
    rw [hset_eq]
    exact NullMeasurableSet.iInter fun i => (hcoord_aem i).nullMeasurable measurableSet_Ioi
  let ind : RotModel.Ω n p k M → ENNReal :=
    {y | x < RotModel.v0 hM Bh y}.indicator (fun _ => (1 : ENNReal))
  have hind_aem : AEMeasurable ind (RotModel.μ (M := M) ρ ν) :=
    aemeasurable_const.indicator₀ hnull
  have hind_prod : ∀ ω R Φ,
      ind (ω, R, Φ) = ∏ i : Fin M, ({φ : Mat n k → ℝ | x < φ (hc ω * Bhᵀ)}.indicator (fun _ => (1 : ENNReal))) (Φ i) := by
    intro ω R Φ
    by_cases h : ∀ i : Fin M, x < Φ i (hc ω * Bhᵀ)
    · have hm : (ω, R, Φ) ∈ {y : RotModel.Ω n p k M | x < RotModel.v0 hM Bh y} := by
        rw [hset_eq]; exact Set.mem_iInter.2 h
      simp only [ind, Set.indicator_of_mem hm]
      symm; refine Finset.prod_eq_one fun i _ => ?_
      have hi : Φ i ∈ {φ : Mat n k → ℝ | x < φ (hc ω * Bhᵀ)} := h i
      simp [Set.indicator_of_mem hi]
    · have hm : (ω, R, Φ) ∉ {y : RotModel.Ω n p k M | x < RotModel.v0 hM Bh y} := by
        rw [hset_eq]; exact fun h' => h (Set.mem_iInter.1 h')
      simp only [ind, Set.indicator_of_notMem hm]
      push Not at h
      obtain ⟨i, hi⟩ := h
      symm; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hi' : Φ i ∉ {φ : Mat n k → ℝ | x < φ (hc ω * Bhᵀ)} := not_lt.2 hi
      simp [Set.indicator_of_notMem hi']
  have hω_aem_all : ∀ ω : Noise n p k → ℝ,
      AEMeasurable (fun q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) => ind (ω, q.1, q.2)) (μR.prod μΦ) := by
    intro ω
    have hms : MeasurableSet {q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) |
        ∀ i : Fin M, x < q.2 i (hc ω * Bhᵀ)} := by
      have heq : {q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) | ∀ i : Fin M, x < q.2 i (hc ω * Bhᵀ)} =
          ⋂ i : Fin M, {q | x < q.2 i (hc ω * Bhᵀ)} := by ext q; simp
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const ((measurable_pi_apply (hc ω * Bhᵀ)).comp ((measurable_pi_apply i).comp measurable_snd))
    have heq_f : (fun q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) => ind (ω, q.1, q.2)) =
        {q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) | ∀ i : Fin M, x < q.2 i (hc ω * Bhᵀ)}.indicator
          (fun _ => (1 : ENNReal)) := by
      funext ⟨R, Φ⟩
      by_cases h : ∀ i : Fin M, x < Φ i (hc ω * Bhᵀ)
      · have h1 : (ω, R, Φ) ∈ {y : RotModel.Ω n p k M | x < RotModel.v0 hM Bh y} := by
          rw [hset_eq]; exact Set.mem_iInter.2 h
        have h2 : (R, Φ) ∈ {q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) | ∀ i : Fin M, x < q.2 i (hc ω * Bhᵀ)} := h
        simp [ind, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : (ω, R, Φ) ∉ {y : RotModel.Ω n p k M | x < RotModel.v0 hM Bh y} := by
          rw [hset_eq]; exact fun h' => h (Set.mem_iInter.1 h')
        have h2 : (R, Φ) ∉ {q : (Fin M → Mat p k) × (Fin M → (Mat n k → ℝ)) | ∀ i : Fin M, x < q.2 i (hc ω * Bhᵀ)} := h
        simp [ind, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [heq_f]
    exact (measurable_const.indicator hms).aemeasurable
  have hlin_eq : ∫⁻ y, ind y ∂(RotModel.μ (M := M) ρ ν) =
      ∫⁻ ω, (ν {φ | x < φ (hc ω * Bhᵀ)}) ^ M ∂(gam n p k) := by
    rw [hμ_eq, MeasureTheory.lintegral_prod _ hind_aem]
    refine lintegral_congr fun ω => ?_
    rw [MeasureTheory.lintegral_prod _ (hω_aem_all ω)]
    have hinner : ∀ R : Fin M → Mat p k,
        ∫⁻ Φ, ind (ω, R, Φ) ∂μΦ = (ν {φ | x < φ (hc ω * Bhᵀ)}) ^ M := by
      intro R
      simp_rw [hind_prod ω R]
      rw [lintegral_fin_prod_eq_prod ν (fun _ φ => ({φ : Mat n k → ℝ | x < φ (hc ω * Bhᵀ)}.indicator (fun _ => (1 : ENNReal))) φ)
        (fun _ => (measurable_const.indicator (measurableSet_lt measurable_const (measurable_pi_apply _))).aemeasurable)]
      have h1 : ∫⁻ φ, ({φ : Mat n k → ℝ | x < φ (hc ω * Bhᵀ)}.indicator (fun _ => (1 : ENNReal))) φ ∂ν =
            ν {φ | x < φ (hc ω * Bhᵀ)} :=
        MeasureTheory.lintegral_indicator_one (measurableSet_lt measurable_const (measurable_pi_apply _))
      simp [Finset.prod_const, Finset.card_univ, h1]
    simp [hinner]
  have hreal : (RotModel.μ (M := M) ρ ν).real {y | x < RotModel.v0 hM Bh y} =
      (∫⁻ y, ind y ∂(RotModel.μ (M := M) ρ ν)).toReal := by
    rw [Measure.real, ← MeasureTheory.lintegral_indicator_one₀ hnull]
    rfl
  rw [hreal, hlin_eq]
  have houter_aem : AEMeasurable (fun ω : Noise n p k → ℝ => (ν {φ | x < φ (hc ω * Bhᵀ)}) ^ M) (gam n p k) := by
    simp_rw [rotPsi_compl_ennreal ν x]
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).comp_aemeasurable
      (rotPsi_aemeasurable (μA := gam n p k) hn hν hhc_meas x)).pow_const M
  have houter_lt : ∀ ω : Noise n p k → ℝ, (ν {φ | x < φ (hc ω * Bhᵀ)}) ^ M < ⊤ := fun ω =>
    ENNReal.pow_lt_top (lt_of_le_of_lt prob_le_one ENNReal.one_lt_top)
  rw [← MeasureTheory.integral_toReal houter_aem (ae_of_all _ houter_lt)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [ENNReal.toReal_pow, rotPsi_compl_ennreal ν x,
    ENNReal.toReal_ofReal (by have : rotPsi ν x (hc ω * Bhᵀ) ≤ 1 := measureReal_le_one _; linarith)]

open RotModel in
/-- **`prop:rotinv`** (inner positivity for rotation-invariant landscapes; every `k`). With `Q_R ⪰ λI`, `λ > 0`,
`κ = (2 tr Q_L/λ)^{1/2}`, `δ ∈ (0, λ/2]` and `ε_n(δ) = P(‖B̂(hᵀh/n)B̂ᵀ − Q_R‖_F > δ)`:
`P(V₁ > x + κδn) ≤ 2ε_n(δ) + (P(V₀⁰ > x)/(1 − ε_n(δ)))^{1/2}` for every `x`. -/
theorem prop_rotinv_finite {n p k M : ℕ} (hn : 0 < n) (hp : 0 < p) (hM : 0 < M) {QL QR Bh : Matrix (Fin k) (Fin k) ℝ}
    {Cf lam δ : ℝ} (hBh : Bh * Bhᵀ = QR) (hlam : 0 < lam) (hQR : ∀ v : Fin k → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (QR *ᵥ v))
    (hδ : δ ∈ Ioc 0 (lam / 2)) (ρ : Measure (Mat p k)) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ R ∂ρ, R ∈ shell p QR)
    (ν : Measure (Mat n k → ℝ)) (hν : InvLaw n k QL Cf ν) (x : ℝ) :
    let κ := √(2 * trace QL / lam)
    let ε := (gam n p k).real {ω | δ < √(sqn (Bh * ((n : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ - QR))}
    (μ (M := M) ρ ν).real {y | x + κ * δ * n < v1 hM y} ≤
      2 * ε + √((μ (M := M) ρ ν).real {y | x < v0 hM Bh y} / (1 - ε)) := by
  have : IsProbabilityMeasure ν := hν.prob
  have : IsProbabilityMeasure (μ (M := M) ρ ν) := by unfold μ; infer_instance
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set κ := √(2 * trace QL / lam)
  set Gset : Set (Mat n k) := {y | √(sqn ((n : ℝ)⁻¹ • (yᵀ * y) - QR)) ≤ δ}
  have hG_meas : MeasurableSet Gset := by
    have hcont : Continuous (fun y : Mat n k => √(sqn ((n : ℝ)⁻¹ • (yᵀ * y) - QR))) := by
      refine Real.continuous_sqrt.comp ?_
      simp only [sqn, frob, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply]
      fun_prop
    exact measurableSet_le hcont.measurable measurable_const
  have hgram_hc : ∀ ω : Noise n p k → ℝ,
      (n : ℝ)⁻¹ • ((hc ω * Bhᵀ)ᵀ * (hc ω * Bhᵀ)) = Bh * ((n : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ := fun ω => by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  set ε := (gam n p k).real {ω | δ < √(sqn (Bh * ((n : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ - QR))}
  have hε0 : 0 ≤ ε := measureReal_nonneg
  have hε1 : ε ≤ 1 := measureReal_le_one _
  -- Trivial case ε = 1
  by_cases hε_eq : ε = 1
  · have hP1 : (μ (M := M) ρ ν).real {y | x + κ * δ * n < v1 hM y} ≤ 1 := measureReal_le_one _
    linarith [Real.sqrt_nonneg ((μ (M := M) ρ ν).real {y | x < v0 hM Bh y} / (1 - ε))]
  have hε_lt : ε < 1 := lt_of_le_of_ne hε1 hε_eq
  -- Step 1+2: psi monotonicity on Gset
  have hpsi_mono : ∀ y ∈ Gset, ∀ y' ∈ Gset, rotPsi ν x y ≤ rotPsi ν (x + κ * δ * n) y' := by
    intro y hy y' hy'
    obtain ⟨O, hO_orth, hO_dist⟩ := rotinv_align hn hlam hQR hδ hy hy'
    have hinv : rotPsi ν x y = rotPsi ν x (O * y) := by
      have hm := hν.inv y O hO_orth
      have hms : MeasurableSet (Set.Iic x) := measurableSet_Iic
      have h1 : (ν.map (fun Φ => Φ (O * y))).real (Set.Iic x) = rotPsi ν x (O * y) := by
        rw [Measure.real, Measure.map_apply (measurable_pi_apply (O * y)) hms]; rfl
      have h2 : (ν.map (fun Φ => Φ y)).real (Set.Iic x) = rotPsi ν x y := by
        rw [Measure.real, Measure.map_apply (measurable_pi_apply y) hms]; rfl
      rw [← h1, ← h2, hm]
    rw [hinv, rotPsi, rotPsi]
    have hle_ae : ∀ᵐ Φ ∂ν, Φ (O * y) ≤ x → Φ y' ≤ x + κ * δ * n := by
      filter_upwards [hν.form] with Φ hform hle
      obtain ⟨htr0, hlip, _⟩ := rotinv_lip_of_form hn hform
      have hd : |Φ y' - Φ (O * y)| ≤ √((n : ℝ) * trace QL) * √(sqn (y' - O * y)) := hlip y' (O * y)
      have hsym : sqn (y' - O * y) = sqn (O * y - y') := by
        simp only [sqn, frob, Matrix.sub_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsym] at hd
      have hprod : √((n : ℝ) * trace QL) * (δ * √(2 * (n : ℝ) / lam)) = κ * δ * n := by
        have h1 : √((n : ℝ) * trace QL) * √(2 * (n : ℝ) / lam) = √(2 * trace QL / lam) * (n : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]
          have h2 : (n : ℝ) * trace QL * (2 * (n : ℝ) / lam) = (2 * trace QL / lam) * (n : ℝ) ^ 2 := by ring
          rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]
        calc √((n : ℝ) * trace QL) * (δ * √(2 * (n : ℝ) / lam))
            = δ * (√((n : ℝ) * trace QL) * √(2 * (n : ℝ) / lam)) := by ring
          _ = δ * (κ * (n : ℝ)) := by rw [h1]
          _ = κ * δ * n := by ring
      have hlip_le : Φ y' - Φ (O * y) ≤ κ * δ * n := by
        calc Φ y' - Φ (O * y) ≤ |Φ y' - Φ (O * y)| := le_abs_self _
          _ ≤ √((n : ℝ) * trace QL) * √(sqn (O * y - y')) := hd
          _ ≤ √((n : ℝ) * trace QL) * (δ * √(2 * (n : ℝ) / lam)) :=
              mul_le_mul_of_nonneg_left hO_dist (Real.sqrt_nonneg _)
          _ = κ * δ * n := hprod
      linarith
    have hsub_ae : ({Φ | Φ (O * y) ≤ x} : Set (Mat n k → ℝ)) ≤ᵐ[ν] {Φ | Φ y' ≤ x + κ * δ * n} := hle_ae
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
  -- Express tails via `rotinv_tail_v1` and `rotinv_tail_v0`
  have hv1_eq := rotinv_tail_v1 hn hM ρ ν hν (x + κ * δ * n)
  have hv0_eq := rotinv_tail_v0 hn hM (Bh := Bh) ρ ν hν x
  -- Step 3: pointwise comparison for good ω0
  let ηX : (Noise n p k → ℝ) → ℝ := fun ω => ρ.real {R1 | Xc ω * R1 ∉ Gset}
  have hXc_meas : Measurable (fun q : (Noise n p k → ℝ) × Mat p k => Xc q.1 * q.2) := by
    refine Continuous.measurable ?_
    refine continuous_pi fun r => continuous_pi fun a => ?_
    simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
    fun_prop
  have hhc_meas : Measurable (fun ω : Noise n p k → ℝ => hc ω * Bhᵀ) := by
    refine Continuous.measurable ?_
    refine continuous_pi fun r => continuous_pi fun a => ?_
    simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]
    fun_prop
  have hE_ηX : ∫ ω, ηX ω ∂(gam n p k) = ε := by
    let badSet : Set ((Noise n p k → ℝ) × Mat p k) := {q | Xc q.1 * q.2 ∉ Gset}
    have hbad_meas : MeasurableSet badSet := hXc_meas hG_meas.compl
    have h1 : ∫ ω, ηX ω ∂(gam n p k) = ((gam n p k).prod ρ).real badSet := by
      have hlin : ∫⁻ ω, ρ {R1 : Mat p k | Xc ω * R1 ∉ Gset} ∂(gam n p k) = ((gam n p k).prod ρ) badSet := by
        rw [Measure.prod_apply hbad_meas]
        rfl
      have hη_meas : Measurable (fun ω : Noise n p k → ℝ => ρ {R1 : Mat p k | Xc ω * R1 ∉ Gset}) := by
        have heq : (fun ω : Noise n p k → ℝ => ρ {R1 : Mat p k | Xc ω * R1 ∉ Gset}) =
            fun ω => ∫⁻ R1 : Mat p k, badSet.indicator (fun _ => (1 : ENNReal)) (ω, R1) ∂ρ := by
          funext ω
          have hms : MeasurableSet {R1 : Mat p k | Xc ω * R1 ∉ Gset} :=
            (measurable_Xc_mul_right ω) hG_meas.compl
          rw [← MeasureTheory.lintegral_indicator_one hms]
          refine lintegral_congr fun R1 => ?_
          by_cases h : Xc ω * R1 ∉ Gset <;> simp [Set.indicator, badSet, h]
        rw [heq]
        exact (measurable_const.indicator hbad_meas).lintegral_prod_right'
      have hlt : ∀ ω : Noise n p k → ℝ, ρ {R1 : Mat p k | Xc ω * R1 ∉ Gset} < ⊤ := fun _ =>
        lt_of_le_of_lt prob_le_one ENNReal.one_lt_top
      rw [Measure.real, ← hlin, ← MeasureTheory.integral_toReal hη_meas.aemeasurable (ae_of_all _ hlt)]
      rfl
    have h2 : ((gam n p k).prod ρ).real badSet = ∫ R1 : Mat p k, (gam n p k).real {ω | Xc ω * R1 ∉ Gset} ∂ρ := by
      have hlin : ∫⁻ R1 : Mat p k, (gam n p k) {ω | Xc ω * R1 ∉ Gset} ∂ρ = ((gam n p k).prod ρ) badSet := by
        rw [Measure.prod_apply_symm hbad_meas]
        rfl
      have hm : Measurable (fun R1 : Mat p k => (gam n p k) {ω | Xc ω * R1 ∉ Gset}) := by
        have heq : (fun R1 : Mat p k => (gam n p k) {ω | Xc ω * R1 ∉ Gset}) =
            fun R1 => ∫⁻ ω : Noise n p k → ℝ, badSet.indicator (fun _ => (1 : ENNReal)) (ω, R1) ∂(gam n p k) := by
          funext R1
          have hms : MeasurableSet {ω : Noise n p k → ℝ | Xc ω * R1 ∉ Gset} :=
            (hXc_meas.comp (measurable_id.prodMk measurable_const)) hG_meas.compl
          rw [← MeasureTheory.lintegral_indicator_one hms]
          refine lintegral_congr fun ω => ?_
          by_cases h : Xc ω * R1 ∉ Gset <;> simp [Set.indicator, badSet, h]
        rw [heq]
        exact (measurable_const.indicator hbad_meas).lintegral_prod_left'
      have hlt : ∀ R1 : Mat p k, (gam n p k) {ω | Xc ω * R1 ∉ Gset} < ⊤ := fun _ =>
        lt_of_le_of_lt prob_le_one ENNReal.one_lt_top
      rw [Measure.real, ← hlin, ← MeasureTheory.integral_toReal hm.aemeasurable (ae_of_all _ hlt)]
      rfl
    have hlaw : ∀ R ∈ shell p QR,
        (gam n p k).map (fun ω : Noise n p k → ℝ => Xc ω * R) =
          (gam n p k).map (fun ω : Noise n p k → ℝ => hc ω * Bhᵀ) := by
      have hV1_empty : V1 ({0} : Set (Mat n k)) (∅ : Set (Mat p k)) (fun _ _ => 0) = fun _ => 0 := by
        ext ω; simp [V1, Vt, mmSet]
      have hV0_empty : V0 0 Bh ({0} : Set (Mat n k)) (∅ : Set (Mat p k)) (fun _ _ => 0) = fun _ => 0 := by
        ext ω; simp [V0, Vt, mmSet]
      exact (lem_process (n := n) (p := p) (k := k) hp QR Bh hBh ({0} : Set (Mat n k)) ∅ (fun _ _ => 0)
        (Set.singleton_nonempty 0) (fun _ h => absurd h (Set.notMem_empty _))
        (fun _ => ⟨by simp, by simp⟩)
        ⟨by rw [hV1_empty]; exact integrable_const (0 : ℝ),
         by rw [hV0_empty]; exact integrable_const (0 : ℝ)⟩
        (fun _ h => absurd h (Set.notMem_empty _))).2.2.2.1
    rw [h1, h2]
    have hae_eq : ∀ᵐ R1 ∂ρ, (gam n p k).real {ω | Xc ω * R1 ∉ Gset} = ε := by
      filter_upwards [hρ] with R1 hR1
      have hm1 : Measurable (fun ω : Noise n p k → ℝ => Xc ω * R1) :=
        hXc_meas.comp (measurable_id.prodMk measurable_const)
      have ha : (gam n p k).real {ω | Xc ω * R1 ∉ Gset} =
          ((gam n p k).map (fun ω : Noise n p k → ℝ => Xc ω * R1)).real Gsetᶜ := by
        rw [Measure.real, Measure.real, Measure.map_apply hm1 hG_meas.compl]; rfl
      have hb : ((gam n p k).map (fun ω : Noise n p k → ℝ => hc ω * Bhᵀ)).real Gsetᶜ = ε := by
        rw [Measure.real, Measure.map_apply hhc_meas hG_meas.compl]
        simp only [ε, Measure.real]
        congr 2
        ext ω
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Gset, hgram_hc ω, not_le]
      rw [ha]
      have hmap := congrArg (fun m : Measure (Mat n k) => m.real Gsetᶜ) (hlaw R1 hR1)
      exact hmap.trans hb
    rw [integral_congr_ae hae_eq, integral_const]
    simp
  have hηX_int : Integrable ηX (gam n p k) := by
    let badSet : Set ((Noise n p k → ℝ) × Mat p k) := {q | Xc q.1 * q.2 ∉ Gset}
    have hbad_meas : MeasurableSet badSet := hXc_meas hG_meas.compl
    have hm_en : Measurable (fun ω : Noise n p k → ℝ => ρ {R1 : Mat p k | Xc ω * R1 ∉ Gset}) := by
      have heq : (fun ω : Noise n p k → ℝ => ρ {R1 : Mat p k | Xc ω * R1 ∉ Gset}) =
          fun ω => ∫⁻ R1 : Mat p k, badSet.indicator (fun _ => (1 : ENNReal)) (ω, R1) ∂ρ := by
        funext ω
        have hms : MeasurableSet {R1 : Mat p k | Xc ω * R1 ∉ Gset} :=
          (measurable_Xc_mul_right ω) hG_meas.compl
        rw [← MeasureTheory.lintegral_indicator_one hms]
        refine lintegral_congr fun R1 => ?_
        by_cases h : Xc ω * R1 ∉ Gset <;> simp [Set.indicator, badSet, h]
      rw [heq]
      exact (measurable_const.indicator hbad_meas).lintegral_prod_right'
    have hm : Measurable ηX := ENNReal.measurable_toReal.comp hm_en
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one _
  have hpointwise : ∀ ω₀ : Noise n p k → ℝ, hc ω₀ * Bhᵀ ∈ Gset →
      (μ (M := M) ρ ν).real {y | x + κ * δ * n < v1 hM y} ≤
        (1 - rotPsi ν x (hc ω₀ * Bhᵀ)) ^ M + ε := by
    intro ω₀ hω₀
    set a := rotPsi ν x (hc ω₀ * Bhᵀ)
    have ha0 : 0 ≤ a := measureReal_nonneg
    have ha1 : a ≤ 1 := measureReal_le_one _
    have hbound_ω : ∀ ω, (∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ) ^ M ≤
        (1 - a) ^ M + ηX ω := by
      intro ω
      have hY : Measurable (fun R1 : Mat p k => Xc ω * R1) := measurable_Xc_mul_right ω
      set B := {R1 : Mat p k | Xc ω * R1 ∉ Gset}
      have hBm : MeasurableSet B := hY hG_meas.compl
      have hint1 : Integrable (fun R1 => 1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ρ := by
        have hae : AEMeasurable (fun R1 : Mat p k => 1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ρ :=
          (measurable_const.sub measurable_id).comp_aemeasurable
            (rotPsi_aemeasurable (μA := ρ) hn hν hY (x + κ * δ * n))
        refine Integrable.of_bound hae.aestronglyMeasurable 1 (ae_of_all _ fun R1 => ?_)
        have h0 : 0 ≤ rotPsi ν (x + κ * δ * n) (Xc ω * R1) := measureReal_nonneg
        have h1 : rotPsi ν (x + κ * δ * n) (Xc ω * R1) ≤ 1 := measureReal_le_one _
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
      have hint_ub : Integrable (fun R1 => B.indicator (fun _ => (1 : ℝ)) R1 + Bᶜ.indicator (fun _ => 1 - a) R1) ρ :=
        ((integrable_const (1 : ℝ)).indicator hBm).add ((integrable_const (1 - a)).indicator hBm.compl)
      have hle_R : ∀ R1, 1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1) ≤
          B.indicator (fun _ => (1 : ℝ)) R1 + Bᶜ.indicator (fun _ => 1 - a) R1 := by
        intro R1
        by_cases hR1 : R1 ∈ B
        · have hR1c : R1 ∉ Bᶜ := fun h => h hR1
          rw [Set.indicator_of_mem hR1, Set.indicator_of_notMem hR1c, add_zero]
          have : 0 ≤ rotPsi ν (x + κ * δ * n) (Xc ω * R1) := measureReal_nonneg
          linarith
        · have hR1c : R1 ∈ Bᶜ := hR1
          rw [Set.indicator_of_notMem hR1, Set.indicator_of_mem hR1c, zero_add]
          have hgood : Xc ω * R1 ∈ Gset := by simpa [B] using hR1
          linarith [hpsi_mono (hc ω₀ * Bhᵀ) hω₀ (Xc ω * R1) hgood]
      have hint_le : ∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ ≤
          (1 - ηX ω) * (1 - a) + ηX ω * 1 := by
        calc ∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ
            ≤ ∫ R1, (B.indicator (fun _ => (1 : ℝ)) R1 + Bᶜ.indicator (fun _ => 1 - a) R1) ∂ρ :=
              integral_mono hint1 hint_ub hle_R
          _ = (∫ R1, B.indicator (fun _ => (1 : ℝ)) R1 ∂ρ) + ∫ R1, Bᶜ.indicator (fun _ => 1 - a) R1 ∂ρ :=
              integral_add ((integrable_const _).indicator hBm) ((integrable_const _).indicator hBm.compl)
          _ = (∫ _R1 in B, (1 : ℝ) ∂ρ) + ∫ _R1 in Bᶜ, (1 - a) ∂ρ := by
              rw [MeasureTheory.integral_indicator hBm, MeasureTheory.integral_indicator hBm.compl]
          _ = ρ.real B * 1 + ρ.real Bᶜ * (1 - a) := by
              rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
          _ = (1 - ηX ω) * (1 - a) + ηX ω * 1 := by
              have hcB : ρ.real Bᶜ = 1 - ρ.real B := probReal_compl_eq_one_sub hBm
              rw [hcB]; dsimp only [ηX, B]; ring
      have hnn_int : 0 ≤ ∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ :=
        integral_nonneg fun R1 => by
          have : rotPsi ν (x + κ * δ * n) (Xc ω * R1) ≤ 1 := measureReal_le_one _
          change 0 ≤ 1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1); linarith
      have hη0 : 0 ≤ ηX ω := measureReal_nonneg
      have hη1 : ηX ω ≤ 1 := measureReal_le_one _
      have hconv := (convexOn_pow M).2 (show 1 - a ∈ Set.Ici (0 : ℝ) by change 0 ≤ 1 - a; linarith)
        (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by change (0 : ℝ) ≤ 1; norm_num)
        (show 0 ≤ 1 - ηX ω by linarith) hη0 (by ring)
      simp only [smul_eq_mul, one_pow, mul_one] at hconv
      have hpow_le : (∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ) ^ M ≤
          ((1 - ηX ω) * (1 - a) + ηX ω) ^ M := by
        simpa only [mul_one] using pow_le_pow_left₀ hnn_int hint_le M
      have h1aM : 0 ≤ (1 - a) ^ M := pow_nonneg (by linarith) M
      nlinarith
    have hint_lhs : Integrable (fun ω => (∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ) ^ M) (gam n p k) := by
      -- Bounded by 1 and AEStronglyMeasurable (from `rotinv_tail_v1`'s integrand, or via `hXc_meas`)
      have h1 := rotinv_tail_v1 hn hM ρ ν hν (x + κ * δ * n)
      -- Even simpler: integrate directly via `integral_mono` after proving AEStronglyMeasurable
      have haes : AEStronglyMeasurable (fun ω => (∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ) ^ M) (gam n p k) := by
        have hψ : AEMeasurable (fun q : (Noise n p k → ℝ) × Mat p k => 1 - rotPsi ν (x + κ * δ * n) (Xc q.1 * q.2))
            ((gam n p k).prod ρ) :=
          (measurable_const.sub measurable_id).comp_aemeasurable
            (rotPsi_aemeasurable (μA := (gam n p k).prod ρ) hn hν hXc_meas (x + κ * δ * n))
        exact (hψ.aestronglyMeasurable.integral_prod_right').pow M
      refine Integrable.of_bound haes 1 (ae_of_all _ fun ω => ?_)
      have hnn : 0 ≤ ∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ :=
        integral_nonneg fun R1 => by
          have : rotPsi ν (x + κ * δ * n) (Xc ω * R1) ≤ 1 := measureReal_le_one _
          change 0 ≤ 1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1); linarith
      have hle1 : ∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ ≤ 1 := by
        calc ∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ
            ≤ ∫ _R1, (1 : ℝ) ∂ρ := by
              have hY : Measurable (fun R1 : Mat p k => Xc ω * R1) := measurable_Xc_mul_right ω
              have hint1 : Integrable (fun R1 => 1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ρ := by
                have hae : AEMeasurable (fun R1 : Mat p k => 1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ρ :=
                  (measurable_const.sub measurable_id).comp_aemeasurable
                    (rotPsi_aemeasurable (μA := ρ) hn hν hY (x + κ * δ * n))
                refine Integrable.of_bound hae.aestronglyMeasurable 1 (ae_of_all _ fun R1 => ?_)
                have h0 : 0 ≤ rotPsi ν (x + κ * δ * n) (Xc ω * R1) := measureReal_nonneg
                have h1' : rotPsi ν (x + κ * δ * n) (Xc ω * R1) ≤ 1 := measureReal_le_one _
                rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
              exact integral_mono hint1 (integrable_const 1) fun R1 => by
                have : 0 ≤ rotPsi ν (x + κ * δ * n) (Xc ω * R1) := measureReal_nonneg; linarith
          _ = 1 := by simp
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn M)]
      exact pow_le_one₀ hnn hle1
    rw [hv1_eq]
    calc ∫ ω, (∫ R1, (1 - rotPsi ν (x + κ * δ * n) (Xc ω * R1)) ∂ρ) ^ M ∂(gam n p k)
        ≤ ∫ ω, ((1 - a) ^ M + ηX ω) ∂(gam n p k) :=
          integral_mono hint_lhs ((integrable_const _).add hηX_int) hbound_ω
      _ = (1 - a) ^ M + ∫ ω, ηX ω ∂(gam n p k) := by
          rw [integral_add (integrable_const _) hηX_int, integral_const]; simp
      _ = (1 - a) ^ M + ε := by rw [hE_ηX]
  -- Average over good ω0
  set Good : Set (Noise n p k → ℝ) := {ω₀ | hc ω₀ * Bhᵀ ∈ Gset}
  have hGood_meas : MeasurableSet Good := hhc_meas hG_meas
  have hGood_prob : (gam n p k).real Good = 1 - ε := by
    have hcompl : Goodᶜ = {ω | δ < √(sqn (Bh * ((n : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ - QR))} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Good, Gset, hgram_hc ω, not_le]
    have h1 := probReal_compl_eq_one_sub (μ := gam n p k) hGood_meas
    rw [hcompl] at h1
    linarith
  have hv0_int : Integrable (fun ω₀ => (1 - rotPsi ν x (hc ω₀ * Bhᵀ)) ^ M) (gam n p k) := by
    have haem : AEMeasurable (fun ω₀ => (1 - rotPsi ν x (hc ω₀ * Bhᵀ)) ^ M) (gam n p k) :=
      ((measurable_const.sub measurable_id).comp_aemeasurable
        (rotPsi_aemeasurable (μA := gam n p k) hn hν hhc_meas x)).pow_const M
    refine Integrable.of_bound haem.aestronglyMeasurable 1 (ae_of_all _ fun ω₀ => ?_)
    have h0 : 0 ≤ rotPsi ν x (hc ω₀ * Bhᵀ) := measureReal_nonneg
    have h1 : rotPsi ν x (hc ω₀ * Bhᵀ) ≤ 1 := measureReal_le_one _
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) M)]
    exact pow_le_one₀ (by linarith) (by linarith)
  set P1 := (μ (M := M) ρ ν).real {y | x + κ * δ * n < v1 hM y}
  set P0 := (μ (M := M) ρ ν).real {y | x < v0 hM Bh y}
  have havg : (1 - ε) * P1 ≤ P0 + (1 - ε) * ε := by
    calc (1 - ε) * P1
        = ∫ _ω₀ in Good, P1 ∂(gam n p k) := by rw [setIntegral_const, smul_eq_mul, hGood_prob]
      _ ≤ ∫ ω₀ in Good, ((1 - rotPsi ν x (hc ω₀ * Bhᵀ)) ^ M + ε) ∂(gam n p k) :=
          setIntegral_mono_on (integrable_const _).integrableOn (hv0_int.add (integrable_const _)).integrableOn
            hGood_meas hpointwise
      _ = (∫ ω₀ in Good, (1 - rotPsi ν x (hc ω₀ * Bhᵀ)) ^ M ∂(gam n p k)) + (1 - ε) * ε := by
          rw [integral_add hv0_int.integrableOn (integrable_const _).integrableOn, setIntegral_const,
            smul_eq_mul, hGood_prob]
      _ ≤ (∫ ω₀, (1 - rotPsi ν x (hc ω₀ * Bhᵀ)) ^ M ∂(gam n p k)) + (1 - ε) * ε := by
          have hle : ∫ ω₀ in Good, (1 - rotPsi ν x (hc ω₀ * Bhᵀ)) ^ M ∂(gam n p k) ≤
              ∫ ω₀, (1 - rotPsi ν x (hc ω₀ * Bhᵀ)) ^ M ∂(gam n p k) :=
            setIntegral_le_integral hv0_int (ae_of_all _ fun ω₀ =>
              pow_nonneg (by have : rotPsi ν x (hc ω₀ * Bhᵀ) ≤ 1 := measureReal_le_one _; linarith) M)
          linarith
      _ = P0 + (1 - ε) * ε := by rw [hv0_eq]
  have hP1_le : P1 ≤ ε + P0 / (1 - ε) := by
    have h1ε : 0 < 1 - ε := by linarith
    have h1 : P1 - ε ≤ P0 / (1 - ε) := by
      rw [le_div_iff₀ h1ε]; linarith
    linarith
  set q := P0 / (1 - ε)
  have hq0 : 0 ≤ q := div_nonneg measureReal_nonneg (by linarith)
  by_cases hq1 : q ≤ 1
  · have hq_le : q ≤ √q := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  · push Not at hq1
    have h1_lt : 1 < √q := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hP1_1 : P1 ≤ 1 := measureReal_le_one _
    linarith

/-! #### Helpers for asymptotic `prop:rotinv` -/

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) : Integrable (fun a => g (f a)) μ := by
  have hmap : Integrable g (μ.map f) := hmp.map_eq.symm ▸ hg
  exact (integrable_map_measure (hmp.map_eq.symm ▸ hg.aestronglyMeasurable) hmp.measurable.aemeasurable).1 hmap

private lemma sqn_mul_le {m l r : ℕ} (A : Mat m l) (B : Mat l r) :
    sqn (A * B) ≤ sqn A * sqn B := by
  simp only [sqn, frob, Matrix.mul_apply]
  calc ∑ i : Fin m, ∑ j : Fin r, (∑ a : Fin l, A i a * B a j) * (∑ a : Fin l, A i a * B a j)
      ≤ ∑ i : Fin m, ∑ j : Fin r, (∑ a : Fin l, A i a ^ 2) * (∑ a : Fin l, B a j ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← pow_two]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => A i a) (fun a => B a j)
    _ = (∑ i : Fin m, ∑ a : Fin l, A i a * A i a) * (∑ b : Fin l, ∑ j : Fin r, B b j * B b j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        simp_rw [pow_two]
        congr 1
        rw [Finset.sum_comm]

private lemma integral_sq_gaussianReal_std : ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  have hv := ProbabilityTheory.variance_eq_sub (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have h0 : ∫ t : ℝ, id t ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := ProbabilityTheory.integral_id_gaussianReal
  rw [ProbabilityTheory.variance_id_gaussianReal, h0] at hv
  simpa using hv.symm

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) : ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)]

private lemma integrable_pow_gaussianReal_std (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) (ProbabilityTheory.gaussianReal 0 1) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have h := (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) ((m : ℕ) : ENNReal) (by simp)).integrable_norm_pow hm
    refine h.mono' (continuous_pow m).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]

private lemma gam_coord_mul_integral {n p k : ℕ} (e₁ e₂ : Noise n p k) :
    ∫ ω, ω e₁ * ω e₂ ∂(gam n p k) = if e₁ = e₂ then 1 else 0 := by
  by_cases h : e₁ = e₂
  · subst h
    simp only [↓reduceIte]
    have hmp := measurePreserving_eval (fun _ : Noise n p k => ProbabilityTheory.gaussianReal (0 : ℝ) 1) e₁
    have h1 := integral_comp_mp hmp (integrable_pow_gaussianReal_std 2)
    have h2 : ∫ ω : Noise n p k → ℝ, ω e₁ * ω e₁ ∂(gam n p k) =
        ∫ ω : Noise n p k → ℝ, ω e₁ ^ 2 ∂(gam n p k) := by
      simp_rw [pow_two]
    rw [h2]
    exact h1.trans integral_sq_gaussianReal_std
  · simp only [h, ↓reduceIte]
    let f : Noise n p k → ℝ → ℝ := fun e x => if e = e₁ then x else if e = e₂ then x else 1
    have hprod : ∀ ω : Noise n p k → ℝ, ω e₁ * ω e₂ = ∏ e : Noise n p k, f e (ω e) := fun ω => by
      rw [← Finset.mul_prod_erase Finset.univ (fun e => f e (ω e)) (Finset.mem_univ e₁)]
      have he2 : e₂ ∈ Finset.univ.erase e₁ := Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ e₂⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase e₁) (fun e => f e (ω e)) he2]
      have hrest : ∏ e ∈ (Finset.univ.erase e₁).erase e₂, f e (ω e) = 1 :=
        Finset.prod_eq_one fun e he => by
          have h2 : e ≠ e₂ := (Finset.mem_erase.1 he).1
          have h1 : e ≠ e₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 he).2).1
          simp [f, h1, h2]
      rw [hrest, mul_one]
      simp [f, Ne.symm h]
    simp_rw [hprod]
    have hpi := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Noise n p k => ProbabilityTheory.gaussianReal (0 : ℝ) 1) f
    change ∫ ω, (∏ e : Noise n p k, f e (ω e)) ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1) = 0
    rw [hpi]
    refine Finset.prod_eq_zero (Finset.mem_univ e₁) ?_
    simp [f, ProbabilityTheory.integral_id_gaussianReal]

private lemma gam_coord_integrable_pow {n p k : ℕ} (e : Noise n p k) (m : ℕ) :
    Integrable (fun ω : Noise n p k → ℝ => ω e ^ m) (gam n p k) := by
  have hmp := measurePreserving_eval (fun _ : Noise n p k => ProbabilityTheory.gaussianReal (0 : ℝ) 1) e
  exact integrable_comp_mp hmp (integrable_pow_gaussianReal_std m)

private lemma gam_sqn_hc_Bh {n p k : ℕ} {QR Bh : Matrix (Fin k) (Fin k) ℝ} (hBh : Bh * Bhᵀ = QR) :
    Integrable (fun ω : Noise n p k → ℝ => sqn (hc ω * Bhᵀ)) (gam n p k) ∧
    ∫ ω, sqn (hc ω * Bhᵀ) ∂(gam n p k) = (n : ℝ) * trace QR := by
  have hexp : ∀ ω : Noise n p k → ℝ,
      sqn (hc ω * Bhᵀ) =
        ∑ r : Fin n, ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (Bh a b * Bh a c) * (ω (Sum.inr (Sum.inr (r, b))) * ω (Sum.inr (Sum.inr (r, c)))) := by
    intro ω
    simp only [sqn, frob, Matrix.mul_apply, Matrix.transpose_apply, hc, Xof, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hint_term : ∀ (r : Fin n) (a b c : Fin k),
      Integrable (fun ω : Noise n p k → ℝ =>
        (Bh a b * Bh a c) * (ω (Sum.inr (Sum.inr (r, b))) * ω (Sum.inr (Sum.inr (r, c))))) (gam n p k) := by
    intro r a b c
    have hmul : Integrable (fun ω : Noise n p k → ℝ =>
        ω (Sum.inr (Sum.inr (r, b))) * ω (Sum.inr (Sum.inr (r, c)))) (gam n p k) := by
      have hdom : Integrable (fun ω : Noise n p k → ℝ =>
          ω (Sum.inr (Sum.inr (r, b))) ^ 2 + ω (Sum.inr (Sum.inr (r, c))) ^ 2) (gam n p k) :=
        (gam_coord_integrable_pow _ 2).add (gam_coord_integrable_pow _ 2)
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      have h1 : 0 ≤ (|ω (Sum.inr (Sum.inr (r, b)))| - |ω (Sum.inr (Sum.inr (r, c)))|) ^ 2 := sq_nonneg _
      rw [abs_mul]; nlinarith [sq_abs (ω (Sum.inr (Sum.inr (r, b)))), sq_abs (ω (Sum.inr (Sum.inr (r, c))))]
    exact hmul.const_mul _
  have hint : Integrable (fun ω : Noise n p k → ℝ => sqn (hc ω * Bhᵀ)) (gam n p k) := by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint_term r a b c
  refine ⟨hint, ?_⟩
  simp_rw [hexp]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint_term r a b c]
  have hinner : ∀ r : Fin n,
      ∫ ω, (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        (Bh a b * Bh a c) * (ω (Sum.inr (Sum.inr (r, b))) * ω (Sum.inr (Sum.inr (r, c))))) ∂(gam n p k) =
        trace QR := by
    intro r
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => hint_term r a b c]
    have h1 : ∀ a : Fin k,
        ∫ ω, (∑ b : Fin k, ∑ c : Fin k,
          (Bh a b * Bh a c) * (ω (Sum.inr (Sum.inr (r, b))) * ω (Sum.inr (Sum.inr (r, c))))) ∂(gam n p k) =
          ∑ b : Fin k, Bh a b * Bh a b := by
      intro a
      rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint_term r a b c]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun c _ => hint_term r a b c]
      have h2 : ∀ c : Fin k,
          ∫ ω, (Bh a b * Bh a c) * (ω (Sum.inr (Sum.inr (r, b))) * ω (Sum.inr (Sum.inr (r, c)))) ∂(gam n p k) =
            if b = c then Bh a b * Bh a c else 0 := by
        intro c
        rw [integral_const_mul, gam_coord_mul_integral]
        by_cases hbc : b = c
        · subst hbc; simp
        · have hne : (Sum.inr (Sum.inr (r, b)) : Noise n p k) ≠ Sum.inr (Sum.inr (r, c)) := by
            intro heq; exact hbc (by simpa using heq)
          simp [hbc, hne]
      simp_rw [h2]
      simp
    simp_rw [h1]
    rw [← hBh]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [hinner]
  simp

private lemma gam_sqn_hc_gram_le {n p k : ℕ} (hn : 0 < n) :
    Integrable (fun ω : Noise n p k → ℝ => sqn ((n : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω) - 1)) (gam n p k) ∧
    ∫ ω, sqn ((n : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω) - 1) ∂(gam n p k) ≤
      ((k : ℝ) ^ 2 * (1 + ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1))) / n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let e : Fin n → Fin k → Noise n p k := fun r a => Sum.inr (Sum.inr (r, a))
  have he_inj : ∀ r₁ a₁ r₂ a₂, e r₁ a₁ = e r₂ a₂ ↔ r₁ = r₂ ∧ a₁ = a₂ := fun r₁ a₁ r₂ a₂ => by
    simp [e]
  have hint_prod4 : ∀ (i₁ i₂ i₃ i₄ : Noise n p k),
      Integrable (fun ω : Noise n p k → ℝ => ω i₁ * ω i₂ * ω i₃ * ω i₄) (gam n p k) := by
    intro i₁ i₂ i₃ i₄
    have hdom : Integrable (fun ω : Noise n p k → ℝ =>
        ω i₁ ^ 4 + ω i₂ ^ 4 + ω i₃ ^ 4 + ω i₄ ^ 4) (gam n p k) :=
      (((gam_coord_integrable_pow i₁ 4).add (gam_coord_integrable_pow i₂ 4)).add
        (gam_coord_integrable_pow i₃ 4)).add (gam_coord_integrable_pow i₄ 4)
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    have h12 : |ω i₁ * ω i₂| ≤ (ω i₁ ^ 2 + ω i₂ ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|ω i₁| - |ω i₂|), sq_abs (ω i₁), sq_abs (ω i₂)]
    have h34 : |ω i₃ * ω i₄| ≤ (ω i₃ ^ 2 + ω i₄ ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|ω i₃| - |ω i₄|), sq_abs (ω i₃), sq_abs (ω i₄)]
    have h1234 : |ω i₁ * ω i₂ * ω i₃ * ω i₄| ≤ ((ω i₁ ^ 2 + ω i₂ ^ 2) / 2) * ((ω i₃ ^ 2 + ω i₄ ^ 2) / 2) := by
      have hmul : |ω i₁ * ω i₂ * ω i₃ * ω i₄| = |ω i₁ * ω i₂| * |ω i₃ * ω i₄| := by
        rw [mul_assoc (ω i₁ * ω i₂), abs_mul]
      rw [hmul]
      exact mul_le_mul h12 h34 (abs_nonneg _) (by positivity)
    have hsq1 : ((ω i₁ ^ 2 + ω i₂ ^ 2) / 2) ^ 2 ≤ (ω i₁ ^ 4 + ω i₂ ^ 4) / 2 := by
      nlinarith [sq_nonneg (ω i₁ ^ 2 - ω i₂ ^ 2)]
    have hsq2 : ((ω i₃ ^ 2 + ω i₄ ^ 2) / 2) ^ 2 ≤ (ω i₃ ^ 4 + ω i₄ ^ 4) / 2 := by
      nlinarith [sq_nonneg (ω i₃ ^ 2 - ω i₄ ^ 2)]
    nlinarith [sq_nonneg ((ω i₁ ^ 2 + ω i₂ ^ 2) / 2 - (ω i₃ ^ 2 + ω i₄ ^ 2) / 2)]
  have hint_entry : ∀ (a b : Fin k),
      Integrable (fun ω : Noise n p k → ℝ =>
        ((n : ℝ)⁻¹ * (∑ r : Fin n, ω (e r a) * ω (e r b)) - (if a = b then 1 else 0)) ^ 2) (gam n p k) := by
    intro a b
    have h1 : Integrable (fun ω : Noise n p k → ℝ =>
        (∑ r : Fin n, ω (e r a) * ω (e r b)) ^ 2) (gam n p k) := by
      have heq : ∀ ω : Noise n p k → ℝ,
          (∑ r : Fin n, ω (e r a) * ω (e r b)) ^ 2 =
            ∑ r : Fin n, ∑ s : Fin n, ω (e r a) * ω (e r b) * ω (e s a) * ω (e s b) := fun ω => by
        rw [pow_two, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      simp_rw [heq]
      exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint_prod4 _ _ _ _
    have h2 : Integrable (fun ω : Noise n p k → ℝ =>
        ∑ r : Fin n, ω (e r a) * ω (e r b)) (gam n p k) := by
      refine integrable_finsetSum _ fun r _ => ?_
      have hdom := (gam_coord_integrable_pow (e r a) 2).add (gam_coord_integrable_pow (e r b) 2)
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
      change |ω (e r a) * ω (e r b)| ≤ ω (e r a) ^ 2 + ω (e r b) ^ 2
      rw [abs_mul]
      nlinarith [sq_nonneg (|ω (e r a)| - |ω (e r b)|), sq_abs (ω (e r a)), sq_abs (ω (e r b))]
    have hexp : ∀ ω : Noise n p k → ℝ,
        ((n : ℝ)⁻¹ * (∑ r : Fin n, ω (e r a) * ω (e r b)) - (if a = b then 1 else 0)) ^ 2 =
          ((n : ℝ)⁻¹) ^ 2 * (∑ r : Fin n, ω (e r a) * ω (e r b)) ^ 2 -
          2 * (if a = b then (1 : ℝ) else 0) * (n : ℝ)⁻¹ * (∑ r : Fin n, ω (e r a) * ω (e r b)) +
          (if a = b then (1 : ℝ) else 0) ^ 2 := fun ω => by ring
    simp_rw [hexp]
    exact ((h1.const_mul _).sub (h2.const_mul _)).add (integrable_const _)
  have hsqn_eq : ∀ ω : Noise n p k → ℝ,
      sqn ((n : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω) - 1) =
        ∑ a : Fin k, ∑ b : Fin k,
          ((n : ℝ)⁻¹ * (∑ r : Fin n, ω (e r a) * ω (e r b)) - (if a = b then 1 else 0)) ^ 2 := by
    intro ω
    simp only [sqn, frob, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, hc, Xof, Matrix.of_apply, e, pow_two]
  have hint : Integrable (fun ω : Noise n p k → ℝ => sqn ((n : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω) - 1)) (gam n p k) := by
    simp_rw [hsqn_eq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_entry a b
  refine ⟨hint, ?_⟩
  let C4 : ℝ := ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)
  have hC4_nn : 0 ≤ C4 := integral_nonneg fun x => sq_nonneg _
  have hentry_bound : ∀ a b : Fin k,
      ∫ ω, ((n : ℝ)⁻¹ * (∑ r : Fin n, ω (e r a) * ω (e r b)) - (if a = b then 1 else 0)) ^ 2 ∂(gam n p k) ≤
        (1 + C4) / n := by
    intro a b
    have hrewrite : ∀ ω : Noise n p k → ℝ,
        ((n : ℝ)⁻¹ * (∑ r : Fin n, ω (e r a) * ω (e r b)) - (if a = b then 1 else 0)) ^ 2 =
          ((n : ℝ)⁻¹) ^ 2 * ∑ r : Fin n, ∑ s : Fin n,
            (ω (e r a) * ω (e r b) - (if a = b then 1 else 0)) *
            (ω (e s a) * ω (e s b) - (if a = b then 1 else 0)) := by
      intro ω
      have h1 : (n : ℝ)⁻¹ * (∑ r : Fin n, ω (e r a) * ω (e r b)) - (if a = b then 1 else 0) =
          (n : ℝ)⁻¹ * ∑ r : Fin n, (ω (e r a) * ω (e r b) - (if a = b then 1 else 0)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
      rw [h1, mul_pow, pow_two (∑ r : Fin n, _), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    have hint_rs : ∀ r s : Fin n,
        Integrable (fun ω : Noise n p k → ℝ =>
          (ω (e r a) * ω (e r b) - (if a = b then 1 else 0)) *
          (ω (e s a) * ω (e s b) - (if a = b then 1 else 0))) (gam n p k) := by
      intro r s
      have hprod2 : ∀ u : Fin n, Integrable (fun ω : Noise n p k → ℝ => ω (e u a) * ω (e u b)) (gam n p k) := by
        intro u
        have hdom := (gam_coord_integrable_pow (e u a) 2).add (gam_coord_integrable_pow (e u b) 2)
        refine hdom.mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
        change |ω (e u a) * ω (e u b)| ≤ ω (e u a) ^ 2 + ω (e u b) ^ 2
        rw [abs_mul]
        nlinarith [sq_nonneg (|ω (e u a)| - |ω (e u b)|), sq_abs (ω (e u a)), sq_abs (ω (e u b))]
      have hexp : ∀ ω : Noise n p k → ℝ,
          (ω (e r a) * ω (e r b) - (if a = b then 1 else 0)) *
          (ω (e s a) * ω (e s b) - (if a = b then 1 else 0)) =
            ω (e r a) * ω (e r b) * ω (e s a) * ω (e s b) -
            (if a = b then (1 : ℝ) else 0) * (ω (e r a) * ω (e r b)) -
            (if a = b then (1 : ℝ) else 0) * (ω (e s a) * ω (e s b)) +
            (if a = b then (1 : ℝ) else 0) ^ 2 := fun ω => by ring
      simp_rw [hexp]
      exact (((hint_prod4 _ _ _ _).sub ((hprod2 r).const_mul _)).sub ((hprod2 s).const_mul _)).add
        (integrable_const _)
    simp_rw [hrewrite]
    rw [integral_const_mul, integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint_rs r s]
    have hterm_rs : ∀ r s : Fin n,
        ∫ ω, (ω (e r a) * ω (e r b) - (if a = b then 1 else 0)) *
          (ω (e s a) * ω (e s b) - (if a = b then 1 else 0)) ∂(gam n p k) =
          if r = s then (if a = b then C4 else 1) else 0 := by
      intro r s
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          have hmp := measurePreserving_eval (fun _ : Noise n p k => ProbabilityTheory.gaussianReal (0 : ℝ) 1) (e r a)
          have hint4 : Integrable (fun x : ℝ => (x ^ 2 - 1) ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
            have heq : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by funext x; ring
            rw [heq]
            exact ((integrable_pow_gaussianReal_std 4).sub ((integrable_pow_gaussianReal_std 2).const_mul 2)).add
              (integrable_const 1)
          have h1 := integral_comp_mp hmp hint4
          simpa [gam, gaussV, pow_two, C4] using h1
        · simp only [hab, ↓reduceIte, sub_zero]
          let f : Noise n p k → ℝ → ℝ := fun i x => if i = e r a then x ^ 2 else if i = e r b then x ^ 2 else 1
          have hne : e r a ≠ e r b := fun h => hab ((he_inj r a r b).1 h).2
          have hprod : ∀ ω : Noise n p k → ℝ,
              ω (e r a) * ω (e r b) * (ω (e r a) * ω (e r b)) = ∏ i : Noise n p k, f i (ω i) := fun ω => by
            rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (ω i)) (Finset.mem_univ (e r a))]
            have hb : e r b ∈ Finset.univ.erase (e r a) := Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩
            rw [← Finset.mul_prod_erase (Finset.univ.erase (e r a)) (fun i => f i (ω i)) hb]
            have hrest : ∏ i ∈ (Finset.univ.erase (e r a)).erase (e r b), f i (ω i) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have h2 : i ≠ e r b := (Finset.mem_erase.1 hi).1
                have h1 : i ≠ e r a := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                simp [f, h1, h2]
            rw [hrest, mul_one]; simp [f, Ne.symm hne]; ring
          simp_rw [hprod]
          have hpi := MeasureTheory.integral_fintype_prod_eq_prod
            (μ := fun _ : Noise n p k => ProbabilityTheory.gaussianReal (0 : ℝ) 1) f
          change ∫ ω, (∏ i : Noise n p k, f i (ω i)) ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1) = 1
          rw [hpi]
          refine Finset.prod_eq_one fun i _ => ?_
          by_cases h1 : i = e r a
          · simp [f, h1, integral_sq_gaussianReal_std]
          · by_cases h2 : i = e r b
            · simp [f, h2, integral_sq_gaussianReal_std]
            · simp [f, h1, h2]
      · simp only [hrs, ↓reduceIte]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          have hne : e r a ≠ e s a := fun h => hrs ((he_inj r a s a).1 h).1
          let f : Noise n p k → ℝ → ℝ := fun i x => if i = e r a then x ^ 2 - 1 else if i = e s a then x ^ 2 - 1 else 1
          have hprod : ∀ ω : Noise n p k → ℝ,
              (ω (e r a) * ω (e r a) - 1) * (ω (e s a) * ω (e s a) - 1) = ∏ i : Noise n p k, f i (ω i) := fun ω => by
            rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (ω i)) (Finset.mem_univ (e r a))]
            have hs' : e s a ∈ Finset.univ.erase (e r a) := Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩
            rw [← Finset.mul_prod_erase (Finset.univ.erase (e r a)) (fun i => f i (ω i)) hs']
            have hrest : ∏ i ∈ (Finset.univ.erase (e r a)).erase (e s a), f i (ω i) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have h2 : i ≠ e s a := (Finset.mem_erase.1 hi).1
                have h1 : i ≠ e r a := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                simp [f, h1, h2]
            rw [hrest, mul_one]; simp [f, Ne.symm hne, pow_two]
          simp_rw [hprod]
          have hpi := MeasureTheory.integral_fintype_prod_eq_prod
            (μ := fun _ : Noise n p k => ProbabilityTheory.gaussianReal (0 : ℝ) 1) f
          change ∫ ω, (∏ i : Noise n p k, f i (ω i)) ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1) = 0
          rw [hpi]
          refine Finset.prod_eq_zero (Finset.mem_univ (e r a)) ?_
          simp only [f, ↓reduceIte]
          rw [integral_sub (integrable_pow_gaussianReal_std 2) (integrable_const 1),
            integral_sq_gaussianReal_std, integral_const]
          simp
        · simp only [hab, ↓reduceIte, sub_zero]
          have h12 : e r a ≠ e r b := fun h => hab ((he_inj r a r b).1 h).2
          have h13 : e r a ≠ e s a := fun h => hrs ((he_inj r a s a).1 h).1
          have h14 : e r a ≠ e s b := fun h => hrs ((he_inj r a s b).1 h).1
          have h23 : e r b ≠ e s a := fun h => hrs ((he_inj r b s a).1 h).1
          have h24 : e r b ≠ e s b := fun h => hrs ((he_inj r b s b).1 h).1
          have h34 : e s a ≠ e s b := fun h => hab ((he_inj s a s b).1 h).2
          let f : Noise n p k → ℝ → ℝ := fun i x =>
            if i = e r a ∨ i = e r b ∨ i = e s a ∨ i = e s b then x else 1
          have hprod : ∀ ω : Noise n p k → ℝ,
              ω (e r a) * ω (e r b) * (ω (e s a) * ω (e s b)) = ∏ i : Noise n p k, f i (ω i) := fun ω => by
            let S : Finset (Noise n p k) := {e r a, e r b, e s a, e s b}
            have hS : ∏ i : Noise n p k, f i (ω i) = ∏ i ∈ S, f i (ω i) := by
              refine (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
              have : ¬ (i = e r a ∨ i = e r b ∨ i = e s a ∨ i = e s b) := by
                simpa [S, Finset.mem_insert, Finset.mem_singleton] using hi
              simp [f, this]
            have hnot1 : e r a ∉ ({e r b, e s a, e s b} : Finset (Noise n p k)) := by
              simp [Finset.mem_insert, Finset.mem_singleton, h12, h13, h14]
            have hnot2 : e r b ∉ ({e s a, e s b} : Finset (Noise n p k)) := by
              simp [Finset.mem_insert, Finset.mem_singleton, h23, h24]
            have hnot3 : e s a ∉ ({e s b} : Finset (Noise n p k)) := by
              simp [Finset.mem_singleton, h34]
            rw [hS]
            simp only [S, Finset.prod_insert hnot1, Finset.prod_insert hnot2, Finset.prod_insert hnot3,
              Finset.prod_singleton, f, true_or, or_true, ↓reduceIte]
            ring
          simp_rw [hprod]
          have hpi := MeasureTheory.integral_fintype_prod_eq_prod
            (μ := fun _ : Noise n p k => ProbabilityTheory.gaussianReal (0 : ℝ) 1) f
          change ∫ ω, (∏ i : Noise n p k, f i (ω i)) ∂(Measure.pi fun _ => ProbabilityTheory.gaussianReal (0 : ℝ) 1) = 0
          rw [hpi]
          refine Finset.prod_eq_zero (Finset.mem_univ (e r a)) ?_
          simp [f, ProbabilityTheory.integral_id_gaussianReal]
    have hsum : ∑ r : Fin n, ∫ ω, (∑ s : Fin n,
        (ω (e r a) * ω (e r b) - (if a = b then 1 else 0)) *
        (ω (e s a) * ω (e s b) - (if a = b then 1 else 0))) ∂(gam n p k) =
        (n : ℝ) * (if a = b then C4 else 1) := by
      have hinner : ∀ r : Fin n,
          ∫ ω, (∑ s : Fin n,
            (ω (e r a) * ω (e r b) - (if a = b then 1 else 0)) *
            (ω (e s a) * ω (e s b) - (if a = b then 1 else 0))) ∂(gam n p k) =
            if a = b then C4 else 1 := by
        intro r
        rw [integral_finsetSum _ fun s _ => hint_rs r s]
        simp_rw [hterm_rs r]
        simp
      simp_rw [hinner]
      simp
    rw [hsum]
    have hval : ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (if a = b then C4 else 1)) =
        (if a = b then C4 else 1) / n := by
      field_simp [hn0.ne']
    rw [hval]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    split_ifs <;> linarith
  simp_rw [hsqn_eq]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_entry a b]
  calc ∑ a : Fin k, ∫ ω, (∑ b : Fin k,
        ((n : ℝ)⁻¹ * (∑ r : Fin n, ω (e r a) * ω (e r b)) - (if a = b then 1 else 0)) ^ 2) ∂(gam n p k)
      = ∑ a : Fin k, ∑ b : Fin k,
          ∫ ω, ((n : ℝ)⁻¹ * (∑ r : Fin n, ω (e r a) * ω (e r b)) - (if a = b then 1 else 0)) ^ 2 ∂(gam n p k) :=
        Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hint_entry a b
    _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, (1 + C4) / n :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry_bound a b
    _ = ((k : ℝ) ^ 2 * (1 + C4)) / n := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma rotinv_v0_v1_integrable_and_bounds {n p k M : ℕ} (hn : 0 < n) (hp : 0 < p) (hM : 0 < M)
    {QL QR Bh : Matrix (Fin k) (Fin k) ℝ} {Cf : ℝ} (hBh : Bh * Bhᵀ = QR)
    (ρ : Measure (Mat p k)) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ R ∂ρ, R ∈ shell p QR)
    (ν : Measure (Mat n k → ℝ)) (hν : InvLaw n k QL Cf ν) :
    let μM := RotModel.μ (M := M) ρ ν
    let U0 : RotModel.Ω n p k M → ℝ := fun y => √(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n) + Cf
    let U1 : RotModel.Ω n p k M → ℝ := fun y => √(trace QL) * √(sqn (Xc y.1 * y.2.1 ⟨0, hM⟩) / n) + Cf
    0 ≤ trace QL ∧ 0 ≤ trace QR ∧
    Integrable (RotModel.v0 hM Bh) μM ∧
    Integrable (RotModel.v1 hM) μM ∧
    Integrable U0 μM ∧ Integrable (fun y => U0 y ^ 2) μM ∧
    Integrable U1 μM ∧ Integrable (fun y => U1 y ^ 2) μM ∧
    (∀ᵐ y ∂μM, |RotModel.v0 hM Bh y / n| ≤ U0 y) ∧
    (∀ᵐ y ∂μM, RotModel.v1 hM y / n ≤ U1 y) ∧
    (∫ y, U0 y ^ 2 ∂μM ≤ 2 * (trace QL * trace QR + Cf ^ 2)) ∧
    (∫ y, U1 y ^ 2 ∂μM ≤ 2 * (trace QL * trace QR + Cf ^ 2)) := by
  have : IsProbabilityMeasure ν := hν.prob
  have : IsProbabilityMeasure (RotModel.μ (M := M) ρ ν) := by unfold RotModel.μ; infer_instance
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have htrL : 0 ≤ trace QL := by
    obtain ⟨Φ, hΦ⟩ := hν.form.exists
    exact (rotinv_lip_of_form hn hΦ).1
  have htrR : 0 ≤ trace QR := by
    rw [← hBh, Matrix.trace_mul_comm, ← frob_eq_trace]
    exact frob_self_nonneg Bh
  let μM := RotModel.μ (M := M) ρ ν
  let μR : Measure (Fin M → Mat p k) := Measure.pi fun _ => ρ
  let μΦ : Measure (Fin M → (Mat n k → ℝ)) := Measure.pi fun _ => ν
  have hXc_meas : Measurable (fun q : (Noise n p k → ℝ) × Mat p k => Xc q.1 * q.2) := by
    refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
    simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
    fun_prop
  have hhc_meas : Measurable (fun ω : Noise n p k → ℝ => hc ω * Bhᵀ) := by
    refine Measurable.of_eval fun r => Measurable.of_eval fun a => ?_
    simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]
    fun_prop
  have hsqn_meas : Measurable (fun y : Mat n k => sqn y) := by
    simp only [sqn, frob]
    refine Finset.measurable_sum Finset.univ fun r _ => Finset.measurable_sum Finset.univ fun a _ => ?_
    have hm : Measurable (fun y : Mat n k => y r a) := (measurable_pi_apply a).comp (measurable_pi_apply r)
    exact hm.mul hm
  -- Measure-preserving projections
  have hmp_fst : MeasurePreserving (fun y : RotModel.Ω n p k M => y.1) μM (gam n p k) :=
    MeasureTheory.measurePreserving_fst
  have hmp_i : ∀ i : Fin M,
      MeasurePreserving (fun y : RotModel.Ω n p k M => (y.1, y.2.1 i)) μM ((gam n p k).prod ρ) := fun i =>
    (MeasurePreserving.id (gam n p k)).prod
      ((measurePreserving_eval (fun _ : Fin M => ρ) i).comp MeasureTheory.measurePreserving_fst)
  -- AEMeasurable for v0 and v1
  have hinf_aem : ∀ (f : Fin M → RotModel.Ω n p k M → ℝ), (∀ i, AEMeasurable (f i) μM) →
      AEMeasurable (fun y => Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) (fun i => f i y)) μM := by
    intro f hf
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    have haux : ∀ (s : Finset (Fin M)) (hs : s.Nonempty),
        AEMeasurable (fun y => s.inf' hs (fun i => f i y)) μM := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hf a
      | cons a s ha hs' ih =>
        have heq : (fun y => (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) (fun i => f i y)) =
            fun y => min (f a y) (s.inf' hs' (fun i => f i y)) := by
          funext y; rw [Finset.inf'_cons hs']
        rw [heq]
        exact (hf a).min ih
    exact haux Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
  have hv0_aem : AEMeasurable (RotModel.v0 hM Bh) μM := by
    refine hinf_aem (fun i y => y.2.2 i (hc y.1 * Bhᵀ)) fun i => ?_
    have hmp : MeasurePreserving (fun y : RotModel.Ω n p k M => (y.1, y.2.2 i)) μM ((gam n p k).prod ν) :=
      (MeasurePreserving.id (gam n p k)).prod
        ((measurePreserving_eval (fun _ : Fin M => ν) i).comp MeasureTheory.measurePreserving_snd)
    exact (rotinv_eval_aemeasurable (μA := gam n p k) hn hν hhc_meas).comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving
  have hv1_aem : AEMeasurable (RotModel.v1 hM) μM := by
    refine hinf_aem (fun i y => y.2.2 i (Xc y.1 * y.2.1 i)) fun i => ?_
    have hmp1 : MeasurePreserving (fun y : RotModel.Ω n p k M => (y.1, (y.2.1 i, y.2.2 i)))
        μM ((gam n p k).prod (ρ.prod ν)) :=
      (MeasurePreserving.id (gam n p k)).prod
        ((measurePreserving_eval (fun _ : Fin M => ρ) i).prod
          (measurePreserving_eval (fun _ : Fin M => ν) i))
    have hmp := (MeasureTheory.measurePreserving_prodAssoc (gam n p k) ρ ν).symm.comp hmp1
    exact (rotinv_eval_aemeasurable (μA := (gam n p k).prod ρ) hn hν hXc_meas).comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving
  -- Integrability and expectation of `sqn (hc ω * Bhᵀ)` and `sqn (Xc ω * R1)`
  obtain ⟨hsq0_int_gam, hsq0_eq_gam⟩ := gam_sqn_hc_Bh (n := n) (p := p) hBh
  have hsq0_int : Integrable (fun y : RotModel.Ω n p k M => sqn (hc y.1 * Bhᵀ)) μM :=
    integrable_comp_mp hmp_fst hsq0_int_gam
  have hsq0_eq : ∫ y, sqn (hc y.1 * Bhᵀ) ∂μM = (n : ℝ) * trace QR := by
    rw [integral_comp_mp hmp_fst hsq0_int_gam, hsq0_eq_gam]
  have hlaw : ∀ R ∈ shell p QR,
      (gam n p k).map (fun ω : Noise n p k → ℝ => Xc ω * R) =
        (gam n p k).map (fun ω : Noise n p k → ℝ => hc ω * Bhᵀ) := by
    have hV1_empty : V1 ({0} : Set (Mat n k)) (∅ : Set (Mat p k)) (fun _ _ => 0) = fun _ => 0 := by
      ext ω; simp [V1, Vt, mmSet]
    have hV0_empty : V0 0 Bh ({0} : Set (Mat n k)) (∅ : Set (Mat p k)) (fun _ _ => 0) = fun _ => 0 := by
      ext ω; simp [V0, Vt, mmSet]
    exact (lem_process (n := n) (p := p) (k := k) hp QR Bh hBh ({0} : Set (Mat n k)) ∅ (fun _ _ => 0)
      (Set.singleton_nonempty 0) (fun _ h => absurd h (Set.notMem_empty _))
      (fun _ => ⟨by simp, by simp⟩)
      ⟨by rw [hV1_empty]; exact integrable_const (0 : ℝ),
       by rw [hV0_empty]; exact integrable_const (0 : ℝ)⟩
      (fun _ h => absurd h (Set.notMem_empty _))).2.2.2.1
  have hsqn_nn : ∀ z : Mat n k, 0 ≤ sqn z := fun z => frob_self_nonneg z
  have hsq1_prod : Integrable (fun q : (Noise n p k → ℝ) × Mat p k => sqn (Xc q.1 * q.2)) ((gam n p k).prod ρ) ∧
      ∫ q, sqn (Xc q.1 * q.2) ∂((gam n p k).prod ρ) = (n : ℝ) * trace QR := by
    have hm : Measurable (fun q : (Noise n p k → ℝ) × Mat p k => sqn (Xc q.1 * q.2)) :=
      hsqn_meas.comp hXc_meas
    have hlin_R : ∀ᵐ R1 ∂ρ, ∫⁻ ω, ENNReal.ofReal (sqn (Xc ω * R1)) ∂(gam n p k) =
        ENNReal.ofReal ((n : ℝ) * trace QR) := by
      filter_upwards [hρ] with R1 hR1
      have h1 : ∫⁻ ω, ENNReal.ofReal (sqn (Xc ω * R1)) ∂(gam n p k) =
          ∫⁻ y, ENNReal.ofReal (sqn y) ∂((gam n p k).map (fun ω => Xc ω * R1)) :=
        (MeasureTheory.lintegral_map (ENNReal.measurable_ofReal.comp hsqn_meas)
          (hXc_meas.comp (measurable_id.prodMk measurable_const))).symm
      have h2 : ∫⁻ y, ENNReal.ofReal (sqn y) ∂((gam n p k).map (fun ω => hc ω * Bhᵀ)) =
          ∫⁻ ω, ENNReal.ofReal (sqn (hc ω * Bhᵀ)) ∂(gam n p k) :=
        MeasureTheory.lintegral_map (ENNReal.measurable_ofReal.comp hsqn_meas) hhc_meas
      have h3 : ENNReal.ofReal (∫ ω, sqn (hc ω * Bhᵀ) ∂(gam n p k)) =
          ∫⁻ ω, ENNReal.ofReal (sqn (hc ω * Bhᵀ)) ∂(gam n p k) :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hsq0_int_gam (ae_of_all _ fun ω => hsqn_nn _)
      have hmap : ∫⁻ y : Mat n k, ENNReal.ofReal (sqn y) ∂((gam n p k).map (fun ω => Xc ω * R1)) =
          ∫⁻ y : Mat n k, ENNReal.ofReal (sqn y) ∂((gam n p k).map (fun ω => hc ω * Bhᵀ)) :=
        congrArg (fun m : Measure (Mat n k) => ∫⁻ y, ENNReal.ofReal (sqn y) ∂m) (hlaw R1 hR1)
      exact h1.trans (hmap.trans (h2.trans (h3.symm.trans (congrArg ENNReal.ofReal hsq0_eq_gam))))
    have hlin_tot : ∫⁻ q, ENNReal.ofReal (sqn (Xc q.1 * q.2)) ∂((gam n p k).prod ρ) =
        ENNReal.ofReal ((n : ℝ) * trace QR) := by
      have hm_of : AEMeasurable (fun q : (Noise n p k → ℝ) × Mat p k => ENNReal.ofReal (sqn (Xc q.1 * q.2)))
          ((gam n p k).prod ρ) := (ENNReal.measurable_ofReal.comp hm).aemeasurable
      rw [MeasureTheory.lintegral_prod_symm _ hm_of]
      rw [lintegral_congr_ae hlin_R, lintegral_const]
      simp
    have hint' : Integrable (fun q : (Noise n p k → ℝ) × Mat p k => sqn (Xc q.1 * q.2)) ((gam n p k).prod ρ) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => hsqn_nn _), hlin_tot]
      exact ENNReal.ofReal_lt_top
    have heq' : ∫ q, sqn (Xc q.1 * q.2) ∂((gam n p k).prod ρ) = (n : ℝ) * trace QR := by
      have h := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ fun q => hsqn_nn _)
      rw [hlin_tot] at h
      have h1 := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_ofReal (integral_nonneg fun q => hsqn_nn _),
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    exact ⟨hint', heq'⟩
  have hsq1_int_i : ∀ i : Fin M, Integrable (fun y : RotModel.Ω n p k M => sqn (Xc y.1 * y.2.1 i)) μM := fun i =>
    integrable_comp_mp (hmp_i i) hsq1_prod.1
  have hsq1_eq_0 : ∫ y, sqn (Xc y.1 * y.2.1 ⟨0, hM⟩) ∂μM = (n : ℝ) * trace QR := by
    rw [integral_comp_mp (hmp_i ⟨0, hM⟩) hsq1_prod.1, hsq1_prod.2]
  -- Helper: from `Integrable S` and `0 ≤ S`, get `Integrable √(S/n)` and `U^2` bound
  have hU_of_S : ∀ (S : RotModel.Ω n p k M → ℝ), (∀ y, 0 ≤ S y) → Integrable S μM →
      ∫ y, S y ∂μM = (n : ℝ) * trace QR →
      let U : RotModel.Ω n p k M → ℝ := fun y => √(trace QL) * √(S y / n) + Cf
      Integrable U μM ∧ Integrable (fun y => U y ^ 2) μM ∧
      ∫ y, U y ^ 2 ∂μM ≤ 2 * (trace QL * trace QR + Cf ^ 2) := by
    intro S hS0 hSint hSeq U
    have hSn : Integrable (fun y => S y / n) μM := hSint.div_const (n : ℝ)
    have hsqrt_int : Integrable (fun y => √(S y / n)) μM := by
      refine (hSn.add (integrable_const (1 : ℝ))).mono'
        (Real.continuous_sqrt.comp_aestronglyMeasurable hSn.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
      change |√(S y / n)| ≤ S y / n + 1
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have h0 : 0 ≤ S y / n := div_nonneg (hS0 y) hn0.le
      nlinarith [Real.sq_sqrt h0, sq_nonneg (√(S y / n) - 1)]
    have hU_int : Integrable U μM := (hsqrt_int.const_mul _).add (integrable_const Cf)
    have hU2_le : ∀ y, U y ^ 2 ≤ 2 * (trace QL * (S y / n) + Cf ^ 2) := fun y => by
      have h1 : (√(trace QL) * √(S y / n)) ^ 2 = trace QL * (S y / n) := by
        rw [mul_pow, Real.sq_sqrt htrL, Real.sq_sqrt (div_nonneg (hS0 y) hn0.le)]
      nlinarith [sq_nonneg (√(trace QL) * √(S y / n) - Cf)]
    have hU2_int : Integrable (fun y => U y ^ 2) μM := by
      refine (((hSn.const_mul (trace QL)).add (integrable_const (Cf ^ 2))).const_mul 2).mono'
        (hU_int.aestronglyMeasurable.pow 2) (ae_of_all _ fun y => ?_)
      change |U y ^ 2| ≤ 2 * (trace QL * (S y / n) + Cf ^ 2)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hU2_le y
    have hU2_bd : ∫ y, U y ^ 2 ∂μM ≤ 2 * (trace QL * trace QR + Cf ^ 2) := by
      calc ∫ y, U y ^ 2 ∂μM
          ≤ ∫ y, 2 * (trace QL * (S y / n) + Cf ^ 2) ∂μM :=
            integral_mono hU2_int (((hSn.const_mul _).add (integrable_const _)).const_mul 2) hU2_le
        _ = 2 * (trace QL * ((∫ y, S y ∂μM) / n) + Cf ^ 2) := by
            rw [integral_const_mul, integral_add (hSn.const_mul _) (integrable_const _),
              integral_const_mul, integral_div, integral_const]; simp
        _ = 2 * (trace QL * trace QR + Cf ^ 2) := by
            rw [hSeq, mul_div_cancel_left₀ _ hn0.ne']
    exact ⟨hU_int, hU2_int, hU2_bd⟩
  obtain ⟨hU0_int, hU02_int, hU02_bd⟩ :=
    hU_of_S (fun y => sqn (hc y.1 * Bhᵀ)) (fun y => hsqn_nn _) hsq0_int hsq0_eq
  obtain ⟨hU1_int, hU12_int, hU12_bd⟩ :=
    hU_of_S (fun y => sqn (Xc y.1 * y.2.1 ⟨0, hM⟩)) (fun y => hsqn_nn _) (hsq1_int_i ⟨0, hM⟩) hsq1_eq_0
  -- All coordinates `Φ i` satisfy `hν.form` a.e.
  have hall_form : ∀ᵐ y ∂μM, ∀ i : Fin M,
      ∃ S ⊆ shell n QL (m := n), S.Nonempty ∧ ∃ fL : Mat n k → ℝ, (∀ L, |fL L| ≤ Cf * n) ∧
        ∀ z, y.2.2 i z = sSup ((fun L => trace (Lᵀ * z) + fL L) '' S) := by
    rw [ae_all_iff]
    intro i
    have hmp : MeasurePreserving (fun y : RotModel.Ω n p k M => y.2.2 i) μM ν :=
      (measurePreserving_eval (fun _ : Fin M => ν) i).comp
        (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd)
    exact hmp.quasiMeasurePreserving.ae hν.form
  have hsqrt_scale : ∀ z : Mat n k, √((n : ℝ) * trace QL) * √(sqn z) / n = √(trace QL) * √(sqn z / n) := by
    intro z
    rw [Real.sqrt_mul hn0.le, Real.sqrt_div (hsqn_nn z)]
    have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hn0
    field_simp [hn0.ne', hsn.ne']
    rw [Real.sq_sqrt hn0.le]; ring
  have hv0_ae : ∀ᵐ y ∂μM, |RotModel.v0 hM Bh y / n| ≤ √(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n) + Cf := by
    filter_upwards [hall_form] with y hy
    have hbd_i : ∀ i : Fin M, |y.2.2 i (hc y.1 * Bhᵀ)| ≤ √((n : ℝ) * trace QL) * √(sqn (hc y.1 * Bhᵀ)) + Cf * n :=
      fun i => (rotinv_lip_of_form hn (hy i)).2.2 (hc y.1 * Bhᵀ)
    have hmin_abs : |RotModel.v0 hM Bh y| ≤ √((n : ℝ) * trace QL) * √(sqn (hc y.1 * Bhᵀ)) + Cf * n := by
      have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => y.2.2 i (hc y.1 * Bhᵀ))
      rw [RotModel.v0, hi]
      exact hbd_i i
    rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    have hmul : (√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n) + Cf) * n =
        √((n : ℝ) * trace QL) * √(sqn (hc y.1 * Bhᵀ)) + Cf * n := by
      rw [add_mul, ← hsqrt_scale, div_mul_cancel₀ _ hn0.ne']
    linarith
  have hv1_ae : ∀ᵐ y ∂μM, RotModel.v1 hM y / n ≤ √(trace QL) * √(sqn (Xc y.1 * y.2.1 ⟨0, hM⟩) / n) + Cf := by
    filter_upwards [hall_form] with y hy
    have hle0 : RotModel.v1 hM y ≤ y.2.2 ⟨0, hM⟩ (Xc y.1 * y.2.1 ⟨0, hM⟩) :=
      Finset.inf'_le _ (Finset.mem_univ (⟨0, hM⟩ : Fin M))
    have hbd0 := (abs_le.1 ((rotinv_lip_of_form hn (hy (⟨0, hM⟩ : Fin M))).2.2 (Xc y.1 * y.2.1 ⟨0, hM⟩))).2
    rw [div_le_iff₀ hn0]
    have hmul : (√(trace QL) * √(sqn (Xc y.1 * y.2.1 ⟨0, hM⟩) / n) + Cf) * n =
        √((n : ℝ) * trace QL) * √(sqn (Xc y.1 * y.2.1 ⟨0, hM⟩)) + Cf * n := by
      rw [add_mul, ← hsqrt_scale, div_mul_cancel₀ _ hn0.ne']
    linarith
  have hv0_int : Integrable (RotModel.v0 hM Bh) μM := by
    refine (hU0_int.const_mul (n : ℝ)).mono' hv0_aem.aestronglyMeasurable ?_
    filter_upwards [hv0_ae] with y hy
    rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0] at hy
    change |RotModel.v0 hM Bh y| ≤ (n : ℝ) * (√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n) + Cf)
    linarith
  have hv1_int : Integrable (RotModel.v1 hM) μM := by
    have hsum_int : Integrable (fun y : RotModel.Ω n p k M =>
        ∑ i : Fin M, (√((n : ℝ) * trace QL) * √(sqn (Xc y.1 * y.2.1 i)) + Cf * n)) μM := by
      refine integrable_finsetSum _ fun i _ => ?_
      have hsqrt_i : Integrable (fun y : RotModel.Ω n p k M => √(sqn (Xc y.1 * y.2.1 i))) μM := by
        refine ((hsq1_int_i i).add (integrable_const (1 : ℝ))).mono'
          (Real.continuous_sqrt.comp_aestronglyMeasurable (hsq1_int_i i).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
        change |√(sqn (Xc y.1 * y.2.1 i))| ≤ sqn (Xc y.1 * y.2.1 i) + 1
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sq_sqrt (hsqn_nn (Xc y.1 * y.2.1 i)),
          sq_nonneg (√(sqn (Xc y.1 * y.2.1 i)) - 1)]
      exact (hsqrt_i.const_mul _).add (integrable_const _)
    refine hsum_int.mono' hv1_aem.aestronglyMeasurable ?_
    filter_upwards [hall_form] with y hy
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => y.2.2 i (Xc y.1 * y.2.1 i))
    rw [Real.norm_eq_abs, RotModel.v1, hi0]
    have hbd_i0 := (rotinv_lip_of_form hn (hy i0)).2.2 (Xc y.1 * y.2.1 i0)
    have hnn : ∀ i : Fin M, 0 ≤ √((n : ℝ) * trace QL) * √(sqn (Xc y.1 * y.2.1 i)) + Cf * n := fun i =>
      (abs_nonneg _).trans ((rotinv_lip_of_form hn (hy i)).2.2 (Xc y.1 * y.2.1 i))
    exact hbd_i0.trans (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i0))
  exact ⟨htrL, htrR, hv0_int, hv1_int, hU0_int, hU02_int, hU1_int, hU12_int, hv0_ae, hv1_ae, hU02_bd, hU12_bd⟩

private lemma rotinv_tail_upper {α : Type} [MeasurableSpace α] {m : Measure α} [IsProbabilityMeasure m]
    {Y U : α → ℝ} {A : Set α} {η B C2 t : ℝ} (hη : 0 < η) (hB : 0 ≤ B) (hC2 : 0 ≤ C2) (ht : 0 < t)
    (hA : NullMeasurableSet A m) (hY : Integrable Y m) (hU : Integrable U m)
    (hU2 : Integrable (fun x => U x ^ 2) m)
    (hU2_bd : ∫ x, U x ^ 2 ∂m ≤ C2)
    (hAc_le : ∀ᵐ x ∂(m.restrict Aᶜ), Y x ≤ η)
    (hA_le : ∀ᵐ x ∂(m.restrict A), Y x ≤ U x + B)
    (hA_prob : m.real A < 2 * t * η)
    (ht_le : (t / 2) * (2 * (C2 + B ^ 2)) ≤ η) :
    ∫ x, Y x ∂m ≤ 3 * η := by
  rw [← integral_add_compl₀ hA hY]
  have hAc : ∫ x in Aᶜ, Y x ∂m ≤ η := by
    calc ∫ x in Aᶜ, Y x ∂m
        ≤ ∫ _x in Aᶜ, η ∂m := integral_mono_ae hY.integrableOn (integrable_const _).integrableOn hAc_le
      _ = m.real Aᶜ * η := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right (measureReal_le_one _) hη.le
      _ = η := one_mul η
  have hUB_int : Integrable (fun x => U x + B) m := hU.add (integrable_const B)
  have hUB2_int : Integrable (fun x => (U x + B) ^ 2) m := by
    have hle : ∀ x, (U x + B) ^ 2 ≤ 2 * (U x ^ 2 + B ^ 2) := fun x => by nlinarith [sq_nonneg (U x - B)]
    refine ((hU2.add (integrable_const (B ^ 2))).const_mul 2).mono'
      (hUB_int.aestronglyMeasurable.pow 2) (ae_of_all _ fun x => ?_)
    change |(U x + B) ^ 2| ≤ 2 * (U x ^ 2 + B ^ 2)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hle x
  have hUB2_bd : ∫ x, (U x + B) ^ 2 ∂m ≤ 2 * (C2 + B ^ 2) := by
    have h1 : ∫ x, (U x + B) ^ 2 ∂m ≤ ∫ x, 2 * (U x ^ 2 + B ^ 2) ∂m :=
      integral_mono hUB2_int ((hU2.add (integrable_const (B ^ 2))).const_mul 2)
        fun x => by nlinarith [sq_nonneg (U x - B)]
    have h2 : ∫ x, 2 * (U x ^ 2 + B ^ 2) ∂m = 2 * ((∫ x, U x ^ 2 ∂m) + B ^ 2) := by
      rw [integral_const_mul, integral_add hU2 (integrable_const (B ^ 2)), integral_const,
        probReal_univ, one_smul]
    linarith
  have hamgm : ∫ x in A, (U x + B) ∂m ≤ m.real A / (2 * t) + (t / 2) * ∫ x, (U x + B) ^ 2 ∂m := by
    have h1 : ∀ x, U x + B ≤ 1 / (2 * t) + (t / 2) * (U x + B) ^ 2 := fun x => by
      have hsq : 0 ≤ (t * (U x + B) - 1) ^ 2 := sq_nonneg _
      have h2 : 2 * t * (U x + B) ≤ 1 + t ^ 2 * (U x + B) ^ 2 := by nlinarith
      have h3 : 1 / (2 * t) + (t / 2) * (U x + B) ^ 2 = (1 + t ^ 2 * (U x + B) ^ 2) / (2 * t) := by
        field_simp [ht.ne']
      rw [h3, le_div_iff₀ (by positivity)]
      linarith
    have hadd : Integrable (fun x => 1 / (2 * t) + (t / 2) * (U x + B) ^ 2) m :=
      (integrable_const _).add (hUB2_int.const_mul _)
    calc ∫ x in A, (U x + B) ∂m
        ≤ ∫ x in A, (1 / (2 * t) + (t / 2) * (U x + B) ^ 2) ∂m :=
          integral_mono hUB_int.integrableOn hadd.integrableOn h1
      _ = (∫ _x in A, (1 / (2 * t) : ℝ) ∂m) + ∫ x in A, (t / 2) * (U x + B) ^ 2 ∂m :=
          integral_add (integrable_const _).integrableOn (hUB2_int.const_mul _).integrableOn
      _ = m.real A * (1 / (2 * t)) + (t / 2) * ∫ x in A, (U x + B) ^ 2 ∂m := by
          rw [setIntegral_const, smul_eq_mul, integral_const_mul]
      _ ≤ m.real A / (2 * t) + (t / 2) * ∫ x, (U x + B) ^ 2 ∂m := by
          have hle := setIntegral_le_integral (s := A) hUB2_int (ae_of_all _ fun x => sq_nonneg _)
          have hmul : m.real A * (1 / (2 * t)) = m.real A / (2 * t) := by ring
          linarith [mul_le_mul_of_nonneg_left hle (half_pos ht).le]
  have hA_int : ∫ x in A, Y x ∂m ≤ ∫ x in A, (U x + B) ∂m :=
    integral_mono_ae hY.integrableOn hUB_int.integrableOn hA_le
  have hp1 : m.real A / (2 * t) ≤ η := (div_le_iff₀ (by positivity)).2 (by linarith)
  linarith [mul_le_mul_of_nonneg_left hUB2_bd (half_pos ht).le]

open RotModel in
/-- **`prop:rotinv`**, asymptotic part. Along a sequence with `k`, `Q_L`, `Q_R`, `C_f` fixed: if `V₀⁰/n − v_n → 0` in
probability, then `P(V₁/n > v_n + η) → 0` for every `η > 0`, and `limsup (E V₁ − E V₀⁰)/n ≤ 0`. -/
theorem prop_rotinv {k : ℕ} {α Cf : ℝ} {n p M : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) (hM : ∀ j, 0 < M j)
    {QL QR Bh : Matrix (Fin k) (Fin k) ℝ} (hBh : Bh * Bhᵀ = QR) (hQR : QR.PosDef)
    (ρ : ∀ j, Measure (Mat (p j) k)) [∀ j, IsProbabilityMeasure (ρ j)] (hρ : ∀ j, ∀ᵐ R ∂ρ j, R ∈ shell (p j) QR)
    (ν : ∀ j, Measure (Mat (n j) k → ℝ)) (hν : ∀ j, InvLaw (n j) k QL Cf (ν j)) (v : ℕ → ℝ)
    (h0 : ∀ η > 0, Tendsto (fun j => (μ (M := M j) (ρ j) (ν j)).real
      {y | η < |v0 (hM j) Bh y / n j - v j|}) atTop (𝓝 0)) :
    (∀ η > 0, Tendsto (fun j => (μ (M := M j) (ρ j) (ν j)).real {y | v j + η < v1 (hM j) y / n j}) atTop (𝓝 0)) ∧
      LimsupLe (fun j => ((∫ y, v1 (hM j) y ∂μ (M := M j) (ρ j) (ν j)) -
        ∫ y, v0 (hM j) Bh y ∂μ (M := M j) (ρ j) (ν j)) / n j) 0 := by
  have hprob_ν : ∀ j, IsProbabilityMeasure (ν j) := fun j => (hν j).prob
  have hprob_μ : ∀ j, IsProbabilityMeasure (μ (M := M j) (ρ j) (ν j)) := fun j => by
    have := hprob_ν j; unfold μ; infer_instance
  -- Spectral lower bound lam > 0 for QR
  have hlam_ex : ∃ lam : ℝ, 0 < lam ∧ ∀ v : Fin k → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (QR *ᵥ v) := by
    by_cases hk : k = 0
    · subst hk
      exact ⟨1, zero_lt_one, fun w => by simp [dotProduct]⟩
    · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
      have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
      let lam := Finset.univ.inf' Finset.univ_nonempty hQR.isHermitian.eigenvalues
      have hlam_pos : 0 < lam := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hQR.isHermitian.eigenvalues
        change 0 < Finset.univ.inf' Finset.univ_nonempty hQR.isHermitian.eigenvalues
        rw [hi]
        exact hQR.eigenvalues_pos i
      refine ⟨lam, hlam_pos, fun w => ?_⟩
      let Q : Matrix (Fin k) (Fin k) ℝ := (hQR.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
      have hQ1 : Qᵀ * Q = 1 := by
        have h := Matrix.mem_unitaryGroup_iff'.1 hQR.isHermitian.eigenvectorUnitary.2
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
      have hspec : QR = Q * Matrix.diagonal hQR.isHermitian.eigenvalues * Qᵀ := by
        have h := hQR.isHermitian.spectral_theorem
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
      let u : Fin k → ℝ := Qᵀ *ᵥ w
      have hu_norm : u ⬝ᵥ u = w ⬝ᵥ w := by
        calc u ⬝ᵥ u = (Qᵀ *ᵥ w) ⬝ᵥ (Qᵀ *ᵥ w) := rfl
          _ = w ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ w)) := by rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
          _ = w ⬝ᵥ ((Q * Qᵀ) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
          _ = w ⬝ᵥ w := by
              have hQ2 : Q * Qᵀ = 1 := by
                have h := Matrix.mem_unitaryGroup_iff.1 hQR.isHermitian.eigenvectorUnitary.2
                simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
              rw [hQ2, Matrix.one_mulVec]
      have hquad : w ⬝ᵥ (QR *ᵥ w) = ∑ i : Fin k, hQR.isHermitian.eigenvalues i * u i ^ 2 := by
        have h1 : w ⬝ᵥ (QR *ᵥ w) = w ⬝ᵥ (Q *ᵥ (Matrix.diagonal hQR.isHermitian.eigenvalues *ᵥ u)) := by
          conv_lhs => rw [hspec]
          simp [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp only [u, dotProduct, Matrix.mulVec_diagonal, pow_two]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hquad, ← hu_norm, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hle : lam ≤ hQR.isHermitian.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hle (mul_self_nonneg (u i))
  obtain ⟨lam, hlam, hQR_lb⟩ := hlam_ex
  -- ε_n(δ) → 0 for every δ > 0
  have heps_tend : ∀ δ > 0, Tendsto (fun j =>
      (gam (n j) (p j) k).real {ω | δ < √(sqn (Bh * ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ - QR))})
      atTop (𝓝 0) := by
    intro δ hδ
    let C4 := ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)
    let C := (sqn Bh ^ 2 / δ ^ 2) * ((k : ℝ) ^ 2 * (1 + C4))
    have hbound : ∀ j,
        (gam (n j) (p j) k).real {ω | δ < √(sqn (Bh * ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ - QR))} ≤
          C / n j := by
      intro j
      obtain ⟨hint, hE⟩ := gam_sqn_hc_gram_le (p := p j) (k := k) (hs.pos j).1
      let S : Set (Noise (n j) (p j) k → ℝ) :=
        {ω | δ < √(sqn (Bh * ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ - QR))}
      let S' : Set (Noise (n j) (p j) k → ℝ) :=
        {ω | δ ^ 2 ≤ sqn Bh ^ 2 * sqn ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω) - 1)}
      have hsub : S ⊆ S' := by
        intro ω hω
        simp only [S, S', Set.mem_ofPred_eq] at hω ⊢
        have hfac : Bh * ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ - QR =
            Bh * (((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) - 1) * Bhᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hBh]
        have hle1 : sqn (Bh * ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ - QR) ≤
            sqn Bh ^ 2 * sqn ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω) - 1) := by
          rw [hfac]
          have h1 := sqn_mul_le (Bh * (((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) - 1)) Bhᵀ
          have h2 := sqn_mul_le Bh (((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) - 1)
          have hBt : sqn Bhᵀ = sqn Bh := by
            simp only [sqn, frob, Matrix.transpose_apply]
            exact Finset.sum_comm
          rw [hBt] at h1
          have hnn : 0 ≤ sqn Bh := frob_self_nonneg Bh
          nlinarith
        have hsq : δ ^ 2 < sqn (Bh * ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ - QR) := by
          have := (Real.lt_sqrt hδ.le).1 hω; linarith
        linarith
      have hmarkov : (gam (n j) (p j) k).real S' ≤
          (∫ ω, sqn Bh ^ 2 * sqn ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω) - 1) ∂(gam (n j) (p j) k)) / δ ^ 2 := by
        have h1 := mul_meas_ge_le_integral_of_nonneg (μ := gam (n j) (p j) k)
          (f := fun ω => sqn Bh ^ 2 * sqn ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω) - 1))
          (ae_of_all _ fun ω => mul_nonneg (sq_nonneg _) (frob_self_nonneg _))
          (hint.const_mul (sqn Bh ^ 2)) (δ ^ 2)
        rw [le_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
        exact h1
      calc (gam (n j) (p j) k).real S
          ≤ (gam (n j) (p j) k).real S' := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ (∫ ω, sqn Bh ^ 2 * sqn ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω) - 1) ∂(gam (n j) (p j) k)) / δ ^ 2 := hmarkov
        _ = (sqn Bh ^ 2 / δ ^ 2) * ∫ ω, sqn ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω) - 1) ∂(gam (n j) (p j) k) := by
            rw [integral_const_mul]; ring
        _ ≤ (sqn Bh ^ 2 / δ ^ 2) * (((k : ℝ) ^ 2 * (1 + C4)) / n j) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ = C / n j := by simp only [C]; ring
    have htendC : Tendsto (fun j => C / (n j : ℝ)) atTop (𝓝 0) := by
      have hp_inf : Tendsto (fun j => (p j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hs.tend
      have hn_inf : Tendsto (fun j => (n j : ℝ)) atTop atTop := by
        have hprod := Filter.Tendsto.pos_mul_atTop hα hs.ratio hp_inf
        refine hprod.congr fun j => ?_
        exact div_mul_cancel₀ _ (Nat.cast_pos.2 (hs.pos j).2).ne'
      simpa using (tendsto_const_nhds (x := C)).div_atTop hn_inf
    exact squeeze_zero (fun j => measureReal_nonneg) hbound htendC
  -- Part 1: P(V₁/n > v_n + η) → 0
  have hpart1 : ∀ η > 0, Tendsto (fun j => (μ (M := M j) (ρ j) (ν j)).real
      {y | v j + η < v1 (hM j) y / n j}) atTop (𝓝 0) := by
    intro η hη
    set κ := √(2 * trace QL / lam)
    have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
    set δ := min (lam / 2) (η / (2 * (κ + 1)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_mem : δ ∈ Ioc 0 (lam / 2) := ⟨hδ_pos, min_le_left _ _⟩
    have hκδ : κ * δ ≤ η / 2 := by
      have h1 : δ ≤ η / (2 * (κ + 1)) := min_le_right _ _
      have h2 : κ * (η / (2 * (κ + 1))) ≤ η / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left h1 hκ0).trans h2
    let ε_seq : ℕ → ℝ := fun j =>
      (gam (n j) (p j) k).real {ω | δ < √(sqn (Bh * ((n j : ℝ)⁻¹ • ((hc ω)ᵀ * hc ω)) * Bhᵀ - QR))}
    let p0_seq : ℕ → ℝ := fun j =>
      (μ (M := M j) (ρ j) (ν j)).real {y | η / 2 < |v0 (hM j) Bh y / n j - v j|}
    have hbound : ∀ j,
        (μ (M := M j) (ρ j) (ν j)).real {y | v j + η < v1 (hM j) y / n j} ≤
          2 * ε_seq j + √(p0_seq j / (1 - ε_seq j)) := by
      intro j
      have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
      set x := (v j + η / 2) * n j
      have hfin := prop_rotinv_finite (hs.pos j).1 (hs.pos j).2 (hM j) (QL := QL) (QR := QR) (Bh := Bh)
        hBh hlam hQR_lb hδ_mem (ρ j) (hρ j) (ν j) (hν j) x
      have hsub1 : {y : Ω (n j) (p j) k (M j) | v j + η < v1 (hM j) y / n j} ⊆
          {y : Ω (n j) (p j) k (M j) | x + κ * δ * n j < v1 (hM j) y} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        rw [lt_div_iff₀ hn0] at hy
        have : x + κ * δ * n j ≤ (v j + η) * n j := by
          have : κ * δ * n j ≤ (η / 2) * n j := mul_le_mul_of_nonneg_right hκδ hn0.le
          dsimp only [x]; linarith
        linarith
      have hsub0 : {y : Ω (n j) (p j) k (M j) | x < v0 (hM j) Bh y} ⊆
          {y : Ω (n j) (p j) k (M j) | η / 2 < |v0 (hM j) Bh y / n j - v j|} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        have h1 : v j + η / 2 < v0 (hM j) Bh y / n j := by
          rw [lt_div_iff₀ hn0]; exact hy
        have h2 : η / 2 < v0 (hM j) Bh y / n j - v j := by linarith
        exact h2.trans_le (le_abs_self _)
      have hle1 := measureReal_mono (μ := μ (M := M j) (ρ j) (ν j)) hsub1 (measure_ne_top _ _)
      have hle0 := measureReal_mono (μ := μ (M := M j) (ρ j) (ν j)) hsub0 (measure_ne_top _ _)
      have h1ε : 0 ≤ 1 - ε_seq j := by have : ε_seq j ≤ 1 := measureReal_le_one _; linarith
      have hdiv : (μ (M := M j) (ρ j) (ν j)).real {y | x < v0 (hM j) Bh y} / (1 - ε_seq j) ≤
          p0_seq j / (1 - ε_seq j) := div_le_div_of_nonneg_right hle0 h1ε
      have hsq := Real.sqrt_le_sqrt hdiv
      dsimp only [ε_seq] at hsq ⊢
      linarith
    have htend_rhs : Tendsto (fun j => 2 * ε_seq j + √(p0_seq j / (1 - ε_seq j))) atTop (𝓝 0) := by
      have hε : Tendsto ε_seq atTop (𝓝 0) := heps_tend δ hδ_pos
      have hp0 : Tendsto p0_seq atTop (𝓝 0) := h0 (η / 2) (by positivity)
      have h1ε : Tendsto (fun j => 1 - ε_seq j) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hε
        rwa [sub_zero] at h
      have hdiv : Tendsto (fun j => p0_seq j / (1 - ε_seq j)) atTop (𝓝 0) := by
        have h := hp0.div h1ε one_ne_zero
        rwa [zero_div] at h
      have hsq : Tendsto (fun j => √(p0_seq j / (1 - ε_seq j))) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hdiv
        rwa [Real.sqrt_zero] at h
      have h2ε : Tendsto (fun j => 2 * ε_seq j) atTop (𝓝 0) := by
        have h := hε.const_mul 2
        rwa [mul_zero] at h
      have hsum := h2ε.add hsq
      rwa [add_zero] at hsum
    exact squeeze_zero (fun j => measureReal_nonneg) hbound htend_rhs
  -- Part 2: LimsupLe ((E V₁ - E V₀⁰) / n) 0
  refine ⟨hpart1, ?_⟩
  -- Extract uniform L² bound constant C2
  obtain ⟨htrL, htrR, _⟩ :=
    rotinv_v0_v1_integrable_and_bounds (hs.pos 0).1 (hs.pos 0).2 (hM 0) hBh (ρ 0) (hρ 0) (ν 0) (hν 0)
  set C2 : ℝ := 2 * (trace QL * trace QR + Cf ^ 2)
  have hC2_nn : 0 ≤ C2 := by positivity
  -- Step A: `|v j| ≤ B` eventually
  set B : ℝ := 2 * (C2 + 2)
  have hB0 : 0 ≤ B := by positivity
  have hv_bdd : ∀ᶠ j in atTop, |v j| ≤ B := by
    have h1 := Metric.tendsto_atTop.1 (h0 1 zero_lt_one) (1 / 2) (by norm_num)
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := h1
    refine ⟨N, fun j hj => ?_⟩
    have := hprob_μ j
    obtain ⟨_, _, hv0_int, _, hU0_int, hU02_int, _, _, hv0_ae, _, hU02_bd, _⟩ :=
      rotinv_v0_v1_integrable_and_bounds (hs.pos j).1 (hs.pos j).2 (hM j) hBh (ρ j) (hρ j) (ν j) (hν j)
    let μj := μ (M := M j) (ρ j) (ν j)
    let A : Set (Ω (n j) (p j) k (M j)) := {y | 1 < |v0 (hM j) Bh y / n j - v j|}
    have hA_lt : μj.real A < 1 / 2 := by
      have h := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
      exact h
    have hA_null : NullMeasurableSet A μj :=
      ((continuous_abs.measurable.comp (measurable_id.sub_const (v j))).comp_aemeasurable
        (hv0_int.aestronglyMeasurable.aemeasurable.div_const (n j : ℝ))).nullMeasurable (measurableSet_Ioi (a := (1 : ℝ)))
    have hAc_ge : 1 / 2 ≤ μj.real Aᶜ := by
      have hc : μj.real Aᶜ = 1 - μj.real A := by
        have htot : μj A + μj Aᶜ = 1 := by
          rw [measure_add_measure_compl₀ hA_null, measure_univ]
        have h1' := congrArg ENNReal.toReal htot
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h1'
        simp only [Measure.real]; linarith
      linarith
    have hEU0 : ∫ y, (√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf) ∂μj ≤ C2 + 1 := by
      have hle : ∀ y : Ω (n j) (p j) k (M j),
          √(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf ≤
            (√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf) ^ 2 + 1 := fun y => by
        nlinarith [sq_nonneg ((√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf) - 1)]
      calc ∫ y, (√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf) ∂μj
          ≤ ∫ y, ((√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf) ^ 2 + 1) ∂μj :=
            integral_mono hU0_int (hU02_int.add (integrable_const 1)) hle
        _ = (∫ y, (√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf) ^ 2 ∂μj) + 1 := by
            rw [integral_add hU02_int (integrable_const 1), integral_const, probReal_univ, one_smul]
        _ ≤ C2 + 1 := by linarith
    have hstep : μj.real Aᶜ * |v j| ≤ C2 + 2 := by
      have hle_on : ∀ᵐ y ∂(μj.restrict Aᶜ), |v j| ≤ (√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf) + 1 := by
        filter_upwards [ae_restrict_of_ae hv0_ae, ae_restrict_mem₀ hA_null.compl] with y hy hAc
        have hnot : |v0 (hM j) Bh y / n j - v j| ≤ 1 := not_lt.1 hAc
        have htri : |v j| ≤ |v0 (hM j) Bh y / n j| + |v0 (hM j) Bh y / n j - v j| := by
          have := abs_sub (v0 (hM j) Bh y / n j) (v0 (hM j) Bh y / n j - v j)
          simpa using this
        linarith
      calc μj.real Aᶜ * |v j|
          = ∫ _y in Aᶜ, |v j| ∂μj := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ y in Aᶜ, ((√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf) + 1) ∂μj :=
            integral_mono_ae (integrable_const _).integrableOn (hU0_int.add (integrable_const 1)).integrableOn hle_on
        _ ≤ ∫ y, ((√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf) + 1) ∂μj :=
            setIntegral_le_integral (hU0_int.add (integrable_const 1)) (by
              filter_upwards [hv0_ae] with y hy
              change 0 ≤ √(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf + 1
              linarith [abs_nonneg (v0 (hM j) Bh y / n j)])
        _ = (∫ y, (√(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf) ∂μj) + 1 := by
            rw [integral_add hU0_int (integrable_const 1), integral_const, probReal_univ, one_smul]
        _ ≤ C2 + 2 := by linarith
    nlinarith [abs_nonneg (v j)]
  -- Step B: for every ε > 0, eventually (E V₁ - E V₀⁰) / n ≤ ε
  intro ε hε
  rw [Filter.eventually_atTop]
  set η : ℝ := ε / 6
  have hη : 0 < η := by positivity
  set Vbd : ℝ := 2 * (C2 + B ^ 2)
  have hVbd : 0 ≤ Vbd := by positivity
  set t : ℝ := η / (Vbd + 1)
  have ht : 0 < t := by positivity
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hv_bdd
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (h0 η hη) (2 * t * η) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 (hpart1 η hη) (2 * t * η) (by positivity)
  refine ⟨max N0 (max N1 N2), fun j hj => ?_⟩
  have hj0 : N0 ≤ j := le_trans (le_max_left _ _) hj
  have hj1 : N1 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
  have hj2 : N2 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
  have hvB : |v j| ≤ B := hN0 j hj0
  have := hprob_μ j
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
  obtain ⟨_, _, hv0_int, hv1_int, hU0_int, hU02_int, hU1_int, hU12_int, hv0_ae, hv1_ae, hU02_bd, hU12_bd⟩ :=
    rotinv_v0_v1_integrable_and_bounds (hs.pos j).1 (hs.pos j).2 (hM j) hBh (ρ j) (hρ j) (ν j) (hν j)
  let μj := μ (M := M j) (ρ j) (ν j)
  let U0 : Ω (n j) (p j) k (M j) → ℝ := fun y => √(trace QL) * √(sqn (hc y.1 * Bhᵀ) / n j) + Cf
  let U1 : Ω (n j) (p j) k (M j) → ℝ := fun y => √(trace QL) * √(sqn (Xc y.1 * y.2.1 ⟨0, hM j⟩) / n j) + Cf
  have ht_le : (t / 2) * (2 * (C2 + B ^ 2)) ≤ η := by
    have : Vbd / (Vbd + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have heq : (t / 2) * (2 * (C2 + B ^ 2)) = (η / 2) * (Vbd / (Vbd + 1)) := by dsimp only [t, Vbd]; ring
    rw [heq]; nlinarith
  -- Sub-bound 1: v j - E[v0 / n j] ≤ 3 * η
  have hsub_v0 : v j - (∫ y, v0 (hM j) Bh y ∂μj) / n j ≤ 3 * η := by
    let A0 : Set (Ω (n j) (p j) k (M j)) := {y | η < |v0 (hM j) Bh y / n j - v j|}
    have hA0_null : NullMeasurableSet A0 μj :=
      ((continuous_abs.measurable.comp (measurable_id.sub_const (v j))).comp_aemeasurable
        (hv0_int.aestronglyMeasurable.aemeasurable.div_const (n j : ℝ))).nullMeasurable (measurableSet_Ioi (a := η))
    have hA0_lt : μj.real A0 < 2 * t * η := by
      have h := hN1 j hj1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
      exact h
    have hdiv_eq : v j - (∫ y, v0 (hM j) Bh y ∂μj) / n j = ∫ y, (v j - v0 (hM j) Bh y / n j) ∂μj := by
      rw [integral_sub (integrable_const _) (hv0_int.div_const _), integral_const, integral_div,
        probReal_univ, one_smul]
    rw [hdiv_eq]
    refine rotinv_tail_upper hη hB0 hC2_nn ht hA0_null
      ((integrable_const (v j)).sub (hv0_int.div_const (n j : ℝ))) hU0_int hU02_int hU02_bd ?_ ?_ hA0_lt ht_le
    · filter_upwards [ae_restrict_mem₀ hA0_null.compl] with y hy
      have h1 : |v0 (hM j) Bh y / n j - v j| ≤ η := not_lt.1 hy
      linarith [(abs_le.1 h1).1]
    · filter_upwards [ae_restrict_of_ae hv0_ae] with y hy
      have h1 := (abs_le.1 hy).1
      have h2 := (abs_le.1 hvB).2
      linarith
  -- Sub-bound 2: E[v1 / n j] - v j ≤ 3 * η
  have hsub_v1 : (∫ y, v1 (hM j) y ∂μj) / n j - v j ≤ 3 * η := by
    let A1 : Set (Ω (n j) (p j) k (M j)) := {y | v j + η < v1 (hM j) y / n j}
    have hA1_null : NullMeasurableSet A1 μj :=
      (hv1_int.aestronglyMeasurable.aemeasurable.div_const (n j : ℝ)).nullMeasurable measurableSet_Ioi
    have hA1_lt : μj.real A1 < 2 * t * η := by
      have h := hN2 j hj2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
      exact h
    have hdiv_eq : (∫ y, v1 (hM j) y ∂μj) / n j - v j = ∫ y, (v1 (hM j) y / n j - v j) ∂μj := by
      rw [integral_sub (hv1_int.div_const _) (integrable_const _), integral_const, integral_div,
        probReal_univ, one_smul]
    rw [hdiv_eq]
    refine rotinv_tail_upper hη hB0 hC2_nn ht hA1_null
      ((hv1_int.div_const (n j : ℝ)).sub (integrable_const (v j))) hU1_int hU12_int hU12_bd ?_ ?_ hA1_lt ht_le
    · filter_upwards [ae_restrict_mem₀ hA1_null.compl] with y hy
      have h1 : v1 (hM j) y / n j ≤ v j + η := not_lt.1 hy
      linarith
    · filter_upwards [ae_restrict_of_ae hv1_ae] with y hy
      have h2 := (abs_le.1 hvB).1
      linarith
  dsimp only
  rw [sub_div]
  dsimp only [η] at hsub_v0 hsub_v1
  linarith

/-! ### The first-moment limit for random codes (`sec:remclass`) -/

/-- **`lem:radial`** (quenched radial large deviations). For `R₁` uniform on the sphere of radius `√p`,
independent of `X`, `r ∈ W` and `ε > 0`:
`P( P(| |XR₁|²/n − r| ≤ ε | X) ≥ e^{−p(I(r)+ε)} ) → 1`. -/
theorem lem_radial {α r ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hr : r ∈ window α) (hε : 0 < ε) :
    ProbTo1 (fun j => gam (n j) (p j) 1) fun j =>
      {ω | exp (-(p j) * (Irate α r + ε)) ≤
        (shellUnif (p j)).real {R | |sqn (Xc ω * R) / n j - r| ≤ ε}} := by
  sorry

/-- `−(1/p) log q` in `EReal`, with `−log 0 = +∞`. -/
def negLogRate (q : ℝ) (p : ℕ) : EReal := if q ≤ 0 then ⊤ else ((-(log q) / p : ℝ) : EReal)

/-- A fixed unit vector `θ₀ ∈ ℝ^{n×1}` (the first basis vector). -/
def theta0 (n : ℕ) : Mat n 1 := Matrix.of fun i _ => if (i : ℕ) = 0 then 1 else 0

/-- `ψ_n(x, r) = P(Φ₁(√(rn) θ₀) ≤ xn)`. -/
def psiN {n : ℕ} (ν : Measure (Mat n 1 → ℝ)) (x r : ℝ) : ℝ :=
  ν.real {Φ | Φ (√(r * n) • theta0 n) ≤ x * n}

/-- The lower angular rate `J⁻(x,r) = liminf −(1/p) log ψ_n(x,r)`. -/
def Jm {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) (x r : ℝ) : EReal :=
  liminf (fun j => negLogRate (psiN (ν j) x r) (p j)) atTop

/-- The upper angular rate `J⁺(x,r) = limsup −(1/p) log ψ_n(x,r)`. -/
def Jp {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) (x r : ℝ) : EReal :=
  limsup (fun j => negLogRate (psiN (ν j) x r) (p j)) atTop

/-- `Λ⁻(x) = inf_{r > 0} [I(r) + J⁻(x,r)]`. -/
def LamM (α : ℝ) {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) (x : ℝ) : EReal :=
  ⨅ r ∈ Ioi (0 : ℝ), ((Irate α r : ℝ) : EReal) + Jm p ν x r

/-- `Λ⁺_W(x) = inf_{r ∈ W} [I(r) + J⁺(x,r)]`. -/
def LamPW (α : ℝ) {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) (x : ℝ) : EReal :=
  ⨅ r ∈ window α, ((Irate α r : ℝ) : EReal) + Jp p ν x r

/-- `x_FM = sup {x : Λ⁻(x) > γ}`. -/
def xFM (α γ : ℝ) {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) : ℝ :=
  sSup {x | (γ : EReal) < LamM α p ν x}

/-- `x_W = inf {x : Λ⁺_W(x) < γ}`. -/
def xW (α γ : ℝ) {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) : ℝ :=
  sInf {x | LamPW α p ν x < (γ : EReal)}

/-- `x₀₀⁻ = sup {x : J⁻(x,1) > γ}`. -/
def x00m (γ : ℝ) {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) : ℝ :=
  sSup {x | (γ : EReal) < Jm p ν x 1}

/-- `x₀₀ = inf {x : J⁺(x,1) < γ}`. -/
def x00 (γ : ℝ) {n : ℕ → ℕ} (p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) : ℝ :=
  sInf {x | Jp p ν x 1 < (γ : EReal)}

/-- The random-code model of `sec:remclass`: `k = 1`, `Q_L = Q_R = 1`, `α > 1`, `M = ⌈e^{γp}⌉` uniform codewords,
i.i.d. rotation-invariant landscapes `ν_j`. -/
structure RemClass (α γ Cf : ℝ) (n p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) : Prop where
  hα : 1 < α
  hγ : 0 < γ
  sizes : Sizes α n p
  inv : ∀ j, InvLaw (n j) 1 one1 Cf (ν j)

/-- The law of the `j`-th problem of `RemClass`. -/
def remμ (γ : ℝ) (n p : ℕ → ℕ) (ν : ∀ j, Measure (Mat (n j) 1 → ℝ)) (j : ℕ) :
    Measure (RotModel.Ω (n j) (p j) 1 (Mcode γ (p j))) :=
  RotModel.μ (shellUnif (p j)) (ν j)

lemma Mcode_pos (γ : ℝ) (p : ℕ) : 0 < Mcode γ p := Nat.lt_ceil.mpr (by simpa using exp_pos (γ * p))

/-- **`prop:remclass`** (first-moment limit for random codes with invariant landscapes).
(i) `P(V₁ ≤ xn) → 0` for `x < x_FM` and `P(V₁ > xn) → 0` for `x > x_W`;
(ii) `P(V₀⁰ ≤ xn) → 0` for `x < x₀₀⁻` and `P(V₀⁰ > xn) → 0` for `x > x₀₀`;
if `x_FM = x_W` then `V₁/n → x_FM`, and if `x₀₀⁻ = x₀₀` then `V₀⁰/n → x₀₀`, in probability and in `L¹`. -/
theorem prop_remclass {α γ Cf : ℝ} {n p : ℕ → ℕ} {ν : ∀ j, Measure (Mat (n j) 1 → ℝ)}
    (h : RemClass α γ Cf n p ν) :
    let V1j := fun j y => RotModel.v1 (Mcode_pos γ (p j)) y / (n j : ℝ)
    let V0j := fun j y => RotModel.v0 (Mcode_pos γ (p j)) one1 y / (n j : ℝ)
    (∀ x < xFM α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | V1j j y ≤ x}) ∧
    (∀ x > xW α γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | x < V1j j y}) ∧
    (∀ x < x00m γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | V0j j y ≤ x}) ∧
    (∀ x > x00 γ p ν, ProbTo0 (remμ γ n p ν) fun j => {y | x < V0j j y}) ∧
    (xFM α γ p ν = xW α γ p ν →
      ConvProb (remμ γ n p ν) V1j (xFM α γ p ν) ∧ ConvL1 (remμ γ n p ν) V1j (xFM α γ p ν)) ∧
    (x00m γ p ν = x00 γ p ν →
      ConvProb (remμ γ n p ν) V0j (x00 γ p ν) ∧ ConvL1 (remμ γ n p ν) V0j (x00 γ p ν)) := by
  sorry

end FrozenCGMT.Limit
