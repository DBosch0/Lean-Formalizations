/-
Paper III (`paper3.tex`, "The limit of non-convex Gaussian min–max problems"): the setting (`sec:setting`) and the
common vocabulary of `Limit/`.

**Status: proved, no `sorry`.** Definitions and `lem:process` (`lem_process`) are proved.
See `docs/paper3.md`.

The concrete model is that of Paper II (`Static/Model`): the noise is one standard Gaussian vector
`ω : Noise n p k → ℝ`, read as `(√p X, g, h)`, so `X_ij ~ N(0, 1/p)`. For `A ⪰ 0` with a factor `Â`, `ÂÂᵀ = A`,
and a factor `B̂` of `Q_R`, the Paper II process `PsiC Â B̂` is the auxiliary process `Ψ^A` of `eq:auxA`
(`√α tr(gᵀRA^{1/2}) + tr(hᵀLQ_R^{1/2})`; any factor of `A` gives the same law). So
* `V₁ = Vt Â B̂ S_L S_R f 1 ω` is the original value (it does not depend on `Â`, `B̂`),
* `V₀^A = Vt Â B̂ S_L S_R f 0 ω` is the auxiliary value of `eq:auxA`.
Index sets are sets of matrices (`mmSet` reads `min max` as `inf sup`); a finite outer set is `Set.range Rf` for a
code `Rf : Fin M → Mat p k`.

Asymptotic statements use sequences indexed by `j : ℕ` with sizes `n j`, `p j` (`Sizes`), and the predicates
`ConvProb`, `ConvL1`, `ProbTo0`, `LiminfGe`, `LimsupLe` below.
-/
import GaussianComparison.Static.MGordonQuant
import GaussianComparison.Static.Counter

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Asymptotic vocabulary -/

section Asymptotic

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]

/-- Sizes of a sequence of problems: `n j, p j > 0`, `p j → ∞`, `n j / p j → α`. -/
structure Sizes (α : ℝ) (n p : ℕ → ℕ) : Prop where
  pos : ∀ j, 0 < n j ∧ 0 < p j
  tend : Tendsto p atTop atTop
  ratio : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α)

/-- `Y_j → v` in probability under `μ_j`. -/
def ConvProb (μ : ∀ j, Measure (Ω j)) (Y : ∀ j, Ω j → ℝ) (v : ℝ) : Prop :=
  ∀ η > 0, Tendsto (fun j => (μ j).real {ω | η < |Y j ω - v|}) atTop (𝓝 0)

/-- `Y_j → v` in `L¹(μ_j)`. -/
def ConvL1 (μ : ∀ j, Measure (Ω j)) (Y : ∀ j, Ω j → ℝ) (v : ℝ) : Prop :=
  Tendsto (fun j => ∫ ω, |Y j ω - v| ∂(μ j)) atTop (𝓝 0)

/-- `μ_j(E_j) → 0`. -/
def ProbTo0 (μ : ∀ j, Measure (Ω j)) (E : ∀ j, Set (Ω j)) : Prop :=
  Tendsto (fun j => (μ j).real (E j)) atTop (𝓝 0)

/-- `μ_j(E_j) → 1`. -/
def ProbTo1 (μ : ∀ j, Measure (Ω j)) (E : ∀ j, Set (Ω j)) : Prop :=
  Tendsto (fun j => (μ j).real (E j)) atTop (𝓝 1)

end Asymptotic

/-- `liminf_j a_j ≥ c`, as in Paper II: `∀ ε > 0, ∀ᶠ j, c − ε ≤ a_j`. -/
def LiminfGe (a : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ j in atTop, c - ε ≤ a j

/-- `limsup_j a_j ≤ c`: `∀ ε > 0, ∀ᶠ j, a_j ≤ c + ε`. -/
def LimsupLe (a : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ j in atTop, a j ≤ c + ε

/-! ### The finite model -/

variable {n p k : ℕ}

/-- The law of the noise `ω = (√p X, g, h)`. -/
abbrev gam (n p k : ℕ) : Measure (Noise n p k → ℝ) := gaussV (E := Noise n p k) 1

/-- `X = p^{-1/2}(ω_ij)`, an `n × p` matrix with i.i.d. `N(0, 1/p)` entries. -/
def Xc (ω : Noise n p k → ℝ) : Matrix (Fin n) (Fin p) ℝ := (√(p : ℝ))⁻¹ • Xof fun e => ω (Sum.inl e)

/-- `g ∈ ℝ^{p×k}`, i.i.d. standard. -/
def gc (ω : Noise n p k → ℝ) : Mat p k := Xof fun e => ω (Sum.inr (Sum.inl e))

/-- `h ∈ ℝ^{n×k}`, i.i.d. standard. -/
def hc (ω : Noise n p k → ℝ) : Mat n k := Xof fun e => ω (Sum.inr (Sum.inr e))

/-- The value `V_t = min_{R ∈ S_R} max_{L ∈ S_L} H_t(L,R)`, as a random variable. `t = 1`: `V₁`; `t = 0`: `V₀^A`
(with `Â` a factor of `A`, `B̂` a factor of `Q_R`). -/
def Vt (Ah Bh : Matrix (Fin k) (Fin k) ℝ) (SL : Set (Mat n k)) (SR : Set (Mat p k))
    (f : Mat n k → Mat p k → ℝ) (t : ℝ) (ω : Noise n p k → ℝ) : ℝ :=
  mmSet SL SR (Hc Ah Bh f t ω)

/-- The original value `V₁ = min_R max_L [tr(LᵀXR) + f(L,R)]`. -/
def V1 (SL : Set (Mat n k)) (SR : Set (Mat p k)) (f : Mat n k → Mat p k → ℝ) (ω : Noise n p k → ℝ) : ℝ :=
  Vt 0 0 SL SR f 1 ω

/-- The auxiliary value `V₀^A` of `eq:auxA`, with `ÂÂᵀ = A` and `B̂B̂ᵀ = Q_R`. -/
def V0 (Ah Bh : Matrix (Fin k) (Fin k) ℝ) (SL : Set (Mat n k)) (SR : Set (Mat p k))
    (f : Mat n k → Mat p k → ℝ) (ω : Noise n p k → ℝ) : ℝ :=
  Vt Ah Bh SL SR f 0 ω

/-- The Gram shell `𝕊 = {L : LᵀL = cQ}` (`c = n` for `𝕊_L`, `c = p` for `𝕊_R`). -/
def shell (c : ℕ) {m : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) : Set (Mat m k) := {L | OnShell (c : ℝ) Q L}

/-- The inner value `Φ_R(y) = max_{L ∈ S_L} [tr(Lᵀy) + f(L,R)]` (`lem:process`). -/
def PhiR (SL : Set (Mat n k)) (f : Mat n k → Mat p k → ℝ) (R : Mat p k) (y : Mat n k) : ℝ :=
  sSup ((fun L => trace (Lᵀ * y) + f L R) '' SL)

/-- The first moment `N_n(x) = Σ_R P(Φ_R(XR) ≤ x)` of `sec:secmom` (equal, on the shell, to that of `prop:fm`). -/
def Nn {M : ℕ} (SL : Set (Mat n k)) (Rf : Fin M → Mat p k) (f : Mat n k → Mat p k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (gam n p k).real {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x}

/-- The first moment of `prop:fm`, with the shared field `hQ_R^{1/2}` (`B̂` a factor of `Q_R`). -/
def NnAux {M : ℕ} (Bh : Matrix (Fin k) (Fin k) ℝ) (SL : Set (Mat n k)) (Rf : Fin M → Mat p k)
    (f : Mat n k → Mat p k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (gam n p k).real {ω | PhiR SL f (Rf i) (hc ω * Bhᵀ) ≤ x}

/-- The second moment `S_n(x) = Σ_{R,R'} P(Φ_R(XR) ≤ x, Φ_{R'}(XR') ≤ x)`. -/
def Sn {M : ℕ} (SL : Set (Mat n k)) (Rf : Fin M → Mat p k) (f : Mat n k → Mat p k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, ∑ i', (gam n p k).real
    {ω | PhiR SL f (Rf i) (Xc ω * Rf i) ≤ x ∧ PhiR SL f (Rf i') (Xc ω * Rf i') ≤ x}

/-- The cross-Gram `Γ_R^{RR'} = RᵀR'/p`. -/
def GamR (R R' : Mat p k) : Matrix (Fin k) (Fin k) ℝ := cg (p : ℝ) R R'

/-- The auxiliary value as a minimum over `R` (part (b) of `lem:process`, without integrability assumptions). -/
lemma V0_eq_sInf (Ah Bh : Matrix (Fin k) (Fin k) ℝ) (SL : Set (Mat n k)) (SR : Set (Mat p k))
    (f : Mat n k → Mat p k → ℝ) (hSL : SL.Nonempty)
    (hbddL : ∀ R ∈ SR, ∀ y : Mat n k, BddAbove ((fun L => trace (Lᵀ * y) + f L R) '' SL))
    (ω : Noise n p k → ℝ) : V0 Ah Bh SL SR f ω =
      sInf ((fun R => √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + PhiR SL f R (hc ω * Bhᵀ)) '' SR) := by
  simp only [V0, Vt, mmSet]
  congr 1
  refine Set.image_congr fun R hR => ?_
  simp only [supSet, Hc, sqrt_zero, zero_mul, zero_add, sub_zero, sqrt_one, one_mul]
  have hPsi : ∀ L : Mat n k, PsiC Ah Bh L R ω =
      √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + trace (Lᵀ * (hc ω * Bhᵀ)) := fun L => by
    simp only [PsiC, PsiQ, gc, hc]
    congr 1
    · congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply,
        Matrix.transpose_apply, Xof, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
    · simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply,
        Matrix.transpose_apply, Xof, Matrix.of_apply, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact Finset.sum_congr rfl fun a _ => by ring
  have heq : (fun L => PsiC Ah Bh L R ω + f L R) '' SL =
      (fun y => √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + y) ''
        ((fun L => trace (Lᵀ * (hc ω * Bhᵀ)) + f L R) '' SL) := by
    rw [Set.image_image]
    refine Set.image_congr fun L _ => ?_
    rw [hPsi L]; ring
  rw [heq, PhiR]
  have hmono : Monotone (fun y : ℝ => √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + y) :=
    fun _ _ h => by linarith
  have hcont : Continuous (fun y : ℝ => √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + y) :=
    continuous_const.add continuous_id
  exact (hmono.map_csSup_of_continuousAt hcont.continuousAt (hSL.image _) (hbddL R hR (hc ω * Bhᵀ))).symm


/-- **`lem:process`.** (a) For fixed `R, R'`, `E[(XR)_{ia}(XR')_{jb}] = δ_{ij}(Γ_R^{RR'})_{ab}`. (b) `V₁ = min_R Φ_R(XR)`
and `V₀^A = min_R [√α tr(gᵀRÂ) + Φ_R(hB̂ᵀ)]` (`V₀^A` with the factor `B̂` of `Q_R`). (c) On the shell, `XR` has the law
of `hB̂ᵀ`. (d) For deterministic `f`, `E V₀⁰ ≤ min_R E Φ_R(hB̂ᵀ)` and `E V₁ ≤ min_R E Φ_R(hB̂ᵀ)` (`eq:trivial`); the
second display is stated for each `R ∈ S_R`. Standing hypotheses of `sec:setting` (`SL` non-empty, inner sups bounded
above, outer infs bounded below) and integrability of the values are assumed. -/
theorem lem_process (hp : 0 < p) (QR Bh : Matrix (Fin k) (Fin k) ℝ) (hBh : Bh * Bhᵀ = QR)
    (SL : Set (Mat n k)) (SR : Set (Mat p k)) (f : Mat n k → Mat p k → ℝ)
    (hSL : SL.Nonempty)
    (hbddL : ∀ R ∈ SR, ∀ y : Mat n k, BddAbove ((fun L => trace (Lᵀ * y) + f L R) '' SL))
    (hbddR : ∀ ω, BddBelow ((fun R => PhiR SL f R (Xc ω * R)) '' SR) ∧
      BddBelow ((fun R => PhiR SL f R (hc ω * Bhᵀ)) '' SR))
    (hint : Integrable (V1 SL SR f) (gam n p k) ∧ Integrable (V0 0 Bh SL SR f) (gam n p k))
    (hΦ : ∀ R ∈ SR, Integrable (fun ω => PhiR SL f R (hc ω * Bhᵀ)) (gam n p k)) :
    (∀ (R R' : Mat p k) (i j : Fin n) (a b : Fin k),
        ∫ ω, (Xc ω * R) i a * (Xc ω * R') j b ∂(gam n p k) = if i = j then GamR R R' a b else 0) ∧
      (∀ ω, V1 SL SR f ω = sInf ((fun R => PhiR SL f R (Xc ω * R)) '' SR)) ∧
      (∀ Ah ω, V0 Ah Bh SL SR f ω =
        sInf ((fun R => √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + PhiR SL f R (hc ω * Bhᵀ)) '' SR)) ∧
      (∀ R ∈ shell p QR (m := p), (gam n p k).map (fun ω => Xc ω * R) = (gam n p k).map (fun ω => hc ω * Bhᵀ)) ∧
      (∀ R ∈ SR, ∫ ω, V0 0 Bh SL SR f ω ∂(gam n p k) ≤ ∫ ω, PhiR SL f R (hc ω * Bhᵀ) ∂(gam n p k)) ∧
      (∀ R ∈ SR ∩ shell p QR, ∫ ω, V1 SL SR f ω ∂(gam n p k) ≤ ∫ ω, PhiR SL f R (hc ω * Bhᵀ) ∂(gam n p k)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : √(p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp0.le
  -- Part (a): covariance of (XR)_{ia} and (XR')_{jb}
  have hpart_a : ∀ (R R' : Mat p k) (i j : Fin n) (a b : Fin k),
      ∫ ω, (Xc ω * R) i a * (Xc ω * R') j b ∂(gam n p k) = if i = j then GamR R R' a b else 0 := by
    intro R R' i j a b
    let c1 : Noise n p k → ℝ := fun e => match e with
      | Sum.inl (i', l) => if i' = i then (√(p : ℝ))⁻¹ * R l a else 0
      | Sum.inr _ => 0
    let c2 : Noise n p k → ℝ := fun e => match e with
      | Sum.inl (j', l) => if j' = j then (√(p : ℝ))⁻¹ * R' l b else 0
      | Sum.inr _ => 0
    have h1 : ∀ ω : Noise n p k → ℝ, (Xc ω * R) i a = ∑ e, c1 e * ω e := fun ω => by
      rw [Fintype.sum_sum_type]
      simp only [c1, zero_mul, sum_const_zero, add_zero, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h2 : ∀ ω : Noise n p k → ℝ, (Xc ω * R') j b = ∑ e, c2 e * ω e := fun ω => by
      rw [Fintype.sum_sum_type]
      simp only [c2, zero_mul, sum_const_zero, add_zero, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1, h2]
    rw [linform_cov, NNReal.coe_one, one_mul, Fintype.sum_sum_type]
    simp only [c1, c2, mul_zero, sum_const_zero, add_zero, Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_comm]
      simp only [↓reduceIte, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      rw [GamR, cg, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.transpose_apply]
      have : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
        rw [← mul_inv, ← sq, hsp]
      calc (√(p : ℝ))⁻¹ * R l a * ((√(p : ℝ))⁻¹ * R' l b)
          = ((√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹) * (R l a * R' l b) := by ring
        _ = (p : ℝ)⁻¹ * (R l a * R' l b) := by rw [this]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun l _ => ?_
      split_ifs with h1' h2' h2'
      · exact absurd (h1'.symm.trans h2') hij
      · ring
      · ring
      · ring
  -- Part (b1): V₁ = sInf (PhiR (Xc ω * R))
  have hpart_b1 : ∀ ω, V1 SL SR f ω = sInf ((fun R => PhiR SL f R (Xc ω * R)) '' SR) := by
    intro ω
    simp only [V1, Vt, mmSet]
    congr 1
    refine Set.image_congr fun R _ => ?_
    simp only [supSet, Hc, sub_self, sqrt_zero, zero_mul, add_zero, sqrt_one, one_mul, PhiR]
    congr 1
    refine Set.image_congr fun L _ => ?_
    simp only [Zc, Xc, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  -- Part (b2): V₀^A = sInf (√(n/p) tr(gᵀ R A) + PhiR (hc ω * Bhᵀ))
  have hpart_b2 : ∀ Ah ω, V0 Ah Bh SL SR f ω =
      sInf ((fun R => √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + PhiR SL f R (hc ω * Bhᵀ)) '' SR) := by
    intro Ah ω
    simp only [V0, Vt, mmSet]
    congr 1
    refine Set.image_congr fun R hR => ?_
    simp only [supSet, Hc, sqrt_zero, zero_mul, zero_add, sub_zero, sqrt_one, one_mul]
    have hPsi : ∀ L : Mat n k, PsiC Ah Bh L R ω =
        √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + trace (Lᵀ * (hc ω * Bhᵀ)) := fun L => by
      simp only [PsiC, PsiQ, gc, hc]
      congr 1
      · congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply,
          Matrix.transpose_apply, Xof, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
      · simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply,
          Matrix.transpose_apply, Xof, Matrix.of_apply, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        exact Finset.sum_congr rfl fun a _ => by ring
    have heq : (fun L => PsiC Ah Bh L R ω + f L R) '' SL =
        (fun y => √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + y) ''
          ((fun L => trace (Lᵀ * (hc ω * Bhᵀ)) + f L R) '' SL) := by
      rw [Set.image_image]
      refine Set.image_congr fun L _ => ?_
      rw [hPsi L]; ring
    rw [heq, PhiR]
    have hmono : Monotone (fun y : ℝ => √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + y) :=
      fun _ _ h => by linarith
    have hcont : Continuous (fun y : ℝ => √((n : ℝ) / p) * trace ((gc ω)ᵀ * R * Ah) + y) :=
      continuous_const.add continuous_id
    exact (hmono.map_csSup_of_continuousAt hcont.continuousAt (hSL.image _) (hbddL R hR (hc ω * Bhᵀ))).symm
  -- Part (c): on shell p QR, law(Xc ω * R) = law(hc ω * Bhᵀ)
  have hpart_c : ∀ R ∈ shell p QR (m := p),
      (gam n p k).map (fun ω => Xc ω * R) = (gam n p k).map (fun ω => hc ω * Bhᵀ) := by
    intro R hR
    have hRR : Rᵀ * R = (p : ℝ) • QR := hR
    let flat : Mat n k → (Fin n × Fin k → ℝ) := fun M p => M p.1 p.2
    have hflat_inv : ∀ M : Mat n k, Xof (flat M) = M := fun M => by ext i a; rfl
    have hXof_meas : Measurable (Xof : (Fin n × Fin k → ℝ) → Mat n k) :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun a => measurable_pi_apply (i, a)
    have hc1 : Continuous (fun ω : Noise n p k → ℝ => flat (Xc ω * R)) := by
      refine continuous_pi fun q => ?_
      simp only [flat, Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
      fun_prop
    have hc2 : Continuous (fun ω : Noise n p k → ℝ => flat (hc ω * Bhᵀ)) := by
      refine continuous_pi fun q => ?_
      simp only [flat, hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]
      fun_prop
    have hlaw_flat : (gam n p k).map (fun ω => flat (Xc ω * R)) =
        (gam n p k).map (fun ω => flat (hc ω * Bhᵀ)) := by
      refine Measure.ext_of_charFunDual (funext fun L => ?_)
      rw [charFunDual_apply, charFunDual_apply,
        integral_map hc1.aemeasurable (by fun_prop), integral_map hc2.aemeasurable (by fun_prop)]
      let c : Fin n × Fin k → ℝ := fun q => L (Pi.single q 1)
      have hL : ∀ x : Fin n × Fin k → ℝ, L x = ∑ q : Fin n × Fin k, c q * x q := fun x => by
        conv_lhs => rw [← Finset.univ_sum_single x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [show Pi.single q (x q) = x q • (Pi.single q 1 : Fin n × Fin k → ℝ) by
          ext q'; by_cases h : q' = q <;> simp [h], map_smul, smul_eq_mul, mul_comm]
      let w1 : Noise n p k → ℝ := fun e => match e with
        | Sum.inl (i, l) => (√(p : ℝ))⁻¹ * ∑ a : Fin k, c (i, a) * R l a
        | Sum.inr _ => 0
      let w2 : Noise n p k → ℝ := fun e => match e with
        | Sum.inr (Sum.inr (i, l)) => ∑ a : Fin k, c (i, a) * Bh a l
        | _ => 0
      have hL1 : ∀ ω, L (flat (Xc ω * R)) = ∑ e, w1 e * ω e := fun ω => by
        rw [hL, Fintype.sum_prod_type, Fintype.sum_sum_type]
        simp only [w1, zero_mul, sum_const_zero, add_zero, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [flat, Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
      have hL2 : ∀ ω, L (flat (hc ω * Bhᵀ)) = ∑ e, w2 e * ω e := fun ω => by
        rw [hL, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [w2, zero_mul, sum_const_zero, zero_add, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [flat, hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hL1, hL2]
      rw [integral_exp_lin_gaussV, integral_exp_lin_gaussV]
      congr 3
      have hsq1 : ∑ e, w1 e ^ 2 = ∑ i : Fin n, ∑ a : Fin k, ∑ b : Fin k, c (i, a) * c (i, b) * QR a b := by
        rw [Fintype.sum_sum_type]
        simp only [w1, zero_pow two_ne_zero, sum_const_zero, add_zero, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hterm : ∀ l : Fin p, ((√(p : ℝ))⁻¹ * ∑ a : Fin k, c (i, a) * R l a) ^ 2 =
            ∑ a : Fin k, ∑ b : Fin k, c (i, a) * c (i, b) * ((p : ℝ)⁻¹ * (R l a * R l b)) := fun l => by
          rw [mul_pow, inv_pow, hsp, sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hgram : ∑ l : Fin p, R l a * R l b = (p : ℝ) * QR a b := by
          have := congrFun (congrFun hRR a) b
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using this
        rw [hgram, inv_mul_cancel_left₀ hp0.ne']
      have hsq2 : ∑ e, w2 e ^ 2 = ∑ i : Fin n, ∑ a : Fin k, ∑ b : Fin k, c (i, a) * c (i, b) * QR a b := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [w2, zero_pow two_ne_zero, sum_const_zero, zero_add, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hterm : ∀ l : Fin k, (∑ a : Fin k, c (i, a) * Bh a l) ^ 2 =
            ∑ a : Fin k, ∑ b : Fin k, c (i, a) * c (i, b) * (Bh a l * Bh b l) := fun l => by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum]
        have hgram : ∑ l : Fin k, Bh a l * Bh b l = QR a b := by
          have := congrFun (congrFun hBh a) b
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
        rw [hgram]
      rw [hsq1, hsq2]
    have hmap1 : (gam n p k).map (fun ω => Xc ω * R) =
        ((gam n p k).map (fun ω => flat (Xc ω * R))).map Xof := by
      rw [Measure.map_map hXof_meas hc1.measurable]
      exact congrArg (fun f => Measure.map f (gam n p k)) (funext fun ω => (hflat_inv _).symm)
    have hmap2 : (gam n p k).map (fun ω => hc ω * Bhᵀ) =
        ((gam n p k).map (fun ω => flat (hc ω * Bhᵀ))).map Xof := by
      rw [Measure.map_map hXof_meas hc2.measurable]
      exact congrArg (fun f => Measure.map f (gam n p k)) (funext fun ω => (hflat_inv _).symm)
    rw [hmap1, hmap2, hlaw_flat]
  -- Part (d1): E V₀⁰ ≤ E Φ_R(hB̂ᵀ)
  have hpart_d1 : ∀ R ∈ SR, ∫ ω, V0 0 Bh SL SR f ω ∂(gam n p k) ≤
      ∫ ω, PhiR SL f R (hc ω * Bhᵀ) ∂(gam n p k) := by
    intro R hR
    refine integral_mono hint.2 (hΦ R hR) fun ω => ?_
    rw [hpart_b2 0 ω]
    have hsimp : (fun R' => √((n : ℝ) / p) * trace ((gc ω)ᵀ * R' * 0) + PhiR SL f R' (hc ω * Bhᵀ)) =
        fun R' => PhiR SL f R' (hc ω * Bhᵀ) := funext fun R' => by simp
    rw [hsimp]
    exact csInf_le (hbddR ω).2 ⟨R, hR, rfl⟩
  -- Part (d2): E V₁ ≤ E Φ_R(hB̂ᵀ) for R ∈ SR ∩ shell p QR
  have hpart_d2 : ∀ R ∈ SR ∩ shell p QR, ∫ ω, V1 SL SR f ω ∂(gam n p k) ≤
      ∫ ω, PhiR SL f R (hc ω * Bhᵀ) ∂(gam n p k) := by
    intro R ⟨hR_SR, hR_sh⟩
    have hPhi_lsc : LowerSemicontinuous (PhiR SL f R) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro a
      have hpre : PhiR SL f R ⁻¹' Set.Ioi a = ⋃ L ∈ SL, {y : Mat n k | a < trace (Lᵀ * y) + f L R} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, PhiR]
        rw [lt_csSup_iff (hbddL R hR_SR y) (hSL.image _)]
        constructor
        · rintro ⟨_, ⟨L, hL, rfl⟩, ha⟩; exact ⟨L, hL, ha⟩
        · rintro ⟨L, hL, ha⟩; exact ⟨trace (Lᵀ * y) + f L R, ⟨L, hL, rfl⟩, ha⟩
      rw [hpre]
      refine isOpen_biUnion fun L _ => ?_
      have hcont : Continuous (fun y : Mat n k => trace (Lᵀ * y) + f L R) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        fun_prop
      exact isOpen_lt continuous_const hcont
    have hPhi_meas : Measurable (PhiR SL f R) := hPhi_lsc.measurable
    have hc1 : Continuous (fun ω : Noise n p k → ℝ => Xc ω * R) := by
      refine continuous_pi fun i => continuous_pi fun a => ?_
      simp only [Xc, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Xof, Matrix.of_apply]
      fun_prop
    have hc2 : Continuous (fun ω : Noise n p k → ℝ => hc ω * Bhᵀ) := by
      refine continuous_pi fun i => continuous_pi fun a => ?_
      simp only [hc, Matrix.mul_apply, Xof, Matrix.of_apply, Matrix.transpose_apply]
      fun_prop
    have hlaw := hpart_c R hR_sh
    have hint_XR : Integrable (fun ω => PhiR SL f R (Xc ω * R)) (gam n p k) := by
      have hi2 : Integrable (PhiR SL f R) ((gam n p k).map (fun ω => hc ω * Bhᵀ)) :=
        (integrable_map_measure hPhi_meas.aestronglyMeasurable hc2.aemeasurable).2 (hΦ R hR_SR)
      rw [← hlaw] at hi2
      exact (integrable_map_measure hPhi_meas.aestronglyMeasurable hc1.aemeasurable).1 hi2
    have heq_int : ∫ ω, PhiR SL f R (Xc ω * R) ∂(gam n p k) =
        ∫ ω, PhiR SL f R (hc ω * Bhᵀ) ∂(gam n p k) := by
      rw [← integral_map hc1.aemeasurable hPhi_meas.aestronglyMeasurable, hlaw,
        integral_map hc2.aemeasurable hPhi_meas.aestronglyMeasurable]
    rw [← heq_int]
    refine integral_mono hint.1 hint_XR fun ω => ?_
    rw [hpart_b1 ω]
    exact csInf_le (hbddR ω).1 ⟨R, hR_SR, rfl⟩
  exact ⟨hpart_a, hpart_b1, hpart_b2, hpart_c, hpart_d1, hpart_d2⟩

end GaussianComparison.Limit
