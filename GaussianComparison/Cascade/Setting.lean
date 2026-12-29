/-
Paper V, `sec:setting`: the soft minimum, the cascade functional, and overlaps at a state (`lem:exchange`, `eq:split`,
`lem:cascade` (iii)–(iv)).

**Status: proved.** Every claim in this file is proved, with the tools of `RecLip.lean`, `RecAvg.lean` and
`RecCont.lean`. Gibbs averages over a cascade are taken in the recursive form; that they agree with averages over a
genuine Ruelle cascade is `lem_cascade_i`, `lem_cascade_ii` of `Ruelle.lean`, not proved yet. See `docs/paper5.md`.

Formulation.
* *The problem.* `Sys n p k` holds the data `(λ, π, Φ)`: the inverse temperature, the measure on the outer set, and the
  landscape `Φ R Y = Φ_R(Y)`. `Sys.FF` is the soft minimum `𝔽_n(λ)` (`eq:F`). `α` is `n/p` at finite size, as in the
  paper. The measure `π` is finite, not necessarily a probability (type classes carry the weights `μ^{⊗p}`).
* *Marks.* Every vertex carries a copy of Paper II's noise `ω = (√p X, g, h) : Noise n p k → ℝ`. The matrix `X` is read
  from the root mark only, so all branches share it; `g` and `h` of the mark at depth `l` are `ξ⁽ˡ⁾`, `η⁽ˡ⁾`.
* *Tuples* `(a_0, …, a_r)` are functions `ℕ → KM k`; only the values at `l ≤ r` matter. The Loewner order `A ⪯ B` is
  `(B − A).PosSemidef`.
* *States* are triples `(t, a, b)`. `Sys.F` is `eq:Fstate` (in the recursive form of `Ruelle.lean`), `Sys.T a b` is
  `𝖳[a,b] = F(1;a,b)`, and `Sys.P`, `Sys.Snr` are `𝒫_{n,r}`, `𝒮_{n,r}` (`eq:P`).
* *Gradients.* `gradM φ Y` is the matrix `∇φ(Y)`; norms on matrices are Mathlib's elementwise norm (the statements do
  not depend on this choice).
* *Regularity.* `Landscape` is the standing assumption of `sec:problem`, including the bound on `Φ_R(0)` over the
  outer set, without which `E_R e^{−λΦ_R(XR)}` can be infinite.
-/
import GaussianComparison.Cascade.RecCont
import GaussianComparison.Frozen.FPExist
import GaussianComparison.Limit.HierRec

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### Matrices, tuples and admissible paths -/

/-- `k × k` real matrices. -/
abbrev KM (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

variable {n p k r : ℕ}

/-- The square root of a positive semi-definite matrix. -/
def msq (A : KM k) : KM k := CFC.sqrt A

/-- The Frobenius norm. -/
def nF {m l : ℕ} (A : Matrix (Fin m) (Fin l) ℝ) : ℝ := √(frob A A)

/-- `a_{l−1}`, with `a_{−1} = 0`. -/
def prevM (a : ℕ → KM k) (l : ℕ) : KM k := if l = 0 then 0 else a (l - 1)

/-- `0 ⪯ a_0 ⪯ ⋯ ⪯ a_r`: a monotone tuple in `𝕊_k^+`. -/
structure MonoT (r : ℕ) (a : ℕ → KM k) : Prop where
  zero : (a 0).PosSemidef
  step : ∀ l < r, (a (l + 1) - a l).PosSemidef

/-- `𝒦_A = {0 ⪯ A_0 ⪯ ⋯ ⪯ A_r ⪯ Q_L}`. -/
def KA (r : ℕ) (QL : KM k) : Set (ℕ → KM k) := {A | MonoT r A ∧ (QL - A r).PosSemidef}

/-- `𝒦_B = {0 ⪯ B_0 ⪯ ⋯ ⪯ B_r = Q_R}`. -/
def KB (r : ℕ) (QR : KM k) : Set (ℕ → KM k) := {B | MonoT r B ∧ B r = QR}

/-! ### Landscapes and the soft minimum -/

/-- The gradient of `φ : ℝ^{n×k} → ℝ`, as a matrix. -/
def gradM (φ : Mat n k → ℝ) (Y : Mat n k) : Mat n k := Matrix.of fun i a => fderiv ℝ φ Y (Matrix.single i a 1)

/-- The data of a problem: `λ`, the measure `π` on the outer set, and the landscape `Φ_R(Y)`. -/
structure Sys (n p k : ℕ) where
  /-- the inverse temperature -/
  lam : ℝ
  /-- the measure on the outer set -/
  π₀ : Measure (Mat p k)
  /-- the landscape -/
  Φ : Mat p k → Mat n k → ℝ

/-- `𝔽_n(λ) = −(λn)⁻¹ E log E_R e^{−λΦ_R(XR)}` (`eq:F`). -/
def Sys.FF (S : Sys n p k) : ℝ :=
  -(S.lam * n)⁻¹ * ∫ ω, log (∫ R, exp (-S.lam * S.Φ R (Xc ω * R)) ∂S.π₀) ∂gam n p k

/-- The outer set `I_R`: a non-empty compact subset of the Gram shell `𝕊_R(Q_R)`, with a finite non-zero Borel
measure `π` carried by it. -/
structure Outer (QR : KM k) (SR : Set (Mat p k)) (π₀ : Measure (Mat p k)) : Prop where
  cpt : IsCompact SR
  ne : SR.Nonempty
  shell : ∀ R ∈ SR, OnShell (p : ℝ) QR R
  fin : IsFiniteMeasure π₀
  nz : π₀ ≠ 0
  supp : π₀ SRᶜ = 0

/-- The standing assumptions on a landscape (`sec:problem`): jointly measurable, `C²` in `Y` with first and second
derivatives bounded uniformly in `R`, and `∇Φ_R(Y)ᵀ∇Φ_R(Y) ⪯ nQ_L` (`eq:H1_k`). `bdd0` bounds `Φ_R(0)` over
the outer set. -/
structure Landscape (QL : KM k) (SR : Set (Mat p k)) (Φ : Mat p k → Mat n k → ℝ) : Prop where
  meas : Measurable (Function.uncurry Φ)
  smooth : ∀ R ∈ SR, ContDiff ℝ 2 (Φ R)
  bdd : ∃ C, ∀ R ∈ SR, ∀ Y, ‖iteratedFDeriv ℝ 1 (Φ R) Y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (Φ R) Y‖ ≤ C
  bdd0 : ∃ C, ∀ R ∈ SR, |Φ R 0| ≤ C
  grad : ∀ R ∈ SR, ∀ Y, ((n : ℝ) • QL - (gradM (Φ R) Y)ᵀ * gradM (Φ R) Y).PosSemidef

/-- `D²φ ⪯ K I`, written without second derivatives: `(K/2)|Y|² − φ` is convex. -/
def HessLe (K : ℝ) (φ : Mat n k → ℝ) : Prop := ConvexOn ℝ Set.univ fun Y => K / 2 * frob Y Y - φ Y

/-- The setting of `sec:setting` and `sec:interp`: `n, p > 0`, `λ > 0`, `Q_L, Q_R ⪰ 0`, a compact outer set on the shell
of `Q_R` with a probability `π`, and a landscape. -/
structure Sys.Good (S : Sys n p k) (QL QR : KM k) (SR : Set (Mat p k)) : Prop where
  hn : 0 < n
  hp : 0 < p
  hlam : 0 < S.lam
  hQL : QL.PosSemidef
  hQR : QR.PosSemidef
  outer : Outer QR SR S.π₀
  prob : IsProbabilityMeasure S.π₀
  land : Landscape QL SR S.Φ

/-- The ground state `V = min_{R ∈ I_R} Φ_R(XR)`. -/
def groundV (SR : Set (Mat p k)) (Φ : Mat p k → Mat n k → ℝ) (ω : Noise n p k → ℝ) : ℝ :=
  sInf ((fun R => Φ R (Xc ω * R)) '' SR)

/-- The setting of `lem:exchange`: a finite outer set, each point of `π`-probability at least `e^{−c_π n}`. -/
structure FinOuter (SR : Set (Mat p k)) (π₀ : Measure (Mat p k)) (Φ : Mat p k → Mat n k → ℝ) (c : ℝ) : Prop where
  hn : 0 < n
  fin : SR.Finite
  ne : SR.Nonempty
  prob : IsProbabilityMeasure π₀
  supp : π₀ SRᶜ = 0
  mass : ∀ R ∈ SR, exp (-c * n) ≤ π₀.real {R}
  int : ∀ R ∈ SR, Integrable (fun ω => Φ R (Xc ω * R)) (gam n p k)

/-! #### Proof of `lem:exchange` -/

section Exchange

variable {SR : Set (Mat p k)} {π₀ : Measure (Mat p k)} {Φ : Mat p k → Mat n k → ℝ} {c : ℝ}

/-- An average over a finite outer set is a finite sum. -/
lemma FinOuter.integral_eq (h : FinOuter SR π₀ Φ c) (g : Mat p k → ℝ) :
    ∫ R, g R ∂π₀ = ∑ R ∈ h.fin.toFinset, π₀.real {R} * g R := by
  have := h.prob
  have hae : ∀ᵐ R ∂π₀, R ∈ (h.fin.toFinset : Set (Mat p k)) := by
    rw [Set.Finite.coe_toFinset]; exact h.supp
  have e := setIntegral_finset (μ := π₀) (f := g) h.fin.toFinset IntegrableOn.finset
  rw [Measure.restrict_eq_self_of_ae_mem hae] at e
  simpa only [smul_eq_mul] using e

lemma FinOuter.sum_mass (h : FinOuter SR π₀ Φ c) : ∑ R ∈ h.fin.toFinset, π₀.real {R} = 1 := by
  have := h.prob
  have := h.integral_eq fun _ => 1
  simpa using this.symm

lemma FinOuter.groundV_mem (h : FinOuter SR π₀ Φ c) (ω : Noise n p k → ℝ) :
    ∃ R ∈ SR, Φ R (Xc ω * R) = groundV SR Φ ω ∧ ∀ R' ∈ SR, groundV SR Φ ω ≤ Φ R' (Xc ω * R') := by
  have hf := h.fin.image fun R => Φ R (Xc ω * R)
  obtain ⟨R, hR, e⟩ := (h.ne.image fun R => Φ R (Xc ω * R)).csInf_mem hf
  exact ⟨R, hR, e, fun R' hR' => csInf_le hf.bddBelow ⟨R', hR', rfl⟩⟩

/-- `e^{−cn}e^{−λV} ≤ E_R e^{−λΦ_R} ≤ e^{−λV}`, after taking logarithms. -/
lemma FinOuter.log_bounds (h : FinOuter SR π₀ Φ c) {lam : ℝ} (hl : 0 < lam) (ω : Noise n p k → ℝ) :
    -c * n - lam * groundV SR Φ ω ≤ log (∫ R, exp (-lam * Φ R (Xc ω * R)) ∂π₀) ∧
      log (∫ R, exp (-lam * Φ R (Xc ω * R)) ∂π₀) ≤ -lam * groundV SR Φ ω := by
  obtain ⟨R, hR, e, hmin⟩ := h.groundV_mem ω
  rw [h.integral_eq fun R => exp (-lam * Φ R (Xc ω * R))]
  have hlow : exp (-c * n - lam * groundV SR Φ ω) ≤
      ∑ R ∈ h.fin.toFinset, π₀.real {R} * exp (-lam * Φ R (Xc ω * R)) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun R => π₀.real {R} * exp (-lam * Φ R (Xc ω * R)))
      (fun R _ => by positivity) (h.fin.mem_toFinset.2 hR))
    rw [e, sub_eq_add_neg, exp_add, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (h.mass R hR) (exp_pos _).le
  have hup : ∑ R ∈ h.fin.toFinset, π₀.real {R} * exp (-lam * Φ R (Xc ω * R)) ≤ exp (-lam * groundV SR Φ ω) := by
    calc _ ≤ ∑ R ∈ h.fin.toFinset, π₀.real {R} * exp (-lam * groundV SR Φ ω) := by
          refine Finset.sum_le_sum fun R' hR' => mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) measureReal_nonneg
          have := mul_le_mul_of_nonneg_left (hmin R' (h.fin.mem_toFinset.1 hR')) hl.le
          linarith
      _ = _ := by rw [← Finset.sum_mul, h.sum_mass, one_mul]
  refine ⟨?_, ?_⟩
  · have := log_le_log (exp_pos _) hlow
    rwa [log_exp] at this
  · have := log_le_log ((exp_pos _).trans_le hlow) hup
    rwa [log_exp] at this

lemma FinOuter.integrable_groundV (h : FinOuter SR π₀ Φ c) :
    Integrable (groundV SR Φ) (gam n p k) := by
  have hne : h.fin.toFinset.Nonempty := (Set.Finite.toFinset_nonempty _).2 h.ne
  have e : groundV SR Φ = fun ω => h.fin.toFinset.inf' hne fun R => Φ R (Xc ω * R) := by
    funext ω
    rw [Finset.inf'_eq_csInf_image, Set.Finite.coe_toFinset]; rfl
  have hsum : Integrable (fun ω => ∑ R ∈ h.fin.toFinset, |Φ R (Xc ω * R)|) (gam n p k) :=
    integrable_finsetSum _ fun R hR => (h.int R (h.fin.mem_toFinset.1 hR)).abs
  refine hsum.mono' ?_ (Eventually.of_forall fun ω => ?_)
  · rw [e]
    have := Finset.inf'_induction hne (fun R (ω : Noise n p k → ℝ) => Φ R (Xc ω * R))
      (p := fun u => AEStronglyMeasurable u (gam n p k)) (fun _ h1 _ h2 => h1.inf h2)
      fun R hR => (h.int R (h.fin.mem_toFinset.1 hR)).aestronglyMeasurable
    convert this using 1
    funext ω; simp [Finset.inf'_apply]
  · obtain ⟨R, hR, e', -⟩ := h.groundV_mem ω
    rw [← e', Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun R => |Φ R (Xc ω * R)|) (fun _ _ => abs_nonneg _) (h.fin.mem_toFinset.2 hR)

lemma FinOuter.integrable_log (h : FinOuter SR π₀ Φ c) {lam : ℝ} (hl : 0 < lam) :
    Integrable (fun ω => log (∫ R, exp (-lam * Φ R (Xc ω * R)) ∂π₀)) (gam n p k) := by
  have hV := h.integrable_groundV
  refine ((hV.abs.const_mul lam).add (integrable_const (|c| * n))).mono' ?_ (Eventually.of_forall fun ω => ?_)
  · have : (fun ω : Noise n p k → ℝ => log (∫ R, exp (-lam * Φ R (Xc ω * R)) ∂π₀)) =
        fun ω => log (∑ R ∈ h.fin.toFinset, π₀.real {R} * exp (-lam * Φ R (Xc ω * R))) := by
      funext ω; rw [h.integral_eq fun R => exp (-lam * Φ R (Xc ω * R))]
    rw [this]
    refine (measurable_log.comp_aemeasurable ?_).aestronglyMeasurable
    refine Finset.aemeasurable_fun_sum _ fun R hR => AEMeasurable.const_mul ?_ _
    exact measurable_exp.comp_aemeasurable
      ((h.int R (h.fin.mem_toFinset.1 hR)).aestronglyMeasurable.aemeasurable.const_mul _)
  · obtain ⟨h1, h2⟩ := h.log_bounds hl ω
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hc := mul_le_mul_of_nonneg_right (le_abs_self c) hn
    have hc0 := mul_nonneg (abs_nonneg c) hn
    have hV1 := mul_le_mul_of_nonneg_left (le_abs_self (groundV SR Φ ω)) hl.le
    have hV2 := mul_le_mul_of_nonneg_left (neg_abs_le (groundV SR Φ ω)) hl.le
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor <;> linarith

/-- `λ ↦ −λ⁻¹ log E_R e^{−λφ}` is non-increasing, by the power-mean inequality. -/
lemma FinOuter.log_anti (h : FinOuter SR π₀ Φ c) {l₁ l₂ : ℝ} (h1 : 0 < l₁) (h12 : l₁ ≤ l₂) (φ : Mat p k → ℝ) :
    l₁⁻¹ * log (∫ R, exp (-l₁ * φ R) ∂π₀) ≤ l₂⁻¹ * log (∫ R, exp (-l₂ * φ R) ∂π₀) := by
  have h2 : 0 < l₂ := h1.trans_le h12
  have hq : 1 ≤ l₂ / l₁ := (one_le_div h1).2 h12
  have hpos : 0 < ∑ R ∈ h.fin.toFinset, π₀.real {R} * exp (-l₁ * φ R) := by
    refine Finset.sum_pos (fun R hR => mul_pos ?_ (exp_pos _)) ((Set.Finite.toFinset_nonempty _).2 h.ne)
    exact (exp_pos _).trans_le (h.mass R (h.fin.mem_toFinset.1 hR))
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow h.fin.toFinset (fun R => π₀.real {R})
    (fun R => exp (-l₁ * φ R)) (fun _ _ => measureReal_nonneg) h.sum_mass (fun _ _ => (exp_pos _).le) hq
  have e : ∀ R, exp (-l₁ * φ R) ^ (l₂ / l₁) = exp (-l₂ * φ R) := fun R => by
    rw [← exp_mul]; congr 1; field_simp
  simp only [e] at hJ
  have hlog := log_le_log (rpow_pos_of_pos hpos _) hJ
  rw [log_rpow hpos] at hlog
  rw [h.integral_eq fun R => exp (-l₁ * φ R), h.integral_eq fun R => exp (-l₂ * φ R)]
  calc _ = l₂⁻¹ * (l₂ / l₁ * log (∑ R ∈ h.fin.toFinset, π₀.real {R} * exp (-l₁ * φ R))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 h2.le)

end Exchange

/-- **`lem:exchange`** (zero temperature), finite `n`: `0 ≤ 𝔽_n(λ) − E V/n ≤ c_π/λ`, and `λ ↦ 𝔽_n(λ)` is
non-increasing. -/
theorem lem_exchange {SR : Set (Mat p k)} {π₀ : Measure (Mat p k)} {Φ : Mat p k → Mat n k → ℝ} {c : ℝ}
    (h : FinOuter SR π₀ Φ c) :
    (∀ lam > 0, 0 ≤ (Sys.mk lam π₀ Φ).FF - (∫ ω, groundV SR Φ ω ∂gam n p k) / n ∧
      (Sys.mk lam π₀ Φ).FF - (∫ ω, groundV SR Φ ω ∂gam n p k) / n ≤ c / lam) ∧
    AntitoneOn (fun lam => (Sys.mk lam π₀ Φ).FF) (Set.Ioi 0) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  refine ⟨fun lam hl => ?_, fun l₁ h1 l₂ h2 h12 => ?_⟩
  · have hV := h.integrable_groundV
    have hL := h.integrable_log hl
    have h1 : ∫ ω, (-c * n - lam * groundV SR Φ ω) ∂gam n p k ≤
        ∫ ω, log (∫ R, exp (-lam * Φ R (Xc ω * R)) ∂π₀) ∂gam n p k :=
      integral_mono ((integrable_const _).sub (hV.const_mul _)) hL fun ω => (h.log_bounds hl ω).1
    have h2 : ∫ ω, log (∫ R, exp (-lam * Φ R (Xc ω * R)) ∂π₀) ∂gam n p k ≤
        ∫ ω, -lam * groundV SR Φ ω ∂gam n p k :=
      integral_mono hL (hV.const_mul _) fun ω => (h.log_bounds hl ω).2
    rw [integral_sub (integrable_const _) (hV.const_mul _), integral_const, integral_const_mul] at h1
    rw [integral_const_mul] at h2
    simp only [probReal_univ, one_smul] at h1
    simp only [Sys.FF]
    set I := ∫ ω, log (∫ R, exp (-lam * Φ R (Xc ω * R)) ∂π₀) ∂gam n p k
    set E := ∫ ω, groundV SR Φ ω ∂gam n p k
    have e : -(lam * n)⁻¹ * I - E / n = (lam * n)⁻¹ * (-I - lam * E) := by field_simp
    have e' : c / lam = (lam * n)⁻¹ * (c * n) := by field_simp
    have hln : 0 ≤ (lam * n)⁻¹ := by positivity
    rw [e, e']
    exact ⟨mul_nonneg hln (by linarith), mul_le_mul_of_nonneg_left (by linarith) hln⟩
  · have h1' : 0 < l₁ := h1
    have h2' : 0 < l₂ := h2
    have hle : l₁⁻¹ * ∫ ω, log (∫ R, exp (-l₁ * Φ R (Xc ω * R)) ∂π₀) ∂gam n p k ≤
        l₂⁻¹ * ∫ ω, log (∫ R, exp (-l₂ * Φ R (Xc ω * R)) ∂π₀) ∂gam n p k := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_mono ((h.integrable_log h1').const_mul _) ((h.integrable_log h2').const_mul _)
        fun ω => h.log_anti h1' h12 fun R => Φ R (Xc ω * R)
    simp only [Sys.FF, mul_inv]
    have := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hn.le)
    linarith

/-- **`lem:exchange`**, the limits: `limsup_n E V/n = lim_{λ→∞} limsup_n 𝔽_n(λ)`, and the same for `liminf`
(in the extended reals). -/
theorem lem_exchange_lim {n p : ℕ → ℕ} {SR : ∀ j, Set (Mat (p j) k)} {π₀ : ∀ j, Measure (Mat (p j) k)}
    {Φ : ∀ j, Mat (p j) k → Mat (n j) k → ℝ} {c : ℝ} (h : ∀ j, FinOuter (SR j) (π₀ j) (Φ j) c) :
    Tendsto (fun lam => limsup (fun j => ((Sys.mk lam (π₀ j) (Φ j)).FF : EReal)) atTop) atTop
        (𝓝 (limsup (fun j => (((∫ ω, groundV (SR j) (Φ j) ω ∂gam (n j) (p j) k) / n j : ℝ) : EReal)) atTop)) ∧
      Tendsto (fun lam => liminf (fun j => ((Sys.mk lam (π₀ j) (Φ j)).FF : EReal)) atTop) atTop
        (𝓝 (liminf (fun j => (((∫ ω, groundV (SR j) (Φ j) ω ∂gam (n j) (p j) k) / n j : ℝ) : EReal)) atTop)) := by
  set f : ℝ → ℕ → EReal := fun lam j => ((Sys.mk lam (π₀ j) (Φ j)).FF : EReal)
  set g : ℕ → EReal := fun j => (((∫ ω, groundV (SR j) (Φ j) ω ∂gam (n j) (p j) k) / n j : ℝ) : EReal)
  have hlow : ∀ lam > 0, ∀ j, g j ≤ f lam j := fun lam hl j => by
    have := ((lem_exchange (h j)).1 lam hl).1
    exact EReal.coe_le_coe_iff.2 (by linarith)
  have hup : ∀ lam > 0, ∀ j, f lam j ≤ g j + ((c / lam : ℝ) : EReal) := fun lam hl j => by
    have := ((lem_exchange (h j)).1 lam hl).2
    simp only [f, g]
    rw [← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  have hc : Tendsto (fun lam : ℝ => ((c / lam : ℝ) : EReal)) atTop (𝓝 0) := by
    exact (continuous_coe_real_ereal.tendsto 0).comp (tendsto_const_nhds (x := c) |>.div_atTop tendsto_id)
  have hlim : ∀ a : EReal, Tendsto (fun lam : ℝ => a + ((c / lam : ℝ) : EReal)) atTop (𝓝 a) := fun a => by
    have := (EReal.continuousAt_add (p := (a, 0)) (by simp) (by simp)).tendsto.comp
      ((tendsto_const_nhds (x := a)).prodMk_nhds hc)
    simpa [Function.comp_def] using this
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim _) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with lam hl
      exact limsup_le_limsup (Eventually.of_forall (hlow lam hl))
    · filter_upwards [eventually_gt_atTop 0] with lam hl
      refine (limsup_le_limsup (Eventually.of_forall (hup lam hl))).trans ?_
      refine (EReal.limsup_add_le (by simp) (by simp)).trans (by simp)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim _) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with lam hl
      exact liminf_le_liminf (Eventually.of_forall (hlow lam hl))
    · filter_upwards [eventually_gt_atTop 0] with lam hl
      refine (liminf_le_liminf (Eventually.of_forall (hup lam hl))).trans ?_
      have e : (fun j => g j + ((c / lam : ℝ) : EReal)) = (fun _ => ((c / lam : ℝ) : EReal)) + g := by
        funext j; exact add_comm _ _
      rw [e]
      exact (EReal.liminf_add_le (by simp) (by simp)).trans (by simp [add_comm])

/-! ### Fields and states -/

/-- The law of the mark of a vertex, the same at every depth. -/
abbrev mkL (n p k : ℕ) : ℕ → Measure (Noise n p k → ℝ) := fun _ => gam n p k

/-- `g_γ = Σ_{l=0}^r ξ⁽ˡ⁾ (a_l − a_{l−1})^{1/2} ∈ ℝ^{p×k}`. -/
def gF (a : ℕ → KM k) (ω : Branch (Noise n p k → ℝ) r) : Mat p k :=
  ∑ l : Fin (r + 1), gc (ω l) * msq (a l - prevM a l)

/-- `h_γ = Σ_{l=0}^r η⁽ˡ⁾ (b_l − b_{l−1})^{1/2} ∈ ℝ^{n×k}`. -/
def hF (b : ℕ → KM k) (ω : Branch (Noise n p k → ℝ) r) : Mat n k :=
  ∑ l : Fin (r + 1), hc (ω l) * msq (b l - prevM b l)

/-- States `(t, a, b)`. -/
abbrev State (k : ℕ) := ℝ × (ℕ → KM k) × (ℕ → KM k)

/-- `t ∈ [0,1]` and `a`, `b` monotone. -/
def IsState (r : ℕ) (s : State k) : Prop := s.1 ∈ Set.Icc (0 : ℝ) 1 ∧ MonoT r s.2.1 ∧ MonoT r s.2.2

/-- `Y_γ(R) = √(1−t) XR + h_γ`, with `X` read from the root mark. -/
def Yst (s : State k) (ω : Branch (Noise n p k → ℝ) r) (R : Mat p k) : Mat n k :=
  √(1 - s.1) • (Xc (ω 0) * R) + hF s.2.2 ω

/-- The exponent `−λ[Φ_R(Y_γ(R)) + √α tr(g_γᵀR)]` of the Gibbs weight at a state. -/
def Sys.H (S : Sys n p k) (s : State k) (ω : Branch (Noise n p k → ℝ) r) (R : Mat p k) : ℝ :=
  -S.lam * (S.Φ R (Yst s ω R) + √((n : ℝ) / p) * trace ((gF s.2.1 ω)ᵀ * R))

/-- The interpolating free energy `F(t;a,b)` (`eq:Fstate`). -/
def Sys.F (S : Sys n p k) (r : ℕ) (s : State k) : ℝ :=
  -(S.lam * n)⁻¹ * casc (r := r) (mkL n p k) (lfE S.π₀ (S.H s))

/-- `𝖳[a,b] = F(1;a,b)`. -/
def Sys.T (S : Sys n p k) (r : ℕ) (a b : ℕ → KM k) : ℝ := S.F r (1, a, b)

/-- `ℬ(A,B) = (λ/2)(⟨A_r,Q_R⟩ − δ Σ_l ⟨A_l,B_l⟩)`. -/
def Bfun (lam : ℝ) (r : ℕ) (QR : KM k) (A B : ℕ → KM k) : ℝ :=
  lam / 2 * (frob (A r) QR - dl r * ∑ l ∈ range (r + 1), frob (A l) (B l))

/-- `𝒫_{n,r}(A,B) = 𝖳[A,B] + ℬ(A,B)` (`eq:P`). -/
def Sys.P (S : Sys n p k) (r : ℕ) (QR : KM k) (A B : ℕ → KM k) : ℝ := S.T r A B + Bfun S.lam r QR A B

/-- `𝒮_{n,r}(λ) = sup_{B ∈ 𝒦_B} inf_{A ∈ 𝒦_A} 𝒫_{n,r}(A,B)`. -/
def Sys.Snr (S : Sys n p k) (r : ℕ) (QL QR : KM k) : ℝ :=
  sSup ((fun B => sInf ((fun A => S.P r QR A B) '' KA r QL)) '' KB r QR)

/-- The outer term `𝖳_out[a] = −(λn)⁻¹ E log Σ_γ v_γ E_R e^{−λ√α tr(g_γᵀR)}`. -/
def Tout (n : ℕ) (lam : ℝ) (π₀ : Measure (Mat p k)) (r : ℕ) (a : ℕ → KM k) : ℝ :=
  -(lam * n)⁻¹ * casc (r := r) (mkL n p k)
    (lfE π₀ fun ω R => -lam * (√((n : ℝ) / p) * trace ((gF a ω)ᵀ * R)))

/-- The inner term `𝖳_in[b] = −(λn)⁻¹ E log Σ_γ v_γ e^{−λΦ(h_γ)}`. (It does not depend on `p`.) -/
def Tin (p : ℕ) (lam : ℝ) (Φ : Mat n k → ℝ) (r : ℕ) (b : ℕ → KM k) : ℝ :=
  -(lam * n)⁻¹ * casc (r := r) (mkL n p k) fun ω => -lam * Φ (hF b ω)

/-! #### Lipschitz bounds for the fields -/

section Fields

lemma mat_norm_mul_le {a b c : ℕ} (A : Mat a b) (B : Mat b c) : ‖A * B‖ ≤ b * ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l, ‖A i l * B l j‖ ≤ ∑ _l : Fin b, ‖A‖ * ‖B‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul]
        exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

lemma abs_trace_mul_le {a b : ℕ} (A B : Mat a b) : |trace (Aᵀ * B)| ≤ b * a * ‖A‖ * ‖B‖ := by
  rw [Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(Aᵀ * B).diag i| ≤ ∑ _i : Fin b, (a * ‖A‖ * ‖B‖ : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := Matrix.norm_apply_le_norm (Aᵀ * B) (i := i) (j := i)
        have h2 := mat_norm_mul_le Aᵀ B
        rw [Matrix.norm_transpose] at h2
        exact h1.trans h2
    _ = _ := by simp; ring

lemma norm_gc_le (x : Noise n p k → ℝ) : ‖gc x‖ ≤ ‖x‖ :=
  (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => norm_le_pi_norm x (Sum.inr (Sum.inl (i, j)))

lemma norm_hc_le (x : Noise n p k → ℝ) : ‖hc x‖ ≤ ‖x‖ :=
  (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => norm_le_pi_norm x (Sum.inr (Sum.inr (i, j)))

lemma norm_Xc_le (x : Noise n p k → ℝ) : ‖Xc x‖ ≤ (√(p : ℝ))⁻¹ * ‖x‖ := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  have : (Xc x) i j = (√(p : ℝ))⁻¹ * x (Sum.inl (i, j)) := rfl
  rw [this, norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) (by positivity)

lemma gc_sub (x y : Noise n p k → ℝ) : gc (x - y) = gc x - gc y := rfl
lemma hc_sub (x y : Noise n p k → ℝ) : hc (x - y) = hc x - hc y := rfl
lemma Xc_sub (x y : Noise n p k → ℝ) : Xc (x - y) = Xc x - Xc y := by
  ext i j
  change (√(p : ℝ))⁻¹ * (x _ - y _) = (√(p : ℝ))⁻¹ * x _ - (√(p : ℝ))⁻¹ * y _
  ring

/-- `Σ_l ‖(a_l − a_{l−1})^{1/2}‖`, the constant in the Lipschitz bounds for the fields. -/
def msqN (r : ℕ) (a : ℕ → KM k) : ℝ := ∑ l : Fin (r + 1), ‖msq (a l - prevM a l)‖

lemma msqN_nonneg (a : ℕ → KM k) : 0 ≤ msqN r a := Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma field_sub_le {m : ℕ} (a : ℕ → KM k) (F : (Noise n p k → ℝ) → Mat m k) (hF : ∀ x, ‖F x‖ ≤ ‖x‖)
    (hs : ∀ x y, F (x - y) = F x - F y) (ω ω' : Branch (Noise n p k → ℝ) r) :
    ‖∑ l : Fin (r + 1), F (ω l) * msq (a l - prevM a l) - ∑ l : Fin (r + 1), F (ω' l) * msq (a l - prevM a l)‖ ≤
      k * msqN r a * ∑ l, ‖ω l - ω' l‖ := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Matrix.sub_mul, ← hs]
  refine (mat_norm_mul_le _ _).trans ?_
  have h1 : ‖msq (a l - prevM a l)‖ ≤ msqN r a :=
    Finset.single_le_sum (f := fun l : Fin (r + 1) => ‖msq (a l - prevM a l)‖) (fun _ _ => norm_nonneg _) (mem_univ l)
  calc (k : ℝ) * ‖F (ω l - ω' l)‖ * ‖msq (a l - prevM a l)‖ ≤ k * ‖ω l - ω' l‖ * msqN r a :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hF _) (Nat.cast_nonneg _)) h1 (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma gF_sub_le (a : ℕ → KM k) (ω ω' : Branch (Noise n p k → ℝ) r) :
    ‖gF a ω - gF a ω'‖ ≤ k * msqN r a * ∑ l, ‖ω l - ω' l‖ := field_sub_le a gc norm_gc_le gc_sub ω ω'

lemma hF_sub_le (b : ℕ → KM k) (ω ω' : Branch (Noise n p k → ℝ) r) :
    ‖hF b ω - hF b ω'‖ ≤ k * msqN r b * ∑ l, ‖ω l - ω' l‖ := field_sub_le b hc norm_hc_le hc_sub ω ω'

lemma Yst_sub_le {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) (ω ω' : Branch (Noise n p k → ℝ) r) (R : Mat p k) :
    ‖Yst s ω R - Yst s ω' R‖ ≤ (p * ‖R‖ + k * msqN r s.2.2) * ∑ l, ‖ω l - ω' l‖ := by
  have e : Yst s ω R - Yst s ω' R = √(1 - s.1) • (Xc (ω 0 - ω' 0) * R) + (hF s.2.2 ω - hF s.2.2 ω') := by
    simp only [Yst, Xc_sub, Matrix.sub_mul, smul_sub]; abel
  have h1 : √(1 - s.1) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hs.1])
  have h0 : ‖ω 0 - ω' 0‖ ≤ ∑ l, ‖ω l - ω' l‖ :=
    Finset.single_le_sum (f := fun l => ‖ω l - ω' l‖) (fun _ _ => norm_nonneg _) (mem_univ 0)
  have hp : (√(p : ℝ))⁻¹ ≤ 1 ∨ p = 0 := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exact Or.inr h
    · exact Or.inl (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast h)))
  have hX : ‖Xc (ω 0 - ω' 0) * R‖ ≤ p * ‖R‖ * ∑ l, ‖ω l - ω' l‖ := by
    refine (mat_norm_mul_le _ _).trans ?_
    rcases hp with hp | hp
    · have := (norm_Xc_le (ω 0 - ω' 0)).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
      calc (p : ℝ) * ‖Xc (ω 0 - ω' 0)‖ * ‖R‖ ≤ p * (∑ l, ‖ω l - ω' l‖) * ‖R‖ := by
            gcongr; exact this.trans h0
        _ = _ := by ring
    · simp [hp]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), add_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) h1).trans hX) (hF_sub_le _ ω ω')

/-- The Gaussian marks have all exponential moments. -/
lemma expMom_mkL (n p k : ℕ) : ExpMom (mkL n p k) where
  prob _ := inferInstance
  exp _ c := by
    refine (integrable_exp_sum_abs (ι := Noise n p k) |c|).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)))
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i =>
      Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (mem_univ i)

lemma Outer.bdd {QR : KM k} {SR : Set (Mat p k)} {π₀ : Measure (Mat p k)} (h : Outer QR SR π₀) :
    ∃ C, 0 ≤ C ∧ ∀ R ∈ SR, ‖R‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.cpt.isBounded.exists_norm_le
  exact ⟨max C 0, le_max_right _ _, fun R hR => (hC R hR).trans (le_max_left _ _)⟩

lemma Outer.ae_mem {QR : KM k} {SR : Set (Mat p k)} {π₀ : Measure (Mat p k)} (h : Outer QR SR π₀) :
    ∀ᵐ R ∂π₀, R ∈ SR := h.supp

/-- A landscape is Lipschitz in `Y`, uniformly in `R`. -/
lemma Landscape.lip {QL : KM k} {SR : Set (Mat p k)} {Φ : Mat p k → Mat n k → ℝ} (h : Landscape QL SR Φ) :
    ∃ C, 0 ≤ C ∧ ∀ R ∈ SR, ∀ Y Y', |Φ R Y - Φ R Y'| ≤ C * ‖Y - Y'‖ := by
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨max C 0, le_max_right _ _, fun R hR Y Y' => ?_⟩
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (fun Z _ =>
    ((h.smooth R hR).differentiable (by norm_num)) Z) (fun Z _ => ?_) convex_univ (Set.mem_univ Y') (Set.mem_univ Y)
  rw [← norm_iteratedFDeriv_one]
  exact ((hC R hR Z).1).trans (le_max_left _ _)

end Fields

/-! #### The exponent at a state -/

section Exponent

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

/-- A Lipschitz constant for the exponent at a state. -/
def lipH (S : Sys n p k) (r : ℕ) (CΦ CR : ℝ) (s : State k) : ℝ :=
  S.lam * (CΦ * (p * CR + k * msqN r s.2.2) + √((n : ℝ) / p) * (k * p * (k * msqN r s.2.1) * CR))

lemma lipH_nonneg {CΦ CR : ℝ} (hl : 0 ≤ S.lam) (h1 : 0 ≤ CΦ) (h2 : 0 ≤ CR) (s : State k) : 0 ≤ lipH S r CΦ CR s := by
  have := msqN_nonneg (r := r) s.2.1
  have := msqN_nonneg (r := r) s.2.2
  unfold lipH; positivity

lemma H_lip {CΦ CR : ℝ} (hl : 0 ≤ S.lam) (h1 : 0 ≤ CΦ) (hΦ : ∀ R ∈ SR, ∀ Y Y', |S.Φ R Y - S.Φ R Y'| ≤ CΦ * ‖Y - Y'‖)
    (hR : ∀ R ∈ SR, ‖R‖ ≤ CR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) {R : Mat p k} (hRS : R ∈ SR) :
    LipB (r := r) (lipH S r CΦ CR s) fun ω => S.H s ω R := by
  intro ω ω'
  set d := ∑ l, ‖ω l - ω' l‖
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCR := hR R hRS
  have a1 : |S.Φ R (Yst s ω R) - S.Φ R (Yst s ω' R)| ≤ CΦ * ((p * CR + k * msqN r s.2.2) * d) := by
    refine (hΦ R hRS _ _).trans (mul_le_mul_of_nonneg_left ((Yst_sub_le hs ω ω' R).trans ?_) h1)
    gcongr
  have a2 : |trace ((gF s.2.1 ω)ᵀ * R) - trace ((gF s.2.1 ω')ᵀ * R)| ≤ k * p * (k * msqN r s.2.1) * CR * d := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.transpose_sub]
    refine (abs_trace_mul_le _ _).trans ?_
    calc (k : ℝ) * p * ‖gF s.2.1 ω - gF s.2.1 ω'‖ * ‖R‖ ≤ k * p * (k * msqN r s.2.1 * d) * CR := by
          have := msqN_nonneg (r := r) s.2.1
          gcongr
          exact gF_sub_le _ _ _
      _ = _ := by ring
  have b1 := (abs_le.1 a1).1
  have b2 := mul_le_mul_of_nonneg_left (abs_le.1 a2).1 (Real.sqrt_nonneg ((n : ℝ) / p))
  have hsum : 0 ≤ (S.Φ R (Yst s ω R) - S.Φ R (Yst s ω' R) + CΦ * ((p * CR + k * msqN r s.2.2) * d)) +
      √((n : ℝ) / p) * (trace ((gF s.2.1 ω)ᵀ * R) - trace ((gF s.2.1 ω')ᵀ * R) +
        k * p * (k * msqN r s.2.1) * CR * d) := by
    have : -(√((n : ℝ) / p) * (k * p * (k * msqN r s.2.1) * CR * d)) ≤
      √((n : ℝ) / p) * (trace ((gF s.2.1 ω)ᵀ * R) - trace ((gF s.2.1 ω')ᵀ * R)) := by linarith
    linarith
  have := mul_nonneg hl hsum
  simp only [Sys.H, lipH]
  linarith

lemma continuous_Yst_R (s : State k) (ω : Branch (Noise n p k → ℝ) r) : Continuous fun R => Yst s ω R := by
  unfold Yst
  have hm : Continuous fun R : Mat p k => Xc (ω 0) * R := continuous_const.matrix_mul continuous_id
  have hm2 : Continuous fun R : Mat p k => √(1 - s.1) • (Xc (ω 0) * R) := (continuous_const_smul _).comp hm
  exact hm2.add continuous_const

lemma measurable_H_R (hΦ : Measurable (Function.uncurry S.Φ)) (s : State k) (ω : Branch (Noise n p k → ℝ) r) :
    Measurable fun R => S.H s ω R := by
  have h1 : Measurable fun R => S.Φ R (Yst s ω R) :=
    hΦ.comp (measurable_id.prodMk (continuous_Yst_R s ω).measurable)
  have hm : Continuous fun R : Mat p k => (gF s.2.1 ω)ᵀ * R := continuous_const.matrix_mul continuous_id
  have hc : Continuous fun R : Mat p k => trace ((gF s.2.1 ω)ᵀ * R) := hm.matrix_trace
  have h2 := hc.measurable
  exact (h1.add (h2.const_mul _)).const_mul _

/-- On the outer set the exponent is bounded, for fixed marks. -/
lemma Sys.Good.H_bdd (h : S.Good QL QR SR) (s : State k) (ω : Branch (Noise n p k → ℝ) r) :
    ∃ C, ∀ R ∈ SR, |S.H s ω R| ≤ C := by
  obtain ⟨CR, hCR0, hCR⟩ := h.outer.bdd
  obtain ⟨CΦ, hC0, hC⟩ := h.land.lip
  obtain ⟨C0, h0⟩ := h.land.bdd0
  obtain ⟨CY, hCY⟩ := (h.outer.cpt.image (continuous_Yst_R s ω)).isBounded.exists_norm_le
  refine ⟨S.lam * ((C0 + CΦ * CY) + √((n : ℝ) / p) * (k * p * ‖gF s.2.1 ω‖ * CR)), fun R hR => ?_⟩
  have a1 : |S.Φ R (Yst s ω R)| ≤ C0 + CΦ * CY := by
    have := hC R hR (Yst s ω R) 0
    rw [sub_zero] at this
    have h2 := mul_le_mul_of_nonneg_left (hCY _ ⟨R, hR, rfl⟩) hC0
    have h3 := abs_sub_abs_le_abs_sub (S.Φ R (Yst s ω R)) (S.Φ R 0)
    linarith [h0 R hR]
  have a2 : |trace ((gF s.2.1 ω)ᵀ * R)| ≤ k * p * ‖gF s.2.1 ω‖ * CR :=
    (abs_trace_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hCR R hR) (by positivity))
  simp only [Sys.H]
  rw [abs_mul, abs_neg, abs_of_pos h.hlam]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a1 ?_)) h.hlam.le
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left a2 (Real.sqrt_nonneg _)

lemma Sys.Good.H_int (h : S.Good QL QR SR) (s : State k) (ω : Branch (Noise n p k → ℝ) r) :
    Integrable (fun R => exp (S.H s ω R)) S.π₀ := by
  have := h.prob
  obtain ⟨C, hC⟩ := h.H_bdd s ω
  refine (integrable_const (exp C)).mono' (measurable_H_R h.land.meas s ω).exp.aestronglyMeasurable ?_
  filter_upwards [h.outer.ae_mem] with R hR
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.2 ((le_abs_self _).trans (hC R hR))

lemma Sys.Good.H_lip (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K, 0 ≤ K ∧ ∀ R ∈ SR, LipB (r := r) K fun ω => S.H s ω R := by
  obtain ⟨CR, hCR0, hCR⟩ := h.outer.bdd
  obtain ⟨CΦ, hC0, hC⟩ := h.land.lip
  exact ⟨_, lipH_nonneg h.hlam.le hC0 hCR0 s, fun R hR => Cascade.H_lip h.hlam.le hC0 hC hCR hs hR⟩

lemma Sys.Good.lfE_lip (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K, 0 ≤ K ∧ LipB (r := r) K (lfE S.π₀ (S.H s)) := by
  obtain ⟨K, hK, hL⟩ := h.H_lip (r := r) hs
  exact ⟨K, hK, Cascade.lfE_lip h.outer.nz (h.H_int s) (h.outer.ae_mem.mono hL)⟩

end Exponent

/-! #### Proof of `eq:split` -/

section Split

/-- The landscape `0`, used for the outer term. -/
lemma landscape_zero {QL : KM k} (hQL : QL.PosSemidef) (SR : Set (Mat p k)) :
    Landscape (n := n) QL SR fun _ _ => 0 where
  meas := measurable_const
  smooth _ _ := contDiff_const
  bdd := ⟨0, fun R _ Y => by
    constructor
    · rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp
    · rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp⟩
  bdd0 := ⟨0, fun _ _ => by simp⟩
  grad R _ Y := by
    have : gradM (fun _ : Mat n k => (0 : ℝ)) Y = 0 := by ext i j; simp [gradM]
    rw [this, Matrix.mul_zero, sub_zero]
    exact hQL.smul (Nat.cast_nonneg n)

/-- Keep the `g` part of a mark. -/
def prG (z : Noise n p k → ℝ) : Noise n p k → ℝ := fun e => if e.isRight ∧ (e.elim (fun _ => false) Sum.isLeft) then z e else 0

/-- Keep the `h` part of a mark. -/
def prH (z : Noise n p k → ℝ) : Noise n p k → ℝ := fun e => if e.isRight ∧ (e.elim (fun _ => false) Sum.isRight) then z e else 0

lemma prG_idem (z : Noise n p k → ℝ) : prG (prG z) = prG z := by
  funext e; unfold prG; split_ifs <;> rfl

lemma prH_idem (z : Noise n p k → ℝ) : prH (prH z) = prH z := by
  funext e; unfold prH; split_ifs <;> rfl

lemma gc_prG (z : Noise n p k → ℝ) : gc (prG z) = gc z := by
  ext i j; simp [gc, Xof, prG]

lemma hc_prH (z : Noise n p k → ℝ) : hc (prH z) = hc z := by
  ext i j; simp [hc, Xof, prH]

lemma indep_prG_prH : ProbabilityTheory.IndepFun prG prH (gam n p k) := by
  classical
  have hi : ProbabilityTheory.iIndepFun (fun (e : Noise n p k) (z : Noise n p k → ℝ) => z e) (gam n p k) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ (x : ℝ) => x) fun _ => aemeasurable_id
  let A : Finset (Noise n p k) := univ.filter fun e => e.isRight ∧ (e.elim (fun _ => false) Sum.isLeft)
  let B : Finset (Noise n p k) := univ.filter fun e => e.isRight ∧ (e.elim (fun _ => false) Sum.isRight)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro (e | e | e) <;> simp [A, B]
  have h := hi.indepFun_finset A B hAB fun e => measurable_pi_apply e
  have ext_meas : ∀ T : Finset (Noise n p k), Measurable fun (y : T → ℝ) (e : Noise n p k) =>
      if h : e ∈ T then y ⟨e, h⟩ else 0 := fun T => measurable_pi_iff.2 fun e => by
    by_cases he : e ∈ T
    · simpa [he] using measurable_pi_apply (⟨e, he⟩ : T)
    · simp [he]
  have h2 := h.comp (ext_meas A) (ext_meas B)
  convert h2 using 1
  · funext z e
    by_cases he : e ∈ A
    · have := (Finset.mem_filter.1 he).2
      simp only [Function.comp_apply, dite_eq_left he, prG, ite_eq_left this]
    · have : ¬(e.isRight ∧ (e.elim (fun _ => false) Sum.isLeft)) := fun h => he (Finset.mem_filter.2 ⟨mem_univ _, h⟩)
      simp only [Function.comp_apply, dite_eq_right he, prG, ite_eq_right this]
  · funext z e
    by_cases he : e ∈ B
    · have := (Finset.mem_filter.1 he).2
      simp only [Function.comp_apply, dite_eq_left he, prH, ite_eq_left this]
    · have : ¬(e.isRight ∧ (e.elim (fun _ => false) Sum.isRight)) := fun h => he (Finset.mem_filter.2 ⟨mem_univ _, h⟩)
      simp only [Function.comp_apply, dite_eq_right he, prH, ite_eq_right this]

end Split

/-- `eq:split` for a landscape that is only Lipschitz (`h0` holds the hypotheses on the outer set). -/
theorem eq_split_lip {QL QR : KM k} {SR : Set (Mat p k)} {lam : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ}
    (h0 : (Sys.mk lam π₀ fun _ (_ : Mat n k) => (0 : ℝ)).Good QL QR SR)
    (hΦ : ∃ C, 0 ≤ C ∧ ∀ Y Y', |Φ Y - Φ Y'| ≤ C * ‖Y - Y'‖) (hr : 1 ≤ r) {a b : ℕ → KM k} (ha : MonoT r a)
    (hb : MonoT r b) :
    (Sys.mk lam π₀ fun _ => Φ).T r a b = Tout n lam π₀ r a + Tin p lam Φ r b := by
  have hP := expMom_mkL n p k
  -- the outer term is the free energy of the zero landscape
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set U : Branch (Noise n p k → ℝ) r → ℝ := lfE π₀ fun ω R => -lam * (√((n : ℝ) / p) * trace ((gF a ω)ᵀ * R)) with hU
  set V : Branch (Noise n p k → ℝ) r → ℝ := fun ω => -lam * Φ (hF b ω) with hV
  have eU : U = lfE π₀ ((Sys.mk lam π₀ fun _ (_ : Mat n k) => (0 : ℝ)).H (1, a, b)) := by
    rw [hU]; congr 1; funext ω R; simp only [Sys.H, zero_add]
  obtain ⟨K₁, hK₁, hUL⟩ := h0.lfE_lip (r := r) (s := (1, a, b)) h1
  rw [← eU] at hUL
  obtain ⟨C, hC, hΦ⟩ := hΦ
  have hl : 0 < lam := h0.hlam
  have hVL : LipB (lam * (C * (k * msqN r b))) V := by
    intro ω ω'
    have h2 := (abs_le.1 (hΦ (hF b ω) (hF b ω'))).1
    have h3 := mul_le_mul_of_nonneg_left (hF_sub_le b ω ω') hC
    have h4 : 0 ≤ Φ (hF b ω) - Φ (hF b ω') + C * (k * msqN r b * ∑ l, ‖ω l - ω' l‖) := by linarith
    have := mul_nonneg hl.le h4
    simp only [hV]; linarith
  have hsum : lfE π₀ ((Sys.mk lam π₀ fun _ => Φ).H (1, a, b)) = fun ω => U ω + V ω := by
    funext ω
    have hint := h0.H_int (r := r) (1, a, b) ω
    have hpos : 0 < ∫ R, exp (-lam * (√((n : ℝ) / p) * trace ((gF a ω)ᵀ * R))) ∂π₀ := by
      have : NeZero π₀ := ⟨h0.outer.nz⟩
      simp only [Sys.H, zero_add] at hint
      exact integral_exp_pos hint
    have e : ∀ R, exp ((Sys.mk lam π₀ fun _ => Φ).H (1, a, b) ω R) =
        exp (-lam * (√((n : ℝ) / p) * trace ((gF a ω)ᵀ * R))) * exp (V ω) := fun R => by
      rw [← exp_add]
      simp only [Sys.H, Yst, hV, sub_self, Real.sqrt_zero, zero_smul, zero_add]
      congr 1; ring
    simp only [lfE, hU, e]
    rw [integral_mul_const, log_mul hpos.ne' (exp_ne_zero _), log_exp]
  have hK := le_max_left K₁ (lam * (C * (k * msqN r b)))
  have hK' := le_max_right K₁ (lam * (C * (k * msqN r b)))
  have mono : ∀ {K K' : ℝ} {X : Branch (Noise n p k → ℝ) r → ℝ}, K ≤ K' → LipB K X → LipB K' X :=
    fun hKK hX ω ω' => (hX ω ω').trans (by
      have := mul_le_mul_of_nonneg_right hKK (Finset.sum_nonneg fun i (_ : i ∈ univ) => norm_nonneg (ω i - ω' i))
      linarith)
  have hUL' := mono hK hUL
  have hVL' := mono hK' hVL
  have hadd := xrec_add (hK₁.trans hK) hP hUL' hVL' (u := prG) (v := prH) prG_idem prH_idem
    (fun _ => indep_prG_prH)
    (fun ω => by simp only [hU, lfE, gF, gc_prG]) (fun ω => by simp only [hV, hF, hc_prH]) r le_rfl
  have hiU := (hUL'.xrec (hK₁.trans hK) hP r le_rfl).integrable hP
  have hiV := (hVL'.xrec (hK₁.trans hK) hP r le_rfl).integrable hP
  simp only [Sys.T, Sys.F, Tout, Tin, casc, hsum, hadd]
  rw [integral_add hiU hiV, mul_add]

/-- **`eq:split`**: if `Φ` does not depend on `R`, `𝖳[a,b] = 𝖳_out[a] + 𝖳_in[b]`. -/
theorem eq_split {QL QR : KM k} {SR : Set (Mat p k)} {lam : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ}
    (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hr : 1 ≤ r) {a b : ℕ → KM k} (ha : MonoT r a)
    (hb : MonoT r b) :
    (Sys.mk lam π₀ fun _ => Φ).T r a b = Tout n lam π₀ r a + Tin p lam Φ r b := by
  obtain ⟨R₀, hR₀⟩ := h.outer.ne
  obtain ⟨C, hC, hΦ⟩ := h.land.lip
  exact eq_split_lip ⟨h.hn, h.hp, h.hlam, h.hQL, h.hQR, h.outer, h.prob, landscape_zero h.hQL SR⟩
    ⟨C, hC, fun Y Y' => hΦ R₀ hR₀ Y Y'⟩ hr ha hb

/-! ### Overlaps at a state -/

/-- A replica at a state: its branch of marks and its outer point. -/
abbrev Rep (n p k r : ℕ) := Branch (Noise n p k → ℝ) r × Mat p k

/-- `Γ_R¹² = (R¹)ᵀR²/p`. -/
def ovRR (x y : Rep n p k r) : KM k := cg (p : ℝ) x.2 y.2

/-- `∇Φ_R(Y)` for one replica: the inner variable `L`. -/
def Sys.gr (S : Sys n p k) (s : State k) (x : Rep n p k r) : Mat n k := gradM (S.Φ x.2) (Yst s x.1 x.2)

/-- `Γ_L¹² = ∇Φ_{R¹}(Y¹)ᵀ∇Φ_{R²}(Y²)/n`. -/
def Sys.ovLL (S : Sys n p k) (s : State k) (x y : Rep n p k r) : KM k := cg (n : ℝ) (S.gr s x) (S.gr s y)

/-- `E⟨F⟩_l` at a state, for a real function `F` of two replicas. -/
def Sys.lev (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) (F : Rep n p k r → Rep n p k r → ℝ) : ℝ :=
  Cascade.lev (mkL n p k) S.π₀ (S.H s) l F

/-- `E⟨F⟩_l`, for a matrix-valued `F`. -/
def Sys.levM (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) (F : Rep n p k r → Rep n p k r → KM k) : KM k :=
  Matrix.of fun i j => S.lev r s l fun x y => F x y i j

/-- `ρ_l = E⟨Γ_R¹²⟩_l`. -/
def Sys.rho (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) : KM k := S.levM r s l ovRR

/-- `ℓ_l = E⟨Γ_L¹²⟩_l`. -/
def Sys.ell (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) : KM k := S.levM r s l (S.ovLL s)

/-- `S_l = Ẽ[Γ_R¹² | 𝒢_l]`, as a function of the marks up to depth `l`. -/
def Sys.Scond (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) (ω : Branch (Noise n p k → ℝ) r) : KM k :=
  Matrix.of fun i j => condPair (mkL n p k) S.π₀ (S.H s) l (fun x y => ovRR x y i j) ω

/-- `Ẽ[Γ_L¹² | 𝒢_l]`. -/
def Sys.Lcond (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) (ω : Branch (Noise n p k → ℝ) r) : KM k :=
  Matrix.of fun i j => condPair (mkL n p k) S.π₀ (S.H s) l (fun x y => S.ovLL s x y i j) ω

/-- `M_{R,l} = Ẽ[R | 𝒢_l]`. -/
def Sys.MR (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) (ω : Branch (Noise n p k → ℝ) r) : Mat p k :=
  Matrix.of fun i j => condB (mkL n p k) S.π₀ (S.H s) l (fun x => x.2 i j) ω

/-- `M_{L,l} = Ẽ[∇Φ_R(Y) | 𝒢_l]`. -/
def Sys.ML (S : Sys n p k) (r : ℕ) (s : State k) (l : ℕ) (ω : Branch (Noise n p k → ℝ) r) : Mat n k :=
  Matrix.of fun i j => condB (mkL n p k) S.π₀ (S.H s) l (fun x => S.gr s x i j) ω

/-- The recursion is finite at every state, so the averages above are defined by convergent integrals. -/
theorem state_recFin {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) {s : State k}
    (hs : IsState r s) : RecFin (r := r) (mkL n p k) S.π₀ (S.H s) := by
  obtain ⟨K, hK, hL⟩ := h.H_lip (r := r) hs.1
  exact recFin_of_lip hK (expMom_mkL n p k) h.outer.nz (h.H_int s) (h.outer.ae_mem.mono hL)

/-! #### Proof of `lem:cascade` (iii) -/

section LevelMeans

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma measurable_Yst (s : State k) :
    Measurable fun x : Branch (Noise n p k → ℝ) r × Mat p k => Yst s x.1 x.2 := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have h1 : ∀ x : Branch (Noise n p k → ℝ) r × Mat p k, Yst s x.1 x.2 i j =
      √(1 - s.1) * ∑ l, ((√(p : ℝ))⁻¹ * x.1 0 (Sum.inl (i, l))) * x.2 l j +
        ∑ l : Fin (r + 1), ∑ a, x.1 l (Sum.inr (Sum.inr (i, a))) * msq (s.2.2 l - prevM s.2.2 l) a j := fun x => by
    simp only [Yst, hF, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sum_apply, smul_eq_mul]
    rfl
  simp only [h1]
  have m1 : ∀ (l : Fin (r + 1)) e, Measurable fun x : Branch (Noise n p k → ℝ) r × Mat p k => x.1 l e := fun l e =>
    (measurable_pi_apply e).comp ((measurable_pi_apply l).comp measurable_fst)
  have m2 : ∀ a b, Measurable fun x : Branch (Noise n p k → ℝ) r × Mat p k => x.2 a b := fun a b =>
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_snd)
  have a1 : Measurable fun x : Branch (Noise n p k → ℝ) r × Mat p k =>
      ∑ l, ((√(p : ℝ))⁻¹ * x.1 0 (Sum.inl (i, l))) * x.2 l j :=
    Finset.measurable_fun_sum _ fun l _ => ((m1 0 (Sum.inl (i, l))).const_mul _).mul (m2 l j)
  have a2 : Measurable fun x : Branch (Noise n p k → ℝ) r × Mat p k =>
      ∑ l : Fin (r + 1), ∑ a, x.1 l (Sum.inr (Sum.inr (i, a))) * msq (s.2.2 l - prevM s.2.2 l) a j :=
    Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun a _ => (m1 l _).mul_const _
  exact (a1.const_mul _).add a2

lemma measurable_H (hΦ : Measurable (Function.uncurry S.Φ)) (s : State k) :
    Measurable (Function.uncurry (S.H s) : Branch (Noise n p k → ℝ) r × Mat p k → ℝ) := by
  have h1 : Measurable fun x : Branch (Noise n p k → ℝ) r × Mat p k => S.Φ x.2 (Yst s x.1 x.2) :=
    hΦ.comp (measurable_snd.prodMk (measurable_Yst s))
  have h2 : Measurable fun x : Branch (Noise n p k → ℝ) r × Mat p k => trace ((gF s.2.1 x.1)ᵀ * x.2) := by
    have e : ∀ x : Branch (Noise n p k → ℝ) r × Mat p k, trace ((gF s.2.1 x.1)ᵀ * x.2) =
        ∑ j, ∑ i, (∑ l : Fin (r + 1), ∑ a, x.1 l (Sum.inr (Sum.inl (i, a))) *
          msq (s.2.1 l - prevM s.2.1 l) a j) * x.2 i j := fun x => by
      simp only [trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, gF, Matrix.sum_apply]
      rfl
    simp only [e]
    have a1 : ∀ i j, Measurable fun x : Branch (Noise n p k → ℝ) r × Mat p k =>
        ∑ l : Fin (r + 1), ∑ a, x.1 l (Sum.inr (Sum.inl (i, a))) * msq (s.2.1 l - prevM s.2.1 l) a j := fun i j =>
      Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun a _ =>
        Measurable.mul_const ((measurable_pi_apply _).comp ((measurable_pi_apply l).comp measurable_fst)) _
    have a2 : ∀ i j, Measurable fun x : Branch (Noise n p k → ℝ) r × Mat p k => x.2 i j := fun i j =>
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun i _ => (a1 i j).mul (a2 i j)
  exact (h1.add (h2.const_mul _)).const_mul _

/-- The entries of `R` are admissible observables. -/
lemma Sys.Good.nice_R (h : S.Good QL QR SR) :
    ∃ C, ∀ (s : State k) a i, Nice (r := r) S.π₀ (S.H s) C fun x => x.2 a i := by
  have := h.prob
  obtain ⟨C, -, hC⟩ := h.outer.bdd
  have hm : ∀ a i, Measurable fun R : Mat p k => R a i := fun a i =>
    (measurable_pi_apply i).comp (measurable_pi_apply a)
  refine ⟨C, fun s a i => ⟨fun ω => (hm a i).aestronglyMeasurable, fun ω => ?_, ?_⟩⟩
  · filter_upwards [h.outer.ae_mem] with R hR
    exact (Matrix.norm_apply_le_norm R (i := a) (j := i)).trans (hC R hR)
  · exact av_measurable (measurable_H h.land.meas s) ((hm a i).comp measurable_snd)

/-- The entries of `∇Φ_R(Y)` are admissible observables. -/
lemma Sys.Good.nice_L (h : S.Good QL QR SR) :
    ∃ C, ∀ (s : State k) a i, Nice (r := r) S.π₀ (S.H s) C fun x => S.gr s x a i := by
  have := h.prob
  obtain ⟨C, hC0, hC⟩ := h.land.lip
  have hE : ∀ (a : Fin n) (i : Fin k), ‖(Matrix.single a i 1 : Mat n k)‖ ≤ 1 := fun a i =>
    (Matrix.norm_le_iff zero_le_one).2 fun a' i' => by
      rw [Matrix.single_apply]; split_ifs <;> simp
  refine ⟨C, fun s => ?_⟩
  -- difference quotients
  let q : Fin n → Fin k → ℕ → Rep n p k r → ℝ := fun a i N x =>
    ((N : ℝ) + 1) * (S.Φ x.2 (Yst s x.1 x.2 + ((N : ℝ) + 1)⁻¹ • Matrix.single a i 1) - S.Φ x.2 (Yst s x.1 x.2))
  have hqm : ∀ a i N, Measurable (q a i N) := fun a i N => by
    have hY := measurable_Yst (n := n) (p := p) (r := r) s
    have h1 : Measurable fun x : Rep n p k r => S.Φ x.2 (Yst s x.1 x.2) := h.land.meas.comp (measurable_snd.prodMk hY)
    have h2 : Measurable fun x : Rep n p k r =>
        S.Φ x.2 (Yst s x.1 x.2 + ((N : ℝ) + 1)⁻¹ • Matrix.single a i 1) :=
      h.land.meas.comp (measurable_snd.prodMk (hY.add_const _))
    exact (h2.sub h1).const_mul _
  have hqb : ∀ a i N (x : Rep n p k r), x.2 ∈ SR → |q a i N x| ≤ C := fun a i N x hx => by
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 := hC x.2 hx (Yst s x.1 x.2 + ((N : ℝ) + 1)⁻¹ • Matrix.single a i 1) (Yst s x.1 x.2)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    simp only [q]
    rw [abs_mul, abs_of_pos hN]
    calc _ ≤ ((N : ℝ) + 1) * (C * (((N : ℝ) + 1)⁻¹ * ‖(Matrix.single a i 1 : Mat n k)‖)) :=
          mul_le_mul_of_nonneg_left h1 hN.le
      _ = C * ‖(Matrix.single a i 1 : Mat n k)‖ := by field_simp
      _ ≤ C := mul_le_of_le_one_right hC0 (hE a i)
  have hql : ∀ a i (x : Rep n p k r), x.2 ∈ SR → Tendsto (fun N => q a i N x) atTop (𝓝 (S.gr s x a i)) :=
    fun a i x hx => by
    have hd := ((h.land.smooth x.2 hx).differentiable (by norm_num) (Yst s x.1 x.2)).hasFDerivAt
    have hN : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := hd.lim (Matrix.single a i 1) (c := fun N : ℕ => (N : ℝ) + 1) (tendsto_norm_atTop_atTop.comp hN)
    exact this
  have hsm : ∀ a i (ω : Branch (Noise n p k → ℝ) r), AEStronglyMeasurable (fun R => S.gr s (ω, R) a i) S.π₀ :=
    fun a i ω => aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => ((hqm a i N).comp measurable_prodMk_left).aestronglyMeasurable)
      (h.outer.ae_mem.mono fun R hR => hql a i (ω, R) hR)
  have hbd : ∀ a i (ω : Branch (Noise n p k → ℝ) r), ∀ᵐ R ∂S.π₀, |S.gr s (ω, R) a i| ≤ C := fun a i ω => by
    filter_upwards [h.outer.ae_mem] with R hR
    exact le_of_tendsto (hql a i (ω, R) hR).abs (Eventually.of_forall fun N => hqb a i N (ω, R) hR)
  refine fun a i => ⟨hsm a i, hbd a i, ?_⟩
  refine measurable_of_tendsto_metrizable (f := fun N => av S.π₀ (S.H s) (q a i N))
    (fun N => av_measurable (measurable_H h.land.meas s) (hqm a i N)) (tendsto_pi_nhds.2 fun ω => ?_)
  have hp := tilted_prob h.outer.nz (h.H_int s) ω
  have hac := tilted_absolutelyContinuous S.π₀ (S.H s ω)
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun N => ((hqm a i N).comp measurable_prodMk_left).aestronglyMeasurable) (integrable_const C) ?_ ?_
  · exact fun N => hac.ae_le (h.outer.ae_mem.mono fun R hR => hqb a i N (ω, R) hR)
  · exact hac.ae_le (h.outer.ae_mem.mono fun R hR => hql a i (ω, R) hR)

lemma cg_apply {m : ℕ} (c : ℝ) (A B : Mat m k) (i j : Fin k) : cg c A B i j = c⁻¹ * ∑ a, A a i * B a j := by
  simp [cg, Matrix.mul_apply]

lemma cg_psd {m : ℕ} {c : ℝ} (hc : 0 < c) (A : Mat m k) : (cg c A A).PosSemidef := by
  have := (Matrix.posSemidef_conjTranspose_mul_self A).smul (inv_pos.2 hc).le
  simpa [cg, Matrix.conjTranspose_eq_transpose_of_trivial] using this

/-- `|Av|² ≤ c v^⊤Qv` if `AᵀA ⪯ cQ`. -/
lemma sq_le_of_gram {m : ℕ} {c : ℝ} {A : Mat m k} {Q : KM k} (h : (c • Q - Aᵀ * A).PosSemidef) (v : Fin k → ℝ) :
    ∑ a, (∑ i, v i * A a i) ^ 2 ≤ c * ∑ i, ∑ j, v i * Q i j * v j := by
  have h1 := h.dotProduct_mulVec_nonneg v
  have e1 : ∑ a, (∑ i, v i * A a i) ^ 2 = ∑ i, ∑ j, v i * (Aᵀ * A) i j * v j := by
    simp only [pow_two, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  have e2 : star v ⬝ᵥ (c • Q - Aᵀ * A) *ᵥ v =
      c * ∑ i, ∑ j, v i * Q i j * v j - ∑ i, ∑ j, v i * (Aᵀ * A) i j * v j := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1]; linarith

end LevelMeans

/-- **`lem:cascade` (iii)**: `S_l = M_{R,l}ᵀM_{R,l}/p`, `Ẽ[Γ_L¹² | 𝒢_l] = M_{L,l}ᵀM_{L,l}/n`, both positive semi-definite,
and the level means satisfy `0 ⪯ ρ_0 ⪯ ⋯ ⪯ ρ_r ⪯ Q_R`, `0 ⪯ ℓ_0 ⪯ ⋯ ⪯ ℓ_r ⪯ Q_L`. -/
theorem lem_cascade_iii {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (hr : 1 ≤ r)
    {s : State k} (hs : IsState r s) :
    (∀ l ≤ r, ∀ᵐ ω ∂brLaw (mkL n p k) r,
      S.Scond r s l ω = cg (p : ℝ) (S.MR r s l ω) (S.MR r s l ω) ∧ (S.Scond r s l ω).PosSemidef ∧
      S.Lcond r s l ω = cg (n : ℝ) (S.ML r s l ω) (S.ML r s l ω) ∧ (S.Lcond r s l ω).PosSemidef) ∧
    S.rho r s ∈ KA r QR ∧ S.ell r s ∈ KA r QL := by
  have hP := expMom_mkL n p k
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hp : (0 : ℝ) < p := by exact_mod_cast h.hp
  obtain ⟨K, hK, hL⟩ := h.lfE_lip (r := r) hs.1
  obtain ⟨C, hC'⟩ := h.nice_R (r := r)
  obtain ⟨D, hD'⟩ := h.nice_L (r := r)
  have hC := hC' s
  have hD := hD' s
  have hint := h.H_int (r := r) s
  have hS : ∀ l ω, S.Scond r s l ω = cg (p : ℝ) (S.MR r s l ω) (S.MR r s l ω) := fun l ω => by
    ext i j
    simp only [Sys.Scond, Matrix.of_apply, ovRR, cg_apply]
    exact condPair_gram hK hP h.outer.nz hint hL (f := fun x => x.2) hC l ω i j
  have hSL : ∀ l ω, S.Lcond r s l ω = cg (n : ℝ) (S.ML r s l ω) (S.ML r s l ω) := fun l ω => by
    ext i j
    simp only [Sys.Lcond, Matrix.of_apply, Sys.ovLL, cg_apply]
    exact condPair_gram hK hP h.outer.nz hint hL (f := S.gr s) hD l ω i j
  refine ⟨fun l _ => Eventually.of_forall fun ω => ⟨hS l ω, ?_, hSL l ω, ?_⟩, ?_, ?_⟩
  · rw [hS]; exact cg_psd hp _
  · rw [hSL]; exact cg_psd hn _
  · obtain ⟨h1, h2, h3⟩ := level_psd hK hP h.outer.nz hint hL (f := fun x => x.2) hC hp (Q := QR)
      (fun i j => by simpa using (h.hQR.isHermitian.apply i j).symm)
      (fun ω => h.outer.ae_mem.mono fun R hR v => sq_le_of_gram (by
        rw [show Rᵀ * R = (p : ℝ) • QR from h.outer.shell R hR, sub_self]; exact Matrix.PosSemidef.zero) v)
      (S.rho r s) (fun l i j => by simp only [Sys.rho, Sys.levM, Matrix.of_apply, ovRR, cg_apply]; rfl)
    exact ⟨⟨h1, h2⟩, h3⟩
  · obtain ⟨h1, h2, h3⟩ := level_psd hK hP h.outer.nz hint hL (f := S.gr s) hD hn (Q := QL)
      (fun i j => by simpa using (h.hQL.isHermitian.apply i j).symm)
      (fun ω => h.outer.ae_mem.mono fun R hR v => sq_le_of_gram (h.land.grad R hR _) v)
      (S.ell r s) (fun l i j => by simp only [Sys.ell, Sys.levM, Matrix.of_apply, Sys.ovLL, cg_apply]; rfl)
    exact ⟨⟨h1, h2⟩, h3⟩

/-! #### Proof of `lem:cascade` (iv) -/

section StateCont

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma continuous_prevM (l : ℕ) : Continuous fun a : ℕ → KM k => prevM a l := by
  unfold prevM
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

lemma MonoT.incr_psd {a : ℕ → KM k} (h : MonoT r a) {l : ℕ} (hl : l ≤ r) : (a l - prevM a l).PosSemidef := by
  rcases l with _ | l
  · simpa [prevM] using h.zero
  · simpa [prevM] using h.step l hl

/-- The square roots of the increments are continuous on monotone tuples. -/
lemma msq_tendsto {A : Type*} {F : Filter A} {a : A → ℕ → KM k} {a₀ : ℕ → KM k} (ha : Tendsto a F (𝓝 a₀))
    (hm : ∀ᶠ x in F, MonoT r (a x)) (h₀ : MonoT r a₀) (l : Fin (r + 1)) :
    Tendsto (fun x => msq (a x l - prevM (a x) l)) F (𝓝 (msq (a₀ l - prevM a₀ l))) := by
  have hl : (l : ℕ) ≤ r := by have := l.2; omega
  have hc : Continuous fun a : ℕ → KM k => a l - prevM a l := (continuous_apply _).sub (continuous_prevM _)
  have h1 := Bridge.cont_sqrt_psd (K := Fin k) _ (h₀.incr_psd hl)
  refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto a₀).comp ha, ?_⟩)
  exact hm.mono fun x hx => hx.incr_psd hl

lemma lipH_tendsto {A : Type*} {F : Filter A} {s : A → State k} {s₀ : State k} (hs : Tendsto s F (𝓝 s₀))
    (hm : ∀ᶠ x in F, IsState r (s x)) (h₀ : IsState r s₀) (CΦ CR : ℝ) :
    Tendsto (fun x => lipH S r CΦ CR (s x)) F (𝓝 (lipH S r CΦ CR s₀)) := by
  have ha : Tendsto (fun x => (s x).2.1) F (𝓝 s₀.2.1) := ((continuous_fst.comp continuous_snd).tendsto s₀).comp hs
  have hb : Tendsto (fun x => (s x).2.2) F (𝓝 s₀.2.2) := ((continuous_snd.comp continuous_snd).tendsto s₀).comp hs
  have h1 : Tendsto (fun x => msqN r (s x).2.1) F (𝓝 (msqN r s₀.2.1)) :=
    tendsto_finsetSum _ fun l _ => (msq_tendsto ha (hm.mono fun _ h => h.2.1) h₀.2.1 l).norm
  have h2 : Tendsto (fun x => msqN r (s x).2.2) F (𝓝 (msqN r s₀.2.2)) :=
    tendsto_finsetSum _ fun l _ => (msq_tendsto hb (hm.mono fun _ h => h.2.2) h₀.2.2 l).norm
  exact ((((h2.const_mul _).const_add _).const_mul _).add
    ((((h1.const_mul _).const_mul _).mul_const _).const_mul _)).const_mul _

lemma mul_msq_tendsto {A : Type*} {F : Filter A} {m : ℕ} (B : Mat m k) {q : A → KM k} {q₀ : KM k}
    (h : Tendsto q F (𝓝 q₀)) : Tendsto (fun x => B * q x) F (𝓝 (B * q₀)) := by
  have hc : Continuous fun q : KM k => B * q := continuous_const.matrix_mul continuous_id
  exact (hc.tendsto q₀).comp h

lemma Yst_tendsto {A : Type*} {F : Filter A} {s : A → State k} {s₀ : State k} (hs : Tendsto s F (𝓝 s₀))
    (hm : ∀ᶠ x in F, IsState r (s x)) (h₀ : IsState r s₀) (ω : Branch (Noise n p k → ℝ) r) (R : Mat p k) :
    Tendsto (fun x => Yst (s x) ω R) F (𝓝 (Yst s₀ ω R)) := by
  have hb : Tendsto (fun x => (s x).2.2) F (𝓝 s₀.2.2) := ((continuous_snd.comp continuous_snd).tendsto s₀).comp hs
  have ht : Tendsto (fun x => √(1 - (s x).1)) F (𝓝 √(1 - s₀.1)) :=
    ((Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).tendsto s₀).comp hs
  have h1 : Tendsto (fun x => hF (s x).2.2 ω) F (𝓝 (hF s₀.2.2 ω)) :=
    tendsto_finsetSum _ fun l _ => mul_msq_tendsto _ (msq_tendsto hb (hm.mono fun _ h => h.2.2) h₀.2.2 l)
  exact (ht.smul_const _).add h1

lemma H_tendsto {A : Type*} {F : Filter A} {s : A → State k} {s₀ : State k} (hs : Tendsto s F (𝓝 s₀))
    (hm : ∀ᶠ x in F, IsState r (s x)) (h₀ : IsState r s₀) (ω : Branch (Noise n p k → ℝ) r) {R : Mat p k}
    (hΦ : Continuous (S.Φ R)) : Tendsto (fun x => S.H (s x) ω R) F (𝓝 (S.H s₀ ω R)) := by
  have ha : Tendsto (fun x => (s x).2.1) F (𝓝 s₀.2.1) := ((continuous_fst.comp continuous_snd).tendsto s₀).comp hs
  have h1 : Tendsto (fun x => gF (s x).2.1 ω) F (𝓝 (gF s₀.2.1 ω)) :=
    tendsto_finsetSum _ fun l _ => mul_msq_tendsto _ (msq_tendsto ha (hm.mono fun _ h => h.2.1) h₀.2.1 l)
  have hc : Continuous fun g : Mat p k => trace (gᵀ * R) := by
    have : Continuous fun g : Mat p k => gᵀ * R := continuous_id.matrix_transpose.matrix_mul continuous_const
    exact this.matrix_trace
  exact (((hΦ.tendsto _).comp (Yst_tendsto hs hm h₀ ω R)).add
    (((hc.tendsto _).comp h1).const_mul _)).const_mul _

lemma H_zero (s : State k) (R : Mat p k) : S.H (r := r) s 0 R = -S.lam * S.Φ R 0 := by
  have e1 : gc (0 : Noise n p k → ℝ) = 0 := rfl
  have e2 : hc (0 : Noise n p k → ℝ) = 0 := rfl
  have e3 : Xc (0 : Noise n p k → ℝ) = 0 := by ext i j; simp [Xc, Xof]
  simp [Sys.H, Yst, gF, hF, e1, e2, e3]

/-- Along a convergent family of states, the level averages of a Gram overlap converge if the entries do. -/
lemma Sys.Good.lev_tendsto (h : S.Good QL QR SR) {A : Type*} {F : Filter A} [F.IsCountablyGenerated] {s : A → State k}
    {s₀ : State k} (hs : Tendsto s F (𝓝 s₀)) (hm : ∀ᶠ x in F, IsState r (s x)) (h₀ : IsState r s₀) {m k' : ℕ} (c : ℝ)
    {f : State k → Rep n p k r → Mat m k'} {C : ℝ}
    (hf : ∀ s, IsState r s → ∀ u i, Nice (r := r) S.π₀ (S.H s) C fun x => f s x u i)
    (hfl : ∀ u i ω, ∀ R ∈ SR, Tendsto (fun x => f (s x) (ω, R) u i) F (𝓝 (f s₀ (ω, R) u i)))
    {l : ℕ} (hl : l ≤ r) (i j : Fin k') :
    Tendsto (fun x => Cascade.lev (mkL n p k) S.π₀ (S.H (s x)) l fun a b => c⁻¹ * ∑ u, f (s x) a u i * f (s x) b u j) F
      (𝓝 (Cascade.lev (mkL n p k) S.π₀ (S.H s₀) l fun a b => c⁻¹ * ∑ u, f s₀ a u i * f s₀ b u j)) := by
  have := h.prob
  obtain ⟨CR, hCR0, hCR⟩ := h.outer.bdd
  obtain ⟨CΦ, hC0, hC⟩ := h.land.lip
  obtain ⟨C0, hΦ0⟩ := h.land.bdd0
  set K := lipH S r CΦ CR s₀ + 1
  have hK0 := lipH_nonneg (S := S) (r := r) h.hlam.le hC0 hCR0 s₀
  have hK : 0 ≤ K := by positivity
  have hLip : ∀ᶠ x in F, ∀ R ∈ SR, LipB (r := r) K fun ω => S.H (s x) ω R := by
    filter_upwards [hm, (lipH_tendsto (S := S) hs hm h₀ CΦ CR).eventually (gt_mem_nhds (lt_add_one _))] with x h1 h2 R hR
    exact (Cascade.H_lip h.hlam.le hC0 hC hCR h1.1 hR).mono h2.le
  have hLip₀ : ∀ R ∈ SR, LipB (r := r) K fun ω => S.H s₀ ω R := fun R hR =>
    (Cascade.H_lip h.hlam.le hC0 hC hCR h₀.1 hR).mono (lt_add_one _).le
  have hbd : ∀ {s : State k}, (∀ R ∈ SR, LipB (r := r) K fun ω => S.H s ω R) → ∀ ω, ∀ R ∈ SR,
      |S.H s ω R| ≤ S.lam * C0 + K * ∑ i, ‖ω i‖ := fun {s} hs ω R hR => by
    have h1 := (hs R hR).abs_le ω
    rw [H_zero, abs_mul, abs_neg, abs_of_pos h.hlam] at h1
    have := mul_le_mul_of_nonneg_left (hΦ0 R hR) h.hlam.le
    linarith
  have key : ∀ ω u (i : Fin k'), Tendsto (fun x => lfE S.π₀ (S.H (s x)) ω) F (𝓝 (lfE S.π₀ (S.H s₀) ω)) ∧
      Tendsto (fun x => av S.π₀ (S.H (s x)) (fun a => f (s x) a u i) ω) F
        (𝓝 (av S.π₀ (S.H s₀) (fun a => f s₀ a u i) ω)) := fun ω u i =>
    av_tendsto h.outer.nz
      (Eventually.of_forall fun x => (measurable_H_R h.land.meas (s x) ω).aestronglyMeasurable)
      (measurable_H_R h.land.meas s₀ ω).aestronglyMeasurable
      (hLip.mono fun x hx => h.outer.ae_mem.mono fun R hR => hbd hx ω R hR)
      (h.outer.ae_mem.mono fun R hR => hbd hLip₀ ω R hR)
      (h.outer.ae_mem.mono fun R hR => H_tendsto hs hm h₀ ω (h.land.smooth R hR).continuous)
      (hm.mono fun x hx => (hf (s x) hx u i).sm ω) (hm.mono fun x hx => (hf (s x) hx u i).bd ω)
      (h.outer.ae_mem.mono fun R hR => hfl u i ω R hR)
  rcases isEmpty_or_nonempty (Fin m) with hm0 | ⟨⟨u₀⟩⟩
  · simpa [Cascade.lev, condPair, condB] using tendsto_const_nhds
  · exact lev_gram_tendsto hK (expMom_mkL n p k) h.outer.nz (Eventually.of_forall fun x => h.H_int (s x)) (h.H_int s₀)
      (hLip.mono fun x hx => Cascade.lfE_lip h.outer.nz (h.H_int (s x)) (h.outer.ae_mem.mono hx))
      (Cascade.lfE_lip h.outer.nz (h.H_int s₀) (h.outer.ae_mem.mono hLip₀)) (fun ω => (key ω u₀ i).1) c
      (hm.mono fun x hx => hf (s x) hx) (hf s₀ h₀) (fun u i ω => (key ω u i).2) hl i j

end StateCont

/-- **`lem:cascade` (iv)**: for fixed `n` and `r`, `ρ_l` and `ℓ_l` are continuous functions of the state. -/
theorem lem_cascade_iv {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (hr : 1 ≤ r)
    {l : ℕ} (hl : l ≤ r) :
    ContinuousOn (fun s : State k => S.rho r s l) {s | IsState r s} ∧
      ContinuousOn (fun s : State k => S.ell r s l) {s | IsState r s} := by
  obtain ⟨C, hC⟩ := h.nice_R (r := r)
  obtain ⟨D, hD⟩ := h.nice_L (r := r)
  constructor
  · intro s₀ h₀
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have := h.lev_tendsto (F := 𝓝[{s | IsState r s}] s₀) (s := id) (tendsto_id.mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin h₀ (p : ℝ) (f := fun _ x => x.2) (fun s _ => hC s) (fun u i ω R _ => tendsto_const_nhds) hl i j
    refine (this.congr fun s => ?_).trans_eq ?_
    · simp only [Sys.rho, Sys.levM, Matrix.of_apply, ovRR, cg_apply]; rfl
    · simp only [Sys.rho, Sys.levM, Matrix.of_apply, ovRR, cg_apply]; rfl
  · intro s₀ h₀
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have := h.lev_tendsto (F := 𝓝[{s | IsState r s}] s₀) (s := id) (tendsto_id.mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin h₀ (n : ℝ) (f := fun s x => S.gr s x) (fun s _ => hD s) (fun u i ω R hR => by
        have hc : Continuous fun Y => fderiv ℝ (S.Φ R) Y (Matrix.single u i 1) :=
          ((h.land.smooth R hR).continuous_fderiv (by norm_num)).clm_apply continuous_const
        exact (hc.tendsto _).comp (Yst_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin h₀ ω R))
      hl i j
    refine (this.congr fun s => ?_).trans_eq ?_
    · simp only [Sys.ell, Sys.levM, Matrix.of_apply, Sys.ovLL, cg_apply]; rfl
    · simp only [Sys.ell, Sys.levM, Matrix.of_apply, Sys.ovLL, cg_apply]; rfl

end GaussianComparison.Cascade
