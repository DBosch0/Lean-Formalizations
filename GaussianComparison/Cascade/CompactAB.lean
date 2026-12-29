/-
# Paper V: `cor:matrix_compact` (a), (b)

Pieces of the proof of `cor:matrix_compact` (a), (b):
* `hyperplane_of_convex`: under `hyp:Ctype_k` every stationary pair satisfies the hyperplane condition `eq:hyperplane`
  (convexity of `g_ν` and the directional derivative of `lem:gtype` (c)).
-/
import GaussianComparison.Cascade.HuberIn
import GaussianComparison.Cascade.StatBound
import GaussianComparison.Cascade.NucRed
import GaussianComparison.Cascade.TwoPoint
import GaussianComparison.Gaussian.Conc
import GaussianComparison.Cascade.GTypeC

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m : ℕ}

lemma QP_smul {c : ℝ} (hc : 0 ≤ c) {q : ℝ → KM k} (hq : q ∈ QP k) : c • q ∈ QP k := by
  obtain ⟨h1, h2, h3, M, h4⟩ := hq
  refine ⟨fun s hs => (h1 s hs).smul hc, fun s hs t ht hst => ?_, fun s hs => (h3 s hs).const_smul c, c * M,
    fun s hs => ?_⟩
  · have : (c • q) t - (c • q) s = c • (q t - q s) := by simp [smul_sub]
    rw [this]; exact (h2 s hs t ht hst).smul hc
  · have : (c * M) • (1 : KM k) - (c • q) s = c • (M • (1 : KM k) - q s) := by
      simp [smul_sub, mul_smul]
    rw [this]; exact (h4 s hs).smul hc

lemma Loss.𝒜_QP {ℓ : Loss k} {A : ℝ → KM k} (hA : A ∈ ℓ.𝒜) : A ∈ QP k := by
  cases ℓ with
  | lip u QL => exact hA.1
  | quad H => exact hA

lemma Loss.bd_QP {ℓ : Loss k} {C : ℝ} {A : ℝ → KM k} (hA : A ∈ ℓ.bd C) : A ∈ QP k := by
  cases ℓ with
  | lip u QL => exact hA.1
  | quad H => exact hA.1

lemma frob_smul_left (c : ℝ) (A B : KM k) : frob (c • A) B = c * frob A B := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `ipP` only sees the values on `[0,1)` up to a null set. -/
lemma ipP_congr_ae {q B B' : ℝ → KM k} (h : ∀ᵐ s ∂volume.restrict (Set.Ico (0 : ℝ) 1), B s = B' s) :
    ipP q B = ipP q B' := by
  unfold ipP
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  have h' : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), B s = B' s := by
    rwa [← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))]
  exact integral_congr_ae (h'.mono fun s hs => by simp only [hs])

/-- The directional derivative of `g_ν` (part of `lem:gtype` (c)). -/
def GDer (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) : Prop :=
  ∀ q ∈ QP k, ∀ q' ∈ QP k, HasDerivWithinAt (fun θ : ℝ => gnu V μ ν (q + θ • (q' - q)))
    (ipP (q' - q) (dgnu V μ ν q)) (Set.Ici 0) 0

lemma gder_of_gtype {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {ν : Fin m → ℝ}
    (hν : IntType ν) : GDer V μ ν := fun q hq => (lem_gtype_c hV hU hν hq).2.2.1

/-- **Convexity gives the hyperplane condition**: if `g_ν` is convex on `𝒬` (`hyp:Ctype_k`) and `(A_*,B_*)` is a
stationary pair, then `eq:hyperplane` holds. -/
lemma hyperplane_of_convex {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {ℓ : Loss k} {ν : Fin m → ℝ} (hder : GDer V μ ν)
    (hC : ConvexOn ℝ (QP k) (gnu V μ ν)) {C : ℝ} {As Bs : ℝ → KM k} (hst : StatPair α lam V μ ℓ ν C As Bs) :
    Hyperplane α lam V μ ℓ ν As Bs := by
  intro A hA
  set c : ℝ := lam ^ 2 * α / 2 with hc
  have hc0 : 0 < c := by positivity
  set q := c • As
  set q' := c • A
  have hq : q ∈ QP k := QP_smul hc0.le (Loss.bd_QP hst.hA)
  have hq' : q' ∈ QP k := QP_smul hc0.le (Loss.𝒜_QP hA)
  have hD := hder q hq q' hq'
  -- the slope is at most the increment
  have hslope : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, slope (fun θ : ℝ => gnu V μ ν (q + θ • (q' - q))) 0 θ ≤
      gnu V μ ν q' - gnu V μ ν q := by
    intro θ ⟨h0, h1⟩
    have hmem : q + θ • (q' - q) = (1 - θ) • q + θ • q' := by
      funext s; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, sub_smul, one_smul]; abel
    have hcv := hC.2 hq hq' (by linarith : 0 ≤ 1 - θ) h0.le (by ring)
    rw [slope_def_field, sub_zero, zero_smul, add_zero, hmem]
    rw [div_le_iff₀ h0]
    simp only [smul_eq_mul] at hcv
    linarith
  have hD' : ipP (q' - q) (dgnu V μ ν q) ≤ gnu V μ ν q' - gnu V μ ν q := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.1 hD
    have hsub : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext x; simp [lt_iff_le_and_ne, eq_comm]
    rw [hsub] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ using hslope θ hθ
  -- identify the derivative
  have hB : ipP (q' - q) (dgnu V μ ν q) = c * ipP Bs (A - As) := by
    rw [ipP_congr_ae (B' := Bs) hst.stat]
    unfold ipP
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have : (q' - q) s = c • (A s - As s) := by simp [q, q', smul_sub]
    simp only [this, frob_smul_left, Pi.sub_apply]
    rw [frob_comm]
  unfold ToutNu
  have hαl : 0 < α * lam := by positivity
  rw [hB] at hD'
  have : lam / 2 * ipP Bs (A - As) = (α * lam)⁻¹ * (c * ipP Bs (A - As)) := by
    rw [hc]; field_simp
  rw [this, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hD' (inv_nonneg.2 hαl.le)

/-! ### Expected log-sum-exp of Lipschitz functions -/

section LSE

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

lemma log_sum_exp_le_max (N : Finset β) (hN : N.Nonempty) (Y : β → ℝ) :
    log (∑ b ∈ N, exp (Y b)) ≤ log N.card + N.sup' hN Y := by
  have hpos : 0 < ∑ b ∈ N, exp (Y b) := Finset.sum_pos (fun b _ => exp_pos _) hN
  have h1 : ∑ b ∈ N, exp (Y b) ≤ N.card * exp (N.sup' hN Y) := by
    calc ∑ b ∈ N, exp (Y b) ≤ ∑ _b ∈ N, exp (N.sup' hN Y) :=
          Finset.sum_le_sum fun b hb => exp_le_exp.2 (Finset.le_sup' Y hb)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) < N.card := by exact_mod_cast hN.card_pos
  calc log (∑ b ∈ N, exp (Y b)) ≤ log (N.card * exp (N.sup' hN Y)) := Real.log_le_log hpos h1
    _ = _ := by rw [Real.log_mul hc.ne' (exp_pos _).ne', Real.log_exp]

lemma max_le_log_sum_exp (N : Finset β) (hN : N.Nonempty) (Y : β → ℝ) :
    N.sup' hN Y ≤ log (∑ b ∈ N, exp (Y b)) := by
  obtain ⟨b, hb, hbm⟩ := Finset.exists_mem_eq_sup' hN Y
  rw [hbm, ← Real.log_exp (Y b)]
  exact Real.log_le_log (exp_pos _) (Finset.single_le_sum (fun b _ => (exp_pos _).le) hb)

set_option maxHeartbeats 1000000 in
/-- **Expected log-sum-exp**: for `K`-Lipschitz `Y_b` (`b ∈ N`, a finite non-empty set) under the standard Gaussian
and any `s > 0`, `E log Σ_b e^{Y_b} ≤ max_b E Y_b + (1 + 1/s) log |N| + s K²/2`. -/
lemma integral_log_sum_exp_le (N : Finset β) (hN : N.Nonempty) (Y : β → (ι → ℝ) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hY : ∀ b ∈ N, ∀ x y, |Y b x - Y b y| ≤ K * √(∑ i : ι, (x i - y i) ^ 2)) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => log (∑ b ∈ N, exp (Y b x))) (gaussV 1) ∧
    ∫ x, log (∑ b ∈ N, exp (Y b x)) ∂(gaussV 1) ≤
      N.sup' hN (fun b => ∫ x, Y b x ∂(gaussV 1)) + (1 + 1 / s) * log N.card + s * K ^ 2 / 2 := by
  set γ : Measure (ι → ℝ) := gaussV 1
  have hconc := fun b (hb : b ∈ N) => GaussianComparison.Gauss.gaussian_conc_tail_gaussV hK (hY b hb)
  have hcont : ∀ b ∈ N, Continuous (Y b) := fun b hb => (hconc b hb).1
  have hint : ∀ b ∈ N, Integrable (Y b) γ := fun b hb => (hconc b hb).2.1
  set M := N.sup' hN (fun b => ∫ x, Y b x ∂γ)
  set W : (ι → ℝ) → ℝ := fun x => ∑ b ∈ N, exp (s * (Y b x - M))
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast hN.card_pos
  -- integrability of `W`
  have hWi : Integrable W γ := by
    refine integrable_finsetSum N fun b hb => ?_
    have h := (GaussianComparison.Gauss.gaussian_mgf_gaussV hK (hY b hb) s).1
    have e : (fun x => exp (s * (Y b x - M))) = fun x => exp (-(s * M)) * exp (s * Y b x) := by
      funext x; rw [← exp_add]; ring_nf
    rw [e]; exact h.const_mul _
  have hWpos : ∀ x, 0 < W x := fun x => Finset.sum_pos (fun b _ => exp_pos _) hN
  -- `E W ≤ |N| e^{s²K²/2}`
  have hEW : ∫ x, W x ∂γ ≤ N.card * exp (s ^ 2 * K ^ 2 / 2) := by
    rw [integral_finsetSum N fun b hb => ?_]
    · calc ∑ b ∈ N, ∫ x, exp (s * (Y b x - M)) ∂γ ≤ ∑ _b ∈ N, exp (s ^ 2 * K ^ 2 / 2) :=
            Finset.sum_le_sum fun b hb => by
              have h := (GaussianComparison.Gauss.gaussian_mgf_gaussV hK (hY b hb) s).2
              have hMb : ∫ x, Y b x ∂γ ≤ M := Finset.le_sup' (fun b => ∫ x, Y b x ∂γ) hb
              refine le_trans (integral_mono ?_ ?_ fun x => exp_le_exp.2 ?_) h
              · have h1 := (GaussianComparison.Gauss.gaussian_mgf_gaussV hK (hY b hb) s).1
                have e : (fun x => exp (s * (Y b x - M))) = fun x => exp (-(s * M)) * exp (s * Y b x) := by
                  funext x; rw [← exp_add]; ring_nf
                rw [e]; exact h1.const_mul _
              · have h1 := (GaussianComparison.Gauss.gaussian_mgf_gaussV hK (hY b hb) s).1
                have e : (fun x => exp (s * (Y b x - ∫ y, Y b y ∂γ))) =
                    fun x => exp (-(s * ∫ y, Y b y ∂γ)) * exp (s * Y b x) := by
                  funext x; rw [← exp_add]; ring_nf
                rw [e]; exact h1.const_mul _
              · exact mul_le_mul_of_nonneg_left (by linarith) hs.le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · have h1 := (GaussianComparison.Gauss.gaussian_mgf_gaussV hK (hY b hb) s).1
      have e : (fun x => exp (s * (Y b x - M))) = fun x => exp (-(s * M)) * exp (s * Y b x) := by
        funext x; rw [← exp_add]; ring_nf
      rw [e]; exact h1.const_mul _
  have hEWpos : 0 < ∫ x, W x ∂γ := by
    obtain ⟨b, hb⟩ := hN
    have h1 : Integrable (fun x => exp (s * (Y b x - M))) γ := by
      have h1 := (GaussianComparison.Gauss.gaussian_mgf_gaussV hK (hY b hb) s).1
      have e : (fun x => exp (s * (Y b x - M))) = fun x => exp (-(s * M)) * exp (s * Y b x) := by
        funext x; rw [← exp_add]; ring_nf
      rw [e]; exact h1.const_mul _
    refine lt_of_lt_of_le (integral_exp_pos h1) (integral_mono h1 hWi fun x => ?_)
    exact Finset.single_le_sum (f := fun b => exp (s * (Y b x - M))) (fun b _ => (exp_pos _).le) hb
  set EW := ∫ x, W x ∂γ
  -- the pointwise bound
  have hpt : ∀ x, log (∑ b ∈ N, exp (Y b x)) ≤
      log N.card + M + 1 / s * (W x / EW + log EW - 1) := by
    intro x
    have h1 := log_sum_exp_le_max N hN fun b => Y b x
    have h2 := max_le_log_sum_exp N hN fun b => s * (Y b x - M)
    have hmax : N.sup' hN (fun b => s * (Y b x - M)) = s * (N.sup' hN (fun b => Y b x) - M) := by
      have hmx : ∀ a b : ℝ, s * (max a b - M) = max (s * (a - M)) (s * (b - M)) := fun a b => by
        rw [← max_sub_sub_right, mul_max_of_nonneg _ _ hs.le]
      exact (Finset.apply_sup'_eq_sup'_comp hN (fun t : ℝ => s * (t - M)) hmx).symm
    rw [hmax] at h2
    have h3 : log (W x) ≤ W x / EW + log EW - 1 := by
      have := Real.log_le_sub_one_of_pos (div_pos (hWpos x) hEWpos)
      rw [Real.log_div (hWpos x).ne' hEWpos.ne'] at this
      linarith
    have h4 : N.sup' hN (fun b => Y b x) ≤ M + 1 / s * log (W x) := by
      have : N.sup' hN (fun b => Y b x) - M ≤ log (W x) / s := (le_div_iff₀' hs).2 h2
      rw [one_div_mul_eq_div]; linarith
    have h5 : 1 / s * log (W x) ≤ 1 / s * (W x / EW + log EW - 1) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  -- integrability of the left side
  obtain ⟨b₀, hb₀⟩ := hN
  have hLi : Integrable (fun x => log (∑ b ∈ N, exp (Y b x))) γ := by
    have hc : Continuous fun x => log (∑ b ∈ N, exp (Y b x)) :=
      (continuous_finsetSum N fun b hb => (hcont b hb).rexp).log fun x =>
        (Finset.sum_pos (fun b _ => exp_pos _) ⟨b₀, hb₀⟩).ne'
    refine ((integrable_finsetSum N fun b hb => (hint b hb).abs).add (integrable_const (log N.card))).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h1 := log_sum_exp_le_max N ⟨b₀, hb₀⟩ fun b => Y b x
    have h2 := max_le_log_sum_exp N ⟨b₀, hb₀⟩ fun b => Y b x
    have h3 : Y b₀ x ≤ N.sup' ⟨b₀, hb₀⟩ (fun b => Y b x) := Finset.le_sup' (fun b => Y b x) hb₀
    have h4 : N.sup' ⟨b₀, hb₀⟩ (fun b => Y b x) ≤ ∑ b ∈ N, |Y b x| := by
      obtain ⟨b', hb', he⟩ := Finset.exists_mem_eq_sup' ⟨b₀, hb₀⟩ fun b => Y b x
      rw [he]
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun b => |Y b x|) (fun b _ => abs_nonneg _) hb')
    have h5 : -(∑ b ∈ N, |Y b x|) ≤ Y b₀ x := by
      have := Finset.single_le_sum (f := fun b => |Y b x|) (fun b _ => abs_nonneg _) hb₀
      have := neg_abs_le (Y b₀ x)
      linarith
    have hlogc : 0 ≤ log (N.card : ℝ) := Real.log_nonneg (by exact_mod_cast Finset.card_pos.2 ⟨b₀, hb₀⟩)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith
    · linarith
  refine ⟨hLi, ?_⟩
  have hWd : Integrable (fun x => W x / EW) γ := hWi.div_const EW
  have hA : Integrable (fun x => W x / EW + log EW - 1) γ := (hWd.add (integrable_const _)).sub (integrable_const _)
  have hR : Integrable (fun x => log N.card + M + 1 / s * (W x / EW + log EW - 1)) γ :=
    (integrable_const _).add (hA.const_mul _)
  have hmono := integral_mono hLi hR hpt
  have h1 : ∫ x, W x / EW ∂γ = 1 := by rw [integral_div, div_self hEWpos.ne']
  have h2 : ∫ x, (W x / EW + log EW - 1) ∂γ = 1 + log EW - 1 := by
    have hWc : Integrable (fun x => W x / EW + log EW) γ := hWd.add (integrable_const _)
    rw [integral_sub hWc (integrable_const _), integral_add hWd (integrable_const _), h1]
    simp
  have h3 : ∫ x, (log N.card + M + 1 / s * (W x / EW + log EW - 1)) ∂γ = log N.card + M + 1 / s * (1 + log EW - 1) := by
    rw [integral_add (integrable_const _) (hA.const_mul _), integral_const_mul, h2]
    simp
  rw [h3] at hmono
  have hlogEW : log EW ≤ log N.card + s ^ 2 * K ^ 2 / 2 := by
    calc log EW ≤ log (N.card * exp (s ^ 2 * K ^ 2 / 2)) := Real.log_le_log hEWpos hEW
      _ = _ := by rw [Real.log_mul hcard.ne' (exp_pos _).ne', Real.log_exp]
  have h4 : 1 / s * (1 + log EW - 1) ≤ 1 / s * log N.card + s * K ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left hlogEW (by positivity : 0 ≤ 1 / s)
    have e : 1 / s * (log N.card + s ^ 2 * K ^ 2 / 2) = 1 / s * log N.card + s * K ^ 2 / 2 := by
      field_simp
    have e2 : 1 / s * (1 + log EW - 1) = 1 / s * log EW := by ring
    rw [e2]; linarith
  have e3 : (1 + 1 / s) * log N.card = log N.card + 1 / s * log N.card := by ring
  rw [e3]
  linarith

end LSE

/-! ### Soft minima over `Λ^p` with a type potential, and the types -/

section Mintypes

variable {n p : ℕ}

/-- The set of types `𝒫_p(Λ)`. -/
def TySet (p m : ℕ) : Finset (Fin m → ℝ) := (univ : Finset (Fin p → Fin m)).image typ

lemma mem_TySet {ν : Fin m → ℝ} : ν ∈ TySet p m ↔ IsType p ν := by
  simp [TySet, IsType]

lemma TySet_nonempty (hm : 0 < m) : (TySet p m).Nonempty := ⟨_, Finset.mem_image_of_mem typ (mem_univ fun _ => ⟨0, hm⟩)⟩

lemma card_TySet_le : ((TySet p m).card : ℝ) ≤ (p + 1) ^ m := by
  have hcnt : ∀ (c : Fin p → Fin m) x, cnt c x < p + 1 := fun c x => by
    have := Finset.card_le_univ (univ.filter fun i => c i = x)
    simp only [Fintype.card_fin] at this
    exact Nat.lt_succ_of_le this
  set f : (Fin p → Fin m) → (Fin m → Fin (p + 1)) := fun c x => ⟨cnt c x, hcnt c x⟩
  set g : (Fin m → Fin (p + 1)) → (Fin m → ℝ) := fun N x => ((N x : ℕ) : ℝ) / p
  have hTy : TySet p m = (univ.image f).image g := by
    rw [Finset.image_image]; rfl
  have h1 : (TySet p m).card ≤ (p + 1) ^ m := by
    rw [hTy]
    refine (Finset.card_image_le).trans ((Finset.card_le_univ _).trans ?_)
    simp
  exact_mod_cast h1

/-- The partition function with the type potential: `Σ_c μ^{⊗p}(c) e^{−λpG(ν̂(c))} e^{E(c)}`. -/
def ZG (μ : Fin m → ℝ) (lam : ℝ) (G : (Fin m → ℝ) → ℝ) (E : (Fin p → Fin m) → ℝ) : ℝ :=
  ∑ c, (∏ i, μ (c i)) * exp (-lam * p * G (typ c)) * exp (E c)

lemma ZG_eq_types (μ : Fin m → ℝ) (lam : ℝ) (G : (Fin m → ℝ) → ℝ) (E : (Fin p → Fin m) → ℝ) :
    ZG μ lam G E = ∑ ν ∈ TySet p m, exp (-lam * p * G ν) * Zty μ E ν := by
  classical
  unfold ZG Zty
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := TySet p m) (g := typ)
    (fun c _ => Finset.mem_image_of_mem typ (mem_univ c))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [(Finset.mem_filter.1 hc).2]; ring

lemma FFG_eq {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (lam : ℝ) (G : (Fin m → ℝ) → ℝ)
    (u : (Fin k → ℝ) → ℝ) :
    (Sys.mk lam (prodMG p lam V μ G) fun _ => sepPhi n u).FF =
      -(lam * n)⁻¹ * ∫ ω, log (ZG μ lam G (Eng n lam u V ω)) ∂gam n p k := by
  simp only [Sys.FF]
  congr 2; funext ω
  congr 1
  have := integral_sum_smul_dirac (X := Mat p k) (univ : Finset (Fin p → Fin m))
    (fun c => (∏ i, μ (c i)) * exp (-lam * p * G (typ c)))
    (fun c => mul_nonneg (Finset.prod_nonneg fun i _ => hμ _) (exp_pos _).le) (rowsV V)
    (fun R => exp (-lam * sepPhi n u (Xc ω * R)))
  simp only [prodMG] at this ⊢
  rw [this]; rfl

lemma ZG_pos {μ : Fin m → ℝ} (hpos : ∀ x, 0 < μ x) (hm : 0 < m) (lam : ℝ) (G : (Fin m → ℝ) → ℝ)
    (E : (Fin p → Fin m) → ℝ) : 0 < ZG μ lam G E := by
  unfold ZG
  have : Nonempty (Fin p → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  exact Finset.sum_pos (fun c _ => by have := Finset.prod_pos fun i (_ : i ∈ univ) => hpos (c i); positivity)
    univ_nonempty

lemma ZG_ge {μ : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (lam : ℝ) (G : (Fin m → ℝ) → ℝ) (E : (Fin p → Fin m) → ℝ)
    {ν : Fin m → ℝ} (hν : IsType p ν) : exp (-lam * p * G ν) * Zty μ E ν ≤ ZG μ lam G E := by
  rw [ZG_eq_types]
  exact Finset.single_le_sum (f := fun ν => exp (-lam * p * G ν) * Zty μ E ν)
    (fun ν _ => mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun c _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => hμ _) (exp_pos _).le)) (mem_TySet.2 hν)

/-- `|log Σ w e^E − log Σ w e^{E'}| ≤ D` when `|E − E'| ≤ D` termwise. -/
lemma abs_log_sum_exp_sub {ι : Type*} (S : Finset ι) (w E E' : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) {D : ℝ}
    (hD : ∀ i ∈ S, |E i - E' i| ≤ D) (h1 : 0 < ∑ i ∈ S, w i * exp (E i)) (h2 : 0 < ∑ i ∈ S, w i * exp (E' i)) :
    |log (∑ i ∈ S, w i * exp (E i)) - log (∑ i ∈ S, w i * exp (E' i))| ≤ D := by
  have key : ∀ (E E' : ι → ℝ), (∀ i ∈ S, |E i - E' i| ≤ D) → 0 < ∑ i ∈ S, w i * exp (E i) →
      0 < ∑ i ∈ S, w i * exp (E' i) →
      log (∑ i ∈ S, w i * exp (E i)) ≤ log (∑ i ∈ S, w i * exp (E' i)) + D := by
    intro E E' hD h1 h2
    have : ∑ i ∈ S, w i * exp (E i) ≤ exp D * ∑ i ∈ S, w i * exp (E' i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have : exp (E i) ≤ exp D * exp (E' i) := by
        rw [← exp_add]; exact exp_le_exp.2 (by linarith [(abs_le.1 (hD i hi)).2])
      nlinarith [hw i hi]
    calc log (∑ i ∈ S, w i * exp (E i)) ≤ log (exp D * ∑ i ∈ S, w i * exp (E' i)) := Real.log_le_log h1 this
      _ = _ := by rw [Real.log_mul (exp_pos _).ne' h2.ne', Real.log_exp]; ring
  rw [abs_le]
  constructor
  · have := key E' E (fun i hi => by rw [abs_sub_comm]; exact hD i hi) h2 h1; linarith
  · have := key E E' hD h1 h2; linarith

lemma sepPhi_lip {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hc : LipschitzWith c u) (Y Y' : Mat n k) :
    |sepPhi n u Y - sepPhi n u Y'| ≤ c * √(n : ℝ) * √(frob (Y - Y') (Y - Y')) := by
  have hrow : ∀ i, |u (Y i) - u (Y' i)| ≤ c * √(∑ a, (Y i a - Y' i a) ^ 2) := fun i => by
    have := hc.dist_le_mul (Y i) (Y' i)
    rw [Real.dist_eq] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ c.2)
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
    rw [Real.norm_eq_abs]
    exact abs_le_sqrt_sum (Y i - Y' i) a
  calc |sepPhi n u Y - sepPhi n u Y'| = |∑ i, (u (Y i) - u (Y' i))| := by
        simp only [sepPhi, Finset.sum_sub_distrib]
    _ ≤ ∑ i, c * √(∑ a, (Y i a - Y' i a) ^ 2) := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => hrow i)
    _ = c * ∑ i, √(∑ a, (Y i a - Y' i a) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ c * (√(n : ℝ) * √(∑ i, ∑ a, (Y i a - Y' i a) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_le _ fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _) c.2
    _ = _ := by rw [frob_sub_rows]; ring

/-- For a `c`-Lipschitz loss, `ω ↦ log Z_ν(ω)` is `λc√(n s₂)`-Lipschitz. -/
lemma logZty_lip (hp : 0 < p) {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hc : LipschitzWith c u) {lam : ℝ}
    (hlam : 0 < lam) {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hpos : ∀ x, 0 < μ x) {ν : Fin m → ℝ}
    (hν : IsType p ν) (x y : Noise n p k → ℝ) :
    |log (Zty μ (Eng n lam u V x) ν) - log (Zty μ (Eng n lam u V y) ν)| ≤
      lam * c * √(n : ℝ) * √(s2V V) * √(∑ e, (x e - y e) ^ 2) := by
  unfold Zty
  refine abs_log_sum_exp_sub _ _ _ _ (fun c _ => Finset.prod_nonneg fun i _ => (hpos _).le) (fun c' _ => ?_)
    (Zty_pos hpos _ hν) (Zty_pos hpos _ hν)
  unfold Eng
  have h1 := sepPhi_lip hc (Xc x * rowsV V c') (Xc y * rowsV V c')
  rw [← Matrix.sub_mul] at h1
  have h2 := nF_XcR_sub_le hp (CR := s2V V) (R := rowsV V c') (by linarith [frob_rows V c']) x y
  have : |-lam * sepPhi n u (Xc x * rowsV V c') - -lam * sepPhi n u (Xc y * rowsV V c')| =
      lam * |sepPhi n u (Xc x * rowsV V c') - sepPhi n u (Xc y * rowsV V c')| := by
    rw [← mul_sub, abs_mul, abs_neg, abs_of_pos hlam]
  rw [this]
  calc lam * |sepPhi n u (Xc x * rowsV V c') - sepPhi n u (Xc y * rowsV V c')| ≤
      lam * (c * √(n : ℝ) * (√(s2V V) * √(∑ e, (x e - y e) ^ 2))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hlam.le
    _ = _ := by ring

/-- **`eq:mintypes`, lower half, Lipschitz losses**: for every `s > 0` some type `ν` has
`F^G_n ≥ F_{n,ν} + (p/n)G(ν) − ((1 + 1/s) m log(p+1) + sL²/2)/(λn)`, with `L = λc√(n s₂(Λ))`. -/
lemma FFG_ge_lip (hn : 0 < n) (hp : 0 < p) {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hc : LipschitzWith c u) {lam : ℝ}
    (hlam : 0 < lam) {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (G : (Fin m → ℝ) → ℝ) {s : ℝ}
    (hs : 0 < s) :
    ∃ ν, IsType p ν ∧ Fnu n p lam V μ u ν + (p : ℝ) / n * G ν -
      ((1 + 1 / s) * (m * log (p + 1)) + s * (lam * c * √(n : ℝ) * √(s2V V)) ^ 2 / 2) / (lam * n) ≤
      (Sys.mk lam (prodMG p lam V μ G) fun _ => sepPhi n u).FF := by
  have hpos := hV.pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set L := lam * c * √(n : ℝ) * √(s2V V)
  have hL : 0 ≤ L := by positivity
  set N := TySet p m
  have hN : N.Nonempty := TySet_nonempty hV.ne
  set Y : (Fin m → ℝ) → (Noise n p k → ℝ) → ℝ := fun ν ω => -lam * p * G ν + log (Zty μ (Eng n lam u V ω) ν)
  have hY : ∀ ν ∈ N, ∀ x y, |Y ν x - Y ν y| ≤ L * √(∑ e, (x e - y e) ^ 2) := fun ν hν x y => by
    have := logZty_lip hp hc hlam (V := V) hpos (mem_TySet.1 hν) x y
    simp only [Y, add_sub_add_left_eq_sub]; exact this
  obtain ⟨hI, hle⟩ := integral_log_sum_exp_le N hN Y hL hY hs
  have hZ : ∀ ω, ZG μ lam G (Eng n lam u V ω) = ∑ ν ∈ N, exp (Y ν ω) := fun ω => by
    rw [ZG_eq_types]
    refine Finset.sum_congr rfl fun ν hν => ?_
    simp only [Y]
    rw [exp_add, Real.exp_log (Zty_pos hpos _ (mem_TySet.1 hν))]
  obtain ⟨ν, hνN, hνm⟩ := Finset.exists_mem_eq_sup' hN fun ν => ∫ x, Y ν x ∂(gaussV 1)
  have hTy := mem_TySet.1 hνN
  refine ⟨ν, hTy, ?_⟩
  have hIz : Integrable (fun ω => log (Zty μ (Eng n lam u V ω) ν)) (gam n p k) := by
    have := (GaussianComparison.Gauss.gaussian_conc_tail_gaussV hL (hY ν hνN)).2.1
    have e : (fun ω => log (Zty μ (Eng n lam u V ω) ν)) = fun ω => Y ν ω - (-lam * p * G ν) := by
      funext ω; simp only [Y]; ring
    rw [e]; exact this.sub (integrable_const _)
  have hYint : ∫ x, Y ν x ∂(gaussV 1) = -lam * p * G ν + ∫ ω, log (Zty μ (Eng n lam u V ω) ν) ∂gam n p k := by
    simp only [Y]
    rw [integral_add (integrable_const _) hIz, integral_const]
    simp
  have hcard : log (N.card : ℝ) ≤ m * log (p + 1) := by
    have h1 : (0 : ℝ) < N.card := by exact_mod_cast hN.card_pos
    calc log (N.card : ℝ) ≤ log (((p : ℝ) + 1) ^ m) := Real.log_le_log h1 card_TySet_le
      _ = m * log (p + 1) := by rw [Real.log_pow]
  rw [hνm, hYint] at hle
  have hle' : ∫ ω, log (ZG μ lam G (Eng n lam u V ω)) ∂gam n p k ≤
      -lam * p * G ν + ∫ ω, log (Zty μ (Eng n lam u V ω) ν) ∂gam n p k +
        ((1 + 1 / s) * (m * log (p + 1)) + s * L ^ 2 / 2) := by
    have e : (fun ω => log (ZG μ lam G (Eng n lam u V ω))) = fun ω => log (∑ ν ∈ N, exp (Y ν ω)) := by
      funext ω; rw [hZ]
    rw [e]
    have := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ 1 + 1 / s)
    linarith
  rw [FFG_eq (fun x => (hpos x).le), Fnu_eq (fun x => (hpos x).le)]
  have hc0 : 0 < lam * n := mul_pos hlam hnr
  set E := ∫ ω, log (Zty μ (Eng n lam u V ω) ν) ∂gam n p k
  set err := (1 + 1 / s) * (m * log (p + 1)) + s * L ^ 2 / 2
  have e1 : -(lam * n)⁻¹ * E + (p : ℝ) / n * G ν - err / (lam * n) =
      -(lam * n)⁻¹ * (-lam * p * G ν + E + err) := by
    field_simp; ring
  rw [e1]
  have := mul_le_mul_of_nonneg_left hle' (inv_nonneg.2 hc0.le)
  linarith

/-- **`eq:mintypes`, upper half**: `F^G_n ≤ F_{n,ν} + (p/n)G(ν)` for every type `ν`, given integrability. -/
lemma FFG_le (hn : 0 < n) {u : (Fin k → ℝ) → ℝ} {lam : ℝ} (hlam : 0 < lam) {V : Fin m → Fin k → ℝ}
    {μ : Fin m → ℝ} (hV : FinSet V μ) (G : (Fin m → ℝ) → ℝ) {ν : Fin m → ℝ} (hν : IsType p ν)
    (hIZ : Integrable (fun ω => log (ZG μ lam G (Eng n lam u V ω))) (gam n p k))
    (hIz : Integrable (fun ω => log (Zty μ (Eng n lam u V ω) ν)) (gam n p k)) :
    (Sys.mk lam (prodMG p lam V μ G) fun _ => sepPhi n u).FF ≤ Fnu n p lam V μ u ν + (p : ℝ) / n * G ν := by
  have hpos := hV.pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [FFG_eq (fun x => (hpos x).le), Fnu_eq (fun x => (hpos x).le)]
  have hpt : ∀ ω : Noise n p k → ℝ, -lam * p * G ν + log (Zty μ (Eng n lam u V ω) ν) ≤
      log (ZG μ lam G (Eng n lam u V ω)) := by
    intro ω
    have h1 := ZG_ge (fun x => (hpos x).le) lam G (Eng n lam u V ω) hν
    have h2 := Zty_pos hpos (Eng n lam u V ω) hν
    rw [← Real.log_exp (-lam * p * G ν), ← Real.log_mul (exp_pos _).ne' h2.ne']
    exact Real.log_le_log (by positivity) h1
  have hm := integral_mono ((integrable_const _).add hIz) hIZ hpt
  rw [integral_add' (integrable_const _) hIz, integral_const] at hm
  simp only [probReal_univ, smul_eq_mul, one_mul] at hm
  have hc0 : 0 < lam * n := mul_pos hlam hnr
  have e1 : (p : ℝ) / n * G ν = -(lam * n)⁻¹ * (-lam * p * G ν) := by field_simp
  rw [e1, ← mul_add]
  exact mul_le_mul_of_nonpos_left (by linarith) (by simp only [neg_mul, Left.neg_nonpos_iff]; positivity)

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {a b lam : ℝ}

lemma ZG_le_exp (h : SBSet n p V μ u a b) (hlam : 0 < lam) {G : (Fin m → ℝ) → ℝ} {Gb : ℝ}
    (hG : ∀ ν, IsType p ν → |G ν| ≤ Gb) (ω : Noise n p k → ℝ) :
    ZG μ lam G (Eng n lam u V ω) ≤ exp (lam * p * Gb) * exp (lam * Bnd n u V a b ω) := by
  have hpos := h.hV.pos
  unfold ZG
  calc ∑ c, (∏ i, μ (c i)) * exp (-lam * p * G (typ c)) * exp (Eng n lam u V ω c) ≤
      ∑ c : Fin p → Fin m, (∏ i, μ (c i)) * (exp (lam * p * Gb) * exp (lam * Bnd n u V a b ω)) :=
        Finset.sum_le_sum fun c _ => by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul (exp_le_exp.2 ?_) (exp_le_exp.2 ?_) (exp_pos _).le
            (exp_pos _).le) (Finset.prod_nonneg fun i _ => (hpos _).le)
          · have hG' : -G (typ c) ≤ Gb := by linarith [(abs_le.1 (hG _ ⟨c, rfl⟩)).1]
            have := mul_le_mul_of_nonneg_left hG' (by positivity : (0 : ℝ) ≤ lam * p)
            linarith
          · exact le_of_abs_le (Eng_abs_le h.hp h.ha h.hb h.hab hlam V ω c)
    _ = _ := by rw [← Finset.sum_mul, sum_prod_weights h.hV.sum, one_mul]

/-- `log Z^G` is integrable. -/
lemma logZG_integrable (h : SBSet n p V μ u a b) (hlam : 0 < lam) {G : (Fin m → ℝ) → ℝ} {Gb : ℝ}
    (hG : ∀ ν, IsType p ν → |G ν| ≤ Gb) :
    Integrable (fun ω => log (ZG μ lam G (Eng n lam u V ω))) (gam n p k) := by
  have hpos := h.hV.pos
  have hT := h.const_type
  set ν₀ := typ fun _ : Fin p => (⟨0, h.hV.ne⟩ : Fin m)
  have hI := logZ_integrable h.hn h.hp h.hu h.ha h.hb h.hab hlam V hpos hT
  have hcont : Continuous fun ω : Noise n p k → ℝ => ZG μ lam G (Eng n lam u V ω) := by
    unfold ZG
    exact continuous_finsetSum _ fun c _ => continuous_const.mul ((Eng_cont h.hu n lam V c).rexp)
  have hZ : ∀ ω : Noise n p k → ℝ, 0 < ZG μ lam G (Eng n lam u V ω) := fun ω => ZG_pos hpos h.hV.ne _ _ _
  have hGb : 0 ≤ Gb := (abs_nonneg _).trans (hG ν₀ hT)
  refine ((hI.norm.add (integrable_const (lam * p * Gb))).add
    ((Bnd_integrable h.hn h.hp u V a b).const_mul lam)).mono'
    (hcont.log fun ω => (hZ ω).ne').aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have l1 : -lam * p * G ν₀ + log (Zty μ (Eng n lam u V ω) ν₀) ≤ log (ZG μ lam G (Eng n lam u V ω)) := by
    have h1 := ZG_ge (fun x => (hpos x).le) lam G (Eng n lam u V ω) hT
    have h2 := Zty_pos hpos (Eng n lam u V ω) hT
    rw [← Real.log_exp (-lam * p * G ν₀), ← Real.log_mul (exp_pos _).ne' h2.ne']
    exact Real.log_le_log (by positivity) h1
  have l2 := Real.log_le_log (hZ ω) (ZG_le_exp h hlam hG ω)
  rw [Real.log_mul (exp_pos _).ne' (exp_pos _).ne', Real.log_exp, Real.log_exp] at l2
  have hB : 0 ≤ lam * Bnd n u V a b ω :=
    (abs_nonneg _).trans (Eng_abs_le h.hp h.ha h.hb h.hab hlam V ω (fun _ => ⟨0, h.hV.ne⟩))
  have hG0 : -(lam * p * Gb) ≤ -lam * p * G ν₀ := by
    have h1 := (abs_le.1 (hG ν₀ hT)).2
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ lam * p)
    linarith
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hl0 : 0 ≤ lam * p * Gb := by positivity
  constructor <;> linarith [le_abs_self (log (Zty μ (Eng n lam u V ω) ν₀)),
    neg_abs_le (log (Zty μ (Eng n lam u V ω) ν₀))]

/-- Monotonicity in the loss. -/
lemma FFG_mono {u₁ u₂ : (Fin k → ℝ) → ℝ} (hn : 0 < n) (hlam : 0 < lam) (hV : FinSet V μ) (G : (Fin m → ℝ) → ℝ)
    (hu : ∀ y, u₁ y ≤ u₂ y)
    (h1 : Integrable (fun ω => log (ZG μ lam G (Eng n lam u₁ V ω))) (gam n p k))
    (h2 : Integrable (fun ω => log (ZG μ lam G (Eng n lam u₂ V ω))) (gam n p k)) :
    (Sys.mk lam (prodMG p lam V μ G) fun _ => sepPhi n u₁).FF ≤
      (Sys.mk lam (prodMG p lam V μ G) fun _ => sepPhi n u₂).FF := by
  have hpos := hV.pos
  rw [FFG_eq (fun x => (hpos x).le), FFG_eq (fun x => (hpos x).le)]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  refine mul_le_mul_of_nonpos_left (integral_mono h2 h1 fun ω => Real.log_le_log
    (ZG_pos hpos hV.ne _ _ _) ?_) (by simp only [neg_mul, Left.neg_nonpos_iff]; positivity)
  unfold ZG
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_)
    (mul_nonneg (Finset.prod_nonneg fun i _ => (hpos _).le) (exp_pos _).le)
  unfold Eng sepPhi
  have : ∑ i, u₁ ((Xc ω * rowsV V c) i) ≤ ∑ i, u₂ ((Xc ω * rowsV V c) i) := Finset.sum_le_sum fun i _ => hu _
  nlinarith

/-! #### Zero temperature with the type potential -/

lemma gsV_le' (ω : Noise n p k → ℝ) (G : (Fin m → ℝ) → ℝ) (c : Fin p → Fin m) :
    gsV n p V u G ω ≤ sepPhi n u (Xc ω * rowsV V c) + p * G (typ c) :=
  csInf_le (Set.finite_range _).bddBelow ⟨c, rfl⟩

lemma gsV_attained (hm : 0 < m) (ω : Noise n p k → ℝ) (G : (Fin m → ℝ) → ℝ) :
    ∃ c : Fin p → Fin m, gsV n p V u G ω = sepPhi n u (Xc ω * rowsV V c) + p * G (typ c) := by
  have : Nonempty (Fin p → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  obtain ⟨c, hc⟩ := (Set.range_nonempty fun c : Fin p → Fin m =>
    sepPhi n u (Xc ω * rowsV V c) + p * G (typ c)).csInf_mem (Set.finite_range _)
  exact ⟨c, hc.symm⟩

lemma gsV_meas' (hu : Continuous u) (G : (Fin m → ℝ) → ℝ) :
    Measurable fun ω : Noise n p k → ℝ => gsV n p V u G ω := by
  have hs : Continuous (sepPhi n u) := by
    unfold sepPhi
    exact continuous_finsetSum _ fun i _ => hu.comp (continuous_apply i)
  have : (fun ω : Noise n p k → ℝ => gsV n p V u G ω) = fun ω =>
      ⨅ c : Fin p → Fin m, (sepPhi n u (Xc ω * rowsV V c) + p * G (typ c)) := rfl
  rw [this]
  exact Measurable.iInf fun c => ((hs.comp ((continuous_Xc (n := n) (p := p) (k := k)).matrix_mul
    continuous_const)).add continuous_const).measurable

lemma gsV_abs_le (h : SBSet n p V μ u a b) (hlam : 0 < lam) {G : (Fin m → ℝ) → ℝ} {Gb : ℝ}
    (hG : ∀ ν, IsType p ν → |G ν| ≤ Gb) (ω : Noise n p k → ℝ) :
    |gsV n p V u G ω| ≤ Bnd n u V a b ω + p * Gb := by
  have hE : ∀ c, |sepPhi n u (Xc ω * rowsV V c)| ≤ Bnd n u V a b ω := fun c => by
    have := Eng_abs_le h.hp h.ha h.hb h.hab hlam V ω c
    rw [Eng, abs_mul, abs_neg, abs_of_pos hlam] at this
    exact le_of_mul_le_mul_left this hlam
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hc : ∀ c : Fin p → Fin m, |sepPhi n u (Xc ω * rowsV V c) + p * G (typ c)| ≤ Bnd n u V a b ω + p * Gb :=
    fun c => (abs_add_le _ _).trans (add_le_add (hE c) (by
      rw [abs_mul, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left (hG _ ⟨c, rfl⟩) hp))
  obtain ⟨c, hc'⟩ := gsV_attained (u := u) (V := V) h.hV.ne ω G
  rw [hc']; exact hc c

lemma gsV_integrable (h : SBSet n p V μ u a b) (hlam : 0 < lam) {G : (Fin m → ℝ) → ℝ} {Gb : ℝ}
    (hG : ∀ ν, IsType p ν → |G ν| ≤ Gb) : Integrable (fun ω => gsV n p V u G ω) (gam n p k) :=
  ((Bnd_integrable h.hn h.hp u V a b).add (integrable_const _)).mono' (gsV_meas' h.hu G).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact gsV_abs_le h hlam hG ω)

/-- **`lem:exchange` with the type potential**: `0 ≤ F^G_n − n⁻¹E min[Φ + pG] ≤ (p/n) log(1/min μ)/λ`. -/
lemma FFG_exchange (h : SBSet n p V μ u a b) (hlam : 0 < lam) {G : (Fin m → ℝ) → ℝ} {Gb : ℝ}
    (hG : ∀ ν, IsType p ν → |G ν| ≤ Gb) :
    EgsV n p V u G ≤ (Sys.mk lam (prodMG p lam V μ G) fun _ => sepPhi n u).FF ∧
      (Sys.mk lam (prodMG p lam V μ G) fun _ => sepPhi n u).FF ≤
        EgsV n p V u G + (p : ℝ) / n * (-log (univ.inf' (univ_nonempty_iff.2 ⟨⟨0, h.hV.ne⟩⟩) μ)) / lam := by
  have hpos := h.hV.pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast h.hn
  set μmin := univ.inf' (univ_nonempty_iff.2 ⟨⟨0, h.hV.ne⟩⟩) μ
  have hμmin : 0 < μmin := by
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' (univ_nonempty_iff.2 ⟨⟨0, h.hV.ne⟩⟩) μ
    have e : μmin = μ x := hx
    rw [e]; exact hpos x
  have hgi := gsV_integrable h hlam hG
  have hLi := logZG_integrable h hlam hG
  have hup : ∀ ω, log (ZG μ lam G (Eng n lam u V ω)) ≤ -lam * gsV n p V u G ω := fun ω => by
    rw [← Real.log_exp (-lam * gsV n p V u G ω)]
    refine Real.log_le_log (ZG_pos hpos h.hV.ne _ _ _) ?_
    unfold ZG
    calc ∑ c, (∏ i, μ (c i)) * exp (-lam * p * G (typ c)) * exp (Eng n lam u V ω c) ≤
        ∑ c : Fin p → Fin m, (∏ i, μ (c i)) * exp (-lam * gsV n p V u G ω) :=
          Finset.sum_le_sum fun c _ => by
            rw [mul_assoc, ← exp_add]
            refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Finset.prod_nonneg fun i _ => (hpos _).le)
            have := gsV_le' (u := u) (V := V) ω G c
            simp only [Eng]; nlinarith
      _ = _ := by rw [← Finset.sum_mul, sum_prod_weights h.hV.sum, one_mul]
  have hlow : ∀ ω, p * log μmin - lam * gsV n p V u G ω ≤ log (ZG μ lam G (Eng n lam u V ω)) := fun ω => by
    obtain ⟨c, hc⟩ := gsV_attained (u := u) (V := V) h.hV.ne ω G
    have hprod : μmin ^ p ≤ ∏ i, μ (c i) := by
      calc μmin ^ p = ∏ _i : Fin p, μmin := by simp
        _ ≤ ∏ i, μ (c i) := Finset.prod_le_prod₀ (fun i _ => hμmin.le) fun i _ =>
            Finset.inf'_le μ (mem_univ (c i))
    have hterm : μmin ^ p * exp (-lam * gsV n p V u G ω) ≤ ZG μ lam G (Eng n lam u V ω) := by
      have h1 : (∏ i, μ (c i)) * exp (-lam * p * G (typ c)) * exp (Eng n lam u V ω c) ≤ ZG μ lam G (Eng n lam u V ω) :=
        Finset.single_le_sum (f := fun c => (∏ i, μ (c i)) * exp (-lam * p * G (typ c)) * exp (Eng n lam u V ω c))
          (fun c _ => by have := Finset.prod_pos fun i (_ : i ∈ univ) => hpos (c i); positivity) (mem_univ c)
      have e : exp (-lam * gsV n p V u G ω) = exp (-lam * p * G (typ c)) * exp (Eng n lam u V ω c) := by
        rw [← exp_add, hc]; simp only [Eng]; ring_nf
      rw [e, ← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (exp_pos _).le)
        (exp_pos _).le) h1
    have := Real.log_le_log (by positivity) hterm
    rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp, Real.log_pow] at this
    linarith
  rw [FFG_eq (fun x => (hpos x).le)]
  unfold EgsV
  have hc0 : 0 < lam * n := mul_pos hlam hnr
  have m1 := integral_mono hLi (hgi.const_mul (-lam)) hup
  have m2 := integral_mono ((integrable_const _).sub (hgi.const_mul lam)) hLi hlow
  rw [integral_const_mul] at m1
  rw [integral_sub' (integrable_const _) (hgi.const_mul lam), integral_const, integral_const_mul] at m2
  simp only [probReal_univ, smul_eq_mul, one_mul] at m2
  set I := ∫ ω, gsV n p V u G ω ∂gam n p k
  set J := ∫ ω, log (ZG μ lam G (Eng n lam u V ω)) ∂gam n p k
  constructor
  · rw [div_le_iff₀ hnr]
    have : -(lam * n)⁻¹ * J * n = -J / lam := by field_simp
    rw [this, le_div_iff₀ hlam]; linarith
  · have e : -(lam * n)⁻¹ * J = (-J) / (lam * n) := by ring
    rw [e]
    have : (p : ℝ) / n * -log μmin / lam = (-(p * log μmin)) / (lam * n) := by field_simp
    rw [this, div_eq_mul_inv I, show I * (n : ℝ)⁻¹ = lam * I / (lam * n) by field_simp, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hc0.le

/-! #### The error term vanishes -/

lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 4 * √(√x) := by
  have h1 : log x = 4 * log (√(√x)) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx.le]; ring
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hx))
  rw [h1]; linarith

lemma tendsto_log_div_sqrt {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    Tendsto (fun j => log ((p j : ℝ) + 1) / √(n j : ℝ)) atTop (𝓝 0) := by
  have hn := tendsto_n_atTop hα hs
  set C : ℝ := 2 / α + 1
  have hC : 0 < C := by positivity
  have hev : ∀ᶠ j in atTop, (p j : ℝ) + 1 ≤ C * n j := by
    have h1 := hs.ratio.eventually (lt_mem_nhds (by linarith : α / 2 < α))
    filter_upwards [h1] with j hj
    have hp : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
    have hn1 : (1 : ℝ) ≤ n j := by exact_mod_cast (hs.pos j).1
    rw [lt_div_iff₀ hp] at hj
    have : (p j : ℝ) ≤ 2 / α * n j := by rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
    simp only [C]; nlinarith
  have hbound : ∀ᶠ j in atTop, log ((p j : ℝ) + 1) / √(n j : ℝ) ≤ 4 * √(√C) * (√(√(n j : ℝ)))⁻¹ := by
    filter_upwards [hev] with j hj
    have hn0 : (0 : ℝ) < n j := by exact_mod_cast (hs.pos j).1
    have hp1 : (0 : ℝ) < (p j : ℝ) + 1 := by positivity
    have h1 := log_le_four_sqrt_sqrt hp1
    have h2 : √(√((p j : ℝ) + 1)) ≤ √(√C) * √(√(n j : ℝ)) := by
      rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hC.le]
      exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hj)
    have hs0 : 0 < √(n j : ℝ) := Real.sqrt_pos.2 hn0
    set t := √(√(n j : ℝ)) with ht
    have hss : √(n j : ℝ) = t * t := by rw [ht, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
    have hq0 : 0 < t := Real.sqrt_pos.2 hs0
    rw [div_le_iff₀ hs0, hss]
    calc log ((p j : ℝ) + 1) ≤ 4 * (√(√C) * t) := h1.trans (by linarith)
      _ = 4 * √(√C) * t⁻¹ * (t * t) := by field_simp
  have hlow : ∀ᶠ j in atTop, 0 ≤ log ((p j : ℝ) + 1) / √(n j : ℝ) := Eventually.of_forall fun j =>
    div_nonneg (Real.log_nonneg (by have : (0 : ℝ) ≤ p j := Nat.cast_nonneg _; linarith)) (Real.sqrt_nonneg _)
  have hz : Tendsto (fun j => 4 * √(√C) * (√(√(n j : ℝ)))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => √(√(n j : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hn)
    simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (4 * √(√C))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz hlow hbound

/-- The error of `FFG_ge_lip` at `s = n^{-1/2}`. -/
def errL (m : ℕ) (lam c s2 : ℝ) (n p : ℕ) : ℝ :=
  ((1 + 1 / (1 / √(n : ℝ))) * (m * log (p + 1)) + 1 / √(n : ℝ) * (lam * c * √(n : ℝ) * √s2) ^ 2 / 2) / (lam * n)

lemma tendsto_errL {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) (m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (c : ℝ) {s2 : ℝ} (hs2 : 0 ≤ s2) : Tendsto (fun j => errL m lam c s2 (n j) (p j)) atTop (𝓝 0) := by
  have hn := tendsto_n_atTop hα hs
  have hsq : Tendsto (fun j => (√(n j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)
  have hl := tendsto_log_div_sqrt hα hs
  have e : ∀ j, errL m lam c s2 (n j) (p j) = m / lam * (((√(n j : ℝ))⁻¹ + 1) * (log ((p j : ℝ) + 1) / √(n j : ℝ)))
      + lam * c ^ 2 * s2 / 2 * (√(n j : ℝ))⁻¹ := fun j => by
    have hn0 : (0 : ℝ) < n j := by exact_mod_cast (hs.pos j).1
    have hs0 : 0 < √(n j : ℝ) := Real.sqrt_pos.2 hn0
    unfold errL
    rw [mul_pow, mul_pow, Real.sq_sqrt hs2]
    set t := √(n j : ℝ) with ht
    have hn' : (n j : ℝ) = t ^ 2 := by rw [ht, Real.sq_sqrt hn0.le]
    rw [hn']
    have ht0 : 0 < t := hs0
    field_simp
  simp_rw [e]
  have : Tendsto (fun j => m / lam * (((√(n j : ℝ))⁻¹ + 1) * (log ((p j : ℝ) + 1) / √(n j : ℝ)))
      + lam * c ^ 2 * s2 / 2 * (√(n j : ℝ))⁻¹) atTop (𝓝 (m / lam * ((0 + 1) * 0) + lam * c ^ 2 * s2 / 2 * 0)) :=
    ((((hsq.add tendsto_const_nhds).mul hl)).const_mul _).add (hsq.const_mul _)
  simpa using this

/-! #### `eq:mintypes`, lower half, for every admissible loss -/

lemma SB_of_lip {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hc : LipschitzWith c u) (hn : 0 < n) (hp : 0 < p)
    (hV : FinSet V μ) : ∃ a b, SBSet n p V μ u a b := by
  obtain ⟨a, b, ha, hb, hu, hab⟩ := loss_bound (u := u) (Or.inl ⟨c, hc⟩)
  exact ⟨a, b, hn, hp, hV, ha, hb, hu, hab n⟩

lemma SB_of_OK {ℓ : Loss k} (hℓ : ℓ.OK) (hn : 0 < n) (hp : 0 < p) (hV : FinSet V μ) :
    ∃ a b, SBSet n p V μ ℓ.u a b := by
  obtain ⟨a, b, ha, hb, hu, hab⟩ := Loss.bound hℓ
  exact ⟨a, b, hn, hp, hV, ha, hb, hu, hab n⟩

/-- The free energy with the type potential is, up to `δ`, at least `F_{n,ν} + (p/n)G(ν)` at some type `ν`. -/
lemma lower_types {α : ℝ} (hα : 0 < α) (hV : FinSet V μ) (hU : UnitV V) {ℓ : Loss k} (hℓ : ℓ.OK)
    (hlam : 0 < lam) (hHub : ∀ H : KM k, H.PosDef → HuberConcl k H lam) {G : (Fin m → ℝ) → ℝ} {Gb : ℝ}
    (hG : ∀ ν ∈ stdSimplex ℝ (Fin m), |G ν| ≤ Gb) {n p : ℕ → ℕ} (hs : Sizes α n p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∃ ν, IsType (p j) ν ∧
      Fnu (n j) (p j) lam V μ ℓ.u ν + (p j : ℝ) / n j * G ν - δ ≤
        (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF := by
  have hGt : ∀ j, ∀ ν, IsType (p j) ν → |G ν| ≤ Gb := fun j ν hν => hG ν (hν.mem (hs.pos j).2)
  cases ℓ with
  | lip u QL =>
    obtain ⟨c, hc⟩ := hℓ.1
    filter_upwards [(tendsto_errL hα hs m hlam c (s2V_nonneg V)).eventually (gt_mem_nhds hδ)] with j hj
    obtain ⟨ν, hν, hle⟩ := FFG_ge_lip (hs.pos j).1 (hs.pos j).2 hc hlam hV G (s := 1 / √(n j : ℝ))
      (by have h0 : (0 : ℝ) < n j := (by exact_mod_cast (hs.pos j).1); positivity)
    refine ⟨ν, hν, ?_⟩
    have : errL m lam c (s2V V) (n j) (p j) < δ := hj
    unfold errL at this
    show Fnu (n j) (p j) lam V μ u ν + (p j : ℝ) / n j * G ν - δ ≤
      (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) u).FF
    linarith
  | quad H =>
    obtain ⟨hTr, ε, hε, hF⟩ := hHub H hℓ
    obtain ⟨T, hT1, hTε⟩ : ∃ T ≥ (1 : ℝ), ε T < δ / 2 := by
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hε.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 2)))
      exact ⟨max T 1, le_max_right _ _, hT _ (le_max_left _ _)⟩
    obtain ⟨⟨c, hc⟩, hle⟩ := hTr T hT1
    have hFT := (hF T hT1 hV hU).1
    filter_upwards [(tendsto_errL hα hs m hlam c (s2V_nonneg V)).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 2))] with j hj
    have hn := (hs.pos j).1
    have hp := (hs.pos j).2
    obtain ⟨ν, hν, hge⟩ := FFG_ge_lip hn hp hc hlam hV G (s := 1 / √(n j : ℝ))
      (by have h0 : (0 : ℝ) < n j := (by exact_mod_cast hn); positivity)
    refine ⟨ν, hν, ?_⟩
    obtain ⟨a₁, b₁, h₁⟩ := SB_of_lip hc hn hp hV
    obtain ⟨a₂, b₂, h₂⟩ := SB_of_OK (ℓ := .quad H) hℓ hn hp hV
    have hmono := FFG_mono hn hlam hV G hle (logZG_integrable h₁ hlam (hGt j))
      (logZG_integrable h₂ hlam (hGt j))
    have hH := (hFT (n j) (p j) hn hp ν hν).2
    have : errL m lam c (s2V V) (n j) (p j) < δ / 2 := hj
    unfold errL at this
    show Fnu (n j) (p j) lam V μ (quadU H) ν + (p j : ℝ) / n j * G ν - δ ≤
      (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) (quadU H)).FF
    linarith

/-- A lower bound on the ground state that stays bounded along the sizes. -/
lemma EgsV_ge (h : SBSet n p V μ u a b) {G : (Fin m → ℝ) → ℝ} {Gb : ℝ} (hG : ∀ ν, IsType p ν → |G ν| ≤ Gb) :
    -(|u 0| + a * √(s2V V) * √(cW1 * (1 + (p : ℝ) / n)) + b * s2V V * (cW2 * (1 + (p : ℝ) / n)) +
      (p : ℝ) / n * Gb) ≤ EgsV n p V u G := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast h.hp
  obtain ⟨⟨i1, b1⟩, -, -⟩ := noise_expect (k := k) h.hn h.hp
  obtain ⟨i2, b2⟩ := opn_sq_integral_le (k := k) h.hn h.hp
  have hgi := gsV_integrable h one_pos hG
  have hBi := Bnd_integrable h.hn h.hp u V a b
  have hBG : Integrable (fun ω => -(Bnd n u V a b ω + (p : ℝ) * Gb)) (gam n p k) :=
    (hBi.add (integrable_const ((p : ℝ) * Gb))).neg
  have hm := integral_mono hBG hgi fun ω => by
    have := (abs_le.1 (gsV_abs_le h one_pos hG ω)).1
    show -(Bnd n u V a b ω + (p : ℝ) * Gb) ≤ gsV n p V u G ω
    linarith
  rw [integral_neg, integral_add hBi (integrable_const _), integral_const] at hm
  simp only [probReal_univ, smul_eq_mul, one_mul] at hm
  have hB : ∫ ω, Bnd n u V a b ω ∂gam n p k = |sepPhi n u 0| + a * √(n : ℝ) * √(s2V V) * ∫ ω, Wop ω ∂gam n p k +
      b * s2V V * ∫ ω, Wop ω ^ 2 ∂gam n p k := by
    have e : Bnd (p := p) n u V a b = fun ω : Noise n p k → ℝ => |sepPhi n u 0| +
        (a * √(n : ℝ) * √(s2V V)) * Wop ω + (b * s2V V) * Wop (p := p) ω ^ 2 := by
      funext ω; simp only [Bnd]
      rw [div_pow, Real.sq_sqrt hpr.le, Real.sqrt_mul (s2V_nonneg V)]
      field_simp
    rw [e]
    have ia : Integrable (fun ω : Noise n p k → ℝ => |sepPhi n u 0| + (a * √(n : ℝ) * √(s2V V)) * Wop ω)
        (gam n p k) := (integrable_const _).add (i1.const_mul _)
    have ib : Integrable (fun ω : Noise n p k → ℝ => (b * s2V V) * Wop (p := p) ω ^ 2) (gam n p k) :=
      i2.const_mul _
    have ic : Integrable (fun ω : Noise n p k → ℝ => (a * √(n : ℝ) * √(s2V V)) * Wop ω) (gam n p k) :=
      i1.const_mul _
    calc ∫ ω, (|sepPhi n u 0| + (a * √(n : ℝ) * √(s2V V)) * Wop ω + (b * s2V V) * Wop (p := p) ω ^ 2) ∂gam n p k
        = ∫ ω, (|sepPhi n u 0| + (a * √(n : ℝ) * √(s2V V)) * Wop ω) ∂gam n p k +
            ∫ ω, (b * s2V V) * Wop (p := p) ω ^ 2 ∂gam n p k := integral_add ia ib
      _ = |sepPhi n u 0| + ∫ ω, (a * √(n : ℝ) * √(s2V V)) * Wop (p := p) ω ∂gam n p k +
            ∫ ω, (b * s2V V) * Wop (p := p) ω ^ 2 ∂gam n p k := by
          rw [integral_add (integrable_const _) ic, integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul]
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  have hs0 : sepPhi n u 0 = n * u 0 := by
    unfold sepPhi
    simp only [show ∀ i, (0 : Mat n k) i = 0 from fun i => rfl, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have e1 : √(n : ℝ) * √(cW1 * (n + p)) = n * √(cW1 * (1 + (p : ℝ) / n)) := by
    rw [← Real.sqrt_mul hn.le, show (n : ℝ) * (cW1 * (n + p)) = n ^ 2 * (cW1 * (1 + (p : ℝ) / n)) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
  have e2 : cW2 * ((n : ℝ) + p) = n * (cW2 * (1 + (p : ℝ) / n)) := by field_simp
  have h1 : a * √(n : ℝ) * √(s2V V) * ∫ ω, Wop ω ∂gam n p k ≤ a * √(s2V V) * (n * √(cW1 * (1 + (p : ℝ) / n))) := by
    have b1' : ∫ ω, Wop ω ∂gam n p k ≤ √(cW1 * (n + p)) := b1
    have := mul_le_mul_of_nonneg_left b1' (by have := h.ha; positivity : 0 ≤ a * √(n : ℝ) * √(s2V V))
    calc a * √(n : ℝ) * √(s2V V) * ∫ ω, Wop ω ∂gam n p k ≤ a * √(n : ℝ) * √(s2V V) * √(cW1 * (n + p)) := this
      _ = a * √(s2V V) * (√(n : ℝ) * √(cW1 * (n + p))) := by ring
      _ = _ := by rw [e1]
  have h2 : b * s2V V * ∫ ω, Wop ω ^ 2 ∂gam n p k ≤ b * s2V V * (n * (cW2 * (1 + (p : ℝ) / n))) := by
    rw [← e2]
    have b2' : ∫ ω, Wop ω ^ 2 ∂gam n p k ≤ cW2 * (n + p) := b2
    exact mul_le_mul_of_nonneg_left b2' (mul_nonneg h.hb (s2V_nonneg V))
  rw [hB, hs0, abs_mul, abs_of_pos hn] at hm
  unfold EgsV
  rw [le_div_iff₀ hn]
  have e3 : -(|u 0| + a * √(s2V V) * √(cW1 * (1 + (p : ℝ) / n)) + b * s2V V * (cW2 * (1 + (p : ℝ) / n)) +
      (p : ℝ) / n * Gb) * n = -(n * |u 0| + a * √(s2V V) * (n * √(cW1 * (1 + (p : ℝ) / n))) +
        b * s2V V * (n * (cW2 * (1 + (p : ℝ) / n))) + p * Gb) := by field_simp
  rw [e3]
  linarith

end Mintypes

/-! ### The upper bound -/

section Upper

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {α lam : ℝ}

lemma tendsto_p_div_n {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) :
    Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 α⁻¹) :=
  (hs.ratio.inv₀ hα.ne').congr fun j => by rw [inv_div]

/-- **Upper bound at an interior type**, from `thm:matrix_typeall` (b), (c) and the hyperplane condition. -/
lemma upper_interior (hα : 0 < α) (hV : FinSet V μ) (hU : UnitV V) {ℓ : Loss k} (hℓ : ℓ.OK) (hlam : 0 < lam)
    {n p : ℕ → ℕ} (hs : Sizes α n p) {C : ℝ} (hb : TypeAllB α ℓ C)
    (hA : ∀ ℓ' : Loss k, ℓ'.OK → TypeAllA α lam V μ ℓ' n p) (hUsc : ∀ ℓ' : Loss k, ℓ'.OK → UscConcl α lam V μ ℓ')
    (hHub : ∀ H : KM k, H.PosDef → HuberConcl k H lam) {ν : Fin m → ℝ} (hν : IntType ν) (hder : GDer V μ ν)
    (hcv : ConvexOn ℝ (QP k) (gnu V μ ν)) {G : (Fin m → ℝ) → ℝ} (hG : ContinuousOn G (stdSimplex ℝ (Fin m)))
    {Gb : ℝ} (hGb : ∀ ν ∈ stdSimplex ℝ (Fin m), |G ν| ≤ Gb) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF <
      (Snu α lam V μ ℓ ν).toReal + G ν / α + ε := by
  obtain ⟨νp, hνp, hlim⟩ := exists_types_tendsto hV.ne (fun j => (hs.pos j).2) hs.tend hν.1
  obtain ⟨As, Bs, hst, hub⟩ := hb hV hU hlam hs hν hνp hlim
  have hhyp := hyperplane_of_convex hα hlam hder hcv hst
  have hc := thm_matrix_typeall_c_of hV hU hs hA hUsc hHub hℓ hν hνp hlim hst hub hhyp
  obtain ⟨hfin, -, -⟩ := hUsc ℓ hℓ
  obtain ⟨h1, h2⟩ := hfin ν hν.1
  set r := (Snu α lam V μ ℓ ν).toReal
  have hr : Snu α lam V μ ℓ ν = (r : EReal) := (EReal.coe_toReal h1 h2).symm
  rw [hr] at hc
  have hcR : Tendsto (fun j => Fnu (n j) (p j) lam V μ ℓ.u (νp j)) atTop (𝓝 r) := EReal.tendsto_coe.1 hc
  have hGν : Tendsto (fun j => G (νp j)) atTop (𝓝 (G ν)) :=
    (hG ν hν.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun j =>
      (hνp j).mem (hs.pos j).2⟩)
  have hsum : Tendsto (fun j => Fnu (n j) (p j) lam V μ ℓ.u (νp j) + (p j : ℝ) / n j * G (νp j)) atTop
      (𝓝 (r + α⁻¹ * G ν)) := hcR.add ((tendsto_p_div_n hα hs).mul hGν)
  have hlt : r + α⁻¹ * G ν < r + G ν / α + ε := by rw [div_eq_inv_mul]; linarith
  have hev := hsum.eventually (gt_mem_nhds hlt)
  filter_upwards [hev] with j hj
  have hn := (hs.pos j).1
  have hp := (hs.pos j).2
  obtain ⟨a, b, h⟩ := SB_of_OK hℓ hn hp hV
  have hGt : ∀ ν', IsType (p j) ν' → |G ν'| ≤ Gb := fun ν' hν' => hGb ν' (hν'.mem hp)
  refine lt_of_le_of_lt (FFG_le hn hlam hV G (hνp j) (logZG_integrable h hlam hGt)
    (logZ_integrable hn hp h.hu h.ha h.hb h.hab hlam V hV.pos (hνp j))) hj

/-- Every type is approached from the relative interior without increasing `𝒮^ν + G(ν)/α` by more than `ε`
(`lem:usc` and continuity of `G`). -/
lemma interior_approx (hm : 0 < m) {ℓ : Loss k} (hUsc : UscConcl α lam V μ ℓ) (hα : 0 < α) {G : (Fin m → ℝ) → ℝ}
    (hG : ContinuousOn G (stdSimplex ℝ (Fin m))) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {ε : ℝ}
    (hε : 0 < ε) : ∃ ν', IntType ν' ∧
      (Snu α lam V μ ℓ ν').toReal + G ν' / α < (Snu α lam V μ ℓ ν).toReal + G ν / α + ε := by
  obtain ⟨hfin, husc, -⟩ := hUsc
  set ū : Fin m → ℝ := fun _ => (m : ℝ)⁻¹
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hū : ū ∈ stdSimplex ℝ (Fin m) := ⟨fun _ => by positivity, by simp [ū, hmr.ne']⟩
  set w : ℝ → Fin m → ℝ := fun t => (1 - t) • ν + t • ū
  have hw0 : w 0 = ν := by simp [w]
  have hwc : Continuous w := by
    simp only [w]; fun_prop
  have hws : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ∈ stdSimplex ℝ (Fin m) := fun t ht =>
    convex_stdSimplex ℝ (Fin m) hν hū (by linarith [ht.2]) ht.1 (by ring)
  have hwi : ∀ t ∈ Set.Ioc (0 : ℝ) 1, IntType (w t) := fun t ht => ⟨hws t ⟨ht.1.le, ht.2⟩, fun x => by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ū]
    have := hν.1 x
    have : 0 ≤ (1 - t) * ν x := mul_nonneg (by linarith [ht.2]) this
    have : 0 < t * (m : ℝ)⁻¹ := by have := ht.1; positivity
    linarith⟩
  obtain ⟨h1, h2⟩ := hfin ν hν
  set r := (Snu α lam V μ ℓ ν).toReal
  have hr : Snu α lam V μ ℓ ν = (r : EReal) := (EReal.coe_toReal h1 h2).symm
  have hT : Tendsto w (𝓝[>] 0) (𝓝[stdSimplex ℝ (Fin m)] ν) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hwc.continuousAt (x := 0)).tendsto; rw [hw0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hws t ⟨ht.1.le, ht.2⟩
  have hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), Snu α lam V μ ℓ (w t) < ((r + ε / 2 : ℝ) : EReal) := by
    have := husc ν hν ((r + ε / 2 : ℝ) : EReal) (by
      show Snu α lam V μ ℓ ν < ((r + ε / 2 : ℝ) : EReal)
      rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith))
    exact hT this
  have hGe : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (w t) < G ν + α * (ε / 2) := by
    have := (hG ν hν).tendsto.eventually (gt_mem_nhds (by nlinarith : G ν < G ν + α * (ε / 2)))
    exact hT this
  obtain ⟨t, ⟨hSt, hGt⟩, htI⟩ := ((hS.and hGe).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨w t, hwi t htI, ?_⟩
  obtain ⟨h1', h2'⟩ := hfin (w t) (hws t ⟨htI.1.le, htI.2⟩)
  have hSr : (Snu α lam V μ ℓ (w t)).toReal < r + ε / 2 := by
    rw [← EReal.coe_toReal h1' h2'] at hSt
    exact EReal.coe_lt_coe_iff.1 hSt
  have hGr : G (w t) / α < G ν / α + ε / 2 := by
    rw [div_lt_iff₀ hα]
    have : (G ν / α + ε / 2) * α = G ν + α * (ε / 2) := by field_simp
    linarith
  linarith

/-- **Upper bound at every type** (relative interior and boundary). -/
lemma upper_all (hα : 0 < α) (hV : FinSet V μ) (hU : UnitV V) {ℓ : Loss k} (hℓ : ℓ.OK) (hlam : 0 < lam)
    {n p : ℕ → ℕ} (hs : Sizes α n p) {C : ℝ} (hb : TypeAllB α ℓ C)
    (hA : ∀ ℓ' : Loss k, ℓ'.OK → TypeAllA α lam V μ ℓ' n p) (hUsc : ∀ ℓ' : Loss k, ℓ'.OK → UscConcl α lam V μ ℓ')
    (hHub : ∀ H : KM k, H.PosDef → HuberConcl k H lam) (hder : ∀ ν, IntType ν → GDer V μ ν)
    (hC : HypCtype V μ) {G : (Fin m → ℝ) → ℝ} (hG : ContinuousOn G (stdSimplex ℝ (Fin m)))
    {Gb : ℝ} (hGb : ∀ ν ∈ stdSimplex ℝ (Fin m), |G ν| ≤ Gb) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF <
      (Snu α lam V μ ℓ ν).toReal + G ν / α + ε := by
  obtain ⟨ν', hν', hlt⟩ := interior_approx hV.ne (hUsc ℓ hℓ) hα hG hν (by linarith : 0 < ε / 2)
  filter_upwards [upper_interior hα hV hU hℓ hlam hs hb hA hUsc hHub hν' (hder ν' hν') (hC ν' hν') hG hGb
    (by linarith : 0 < ε / 2)] with j hj
  linarith

end Upper

/-! ### Assembly -/

section Assembly

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {α : ℝ}

/-- The inputs of `cor:matrix_compact` (a), (b) that are other claims of the paper. -/
structure CompactInputs (α : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) : Prop where
  hA : ∀ lam > 0, ∀ ℓ' : Loss k, ℓ'.OK → ∀ {n p : ℕ → ℕ}, Sizes α n p → TypeAllA α lam V μ ℓ' n p
  hUsc : ∀ lam > 0, ∀ ℓ' : Loss k, ℓ'.OK → UscConcl α lam V μ ℓ'
  hHub : ∀ lam > 0, ∀ H : KM k, H.PosDef → HuberConcl k H lam
  hb : ∃ C, TypeAllB α ℓ C
  hder : ∀ ν, IntType ν → GDer V μ ν

lemma G_bound {G : (Fin m → ℝ) → ℝ} (hG : ContinuousOn G (stdSimplex ℝ (Fin m))) :
    ∃ Gb, 0 ≤ Gb ∧ ∀ ν ∈ stdSimplex ℝ (Fin m), |G ν| ≤ Gb := by
  obtain ⟨C, hC⟩ := (isCompact_stdSimplex ℝ (Fin m)).exists_bound_of_continuousOn hG
  exact ⟨max C 0, le_max_right _ _, fun ν hν => (hC ν hν).trans (le_max_left _ _)⟩

lemma uniform_simplex (hm : 0 < m) : (fun _ : Fin m => (m : ℝ)⁻¹) ∈ stdSimplex ℝ (Fin m) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  exact ⟨fun _ => by positivity, by simp [hmr.ne']⟩

/-- The soft minimum converges to `inf_ν [𝒮^ν + G(ν)/α]` (`cor:matrix_compact` (a), (b), first claim). -/
theorem compact_ab_soft (hV : FinSet V μ) (hU : UnitV V) (hC : HypCtype V μ) (hα : 0 < α) {ℓ : Loss k}
    (hℓ : ℓ.OK) {G : (Fin m → ℝ) → ℝ} (hG : ContinuousOn G (stdSimplex ℝ (Fin m)))
    (hI : CompactInputs α V μ ℓ) {lam : ℝ} (hlam : 0 < lam) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    Tendsto (fun j => (((Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF : ℝ) : EReal)) atTop
      (𝓝 (infS α lam V μ ℓ G)) := by
  obtain ⟨Gb, hGb0, hGb⟩ := G_bound hG
  obtain ⟨C, hb⟩ := hI.hb
  have hfin := (hI.hUsc lam hlam ℓ hℓ).1
  set F := fun j => (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF
  set f : (Fin m → ℝ) → ℝ := fun ν => (Snu α lam V μ ℓ ν).toReal + G ν / α
  have hf : ∀ ν ∈ stdSimplex ℝ (Fin m), Snu α lam V μ ℓ ν + ((G ν / α : ℝ) : EReal) = ((f ν : ℝ) : EReal) := by
    intro ν hν
    obtain ⟨h1, h2⟩ := hfin ν hν
    simp only [f, EReal.coe_add, EReal.coe_toReal h1 h2]
  have hIle : ∀ ν ∈ stdSimplex ℝ (Fin m), infS α lam V μ ℓ G ≤ ((f ν : ℝ) : EReal) := fun ν hν => by
    rw [← hf ν hν]; exact iInf₂_le ν hν
  -- the lower bound
  have hL : ∀ ε > 0, ∀ᶠ j in atTop, infS α lam V μ ℓ G ≤ ((F j + ε : ℝ) : EReal) := by
    intro ε hε
    have h1 := lower_types hα hV hU hℓ hlam (fun H hH => hI.hHub lam hlam H hH) hGb hs
      (by linarith : 0 < ε / 3)
    have h2 := hI.hA lam hlam ℓ hℓ hs (ε / 3) (by linarith)
    have h3 : ∀ᶠ j in atTop, |(p j : ℝ) / n j - α⁻¹| * Gb < ε / 3 := by
      have : Tendsto (fun j => |(p j : ℝ) / n j - α⁻¹| * Gb) atTop (𝓝 (|α⁻¹ - α⁻¹| * Gb)) :=
        (((tendsto_p_div_n hα hs).sub tendsto_const_nhds).abs).mul_const _
      rw [sub_self, abs_zero, zero_mul] at this
      exact this.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2, h3] with j ⟨ν, hν, hle⟩ hA' h3'
    have hνs := hν.mem (hs.pos j).2
    obtain ⟨g1, g2⟩ := hfin ν hνs
    have hS := hA' ν hν
    rw [← EReal.coe_toReal g1 g2, EReal.coe_le_coe_iff] at hS
    have hGd : G ν / α ≤ (p j : ℝ) / n j * G ν + ε / 3 := by
      have : |G ν / α - (p j : ℝ) / n j * G ν| ≤ |(p j : ℝ) / n j - α⁻¹| * Gb := by
        rw [show G ν / α - (p j : ℝ) / n j * G ν = -(((p j : ℝ) / n j - α⁻¹) * G ν) by ring, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_left (hGb ν hνs) (abs_nonneg _)
      linarith [(abs_le.1 this).2]
    refine (hIle ν hνs).trans (EReal.coe_le_coe_iff.2 ?_)
    simp only [f]; linarith
  -- the upper bound
  have hUp : ∀ ν ∈ stdSimplex ℝ (Fin m), ∀ ε > 0, ∀ᶠ j in atTop, F j < f ν + ε := fun ν hν ε hε =>
    upper_all hα hV hU hℓ hlam hs hb (fun ℓ' h => hI.hA lam hlam ℓ' h hs) (hI.hUsc lam hlam)
      (fun H hH => hI.hHub lam hlam H hH) hI.hder hC hG hGb hν hε
  have hItop : infS α lam V μ ℓ G ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hIle _ (uniform_simplex hV.ne))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hax, hxI⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    obtain ⟨y, hxy, hyI⟩ := EReal.lt_iff_exists_real_btwn.1 hxI
    have hxy' : x < y := EReal.coe_lt_coe_iff.1 hxy
    filter_upwards [hL (y - x) (by linarith)] with j hj
    have : (y : EReal) < ((F j + (y - x) : ℝ) : EReal) := lt_of_lt_of_le hyI hj
    have := EReal.coe_lt_coe_iff.1 this
    exact lt_trans hax (EReal.coe_lt_coe_iff.2 (by linarith))
  · obtain ⟨ν, hν, hνa⟩ : ∃ ν ∈ stdSimplex ℝ (Fin m), Snu α lam V μ ℓ ν + ((G ν / α : ℝ) : EReal) < a := by
      have := ha; unfold infS at this
      simpa only [iInf_lt_iff, exists_prop] using this
    rw [hf ν hν] at hνa
    obtain ⟨x, hfx, hxa⟩ := EReal.lt_iff_exists_real_btwn.1 hνa
    have hfx' : f ν < x := EReal.coe_lt_coe_iff.1 hfx
    filter_upwards [hUp ν hν (x - f ν) (by linarith)] with j hj
    exact lt_trans (EReal.coe_lt_coe_iff.2 (by linarith)) hxa

lemma p_div_n_le {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) : ∀ᶠ j in atTop, (p j : ℝ) / n j ≤ 2 / α := by
  have := (tendsto_p_div_n hα hs).eventually (ge_mem_nhds (by
    have : α⁻¹ < 2 / α := by rw [div_eq_mul_inv]; have := inv_pos.2 hα; linarith
    exact this))
  exact this

/-- **`cor:matrix_compact` (a), (b), zero temperature**, from the soft-minimum limits. -/
theorem compact_ab_zero (hV : FinSet V μ) (hU : UnitV V) (hC : HypCtype V μ) (hα : 0 < α) {ℓ : Loss k}
    (hℓ : ℓ.OK) {G : (Fin m → ℝ) → ℝ} (hG : ContinuousOn G (stdSimplex ℝ (Fin m)))
    (hI : CompactInputs α V μ ℓ) :
    ∃ L : ℝ, Tendsto (fun lam => infS α lam V μ ℓ G) atTop (𝓝 (L : EReal)) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) V ℓ.u G) atTop (𝓝 L) := by
  obtain ⟨Gb, hGb0, hGb⟩ := G_bound hG
  obtain ⟨a, b, ha, hb, hcont, hab⟩ := Loss.bound hℓ
  have hSB : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ j, SBSet (n j) (p j) V μ ℓ.u a b := fun hs j =>
    ⟨(hs.pos j).1, (hs.pos j).2, hV, ha, hb, hcont, hab _⟩
  have hGt : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ j, ∀ ν, IsType (p j) ν → |G ν| ≤ Gb :=
    fun hs j ν hν => hGb ν (hν.mem (hs.pos j).2)
  set μmin := univ.inf' (univ_nonempty_iff.2 ⟨⟨0, hV.ne⟩⟩) μ
  have hμ1 : μmin ≤ 1 := by
    refine (Finset.inf'_le μ (mem_univ ⟨0, hV.ne⟩)).trans ?_
    rw [← hV.sum]
    exact Finset.single_le_sum (fun x _ => (hV.pos x).le) (mem_univ _)
  have hμ0 : 0 < μmin := by
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' (univ_nonempty_iff.2 ⟨⟨0, hV.ne⟩⟩) μ
    have e : μmin = μ x := hx
    rw [e]; exact hV.pos x
  have hlogμ : 0 ≤ -log μmin := by have := Real.log_nonpos hμ0.le hμ1; linarith
  set K0 := 2 / α * (-log μmin)
  have hK0 : 0 ≤ K0 := by positivity
  -- the exchange bounds, eventually
  have hX : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ lam > 0, ∀ᶠ j in atTop,
      EgsV (n j) (p j) V ℓ.u G ≤ (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF ∧
      (Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF ≤ EgsV (n j) (p j) V ℓ.u G + K0 / lam := by
    intro n p hs lam hlam
    filter_upwards [p_div_n_le hα hs] with j hj
    obtain ⟨e1, e2⟩ := FFG_exchange (hSB hs j) hlam (hGt hs j)
    refine ⟨e1, e2.trans ?_⟩
    have : (p j : ℝ) / n j * -log μmin / lam ≤ K0 / lam :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj hlogμ) hlam.le
    linarith
  -- a lower bound on the ground state
  set B := |ℓ.u 0| + a * √(s2V V) * √(cW1 * (1 + 2 / α)) + b * s2V V * (cW2 * (1 + 2 / α)) + 2 / α * Gb
  have hcW1 : 0 ≤ cW1 := by
    unfold cW1; have : 0 ≤ GaussianComparison.Gauss.gm 1 := by
      unfold GaussianComparison.Gauss.gm; exact integral_nonneg fun t => (even_two_mul 1).pow_nonneg t
    linarith
  have hcW2 : 0 ≤ cW2 := by
    unfold cW2; have : 0 ≤ GaussianComparison.Gauss.gm 1 := by
      unfold GaussianComparison.Gauss.gm; exact integral_nonneg fun t => (even_two_mul 1).pow_nonneg t
    linarith
  have hB : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ᶠ j in atTop, -B ≤ EgsV (n j) (p j) V ℓ.u G := by
    intro n p hs
    filter_upwards [p_div_n_le hα hs] with j hj
    refine le_trans ?_ (EgsV_ge (hSB hs j) (hGt hs j))
    have h1 : 1 + (p j : ℝ) / n j ≤ 1 + 2 / α := by linarith
    have hpn : 0 ≤ (p j : ℝ) / n j := by positivity
    have t1 : a * √(s2V V) * √(cW1 * (1 + (p j : ℝ) / n j)) ≤ a * √(s2V V) * √(cW1 * (1 + 2 / α)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hcW1)) (by positivity)
    have t2 : b * s2V V * (cW2 * (1 + (p j : ℝ) / n j)) ≤ b * s2V V * (cW2 * (1 + 2 / α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hcW2) (mul_nonneg hb (s2V_nonneg V))
    have t3 : (p j : ℝ) / n j * Gb ≤ 2 / α * Gb := mul_le_mul_of_nonneg_right hj hGb0
    simp only [B]; linarith
  -- finiteness of `infS`
  obtain ⟨n₀, p₀, hs₀⟩ := exists_sizes hα
  have hfinS : ∀ lam > 0, infS α lam V μ ℓ G ≠ ⊤ ∧ infS α lam V μ ℓ G ≠ ⊥ := by
    intro lam hlam
    have hT := compact_ab_soft hV hU hC hα hℓ hG hI hlam hs₀
    obtain ⟨h1, h2⟩ := (hI.hUsc lam hlam ℓ hℓ).1 _ (uniform_simplex hV.ne)
    refine ⟨ne_top_of_le_ne_top (EReal.add_ne_top h1 (EReal.coe_ne_top _))
      (iInf₂_le _ (uniform_simplex hV.ne)), ?_⟩
    have hge : ((-B : ℝ) : EReal) ≤ infS α lam V μ ℓ G := by
      refine ge_of_tendsto hT ?_
      filter_upwards [hB hs₀, hX hs₀ lam hlam] with j hj hj'
      exact EReal.coe_le_coe_iff.2 (hj.trans hj'.1)
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
  set sv : ℝ → ℝ := fun lam => (infS α lam V μ ℓ G).toReal
  have hsv : ∀ lam > 0, infS α lam V μ ℓ G = ((sv lam : ℝ) : EReal) := fun lam hlam =>
    (EReal.coe_toReal (hfinS lam hlam).1 (hfinS lam hlam).2).symm
  -- the key estimate
  have hkey : ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ lam > 0, ∀ η > 0, ∀ᶠ j in atTop,
      |EgsV (n j) (p j) V ℓ.u G - sv lam| ≤ K0 / lam + η := by
    intro n p hs lam hlam η hη
    have hT := compact_ab_soft hV hU hC hα hℓ hG hI hlam hs
    rw [hsv lam hlam] at hT
    have hT' := EReal.tendsto_coe.1 hT
    filter_upwards [hX hs lam hlam, (Metric.tendsto_nhds.1 hT') η hη] with j hj hj'
    rw [Real.dist_eq, abs_lt] at hj'
    rw [abs_le]; constructor <;> linarith [hj.1, hj.2]
  -- Cauchy in `λ`
  have hcl : ∀ lam > 0, ∀ lam' > 0, |sv lam - sv lam'| ≤ K0 / lam + K0 / lam' := by
    intro lam hlam lam' hlam'
    refine le_of_forall_pos_lt_add fun η hη => ?_
    obtain ⟨j, hj1, hj2⟩ := ((hkey hs₀ lam hlam (η / 3) (by linarith)).and
      (hkey hs₀ lam' hlam' (η / 3) (by linarith))).exists
    have := abs_sub_le (sv lam) (EgsV (n₀ j) (p₀ j) V ℓ.u G) (sv lam')
    rw [abs_sub_comm] at hj1
    linarith
  have hcau : CauchySeq fun N : ℕ => sv (N + 1) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * K0 / ε)
    refine ⟨N, fun N' hN' => ?_⟩
    rw [Real.dist_eq]
    have hpos : (0 : ℝ) < N + 1 := by positivity
    have hpos' : (0 : ℝ) < N' + 1 := by positivity
    have h := hcl (N' + 1) hpos' (N + 1) hpos
    have hle : (N : ℝ) + 1 ≤ N' + 1 := by exact_mod_cast Nat.add_le_add_right hN' 1
    have h1 : K0 / ((N' : ℝ) + 1) ≤ K0 / ((N : ℝ) + 1) := div_le_div_of_nonneg_left hK0 hpos hle
    have h2 : K0 / ((N : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ hpos]
      have : 2 * K0 / ε < N + 1 := by linarith
      rw [div_lt_iff₀ hε] at this; linarith
    push_cast at h
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have hsvL : ∀ lam > 0, |sv lam - L| ≤ K0 / lam := by
    intro lam hlam
    have hlim : Tendsto (fun N : ℕ => |sv lam - sv ((N : ℝ) + 1)|) atTop (𝓝 |sv lam - L|) :=
      (tendsto_const_nhds.sub hL).abs
    have hb2 : Tendsto (fun N : ℕ => K0 / lam + K0 / ((N : ℝ) + 1)) atTop (𝓝 (K0 / lam + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    rw [add_zero] at hb2
    exact le_of_tendsto_of_tendsto' hlim hb2 fun N => hcl lam hlam _ (by positivity)
  refine ⟨L, ?_, fun {n p} hs => ?_⟩
  · have hsvT : Tendsto sv atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨2 * K0 / ε + 1, fun lam hlam => ?_⟩
      have hl0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (hsvL lam hl0) ?_
      rw [div_lt_iff₀ hl0]
      have : 2 * K0 / ε < lam := by linarith
      rw [div_lt_iff₀ hε] at this; nlinarith
    refine (EReal.tendsto_coe.2 hsvT).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    exact (hsv lam hlam).symm
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set lam := 4 * K0 / ε + 1
    have hl0 : 0 < lam := by positivity
    have hKl : K0 / lam < ε / 4 := by
      rw [div_lt_iff₀ hl0]
      have : 4 * K0 / ε * ε = 4 * K0 := by field_simp
      nlinarith
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hkey hs lam hl0 (ε / 4) (by linarith))
    refine ⟨J, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have h1 := hJ j hj
    have h2 := hsvL lam hl0
    have := abs_sub_le (EgsV (n j) (p j) V ℓ.u G) (sv lam) L
    linarith

end Assembly

/-! ### `cor:matrix_compact` -/

/-- **`cor:matrix_compact` (a), (b)**, from its inputs (`CompactInputs`, as hypotheses). -/
theorem cor_matrix_compact_ab_of {α : ℝ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ)
    (hU : UnitV V) (hC : HypCtype V μ) (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) {G : (Fin m → ℝ) → ℝ}
    (hG : ContinuousOn G (stdSimplex ℝ (Fin m))) (hI : CompactInputs α V μ ℓ) :
    (∀ lam > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => (((Sys.mk lam (prodMG (p j) lam V μ G) fun _ => sepPhi (n j) ℓ.u).FF : ℝ) : EReal)) atTop
        (𝓝 (infS α lam V μ ℓ G))) ∧
    ∃ L : ℝ, Tendsto (fun lam => infS α lam V μ ℓ G) atTop (𝓝 (L : EReal)) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) V ℓ.u G) atTop (𝓝 L) :=
  ⟨fun lam hlam n p hs => compact_ab_soft hV hU hC hα hℓ hG hI hlam hs, compact_ab_zero hV hU hC hα hℓ hG hI⟩

-- `cor_matrix_compact_ab` is proved in `ProductCor.lean`.

-- `cor_matrix_compact_two` is proved in `ProductCor.lean`.

-- `cor_matrix_compact_c_lim` is proved in `ProductCor.lean`.

end GaussianComparison.Cascade
