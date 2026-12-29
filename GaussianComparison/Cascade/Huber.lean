/-
Paper V, `lem:huber` (truncation of quadratic losses).

The free-energy part follows the paper: Jensen's inequality reduces the gap to the Gibbs averages of `(u − u_T)(Y_i)`,
one row at a time; for row `i` the Gibbs measure is `P(· e^{−λh_T(s)})/P(e^{−λh_T(s)})` with `P` the Gibbs measure of the
other rows, which does not depend on row `i` of `X`; the tail bound `gibbs_tail` and a fourth moment finish it. No
exchangeability of the rows is used: every row is bounded in the same way.
-/
import GaussianComparison.Cascade.Cavity
import GaussianComparison.Cascade.TypeMod
import GaussianComparison.Cascade.TinQuadLip

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m : ℕ}

/-! ### The Huber function -/

lemma hTr_le_sq (T s : ℝ) : hTr T s ≤ s ^ 2 / 2 := by
  unfold hTr; split_ifs with h
  · exact le_rfl
  · nlinarith [sq_nonneg (s - T)]

lemma hTr_ge {T s : ℝ} (hT : 0 ≤ T) (hs : T < s) : T * s / 2 ≤ hTr T s := by
  unfold hTr; rw [if_neg (not_le.2 hs)]; nlinarith

lemma sq_sub_hTr {T s : ℝ} (hT : 0 ≤ T) :
    s ^ 2 / 2 - hTr T s ≤ if T < s then s ^ 2 / 2 else 0 := by
  unfold hTr
  split_ifs with h1 h2 h2
  · linarith
  · simp
  · push Not at h1; nlinarith
  · push Not at h1; linarith

lemma hTr_mono_lip {T s s' : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (hss : s ≤ s') :
    0 ≤ hTr T s' - hTr T s ∧ hTr T s' - hTr T s ≤ T * (s' - s) := by
  unfold hTr
  split_ifs with h1 h2 h2 <;> constructor <;> nlinarith

lemma hTr_lip {T s s' : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |hTr T s - hTr T s'| ≤ T * |s - s'| := by
  rcases le_total s s' with h | h
  · obtain ⟨h1, h2⟩ := hTr_mono_lip hT hs h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact h2
  · obtain ⟨h1, h2⟩ := hTr_mono_lip hT hs' h
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; exact h2

/-! ### The tail of the Gibbs measure -/

lemma sq_exp_le {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) : s ^ 2 * exp (-(a * s)) ≤ 2 / a ^ 2 := by
  have h1 : (a * s) ^ 2 / 2 ≤ exp (a * s) := by
    have := Real.quadratic_le_exp_of_nonneg (mul_nonneg ha.le hs)
    nlinarith [mul_nonneg ha.le hs]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  nlinarith [sq_nonneg s, sq_nonneg a]

/-- **The tail bound** of the proof of `lem:huber`: for a probability vector `P` and values `s ≥ 0`, with
`D = Σ P_c s_c²`, the Gibbs measure `P(· e^{−λh_T(s)})/P(e^{−λh_T(s)})` gives `½s²1{s>T}` at most
`16/(λT)² + 2D²/T²`. -/
lemma gibbs_tail {ι : Type*} (S : Finset ι) (P s : ι → ℝ) (hP : ∀ c ∈ S, 0 ≤ P c) (hP1 : ∑ c ∈ S, P c = 1)
    (hs : ∀ c, 0 ≤ s c) {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    ∑ c ∈ S, P c * exp (-(lam * hTr T (s c))) * (if T < s c then s c ^ 2 / 2 else 0) ≤
      (16 / (lam ^ 2 * T ^ 2) + 2 * (∑ c ∈ S, P c * s c ^ 2) ^ 2 / T ^ 2) *
        ∑ c ∈ S, P c * exp (-(lam * hTr T (s c))) := by
  set D := ∑ c ∈ S, P c * s c ^ 2 with hD
  set Z := ∑ c ∈ S, P c * exp (-(lam * hTr T (s c))) with hZ
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun c hc => mul_nonneg (hP c hc) (sq_nonneg _)
  -- Jensen: `Z ≥ e^{−λD/2}`
  have hZ0 : exp (-(lam * D / 2)) ≤ Z := by
    have hj := (convexOn_exp.map_sum_le (t := S) (w := P) (p := fun c => -(lam * hTr T (s c))) hP hP1
      (fun c _ => Set.mem_univ _))
    simp only [smul_eq_mul] at hj
    refine le_trans (Real.exp_le_exp.2 ?_) hj
    have : ∀ c ∈ S, P c * (-(lam * (s c ^ 2 / 2))) ≤ P c * -(lam * hTr T (s c)) := fun c hc =>
      mul_le_mul_of_nonneg_left (by nlinarith [hTr_le_sq T (s c)]) (hP c hc)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum this)
    rw [hD, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have key : ∀ c ∈ S, P c * exp (-(lam * hTr T (s c))) * (if T < s c then s c ^ 2 / 2 else 0) ≤
      P c * (16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2))) +
        2 * D ^ 2 / T ^ 2 * (P c * exp (-(lam * hTr T (s c)))) := by
    intro c hc
    have hPc := hP c hc
    split_ifs with h
    · rcases le_or_gt (2 * D) (T * s c) with h2 | h2
      · -- far tail: `e^{−λh} ≤ e^{−λTs/4} e^{−λD/2}`
        have hh := hTr_ge hT.le h
        have e1 : exp (-(lam * hTr T (s c))) ≤ exp (-(lam * T / 4 * s c)) * exp (-(lam * D / 2)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
        have e2 := sq_exp_le (show 0 < lam * T / 4 by positivity) (hs c)
        have e3 : exp (-(lam * hTr T (s c))) * (s c ^ 2 / 2) ≤
            16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)) := by
          calc exp (-(lam * hTr T (s c))) * (s c ^ 2 / 2)
              ≤ exp (-(lam * T / 4 * s c)) * exp (-(lam * D / 2)) * (s c ^ 2 / 2) :=
                mul_le_mul_of_nonneg_right e1 (by positivity)
            _ = (s c ^ 2 * exp (-(lam * T / 4 * s c))) / 2 * exp (-(lam * D / 2)) := by ring
            _ ≤ (2 / (lam * T / 4) ^ 2) / 2 * exp (-(lam * D / 2)) :=
                mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
            _ = 16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)) := by field_simp; ring
        have := mul_le_mul_of_nonneg_left e3 hPc
        have h0 : 0 ≤ 2 * D ^ 2 / T ^ 2 * (P c * exp (-(lam * hTr T (s c)))) := by positivity
        nlinarith
      · -- `T < s < 2D/T`: `s² ≤ 4D²/T²`
        have hsT : s c ^ 2 / 2 ≤ 2 * D ^ 2 / T ^ 2 := by
          have : s c < 2 * D / T := by rw [lt_div_iff₀ hT]; linarith
          have h0 : 0 ≤ s c := hs c
          rw [le_div_iff₀ (by positivity)]
          have : s c * T < 2 * D := by linarith [(lt_div_iff₀ hT).1 this]
          have := mul_self_lt_mul_self (mul_nonneg h0 hT.le) this
          nlinarith
        have h0 : 0 ≤ P c * (16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2))) := by positivity
        have := mul_le_mul_of_nonneg_left hsT (mul_nonneg hPc (exp_pos (-(lam * hTr T (s c)))).le)
        nlinarith
    · rw [mul_zero]; positivity
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul, ← Finset.mul_sum, add_mul]
  have : 16 / (lam ^ 2 * T ^ 2) * exp (-(lam * D / 2)) ≤ 16 / (lam ^ 2 * T ^ 2) * Z :=
    mul_le_mul_of_nonneg_left hZ0 (by positivity)
  linarith

/-! ### Jensen's inequality for partition functions -/

/-- `log Z₁ − log Z₂ ≤ ⟨E₁ − E₂⟩₁` for weighted finite sums. -/
lemma log_sum_gap {ι : Type*} (S : Finset ι) (w E₁ E₂ : ι → ℝ) (hw : ∀ c ∈ S, 0 ≤ w c)
    (hpos : 0 < ∑ c ∈ S, w c * exp (E₁ c)) :
    log (∑ c ∈ S, w c * exp (E₁ c)) - log (∑ c ∈ S, w c * exp (E₂ c)) ≤
      ∑ c ∈ S, w c * exp (E₁ c) / (∑ c' ∈ S, w c' * exp (E₁ c')) * (E₁ c - E₂ c) := by
  set Z := ∑ c ∈ S, w c * exp (E₁ c)
  set P := fun c => w c * exp (E₁ c) / Z
  have hP : ∀ c ∈ S, 0 ≤ P c := fun c hc => div_nonneg (mul_nonneg (hw c hc) (exp_pos _).le) hpos.le
  have hP1 : ∑ c ∈ S, P c = 1 := by simp only [P]; rw [← Finset.sum_div, div_self hpos.ne']
  have hj := convexOn_exp.map_sum_le (t := S) (w := P) (p := fun c => E₂ c - E₁ c) hP hP1
    (fun c _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  have e2 : ∑ c ∈ S, w c * exp (E₂ c) = Z * ∑ c ∈ S, P c * exp (E₂ c - E₁ c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [P]; rw [Real.exp_sub]; field_simp
  have hpos2 : 0 < ∑ c ∈ S, P c * exp (E₂ c - E₁ c) :=
    lt_of_lt_of_le (exp_pos _) hj
  rw [e2, Real.log_mul hpos.ne' hpos2.ne']
  have := Real.log_le_log (exp_pos _) hj
  rw [Real.log_exp] at this
  have e3 : ∑ c ∈ S, P c * (E₂ c - E₁ c) = -∑ c ∈ S, P c * (E₁ c - E₂ c) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ => by ring
  simp only [P] at this e3 ⊢
  linarith

/-! ### The truncated loss -/

/-- `yᵀHy`. -/
def qfH (H : KM k) (y : Fin k → ℝ) : ℝ := y ⬝ᵥ (H *ᵥ y)

lemma qfH_nonneg {H : KM k} (hH : H.PosSemidef) (y : Fin k → ℝ) : 0 ≤ qfH H y := by
  have := hH.dotProduct_mulVec_nonneg y; simpa [qfH] using this

lemma continuous_hTr (T : ℝ) : Continuous (hTr T) := by
  unfold hTr
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun s hs => ?_
  rw [hs]; ring

lemma quadU_eq {H : KM k} (hH : H.PosSemidef) (y : Fin k → ℝ) : quadU H y = √(qfH H y) ^ 2 / 2 := by
  rw [Real.sq_sqrt (qfH_nonneg hH y), quadU, qfH]; ring

lemma uTr_le_quadU {H : KM k} (hH : H.PosSemidef) (T : ℝ) (y : Fin k → ℝ) : uTr H T y ≤ quadU H y := by
  rw [quadU_eq hH]; exact hTr_le_sq T _

lemma sqrt_qfH_eq {H : KM k} (hH : H.PosSemidef) (y : Fin k → ℝ) :
    √(qfH H y) = ‖(WithLp.toLp 2 (msq H *ᵥ y) : EuclideanSpace ℝ (Fin k))‖ := by
  rw [EuclideanSpace.norm_eq, qfH, ← msq_dot_msq hH]
  congr 1
  simp only [dotProduct, Real.norm_eq_abs, pow_two, abs_mul_abs_self]

lemma norm_toLp_le (v : Fin k → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ ≤ ∑ a, |v a| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  rw [pow_two (∑ a, |v a|), Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [pow_two]
  exact Finset.single_le_sum (f := fun b => |v a| * |v b|) (fun b _ => by positivity) (Finset.mem_univ a)

lemma sqrt_qfH_lip {H : KM k} (hH : H.PosSemidef) (y y' : Fin k → ℝ) :
    |√(qfH H y) - √(qfH H y')| ≤ (∑ a, ∑ b, |msq H a b|) * ‖y - y'‖ := by
  rw [sqrt_qfH_eq hH, sqrt_qfH_eq hH]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← WithLp.toLp_sub, ← Matrix.mulVec_sub]
  refine (norm_toLp_le _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by
    have := norm_le_pi_norm (y - y') b; rwa [Real.norm_eq_abs] at this) (abs_nonneg _)

lemma uTr_lip {H : KM k} (hH : H.PosSemidef) {T : ℝ} (hT : 0 ≤ T) :
    ∃ c, LipschitzWith c (uTr H T) := by
  set cB := ∑ a, ∑ b, |msq H a b|
  have hcB : 0 ≤ cB := by positivity
  refine ⟨⟨T * cB, mul_nonneg hT hcB⟩, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
  simp only [Real.dist_eq, NNReal.coe_mk, uTr]
  have h1 := hTr_lip hT (Real.sqrt_nonneg (y ⬝ᵥ (H *ᵥ y))) (Real.sqrt_nonneg (y' ⬝ᵥ (H *ᵥ y')))
  have h2 := sqrt_qfH_lip hH y y'
  simp only [qfH] at h2
  rw [dist_eq_norm]
  calc _ ≤ T * |√(y ⬝ᵥ (H *ᵥ y)) - √(y' ⬝ᵥ (H *ᵥ y'))| := h1
    _ ≤ T * (cB * ‖y - y'‖) := mul_le_mul_of_nonneg_left h2 hT
    _ = _ := by show T * (cB * ‖y - y'‖) = (T * cB) * ‖y - y'‖; ring

/-! ### Fourth moments -/

/-- `C₄ = E g⁴` for a standard Gaussian. -/
def C4 : ℝ := ∫ x : ℝ, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1

lemma integrable_pow4_gauss : Integrable (fun x : ℝ => x ^ 4) (ProbabilityTheory.gaussianReal 0 1) := by
  have h := (ProbabilityTheory.memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) ((4 : ℕ) : ENNReal)
    (by simp)).integrable_norm_pow (by norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [id_eq, Real.norm_eq_abs]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

lemma C4_nonneg : 0 ≤ C4 := integral_nonneg fun x => by positivity

/-- A linear form of a standard Gaussian vector: `E(b·ω)⁴ = |b|⁴ C₄`. -/
lemma gauss_lin4 {E : Type*} [Fintype E] [DecidableEq E] (b : E → ℝ) :
    Integrable (fun ω : E → ℝ => (∑ e, b e * ω e) ^ 4) (gaussV (E := E) 1) ∧
      ∫ ω, (∑ e, b e * ω e) ^ 4 ∂gaussV (E := E) 1 = (∑ e, b e ^ 2) ^ 2 * C4 := by
  set v : NNReal := ⟨∑ e, b e ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ with hv
  set M : Matrix Unit E ℝ := Matrix.of fun _ e => b e
  have hM : M * Mᵀ = (v : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      Subsingleton.elim i j, if_true, smul_eq_mul, mul_one, hv, pow_two]
    rfl
  have hmap := map_lin_gaussV M v hM
  have hcont : Continuous fun ω : E → ℝ => M *ᵥ ω := by
    refine continuous_pi fun i => ?_; simp only [mulVec, dotProduct]; fun_prop
  have e1 : (fun ω : E → ℝ => (∑ e, b e * ω e) ^ 4) = (fun x : Unit → ℝ => x () ^ 4) ∘ fun ω => M *ᵥ ω := by
    funext ω; simp [M, mulVec, dotProduct]
  -- the law of `x ()` under `gaussV v`
  have hev : (gaussV (E := Unit) v).map (fun x : Unit → ℝ => x ()) = ProbabilityTheory.gaussianReal 0 v :=
    (measurePreserving_eval (fun _ : Unit => ProbabilityTheory.gaussianReal (0 : ℝ) v) ()).map_eq
  have hsc : (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => √(v : ℝ) * x) =
      ProbabilityTheory.gaussianReal 0 v := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt v.coe_nonneg]
  have hs4 : √(v : ℝ) ^ 4 = (v : ℝ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt v.coe_nonneg]
  have mp4 : AEStronglyMeasurable (fun x : ℝ => x ^ 4) ((ProbabilityTheory.gaussianReal 0 1).map
      (fun x : ℝ => √(v : ℝ) * x)) := (continuous_pow 4).aestronglyMeasurable
  have hint1 : Integrable (fun x : ℝ => x ^ 4) (ProbabilityTheory.gaussianReal 0 v) := by
    rw [← hsc]
    refine (integrable_map_measure mp4 (by fun_prop)).2 ?_
    have := integrable_pow4_gauss.const_mul ((v : ℝ) ^ 2)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, mul_pow, hs4]
  have ev4 : AEStronglyMeasurable (fun x : ℝ => x ^ 4) ((gaussV (E := Unit) v).map (fun x : Unit → ℝ => x ())) :=
    (continuous_pow 4).aestronglyMeasurable
  have hint2 : Integrable (fun x : Unit → ℝ => x () ^ 4) (gaussV (E := Unit) v) := by
    rw [← hev] at hint1
    exact (integrable_map_measure ev4 (measurable_pi_apply ()).aemeasurable).1 hint1
  have hval : ∫ x : Unit → ℝ, x () ^ 4 ∂gaussV (E := Unit) v = (v : ℝ) ^ 2 * C4 := by
    have h1 : ∫ x : Unit → ℝ, x () ^ 4 ∂gaussV (E := Unit) v =
        ∫ t, t ^ 4 ∂ProbabilityTheory.gaussianReal 0 v := by
      rw [← hev, integral_map (measurable_pi_apply ()).aemeasurable ev4]
    rw [h1, ← hsc, integral_map (by fun_prop) mp4, C4, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [mul_pow, hs4]
  have mq4 : AEStronglyMeasurable (fun x : Unit → ℝ => x () ^ 4) ((gaussV (E := E) 1).map fun ω => M *ᵥ ω) :=
    ((continuous_apply ()).pow 4).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [e1]
    rw [← hmap] at hint2
    exact (integrable_map_measure mq4 hcont.aemeasurable).1 hint2
  · rw [e1]
    show ∫ ω, (fun x : Unit → ℝ => x () ^ 4) (M *ᵥ ω) ∂gaussV (E := E) 1 = _
    rw [← integral_map hcont.aemeasurable mq4, hmap, hval]
    rfl

lemma qfH_sq_le (H : KM k) (y : Fin k → ℝ) :
    qfH H y ^ 2 ≤ (∑ a, ∑ b, |H a b|) ^ 2 * (k * ∑ a, y a ^ 4) := by
  set N := ∑ a, y a ^ 2
  have hN : 0 ≤ N := by positivity
  have h1 : |qfH H y| ≤ (∑ a, ∑ b, |H a b|) * N := by
    simp only [qfH, dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    have ha : y a ^ 2 ≤ N := Finset.single_le_sum (f := fun a => y a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
    have hb : y b ^ 2 ≤ N := Finset.single_le_sum (f := fun a => y a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)
    rw [show y a * (H a b * y b) = H a b * (y a * y b) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul]
    nlinarith [sq_abs (y a), sq_abs (y b), sq_nonneg (|y a| - |y b|), abs_nonneg (y a), abs_nonneg (y b)]
  have h2 : N ^ 2 ≤ k * ∑ a, y a ^ 4 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k))) (f := fun a => y a ^ 2)
    simp only [card_univ, Fintype.card_fin] at this
    refine this.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun a _ => by ring
  have hc : 0 ≤ ∑ a, ∑ b, |H a b| := by positivity
  calc qfH H y ^ 2 = |qfH H y| ^ 2 := (sq_abs _).symm
    _ ≤ ((∑ a, ∑ b, |H a b|) * N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (∑ a, ∑ b, |H a b|) ^ 2 * N ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### One row of `XR` -/

section Rows

variable {n p : ℕ}

/-- The coefficients of `(XR)_{ia}` as a linear form in the noise. -/
def bR (V : Fin m → Fin k → ℝ) (i : Fin n) (c : Fin p → Fin m) (a : Fin k) (e : Noise n p k) : ℝ :=
  Sum.elim (fun jl : Fin n × Fin p => if jl.1 = i then (√(p : ℝ))⁻¹ * V (c jl.2) a else 0) (fun _ => 0) e

lemma row_lin (V : Fin m → Fin k → ℝ) (ω : Noise n p k → ℝ) (c : Fin p → Fin m) (i : Fin n) (a : Fin k) :
    (Xc ω * rowsV V c) i a = ∑ e, bR V i c a e * ω e := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [bR, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, ite_mul, zero_mul]
  have e : ∀ x : Fin n, (∑ l : Fin p, if x = i then (√(p : ℝ))⁻¹ * V (c l) a * ω (Sum.inl (x, l)) else 0) =
      if x = i then ∑ l : Fin p, (√(p : ℝ))⁻¹ * V (c l) a * ω (Sum.inl (x, l)) else 0 := fun x => by
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq' univ i, mem_univ, if_true]
  simp only [Matrix.mul_apply, Xc, Xof, rowsV, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => by ring

lemma bR_sq (hp : 0 < p) {V : Fin m → Fin k → ℝ} (hU : UnitV V) (i : Fin n) (c : Fin p → Fin m) (a : Fin k) :
    ∑ e, bR V i c a e ^ 2 ≤ 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [bR, Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  have e : ∀ j : Fin n, ∑ l : Fin p, (if j = i then (√(p : ℝ))⁻¹ * V (c l) a else 0) ^ 2 =
      if j = i then ∑ l : Fin p, ((√(p : ℝ))⁻¹ * V (c l) a) ^ 2 else 0 := fun j => by
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq' univ i, mem_univ, if_true]
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hx : ∀ l, V (c l) a ^ 2 ≤ 1 := fun l => by
    have h1 := hU (c l)
    have : V (c l) a ^ 2 ≤ V (c l) ⬝ᵥ V (c l) := by
      rw [dotProduct]
      have := Finset.single_le_sum (f := fun b => V (c l) b * V (c l) b) (fun b _ => mul_self_nonneg _) (mem_univ a)
      simpa [pow_two] using this
    linarith
  calc ∑ l : Fin p, ((√(p : ℝ))⁻¹ * V (c l) a) ^ 2 = (p : ℝ)⁻¹ * ∑ l : Fin p, V (c l) a ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_pow, inv_pow, Real.sq_sqrt hpr.le]
    _ ≤ (p : ℝ)⁻¹ * ∑ l : Fin p, (1 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hx l)
        (by positivity)
    _ = 1 := by simp [hpr.ne']

lemma continuous_row (V : Fin m → Fin k → ℝ) (c : Fin p → Fin m) (i : Fin n) :
    Continuous fun ω : Noise n p k → ℝ => (Xc ω * rowsV V c) i :=
  (continuous_apply i).comp ((continuous_Xc (n := n) (p := p) (k := k)).matrix_mul continuous_const)

lemma continuous_qfH (H : KM k) : Continuous (qfH H) := by unfold qfH; fun_prop

lemma row4 (hp : 0 < p) {V : Fin m → Fin k → ℝ} (hU : UnitV V) (H : KM k) (c : Fin p → Fin m) (i : Fin n) :
    Integrable (fun ω => qfH H ((Xc ω * rowsV V c) i) ^ 2) (gam n p k) ∧
      ∫ ω, qfH H ((Xc ω * rowsV V c) i) ^ 2 ∂gam n p k ≤ (∑ a, ∑ b, |H a b|) ^ 2 * (k ^ 2 * C4) := by
  have hl := fun a => gauss_lin4 (E := Noise n p k) (bR V i c a)
  have hY : ∀ a, (fun ω : Noise n p k → ℝ => ((Xc ω * rowsV V c) i a) ^ 4) =
      fun ω => (∑ e, bR V i c a e * ω e) ^ 4 := fun a => funext fun ω => by rw [row_lin]
  have hint : Integrable (fun ω : Noise n p k → ℝ =>
      (∑ a, ∑ b, |H a b|) ^ 2 * (k * ∑ a, ((Xc ω * rowsV V c) i a) ^ 4)) (gam n p k) := by
    refine (Integrable.const_mul ?_ _)
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun a _ => ?_
    rw [hY a]; exact (hl a).1
  have hm : AEStronglyMeasurable (fun ω => qfH H ((Xc ω * rowsV V c) i) ^ 2) (gam n p k) :=
    (((continuous_qfH H).comp (continuous_row V c i)).pow 2).aestronglyMeasurable
  have hle : ∀ ω : Noise n p k → ℝ, qfH H ((Xc ω * rowsV V c) i) ^ 2 ≤
      (∑ a, ∑ b, |H a b|) ^ 2 * (k * ∑ a, ((Xc ω * rowsV V c) i a) ^ 4) := fun ω => qfH_sq_le H _
  have hI : Integrable (fun ω => qfH H ((Xc ω * rowsV V c) i) ^ 2) (gam n p k) :=
    hint.mono' hm (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle ω)
  refine ⟨hI, (integral_mono hI hint hle).trans ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun a _ => by
    show Integrable (fun ω : Noise n p k → ℝ => ((Xc ω * rowsV V c) i a) ^ 4) _
    rw [hY a]; exact (hl a).1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : ∀ a, ∫ ω, ((Xc ω * rowsV V c) i a) ^ 4 ∂gam n p k ≤ C4 := fun a => by
    rw [hY a, (hl a).2]
    have h1 := bR_sq hp hU i c a
    have h0 : 0 ≤ ∑ e, bR V i c a e ^ 2 := by positivity
    have : (∑ e, bR V i c a e ^ 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith [C4_nonneg]
  calc (k : ℝ) * ∑ a, ∫ ω, ((Xc ω * rowsV V c) i a) ^ 4 ∂gam n p k ≤ k * ∑ _a : Fin k, C4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => this a) (by positivity)
    _ = k ^ 2 * C4 := by simp; ring

/-! ### Resampling one row of `X` -/

lemma gaussV_map_sel₂ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {e : κ → ι}
    (he : Function.Injective e) : (gaussV (E := ι) 1).map (fun z j => z (e j)) = gaussV (E := κ) 1 := by
  set T : Matrix κ ι ℝ := Matrix.of fun j x => if x = e j then 1 else 0 with hTdef
  have hT : T * Tᵀ = 1 := by
    ext j j'
    simp only [hTdef, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero]
    by_cases hj : j = j'
    · subst hj; simp
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : x = e j'
      · rw [if_pos h1, if_neg]; rintro rfl; exact hj (he h1)
      · rw [if_neg h1]
  have e1 : (fun z : ι → ℝ => fun j => z (e j)) = fun z => T *ᵥ z := by
    funext z j; simp [hTdef, Matrix.mulVec, dotProduct]
  rw [e1]; exact gaussV_map_lin T hT

/-- The coordinates of row `i` of `X` are read from the second copy of the noise, all others from the first. -/
def rowSel (i : Fin n) (e : Noise n p k) : Noise n p k ⊕ Noise n p k :=
  Sum.elim (fun jl : Fin n × Fin p => if jl.1 = i then Sum.inr (Sum.inl jl) else Sum.inl (Sum.inl jl))
    (fun x => Sum.inl (Sum.inr x)) e

lemma rowSel_inj (i : Fin n) : Function.Injective (rowSel (p := p) (k := k) i) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y <;> simp only [rowSel, Sum.elim_inl, Sum.elim_inr] at h
  · split_ifs at h <;> simp_all
  · split_ifs at h <;> simp_all
  · split_ifs at h <;> simp_all
  · simp_all

lemma Xc_rowSel_ne (z : Noise n p k ⊕ Noise n p k → ℝ) {i j : Fin n} (hj : j ≠ i) :
    Xc (fun e => z (rowSel i e)) j = Xc (fun e => z (Sum.inl e)) j := by
  funext l; simp [Xc, Xof, rowSel, hj]

lemma Xc_rowSel_eq (z : Noise n p k ⊕ Noise n p k → ℝ) (i : Fin n) :
    Xc (fun e => z (rowSel i e)) i = Xc (fun e => z (Sum.inr e)) i := by
  funext l; simp [Xc, Xof, rowSel]

lemma mul_row_congr {A B : Matrix (Fin n) (Fin p) ℝ} (R : Mat p k) {j : Fin n} (h : A j = B j) :
    (A * R) j = (B * R) j := by
  funext a; simp only [Matrix.mul_apply]; rw [h]

end Rows

/-! ### The Gibbs weights of the other rows -/

section Weights

variable {n p : ℕ} (lam T : ℝ) (H : KM k) (μ : Fin m → ℝ) (V : Fin m → Fin k → ℝ) (ν : Fin m → ℝ)

open Classical in
/-- The type class `T_{p,ν}`. -/
def SetT : Finset (Fin p → Fin m) := univ.filter fun c => typ c = ν

/-- The weight of `c` in the Gibbs measure of the rows other than `i` (truncated loss). -/
def bwO (i : Fin n) (ω : Noise n p k → ℝ) (c : Fin p → Fin m) : ℝ :=
  (∏ l, μ (c l)) * exp (-(lam * ∑ j ∈ univ.erase i, hTr T √(qfH H ((Xc ω * rowsV V c) j))))

/-- The normalised weights `P`. -/
def Pw (i : Fin n) (ω : Noise n p k → ℝ) (c : Fin p → Fin m) : ℝ :=
  bwO lam T H μ V i ω c / ∑ c' ∈ SetT ν, bwO lam T H μ V i ω c'

variable {lam T H μ V ν}

lemma bwO_pos (hμ : ∀ x, 0 < μ x) (i : Fin n) (ω : Noise n p k → ℝ) (c : Fin p → Fin m) :
    0 < bwO lam T H μ V i ω c := mul_pos (Finset.prod_pos fun l _ => hμ _) (exp_pos _)

lemma bwO_sum_pos (hμ : ∀ x, 0 < μ x) (hν : IsType p ν) (i : Fin n) (ω : Noise n p k → ℝ) :
    0 < ∑ c ∈ SetT ν, bwO lam T H μ V i ω c := by
  classical
  obtain ⟨c₀, hc₀⟩ := hν
  exact Finset.sum_pos (fun c _ => bwO_pos hμ i ω c) ⟨c₀, by simp [SetT, hc₀]⟩

lemma Pw_nonneg (hμ : ∀ x, 0 < μ x) (hν : IsType p ν) (i : Fin n) (ω : Noise n p k → ℝ) (c : Fin p → Fin m) :
    0 ≤ Pw lam T H μ V ν i ω c := div_nonneg (bwO_pos hμ i ω c).le (bwO_sum_pos hμ hν i ω).le

lemma Pw_sum (hμ : ∀ x, 0 < μ x) (hν : IsType p ν) (i : Fin n) (ω : Noise n p k → ℝ) :
    ∑ c ∈ SetT ν, Pw lam T H μ V ν i ω c = 1 := by
  simp only [Pw]; rw [← Finset.sum_div, div_self (bwO_sum_pos hμ hν i ω).ne']

lemma Pw_le_one (hμ : ∀ x, 0 < μ x) (hν : IsType p ν) (i : Fin n) (ω : Noise n p k → ℝ) {c : Fin p → Fin m}
    (hc : c ∈ SetT ν) : Pw lam T H μ V ν i ω c ≤ 1 := by
  rw [← Pw_sum hμ hν i ω]
  exact Finset.single_le_sum (f := fun c => Pw lam T H μ V ν i ω c) (fun c _ => Pw_nonneg hμ hν i ω c) hc

lemma continuous_bwO (i : Fin n) (c : Fin p → Fin m) : Continuous fun ω => bwO lam T H μ V i ω c := by
  unfold bwO
  refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun j _ => (continuous_hTr T).comp (Real.continuous_sqrt.comp
      ((continuous_qfH H).comp (continuous_row V c j))))).neg)

lemma continuous_Pw (hμ : ∀ x, 0 < μ x) (hν : IsType p ν) (i : Fin n) (c : Fin p → Fin m) :
    Continuous fun ω => Pw lam T H μ V ν i ω c :=
  (continuous_bwO i c).div (continuous_finsetSum (SetT ν) fun c' _ => continuous_bwO (lam := lam) (T := T) (H := H)
    (μ := μ) (V := V) i c')
    fun ω => (bwO_sum_pos hμ hν i ω).ne'

lemma bwO_sel (z : Noise n p k ⊕ Noise n p k → ℝ) (i : Fin n) (c : Fin p → Fin m) :
    bwO lam T H μ V i (fun e => z (rowSel i e)) c = bwO lam T H μ V i (fun e => z (Sum.inl e)) c := by
  unfold bwO
  have : ∀ j ∈ univ.erase i, hTr T √(qfH H ((Xc (fun e => z (rowSel i e)) * rowsV V c) j)) =
      hTr T √(qfH H ((Xc (fun e => z (Sum.inl e)) * rowsV V c) j)) := fun j hj => by
    rw [mul_row_congr (rowsV V c) (Xc_rowSel_ne z (Finset.ne_of_mem_erase hj))]
  rw [Finset.sum_congr rfl this]

lemma Pw_sel (z : Noise n p k ⊕ Noise n p k → ℝ) (i : Fin n) (c : Fin p → Fin m) :
    Pw lam T H μ V ν i (fun e => z (rowSel i e)) c = Pw lam T H μ V ν i (fun e => z (Sum.inl e)) c := by
  simp only [Pw, bwO_sel]

/-- **The expectation over row `i`**: since `P` does not depend on row `i` of `X`, `E Σ_c P_c (yᵀHy)²` is at most the
fourth moment of one row. -/
lemma Pw_expect (hp : 0 < p) (hU : UnitV V) (hμ : ∀ x, 0 < μ x) (hν : IsType p ν) (i : Fin n) :
    Integrable (fun ω => ∑ c ∈ SetT ν, Pw lam T H μ V ν i ω c * qfH H ((Xc ω * rowsV V c) i) ^ 2) (gam n p k) ∧
      ∫ ω, ∑ c ∈ SetT ν, Pw lam T H μ V ν i ω c * qfH H ((Xc ω * rowsV V c) i) ^ 2 ∂gam n p k ≤
        (∑ a, ∑ b, |H a b|) ^ 2 * (k ^ 2 * C4) := by
  set B := (∑ a, ∑ b, |H a b|) ^ 2 * (k ^ 2 * C4)
  set G : (Fin p → Fin m) → (Noise n p k → ℝ) → ℝ := fun c ω => qfH H ((Xc ω * rowsV V c) i) ^ 2
  set F : (Noise n p k → ℝ) → ℝ := fun ω => ∑ c ∈ SetT ν, Pw lam T H μ V ν i ω c * G c ω
  have hG := fun c => row4 (n := n) hp hU H c i
  have hGc : ∀ c, Continuous (G c) := fun c => ((continuous_qfH H).comp (continuous_row V c i)).pow 2
  have hFc : Continuous F := continuous_finsetSum _ fun c _ => (continuous_Pw hμ hν i c).mul (hGc c)
  have hPi : ∀ c ∈ SetT ν, Integrable (fun ω => Pw lam T H μ V ν i ω c) (gam n p k) := fun c hc =>
    (integrable_const (1 : ℝ)).mono' (continuous_Pw hμ hν i c).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Pw_nonneg hμ hν i ω c)]; exact Pw_le_one hμ hν i ω hc)
  have hFi : Integrable F (gam n p k) := integrable_finsetSum _ fun c hc =>
    (hG c).1.mono' ((continuous_Pw hμ hν i c).mul (hGc c)).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Pw_nonneg hμ hν i ω c) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (Pw_le_one hμ hν i ω hc))
  set G2 : Measure (Noise n p k ⊕ Noise n p k → ℝ) := gaussV (E := Noise n p k ⊕ Noise n p k) 1
  have hsel : G2.map (fun z e => z (rowSel i e)) = gam n p k := gaussV_map_sel₂ (rowSel_inj i)
  have hmeas : Measurable fun (z : Noise n p k ⊕ Noise n p k → ℝ) (e : Noise n p k) => z (rowSel i e) :=
    measurable_pi_iff.2 fun e => measurable_pi_apply _
  have hprod : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : Noise n p k ⊕ Noise n p k => ℝ) G2
      ((gam n p k).prod (gam n p k)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Noise n p k ⊕ Noise n p k => ProbabilityTheory.gaussianReal (0 : ℝ) 1)
  have e1 : ∫ ω, F ω ∂gam n p k = ∫ z, F (fun e => z (rowSel i e)) ∂G2 := by
    rw [← hsel, integral_map hmeas.aemeasurable hFc.aestronglyMeasurable]
  set F' : (Noise n p k → ℝ) × (Noise n p k → ℝ) → ℝ :=
    fun x => ∑ c ∈ SetT ν, Pw lam T H μ V ν i x.1 c * G c x.2
  have e2 : ∀ z : Noise n p k ⊕ Noise n p k → ℝ, F (fun e => z (rowSel i e)) =
      F' (MeasurableEquiv.sumPiEquivProdPi _ z) := fun z => by
    simp only [F, F', G]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Pw_sel, mul_row_congr (rowsV V c) (Xc_rowSel_eq z i)]
    rfl
  have e3 : ∫ z, F (fun e => z (rowSel i e)) ∂G2 = ∫ x, F' x ∂((gam n p k).prod (gam n p k)) := by
    simp_rw [e2]; exact hprod.integral_comp' F'
  have e4 : ∫ x, F' x ∂((gam n p k).prod (gam n p k)) =
      ∑ c ∈ SetT ν, (∫ ω, Pw lam T H μ V ν i ω c ∂gam n p k) * ∫ ω, G c ω ∂gam n p k := by
    rw [integral_finsetSum _ fun c hc => (hPi c hc).mul_prod (hG c).1]
    exact Finset.sum_congr rfl fun c _ => integral_prod_mul (fun ω => Pw lam T H μ V ν i ω c) (G c)
  have hsum : ∑ c ∈ SetT ν, ∫ ω, Pw lam T H μ V ν i ω c ∂gam n p k = 1 := by
    rw [← integral_finsetSum _ hPi]
    simp only [Pw_sum hμ hν i]; simp
  refine ⟨hFi, ?_⟩
  show ∫ ω, F ω ∂gam n p k ≤ B
  rw [e1, e3, e4]
  calc _ ≤ ∑ c ∈ SetT ν, (∫ ω, Pw lam T H μ V ν i ω c ∂gam n p k) * B :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hG c).2
          (integral_nonneg fun ω => Pw_nonneg hμ hν i ω c)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **One row**: the Gibbs average of `½s_i²1{s_i>T}` is at most `16/(λT)² + (2/T²)Σ_c P_c (yᵀHy)²`. -/
lemma row_bound (hH : H.PosSemidef) (hlam : 0 < lam) (hT : 0 < T) (hμ : ∀ x, 0 < μ x) (hν : IsType p ν)
    (ω : Noise n p k → ℝ) (i : Fin n) :
    ∑ c ∈ SetT ν, (∏ l, μ (c l)) * exp (Eng n lam (uTr H T) V ω c) / Zty μ (Eng n lam (uTr H T) V ω) ν *
      (if T < √(qfH H ((Xc ω * rowsV V c) i)) then √(qfH H ((Xc ω * rowsV V c) i)) ^ 2 / 2 else 0) ≤
    16 / (lam ^ 2 * T ^ 2) + 2 / T ^ 2 *
      ∑ c ∈ SetT ν, Pw lam T H μ V ν i ω c * qfH H ((Xc ω * rowsV V c) i) ^ 2 := by
  set S := SetT (p := p) ν
  set sv : (Fin p → Fin m) → ℝ := fun c => √(qfH H ((Xc ω * rowsV V c) i))
  set e : (Fin p → Fin m) → ℝ := fun c => exp (-(lam * hTr T (sv c)))
  set P := fun c => Pw lam T H μ V ν i ω c
  set tl : (Fin p → Fin m) → ℝ := fun c => if T < sv c then sv c ^ 2 / 2 else 0
  set Bs := ∑ c' ∈ S, bwO lam T H μ V i ω c'
  have hBs : 0 < Bs := bwO_sum_pos hμ hν i ω
  have hw : ∀ c, (∏ l, μ (c l)) * exp (Eng n lam (uTr H T) V ω c) = Bs * (P c * e c) := fun c => by
    have hw0 : (∏ l, μ (c l)) * exp (Eng n lam (uTr H T) V ω c) = bwO lam T H μ V i ω c * e c := by
      simp only [bwO, e, sv, Eng, sepPhi]
      rw [← Finset.add_sum_erase _ _ (mem_univ i), mul_assoc, ← Real.exp_add]
      congr 2
      simp only [uTr, qfH]; ring
    rw [hw0]; simp only [P, Pw]
    rw [show (∑ c' ∈ SetT ν, bwO lam T H μ V i ω c') = Bs from rfl]; field_simp
  have hZ : Zty μ (Eng n lam (uTr H T) V ω) ν = Bs * ∑ c ∈ S, P c * e c := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => hw c
  have hP0 : ∀ c ∈ S, 0 ≤ P c := fun c _ => Pw_nonneg hμ hν i ω c
  have hP1 : ∑ c ∈ S, P c = 1 := Pw_sum hμ hν i ω
  have hPe : 0 < ∑ c ∈ S, P c * e c := by
    have := Zty_pos hμ (Eng n lam (uTr H T) V ω) hν
    rw [hZ] at this; exact pos_of_mul_pos_right this hBs.le
  have hgt := gibbs_tail S P sv hP0 hP1 (fun c => Real.sqrt_nonneg _) hlam hT
  have hlhs : ∑ c ∈ S, (∏ l, μ (c l)) * exp (Eng n lam (uTr H T) V ω c) / Zty μ (Eng n lam (uTr H T) V ω) ν *
      tl c = (∑ c ∈ S, P c * e c * tl c) / ∑ c ∈ S, P c * e c := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hw, hZ]; field_simp
  show ∑ c ∈ S, (∏ l, μ (c l)) * exp (Eng n lam (uTr H T) V ω c) / Zty μ (Eng n lam (uTr H T) V ω) ν * tl c ≤ _
  rw [hlhs, div_le_iff₀ hPe]
  refine hgt.trans (mul_le_mul_of_nonneg_right ?_ hPe.le)
  -- `D² ≤ Σ P s⁴`
  have hD : (∑ c ∈ S, P c * sv c ^ 2) ^ 2 ≤ ∑ c ∈ S, P c * qfH H ((Xc ω * rowsV V c) i) ^ 2 := by
    have hj := (convexOn_pow 2).map_sum_le (t := S) (w := P) (p := fun c => sv c ^ 2) hP0 hP1
      (fun c _ => sq_nonneg (sv c))
    simp only [smul_eq_mul] at hj
    refine hj.trans_eq (Finset.sum_congr rfl fun c _ => ?_)
    simp only [sv]; rw [Real.sq_sqrt (qfH_nonneg hH _)]
  have : 2 * (∑ c ∈ S, P c * sv c ^ 2) ^ 2 / T ^ 2 ≤
      2 / T ^ 2 * ∑ c ∈ S, P c * qfH H ((Xc ω * rowsV V c) i) ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **The pointwise gap**: `log Z_{u_T} − log Z_u ≤ λ Σ_i [16/(λT)² + (2/T²) Σ_c P^{(i)}_c (Y_iᵀHY_i)²]`. -/
lemma gap_pt (hH : H.PosSemidef) (hlam : 0 < lam) (hT : 0 < T) (hμ : ∀ x, 0 < μ x) (hν : IsType p ν)
    (ω : Noise n p k → ℝ) :
    log (Zty μ (Eng n lam (uTr H T) V ω) ν) - log (Zty μ (Eng n lam (quadU H) V ω) ν) ≤
      lam * ∑ i : Fin n, (16 / (lam ^ 2 * T ^ 2) + 2 / T ^ 2 *
        ∑ c ∈ SetT ν, Pw lam T H μ V ν i ω c * qfH H ((Xc ω * rowsV V c) i) ^ 2) := by
  set S := SetT (p := p) ν
  set w : (Fin p → Fin m) → ℝ := fun c => ∏ l, μ (c l)
  set sv : Fin n → (Fin p → Fin m) → ℝ := fun i c => √(qfH H ((Xc ω * rowsV V c) i))
  set E₁ := Eng n lam (uTr H T) V ω
  set E₂ := Eng n lam (quadU H) V ω
  have hZ : ∀ E, Zty μ E ν = ∑ c ∈ S, w c * exp (E c) := fun E => rfl
  have hw : ∀ c ∈ S, 0 ≤ w c := fun c _ => Finset.prod_nonneg fun l _ => (hμ _).le
  have hpos : 0 < ∑ c ∈ S, w c * exp (E₁ c) := by rw [← hZ]; exact Zty_pos hμ _ hν
  have h1 := log_sum_gap S w E₁ E₂ hw hpos
  rw [hZ, hZ]
  refine h1.trans ?_
  have hE : ∀ c, E₁ c - E₂ c ≤ lam * ∑ i, (if T < sv i c then sv i c ^ 2 / 2 else 0) := fun c => by
    have : E₁ c - E₂ c = lam * ∑ i, (quadU H ((Xc ω * rowsV V c) i) - uTr H T ((Xc ω * rowsV V c) i)) := by
      simp only [E₁, E₂, Eng, sepPhi, Finset.sum_sub_distrib]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hlam.le
    rw [quadU_eq hH]
    exact sq_sub_hTr hT.le
  have hA : ∀ c ∈ S, 0 ≤ w c * exp (E₁ c) / ∑ c' ∈ S, w c' * exp (E₁ c') := fun c hc =>
    div_nonneg (mul_nonneg (hw c hc) (exp_pos _).le) hpos.le
  calc ∑ c ∈ S, w c * exp (E₁ c) / (∑ c' ∈ S, w c' * exp (E₁ c')) * (E₁ c - E₂ c)
      ≤ ∑ c ∈ S, w c * exp (E₁ c) / (∑ c' ∈ S, w c' * exp (E₁ c')) *
          (lam * ∑ i, (if T < sv i c then sv i c ^ 2 / 2 else 0)) :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hE c) (hA c hc)
    _ = lam * ∑ i, ∑ c ∈ S, w c * exp (E₁ c) / Zty μ E₁ ν * (if T < sv i c then sv i c ^ 2 / 2 else 0) := by
        rw [hZ]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => row_bound hH hlam hT hμ hν ω i) hlam.le

end Weights

/-! ### The free energies at types -/

/-- `ε(T) = (16/λ² + 2C_H²k²C₄)/T²`, with `C_H = Σ_{ab}|H_{ab}|`. -/
def epsH (lam : ℝ) (H : KM k) (T : ℝ) : ℝ := (16 / lam ^ 2 + 2 * ((∑ a, ∑ b, |H a b|) ^ 2 * (k ^ 2 * C4))) / T ^ 2

lemma isSymm_of_posDef {H : KM k} (hH : H.PosDef) : H.IsSymm := by
  have := hH.isHermitian; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

lemma epsH_tendsto (lam : ℝ) (H : KM k) : Tendsto (epsH lam H) atTop (𝓝 0) := by
  unfold epsH
  have := (tendsto_pow_atTop (two_ne_zero)).inv_tendsto_atTop.const_mul
    (16 / lam ^ 2 + 2 * ((∑ a, ∑ b, |H a b|) ^ 2 * (k ^ 2 * C4)))
  simpa [div_eq_mul_inv] using this

/-- **`lem:huber`, free energies**: `0 ≤ F^u_{n,ν} − F^{u_T}_{n,ν} ≤ ε(T)` at every size and type. -/
theorem fnu_gap {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {H : KM k} (hH : H.PosDef)
    {lam : ℝ} (hlam : 0 < lam) {T : ℝ} (hT : 1 ≤ T) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {ν : Fin m → ℝ}
    (hν : IsType p ν) :
    0 ≤ Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ∧
      Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ≤ epsH lam H T := by
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  have hT0 : 0 < T := by linarith
  have hH' := hH.posSemidef
  obtain ⟨a₁, b₁, ha₁, hb₁, hc₁, hab₁⟩ := loss_bound (u := uTr H T) (Or.inl (uTr_lip hH' hT0.le))
  obtain ⟨a₂, b₂, ha₂, hb₂, hc₂, hab₂⟩ := loss_bound (u := quadU H) (Or.inr ⟨H, isSymm_of_posDef hH, rfl⟩)
  have hI₁ := logZ_integrable hn hp hc₁ ha₁ hb₁ (hab₁ n) hlam V hV.pos hν
  have hI₂ := logZ_integrable hn hp hc₂ ha₂ hb₂ (hab₂ n) hlam V hV.pos hν
  rw [Fnu_eq hμ0, Fnu_eq hμ0]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < (lam * n)⁻¹ := by positivity
  set B := (∑ a, ∑ b, |H a b|) ^ 2 * (k ^ 2 * C4)
  have e : -(lam * n)⁻¹ * ∫ ω, log (Zty μ (Eng n lam (quadU H) V ω) ν) ∂gam n p k -
      -(lam * n)⁻¹ * ∫ ω, log (Zty μ (Eng n lam (uTr H T) V ω) ν) ∂gam n p k =
      (lam * n)⁻¹ * ∫ ω, (log (Zty μ (Eng n lam (uTr H T) V ω) ν) -
        log (Zty μ (Eng n lam (quadU H) V ω) ν)) ∂gam n p k := by
    rw [integral_sub hI₁ hI₂]; ring
  rw [e]
  constructor
  · refine mul_nonneg hc.le (integral_nonneg fun ω => ?_)
    refine sub_nonneg.2 (Real.log_le_log (Zty_pos hV.pos _ hν) ?_)
    unfold Zty
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (Finset.prod_nonneg fun l _ => hμ0 _)
    simp only [Eng, sepPhi]
    have : ∑ i, uTr H T ((Xc ω * rowsV V c) i) ≤ ∑ i, quadU H ((Xc ω * rowsV V c) i) :=
      Finset.sum_le_sum fun i _ => uTr_le_quadU hH' T _
    nlinarith
  · set fi : Fin n → (Noise n p k → ℝ) → ℝ := fun i ω => 16 / (lam ^ 2 * T ^ 2) + 2 / T ^ 2 *
        ∑ c ∈ SetT ν, Pw lam T H μ V ν i ω c * qfH H ((Xc ω * rowsV V c) i) ^ 2 with hfi
    have hE := fun i => Pw_expect (lam := lam) (T := T) (H := H) (n := n) hp hU hV.pos hν i
    have hfI : ∀ i ∈ (univ : Finset (Fin n)), Integrable (fi i) (gam n p k) := fun i _ =>
      (integrable_const _).add ((hE i).1.const_mul _)
    have hRi : Integrable (fun ω => lam * ∑ i, fi i ω) (gam n p k) :=
      (integrable_finsetSum (univ : Finset (Fin n)) hfI).const_mul lam
    have hle := integral_mono (hI₁.sub hI₂) hRi fun ω => gap_pt hH' hlam hT0 hV.pos hν ω
    have hfb : ∀ i : Fin n, ∫ ω, fi i ω ∂gam n p k ≤ 16 / (lam ^ 2 * T ^ 2) + 2 / T ^ 2 * B := fun i => by
      rw [hfi, integral_add (integrable_const _) ((hE i).1.const_mul _), integral_const, integral_const_mul]
      simp only [probReal_univ, one_smul]
      have := (hE i).2
      have h2 : (0 : ℝ) ≤ 2 / T ^ 2 := by positivity
      nlinarith
    have hR : ∫ ω, lam * ∑ i, fi i ω ∂gam n p k ≤ lam * n * (16 / (lam ^ 2 * T ^ 2) + 2 / T ^ 2 * B) := by
      rw [integral_const_mul, integral_finsetSum _ hfI]
      calc lam * ∑ i : Fin n, ∫ ω, fi i ω ∂gam n p k ≤ lam * ∑ _i : Fin n, (16 / (lam ^ 2 * T ^ 2) + 2 / T ^ 2 * B) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hfb i) hlam.le
        _ = _ := by simp; ring
    calc (lam * n)⁻¹ * ∫ ω, _ ∂gam n p k ≤ (lam * n)⁻¹ * (lam * n * (16 / (lam ^ 2 * T ^ 2) + 2 / T ^ 2 * B)) :=
          mul_le_mul_of_nonneg_left (hle.trans hR) hc.le
      _ = epsH lam H T := by unfold epsH; field_simp; simp only [B]; ring

-- `lem_huber` (`lem:huber`) is assembled in `HuberIn.lean`, from `fnu_gap` and `tinQ_gap`.

end GaussianComparison.Cascade
