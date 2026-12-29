/-
Paper V, `lem:skew_vanish`: the concrete cascade of `eq:genGibbs` (general marks times a Gaussian retained field),
reduced to the abstract bounds of `Skew.lean` (`skew_le_thermal`, `skew_thermal_bound`).

Formulation (stronger in one respect and weaker in two than the stub in `Interp.lean`, which is replaced by a pointer):
* the general marks live in a normed space with exponential moments (`ExpMom P`), and `H` is Lipschitz in the marks and
  bounded at the zero branch (`HOK H K C₀`); the paper only needs measurability, but every use of the lemma in Paper V
  has Gaussian marks and a Lipschitz `H`;
* `S(R)` does not depend on the root mark (`hSm0`); the applications have `S(R) = R`;
* no finiteness hypothesis `RecFin` is needed (it follows from `HOK`).
-/
import GaussianComparison.Cascade.Skew

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {M Sp : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace Sp] {N k r : ℕ}

/-! ### The law of the marks -/

lemma expMom_skLaw {P : ℕ → Measure M} (hP : ExpMom P) : ExpMom (skLaw P N k) where
  prob l := by haveI := hP.prob l; unfold skLaw; infer_instance
  exp l c := by
    haveI := hP.prob l
    have h1 := hP.exp l |c|
    have h2 := (expMom_gauss (E := Fin N × Fin k)).exp 0 |c|
    have h3 := h1.mul_prod h2
    refine h3.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hz : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    calc c * ‖z‖ ≤ |c| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)
      _ ≤ |c| * (‖z.1‖ + ‖z.2‖) := mul_le_mul_of_nonneg_left hz (abs_nonneg c)
      _ = _ := by ring

/-- The direction of the coordinate `α` of the retained field. -/
def skDir (α : Fin N × Fin k) : SkMark M N k := (0, Pi.single α 1)

lemma ibpDir_skLaw {P : ℕ → Measure M} (hP : ExpMom P) (l : ℕ) (α : Fin N × Fin k) :
    IbpDir (skLaw P N k l) (fun x => x.2 α) (skDir α) where
  cont := (continuous_apply α).comp continuous_snd
  le z := (norm_le_pi_norm z.2 α).trans (norm_snd_le z)
  ibp f f' hd h1 h2 h3 := by
    haveI := hP.prob l
    unfold skLaw at *
    rw [integral_prod _ h1, integral_prod _ h2]
    refine integral_congr_ae ?_
    filter_upwards [h1.prod_right_ae, h2.prod_right_ae, h3.prod_right_ae] with m hm1 hm2 hm3
    refine (ibpDir_gauss α).ibp (fun y => f (m, y)) (fun y => f' (m, y)) (fun y => ?_) hm1 hm2 hm3
    have := hd (m, y)
    have e : (fun s : ℝ => f (m, y + s • Pi.single α (1 : ℝ))) = fun s : ℝ => f ((m, y) + s • skDir α) :=
      funext fun s => by simp [skDir]
    rw [e]; exact this

/-! ### The exponent -/

/-- `T_l = (Σ_l − Σ_{l−1})^{1/2}`. -/
def skT (Sg : ℕ → KM k) (l : ℕ) : KM k := msq (Sg l - prevM Sg l)

lemma trace_T_mul (F S : Mat N k) : trace (Fᵀ * S) = ∑ i, ∑ a, F i a * S i a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma skField_apply (Sg : ℕ → KM k) (ω : Branch (SkMark M N k) r) (i : Fin N) (a : Fin k) :
    skField Sg ω i a = ∑ l : Fin (r + 1), ∑ b, (ω l).2 (i, b) * skT Sg l b a := by
  simp only [skField, Matrix.sum_apply, Matrix.mul_apply, Xof, Matrix.of_apply, skT]

lemma skH_eq {H : Branch M r → Sp → ℝ} {Sm : M → Sp → Mat N k} (hSm0 : ∀ m R, Sm m R = Sm 0 R) (Sg : ℕ → KM k)
    (ω : Branch (SkMark M N k) r) (R : Sp) :
    skH H Sm Sg ω R = H (fun l => (ω l).1) R + ∑ i, ∑ a, skField Sg ω i a * Sm 0 R i a := by
  rw [skH, trace_T_mul, hSm0]

lemma abs_entry_le {S : Mat N k} {B : ℝ} (hS : frob S S ≤ B) (i : Fin N) (a : Fin k) : |S i a| ≤ √B := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt (le_trans ?_ hS)
  have h1 : S i a ^ 2 ≤ ∑ b, S i b * S i b :=
    (pow_two (S i a)).le.trans (Finset.single_le_sum (f := fun b => S i b * S i b) (fun b _ => mul_self_nonneg _)
      (mem_univ a))
  exact h1.trans (Finset.single_le_sum (f := fun j => ∑ b, S j b * S j b)
    (fun j _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _) (mem_univ i))

/-- The Lipschitz constant of the field term. -/
def skKF (Sg : ℕ → KM k) (s0 : ℝ) (r : ℕ) (N : ℕ) : ℝ :=
  ∑ _i : Fin N, ∑ a : Fin k, ∑ l : Fin (r + 1), ∑ b : Fin k, s0 * |skT Sg l b a|

lemma skKF_nonneg (Sg : ℕ → KM k) {s0 : ℝ} (hs0 : 0 ≤ s0) : 0 ≤ skKF Sg s0 r N := by
  unfold skKF; positivity

lemma hok_skH {H : Branch M r → Sp → ℝ} {K C₀ : ℝ} (hH : HOK H K C₀) {Sm : M → Sp → Mat N k}
    (hSm : Measurable (Function.uncurry Sm)) (hSm0 : ∀ m R, Sm m R = Sm 0 R) {B : ℝ}
    (hS : ∀ m R, frob (Sm m R) (Sm m R) ≤ B) (Sg : ℕ → KM k) :
    HOK (skH H Sm Sg) (K + skKF Sg √B r N) C₀ where
  hK := add_nonneg hH.hK (skKF_nonneg Sg (Real.sqrt_nonneg _))
  meas := by
    have e : Function.uncurry (skH H Sm Sg) = fun p : Branch (SkMark M N k) r × Sp =>
        H (fun l => (p.1 l).1) p.2 + ∑ i, ∑ a, skField Sg p.1 i a * Sm 0 p.2 i a := by
      funext p; exact skH_eq hSm0 Sg p.1 p.2
    rw [e]
    have m1 : Measurable fun p : Branch (SkMark M N k) r × Sp => ((fun l => (p.1 l).1 : Branch M r), p.2) := by
      fun_prop
    have hS0 : Measurable (Sm 0) := hSm.comp (measurable_const.prodMk measurable_id)
    refine (hH.meas.comp m1).add (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun a _ => ?_)
    have hF : Measurable fun p : Branch (SkMark M N k) r × Sp => skField Sg p.1 i a := by
      have e : (fun p : Branch (SkMark M N k) r × Sp => skField Sg p.1 i a) =
          fun p => ∑ l : Fin (r + 1), ∑ b, (p.1 l).2 (i, b) * skT Sg l b a :=
        funext fun p => skField_apply Sg p.1 i a
      rw [e]
      refine Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun b _ => ?_
      exact (((measurable_pi_apply (i, b)).comp measurable_snd).comp ((measurable_pi_apply l).comp
        measurable_fst)).mul_const _
    refine hF.mul ?_
    · exact (measurable_pi_apply a).comp ((measurable_pi_apply i).comp (hS0.comp measurable_snd))
  lip R ω ω' := by
    show skH H Sm Sg ω R ≤ skH H Sm Sg ω' R + _
    rw [skH_eq hSm0, skH_eq hSm0]
    have h1 := hH.lip R (fun l => (ω l).1) (fun l => (ω' l).1)
    have h2 : ∑ i, ‖(ω i).1 - (ω' i).1‖ ≤ ∑ i, ‖ω i - ω' i‖ := Finset.sum_le_sum fun i _ => by
      have := norm_fst_le (ω i - ω' i); simpa using this
    set D := ∑ i, ‖ω i - ω' i‖
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsq := fun i a => abs_entry_le (hS 0 R) i a
    have h3 : ∑ i, ∑ a, skField Sg ω i a * Sm 0 R i a - ∑ i, ∑ a, skField Sg ω' i a * Sm 0 R i a ≤
        skKF Sg √B r N * D := by
      rw [← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib, skKF, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
      rw [← sub_mul, skField_apply, skField_apply, ← Finset.sum_sub_distrib]
      calc (∑ l : Fin (r + 1), (∑ b, (ω l).2 (i, b) * skT Sg l b a - ∑ b, (ω' l).2 (i, b) * skT Sg l b a)) *
            Sm 0 R i a ≤ |(∑ l : Fin (r + 1), (∑ b, (ω l).2 (i, b) * skT Sg l b a -
              ∑ b, (ω' l).2 (i, b) * skT Sg l b a)) * Sm 0 R i a| := le_abs_self _
        _ ≤ (∑ l : Fin (r + 1), ∑ b, D * |skT Sg l b a|) * √B := by
          rw [abs_mul]
          refine mul_le_mul ?_ (hsq i a) (abs_nonneg _) (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [← sub_mul, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have e : (ω l).2 (i, b) - (ω' l).2 (i, b) = (ω l - ω' l).2 (i, b) := rfl
          rw [e]
          exact (norm_le_pi_norm _ (i, b)).trans ((norm_snd_le _).trans
            (Finset.single_le_sum (f := fun j => ‖ω j - ω' j‖) (fun j _ => norm_nonneg _) (mem_univ l)))
        _ = ∑ l : Fin (r + 1), ∑ b, √B * |skT Sg l b a| * D := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
    have : (fun l => (ω l).1 : Branch M r) = fun l => (ω l).1 := rfl
    simp only [LipB] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hH.hK]
  bd0 R := by
    rw [skH_eq hSm0]
    have e1 : (fun l => ((0 : Branch (SkMark M N k) r) l).1 : Branch M r) = 0 := rfl
    have e2 : ∀ i a, skField Sg (0 : Branch (SkMark M N k) r) i a = 0 := fun i a => by
      rw [skField_apply]; simp
    simp only [e1, e2, zero_mul, Finset.sum_const_zero, add_zero]
    exact hH.bd0 R

/-! ### Directional derivatives -/

/-- `T̃_j`: the derivative of the field term in the direction `skDir (i,a)` at depth `j` is `Σ_b T_{ab} S_{ib}`. -/
def skTt (Sg : ℕ → KM k) (j : ℕ) (α γ : Fin N × Fin k) : ℝ := if α.1 = γ.1 then skT Sg j α.2 γ.2 else 0

/-- The observables `s_{(i,a)} = S(R)_{ia}`. -/
def skSv (Sm : M → Sp → Mat N k) (α : Fin N × Fin k) (x : Branch (SkMark M N k) r × Sp) : ℝ :=
  Sm (x.1 0).1 x.2 α.1 α.2

lemma sh_fst (j : Fin (r + 1)) (α : Fin N × Fin k) (s : ℝ) (ω : Branch (SkMark M N k) r) (l : Fin (r + 1)) :
    (sh j (skDir α) s ω l).1 = (ω l).1 := by
  by_cases hl : l = j
  · subst hl; simp [sh, skDir]
  · simp [sh, hl]

lemma skField_sh (Sg : ℕ → KM k) (j : Fin (r + 1)) (α : Fin N × Fin k) (s : ℝ) (ω : Branch (SkMark M N k) r)
    (i : Fin N) (a : Fin k) :
    skField Sg (sh j (skDir α) s ω) i a = skField Sg ω i a + s * (if i = α.1 then skT Sg j α.2 a else 0) := by
  rw [skField_apply, skField_apply]
  have : ∀ l : Fin (r + 1), ∑ b, (sh j (skDir α) s ω l).2 (i, b) * skT Sg l b a =
      ∑ b, (ω l).2 (i, b) * skT Sg l b a + if l = j then s * (if i = α.1 then skT Sg j α.2 a else 0) else 0 :=
    fun l => by
    by_cases hl : l = j
    · subst hl
      simp only [sh, Function.update_self, skDir, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, if_true, add_mul, Finset.sum_add_distrib]
      congr 1
      by_cases hi : i = α.1
      · subst hi
        rw [if_pos rfl, Finset.sum_eq_single α.2]
        · simp [Pi.single_apply]
        · intro b _ hb
          simp [Pi.single_apply, Prod.ext_iff, hb]
        · simp
      · rw [if_neg hi, mul_zero]
        refine Finset.sum_eq_zero (fun b _ => ?_)
        simp [Pi.single_apply, Prod.ext_iff, hi]
    · simp [sh, hl]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]

lemma dirD_skH {H : Branch M r → Sp → ℝ} {Sm : M → Sp → Mat N k} (hSm0 : ∀ m R, Sm m R = Sm 0 R) (Sg : ℕ → KM k)
    (j : Fin (r + 1)) (α : Fin N × Fin k) :
    DirD j (skDir α) (fun x => skH H Sm Sg x.1 x.2) (Hp (skTt Sg) (skSv Sm) j α) := by
  intro ω R
  have e : (fun s => skH H Sm Sg (sh j (skDir α) s (ω, R).1) (ω, R).2) =
      fun s => skH H Sm Sg ω R + s * Hp (skTt Sg) (skSv Sm) j α (ω, R) := by
    funext s
    simp only [skH_eq hSm0]
    have e1 : (fun l => (sh j (skDir α) s ω l).1 : Branch M r) = fun l => (ω l).1 := funext (sh_fst j α s ω)
    rw [e1]
    simp only [skField_sh, add_mul, Finset.sum_add_distrib, add_assoc]
    congr 2
    simp only [Hp, skTt, skSv, hSm0 (ω 0).1, ite_mul, zero_mul, mul_ite, mul_zero, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = α.1
    · subst hi; simp only [if_true]; exact Finset.sum_congr rfl fun b _ => by ring
    · simp [hi, Ne.symm hi]
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Hp (skTt Sg) (skSv Sm) j α (ω, R))).const_add (skH H Sm Sg ω R)

lemma dirD_skSv {Sm : M → Sp → Mat N k} (j : Fin (r + 1)) (α γ : Fin N × Fin k) :
    DirD j (skDir α) (skSv Sm γ) fun _ => (0 : ℝ) := by
  intro ω R
  have e : (fun s => skSv Sm γ (sh j (skDir α) s (ω, R).1, (ω, R).2)) = fun _ => skSv Sm γ (ω, R) := by
    funext s; simp only [skSv, sh_fst]
  rw [e]; exact hasDerivAt_const _ _

/-! ### The lower bound on `T̃` -/

lemma skTt_low {Sg : ℕ → KM k} {c : ℝ} (hc : 0 ≤ c) {j : ℕ} (hj : 1 ≤ j)
    (hD : (Sg j - Sg (j - 1) - c • (1 : KM k)).PosSemidef) (w : Fin N × Fin k → ℝ) :
    c * ∑ γ, w γ ^ 2 ≤ ∑ κ, (∑ γ, w γ * skTt Sg j γ κ) ^ 2 := by
  set D := Sg j - Sg (j - 1)
  have hpv : prevM Sg j = Sg (j - 1) := by simp [prevM]; omega
  have hDpsd : D.PosSemidef := by
    have := hD.add (Matrix.PosSemidef.one.smul hc)
    simpa [D] using this
  set T := skT Sg j
  have hT : T = msq D := by simp [T, skT, hpv, D]
  have hTT : ∀ a a', ∑ b, T a b * T a' b = D a a' := fun a a' => by
    have h1 := msq_mul_self hDpsd
    have h2 := msq_transpose D
    have := congrFun (congrFun h1 a) a'
    rw [Matrix.mul_apply] at this
    rw [hT, ← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [← Matrix.transpose_apply (msq D) b a', h2]
  have hrow : ∀ i : Fin N, c * ∑ a, w (i, a) ^ 2 ≤ ∑ b, (∑ a, w (i, a) * T a b) ^ 2 := fun i => by
    have h1 := hD.dotProduct_mulVec_nonneg (fun a => w (i, a))
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h1
    have e : ∑ b, (∑ a, w (i, a) * T a b) ^ 2 = ∑ a, ∑ a', w (i, a) * D a a' * w (i, a') := by
      simp only [pow_two, Finset.sum_mul_sum, ← hTT, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    have e2 : ∑ a, w (i, a) * ∑ a', (D a a' - c * (if a = a' then 1 else 0)) * w (i, a') =
        ∑ a, ∑ a', w (i, a) * D a a' * w (i, a') - c * ∑ a, w (i, a) ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, ite_mul, one_mul, zero_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq, mem_univ, if_true, pow_two]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    linarith
  have e1 : ∀ κ : Fin N × Fin k, ∑ γ, w γ * skTt Sg j γ κ = ∑ a, w (κ.1, a) * T a κ.2 := fun κ => by
    simp only [skTt, mul_ite, mul_zero, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single κ.1]
    · simp [T]
    · intro i _ hi; simp [hi]
    · simp
  simp only [e1, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [← Finset.mul_sum]; exact hrow i

lemma skTt_symm (Sg : ℕ → KM k) (j : ℕ) (α β : Fin N × Fin k) : skTt Sg j α β = skTt Sg j β α := by
  simp only [skTt]
  by_cases h : α.1 = β.1
  · rw [if_pos h, if_pos h.symm, skT, ← Matrix.transpose_apply (msq _) β.2 α.2, msq_transpose]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-! ### The lemma -/

lemma skOv_eq (Sm : M → Sp → Mat N k) (x y : Branch (SkMark M N k) r × Sp) : skOv Sm x y = GmS (skSv Sm) x y := by
  ext a b
  simp only [skOv, cg, GmS, skSv, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Matrix.of_apply]

/-- **`lem:skew_vanish`** (`eq:skew_vanish`; thermal and skew overlaps). If `‖S(R)‖_F² ≤ N C_S` and
`Σ_l − Σ_{l−1} ⪰ μδ I_k` for `1 ≤ l ≤ r`, `μ > 0`, then
`E⟨‖skw Γ¹²‖²⟩ ≤ δ Σ_l E⟨‖Γ¹² − S_l‖²⟩_l ≤ 5 √k C_S² [(μ N C_S)^{−1/3} + (2δ)^{1/3}]`.
No smoothness, convexity or symmetry is assumed, and no synchronization. -/
theorem lem_skew_vanish (hN : 0 < N) {P : ℕ → Measure M} (hP : ExpMom P)
    (π₀ : Measure Sp) [IsFiniteMeasure π₀] (hπ : π₀ ≠ 0) {H : Branch M r → Sp → ℝ} {K C₀ : ℝ} (hH : HOK H K C₀)
    {Sm : M → Sp → Mat N k} (hSm : Measurable (Function.uncurry Sm)) (hSm0 : ∀ m R, Sm m R = Sm 0 R)
    {CS μ : ℝ} (hCS : 0 < CS) (hμ : 0 < μ) (hS : ∀ m R, frob (Sm m R) (Sm m R) ≤ N * CS)
    {Sg : ℕ → KM k} (hinc : ∀ l < r, (Sg (l + 1) - Sg l - (μ * dl r) • (1 : KM k)).PosSemidef) :
    (pairB (skLaw P N k) π₀ (skH H Sm Sg) fun _ x y => frob (skewPart (skOv Sm x y)) (skewPart (skOv Sm x y))) ≤
      (pairB (skLaw P N k) π₀ (skH H Sm Sg) fun l x y =>
        frob (skOv Sm x y - skCond P π₀ H Sm Sg l x.1) (skOv Sm x y - skCond P π₀ H Sm Sg l x.1)) ∧
    (pairB (skLaw P N k) π₀ (skH H Sm Sg) fun l x y =>
        frob (skOv Sm x y - skCond P π₀ H Sm Sg l x.1) (skOv Sm x y - skCond P π₀ H Sm Sg l x.1)) ≤
      5 * √k * CS ^ 2 * ((μ * N * CS) ^ (-(1 / 3) : ℝ) + (2 * dl r) ^ (1 / 3 : ℝ)) := by
  have hP' := expMom_skLaw (N := N) (k := k) hP
  have h := hok_skH (r := r) hH hSm hSm0 hS Sg
  have hB : (0 : ℝ) ≤ N * CS := by positivity
  have hsm : ∀ α, Measurable (skSv (r := r) Sm α) := fun α => by
    have hS0 : Measurable (Sm 0) := hSm.comp (measurable_const.prodMk measurable_id)
    have e : skSv (r := r) Sm α = fun x => Sm 0 x.2 α.1 α.2 := funext fun x => by simp only [skSv, hSm0]
    rw [e]
    exact (measurable_pi_apply α.2).comp ((measurable_pi_apply α.1).comp (hS0.comp measurable_snd))
  have hsB : ∀ x, ∑ α, skSv (r := r) Sm α x ^ 2 ≤ N * CS := fun x => by
    have := hS (x.1 0).1 x.2
    simp only [frob] at this
    simpa only [skSv, Fintype.sum_prod_type, pow_two] using this
  have hcond : ∀ l ω, skCond P π₀ H Sm Sg l ω = Sl (skLaw P N k) π₀ (skH H Sm Sg) (skSv Sm) l ω := fun l ω => by
    ext a b
    simp only [skCond, Sl, Matrix.of_apply, skOv_eq]
  simp only [skOv_eq, hcond]
  refine ⟨skew_le_thermal h hP' hπ hB hsm hsB, ?_⟩
  refine skew_thermal_bound h hP' hπ hCS hN hsm hsB (v := fun _ α => skDir α) (gl := fun _ α x => x.2 α)
    (Tt := skTt Sg) (fun j _ α => ibpDir_skLaw hP j α) (fun j γ => (continuous_apply γ).comp continuous_snd)
    (fun j γ z => (norm_le_pi_norm z.2 γ).trans (norm_snd_le z)) (fun j γ α z s => ?_)
    (fun j _ α => dirD_skH hSm0 Sg j α) (fun j _ α γ => dirD_skSv j α γ) hμ
    (fun j hj hjr w => skTt_low (mul_pos hμ (dl_pos r)).le hj (by
      have := hinc (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this) w) (skTt_symm Sg)
  simp [skDir, Pi.single_apply]

end GaussianComparison.Cascade
