/-
Paper V, `app:conc`, Step 2 of the proof of `thm:conc_k`: the variance bound of Brascamp–Lieb type, in the abstract form.

The marks are standard Gaussian. The free energies `F_l(y, ω)` with an external field `y` are, after adding half of the
squared norm of the inner marks, jointly convex in `(y, ω)` (`joint_cvx`). Shifting `y` by `t w(ω)`, with
`w = ∇_m L` at the conditional mean, gives a midpoint inequality with an `O(t³)` error for the potentials perturbed by
`t L_l + (t²/2) q_l` (`mid_level`). The Gaussian Prékopa–Leindler inequality (`GaussPL.lean`) and a second-order expansion
at `t = 0` give `Var(𝒜 | R = τ) ≤ E[𝒬 | R = τ]` (`var_given`). No derivative of `Φ` is used.
-/
import GaussianComparison.Cascade.RecTaylor
import GaussianComparison.Cascade.GaussPL

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

section BL

variable {N S κ : Type*} [Fintype N] [MeasurableSpace S] [Fintype κ] [DecidableEq κ] {r : ℕ}

/-- The squared norm of the marked coordinates of one mark. -/
def Qi (inn : N → Prop) [DecidablePred inn] (z : N → ℝ) : ℝ := ∑ e, if inn e then z e ^ 2 else 0

/-- `Σ_{j ≤ l} Qi(ω_j)`. -/
def Nq (inn : N → Prop) [DecidablePred inn] (l : ℕ) (ω : Branch (N → ℝ) r) : ℝ :=
  ∑ j : Fin (r + 1), if (j : ℕ) ≤ l then Qi inn (ω j) else 0

/-- The exponent with an external field `y`. -/
def Hty (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (y : κ → ℝ) (ω : Branch (N → ℝ) r) (s : S) : ℝ :=
  H ω s + ∑ i, y i * σ i s

variable (inn : N → Prop) [DecidablePred inn]

lemma Qi_nonneg (z : N → ℝ) : 0 ≤ Qi inn z := Finset.sum_nonneg fun e _ => by split_ifs <;> positivity

lemma Qi_le (z : N → ℝ) : Qi inn z ≤ ∑ e, z e ^ 2 := Finset.sum_le_sum fun e _ => by
  split_ifs <;> [exact le_rfl; positivity]

lemma Nq_le (l : ℕ) (ω : Branch (N → ℝ) r) : Nq inn l ω ≤ ∑ j, ∑ e, ω j e ^ 2 := Finset.sum_le_sum fun j _ => by
  split_ifs <;> [exact Qi_le inn _; exact Finset.sum_nonneg fun _ _ => sq_nonneg _]

lemma Qi_mid (z z' : N → ℝ) : Qi inn z + Qi inn z' = 2 * Qi inn ((2⁻¹ : ℝ) • (z + z')) + 1 / 2 * Qi inn (z - z') := by
  simp only [Qi, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  · ring

lemma Nq_mid (l : ℕ) (x x' : Branch (N → ℝ) r) :
    Nq inn l x + Nq inn l x' = 2 * Nq inn l ((2⁻¹ : ℝ) • (x + x')) + 1 / 2 * Nq inn l (x - x') := by
  simp only [Nq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact Qi_mid inn (x j) (x' j)
  · ring

lemma Nq_update {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) (ω : Branch (N → ℝ) r) (z : N → ℝ) :
    Nq inn i (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z) = Nq inn (i - 1) ω + Qi inn z := by
  set j : Fin (r + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have hj : (j : ℕ) = i := rfl
  simp only [Nq]
  rw [← Finset.add_sum_erase _ _ (mem_univ j), ← Finset.add_sum_erase _ (fun m : Fin (r + 1) =>
    if (m : ℕ) ≤ i - 1 then Qi inn (ω m) else 0) (mem_univ j)]
  rw [if_pos hj.le, if_neg (by omega), Function.update_self, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmj : m ≠ j := (Finset.mem_erase.1 hm).1
  have : (m : ℕ) ≠ i := fun e => hmj (Fin.ext e)
  rw [Function.update_of_ne hmj]
  by_cases h : (m : ℕ) ≤ i
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

variable {P : ℕ → Measure (N → ℝ)} {H : Branch (N → ℝ) r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {σ : κ → S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hσm : ∀ i, Measurable (σ i)) (hσB : ∀ s, ∑ i, σ i s ^ 2 ≤ B)

include hσm hσB hB in
lemma field_bd (y : κ → ℝ) : Measurable (fun s => ∑ i, y i * σ i s) ∧ ∀ s, |∑ i, y i * σ i s| ≤ √((∑ i, y i ^ 2) * B) :=
  ⟨Finset.measurable_sum _ fun i _ => (hσm i).const_mul _, fun s => by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (hσB s) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

include h hσm hσB hB in
lemma hty_ok (y : κ → ℝ) : HOK (Hty H σ y) K (C₀ + 1 * √((∑ i, y i ^ 2) * B)) := by
  obtain ⟨h1, h2⟩ := field_bd hB hσm hσB y
  have := htl_ok h h1 h2 1
  rw [abs_one] at this
  convert this using 1
  funext ω s; simp [Hty, Htl]

include h hP hπ₀ hB hσm hσB in
/-- **Joint convexity of the free energies in the field and the marks**, by Hölder's inequality at each level. -/
theorem joint_cvx (hcvx : ∀ s, ConvexOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s + 1 / 2 * Nq inn r ω) :
    ∀ m ≤ r, ConvexOn ℝ Set.univ fun x : (κ → ℝ) × Branch (N → ℝ) r =>
      Xrec P (lfE π₀ (Hty H σ x.1)) m x.2 + 1 / 2 * Nq inn (r - m) x.2 := by
  have : NeZero π₀ := ⟨hπ₀⟩
  have hK := h.hK
  intro m
  induction m with
  | zero =>
    intro _
    have hi : ∀ x : (κ → ℝ) × Branch (N → ℝ) r, Integrable (fun s => exp (Hty H σ x.1 x.2 s)) π₀ := fun x =>
      (hty_ok h hB hσm hσB x.1).int x.2
    refine (convexOn_log_integral_exp (ν := π₀)
      (g := fun (x : (κ → ℝ) × Branch (N → ℝ) r) s => Hty H σ x.1 x.2 s + 1 / 2 * Nq inn r x.2) ?_ ?_ ?_).congr
      fun x _ => ?_
    · refine Eventually.of_forall fun s => ?_
      have h1 := convexOn_comp_affine (hcvx s) (T := fun x : (κ → ℝ) × Branch (N → ℝ) r => x.2) fun x y a b _ => rfl
      have h2 : ConvexOn ℝ Set.univ fun x : (κ → ℝ) × Branch (N → ℝ) r => ∑ i, x.1 i * σ i s :=
        convexOn_of_affine fun x y a b _ => by
          simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
      refine (h1.add h2).congr fun x _ => ?_
      simp only [Hty, Pi.add_apply]; ring
    · intro x
      refine ((hi x).const_mul (exp (1 / 2 * Nq inn r x.2))).congr (Eventually.of_forall fun s => ?_)
      simp only; rw [exp_add, mul_comm]
    · intro x
      exact (((hty_ok h hB hσm hσB x.1).meas.comp measurable_prodMk_left).add_const _).aestronglyMeasurable
    · simp only [Xrec, lfE, Nat.sub_zero]
      exact log_integral_exp_add_const (hi x) _
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    set i := r - m with hidef
    have h1i : 1 ≤ i := by omega
    have hir : i ≤ r := by omega
    have hζ := zt_pos (r := r) (l := i) (by omega)
    have hprob := hP.prob i
    have : NeZero (P i) := ⟨hprob.ne_zero⟩
    set j : Fin (r + 1) := ⟨i, Nat.lt_succ_of_le hir⟩
    have hX : ∀ y : κ → ℝ, LipB K (Xrec P (lfE π₀ (Hty H σ y)) m) := fun y =>
      ((hty_ok h hB hσm hσB y).lfE_lip hπ₀).xrec hK hP m (by omega)
    have hi : ∀ x : (κ → ℝ) × Branch (N → ℝ) r, Integrable (fun z => exp (zt r i *
        Xrec P (lfE π₀ (Hty H σ x.1)) m (Function.update x.2 j z))) (P i) := fun x =>
      (hX x.1).integrable_exp_update hK hP (zt r i) x.2 j i
    have hconv := convexOn_log_integral_exp (ν := P i) (g := fun (x : (κ → ℝ) × Branch (N → ℝ) r) z =>
        zt r i * Xrec P (lfE π₀ (Hty H σ x.1)) m (Function.update x.2 j z) + zt r i * (1 / 2 * Nq inn (i - 1) x.2))
      (Eventually.of_forall fun z => by
        have h1 := convexOn_comp_affine ih (T := fun x : (κ → ℝ) × Branch (N → ℝ) r =>
          ((x.1, Function.update x.2 j z) : (κ → ℝ) × Branch (N → ℝ) r)) fun x y a b hab => by
            ext1
            · rfl
            · funext q
              by_cases hq : q = j
              · subst hq
                simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Function.update_self]
                rw [← add_smul, hab, one_smul]
              · simp [Function.update_of_ne hq]
        refine ((h1.smul hζ.le).add (convexOn_const (-(zt r i * (1 / 2 * Qi inn z))) convex_univ)).congr fun x _ => ?_
        simp only [Pi.add_apply, smul_eq_mul]
        rw [Nq_update inn h1i hir]; ring)
      (fun x => by
        refine ((hi x).const_mul (exp (zt r i * (1 / 2 * Nq inn (i - 1) x.2)))).congr (Eventually.of_forall fun z => ?_)
        simp only; rw [exp_add, mul_comm])
      (fun x => ((((hX x.1).continuous.measurable.comp (measurable_update x.2)).const_mul _).add_const _).aestronglyMeasurable)
    refine (hconv.smul (inv_nonneg.2 hζ.le)).congr fun x _ => ?_
    simp only [smul_eq_mul]
    rw [log_integral_exp_add_const (hi x), mul_add, ← mul_assoc _ (zt r i), inv_mul_cancel₀ hζ.ne', one_mul,
      show r - (m + 1) = i - 1 by omega]
    rfl

/-! ### The midpoint inequality at one level -/

/-- The coordinates of `s(τ)` as an observable of one replica. -/
def svS (σ : κ → S → ℝ) (i : κ) (x : Branch (N → ℝ) r × S) : ℝ := σ i x.2

/-- `w = 2(s(τ) − M_l)`. -/
def wv (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (l : ℕ) (τ : S)
    (ω : Branch (N → ℝ) r) (i : κ) : ℝ := 2 * (σ i τ - Mv P π₀ H (svS σ) l i ω)

/-- `q_l = wᵀ H_l w`. -/
def ql (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (l : ℕ)
    (x : Branch (N → ℝ) r × S) : ℝ := qf (Hm P π₀ H (svS σ) l x.1) (wv P π₀ H σ l x.2 x.1)

/-- A symmetric form with bounded entries that is nonnegative at `e` satisfies
`qf(w) − qf(w + 2e) ≤ 4 |κ| W C Σ|e|`. -/
lemma qf_shift (X : κ → κ → ℝ) (hs : ∀ α β, X α β = X β α) {CH W : ℝ} (hC : ∀ α β, |X α β| ≤ CH) (hW0 : 0 ≤ W)
    (w e : κ → ℝ) (hw : ∀ α, |w α| ≤ W) (he : 0 ≤ qf X e) :
    qf X w - 4 * (Fintype.card κ * W * CH) * ∑ β, |e β| ≤ qf X fun α => w α + 2 * e α := by
  have h1 : (qf X fun α => w α + 2 * e α) = qf X w + 4 * ∑ β, (∑ α, w α * X α β) * e β + 4 * qf X e := by
    have h2 : ∑ α, ∑ β, e α * X α β * w β = ∑ α, ∑ β, w α * X α β * e β := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hs]; ring
    have h3 : ∑ β, (∑ α, w α * X α β) * e β = ∑ α, ∑ β, w α * X α β * e β := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ => Finset.sum_mul _ _ _
    have h4 : (qf X fun α => w α + 2 * e α) = qf X w + 2 * ∑ α, ∑ β, w α * X α β * e β +
        2 * ∑ α, ∑ β, e α * X α β * w β + 4 * qf X e := by
      simp only [qf, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [h4, h2, h3]; ring
  have h5 : ∀ β, |(∑ α, w α * X α β) * e β| ≤ (Fintype.card κ * W * CH) * |e β| := fun β => by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => W * CH) fun α _ => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (hw α) (hC α β) (abs_nonneg _) hW0
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; exact le_of_eq (by ring)
  have h6 : -((Fintype.card κ * W * CH) * ∑ β, |e β|) ≤ ∑ β, (∑ α, w α * X α β) * e β := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun β _ => (neg_le_neg (h5 β)).trans (neg_abs_le _)
  rw [h1]; linarith

section Mid

include h hP hπ₀ hB hσm hσB

lemma svS_meas (i : κ) : Measurable (svS (N := N) (r := r) σ i) := (hσm i).comp measurable_snd

lemma mU_field {l : ℕ} (w : κ → ℝ) (ω : Branch (N → ℝ) r) :
    mU P π₀ H (fun s => ∑ i, w i * σ i s) l ω = ∑ i, w i * Mv P π₀ H (svS σ) l i ω :=
  condB_fw h hP hπ₀ hB (svS_meas h hP hπ₀ hB hσm hσB) (fun x => hσB x.2) l w ω

lemma qU_field {l : ℕ} (hl : l ≤ r) (w : κ → ℝ) (ω : Branch (N → ℝ) r) :
    qU P π₀ H (fun s => ∑ i, w i * σ i s) l ω = qf (Hm P π₀ H (svS σ) l ω) w := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  have e1 : condB P π₀ H l (fun x => (∑ i, w i * σ i x.2) ^ 2) ω = ∑ α, ∑ β, w α * Qv P π₀ H (svS σ) l α β ω * w β :=
    condB_fw2 h hP hπ₀ hB hsm hsB l w ω
  have e2 : ∀ i ∈ Ioc l r, dcond P (lfE π₀ H) l (fun η => mU P π₀ H (fun s => ∑ i, w i * σ i s) i η ^ 2) ω =
      ∑ α, ∑ β, w α * MMv P π₀ H (svS σ) l i α β ω * w β := fun i hi =>
    (qf_MMv h hP hπ₀ hB hsm hsB (Finset.mem_Ioc.1 hi).1.le (Finset.mem_Ioc.1 hi).2 w ω).symm
  simp only [qU]
  rw [e1, Finset.sum_congr rfl e2, mU_field h hP hπ₀ hB hσm hσB, pow_two, Finset.sum_mul_sum, Finset.sum_comm' (s := Ioc l r)
    (t := fun _ => univ) (t' := univ) (s' := fun _ => Ioc l r) (by simp)]
  simp only [qf, Hm, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

lemma wv_bd {l : ℕ} (hl : l ≤ r) (τ : S) (ω : Branch (N → ℝ) r) : ∑ i, wv P π₀ H σ l τ ω i ^ 2 ≤ 16 * B := by
  have h1 := hσB τ
  have h2 := sum_Mv_sq_le h hP hπ₀ hB (svS_meas (r := r) h hP hπ₀ hB hσm hσB) (fun x => hσB x.2) hl ω
  calc _ ≤ ∑ i, (8 * σ i τ ^ 2 + 8 * Mv P π₀ H (svS σ) l i ω ^ 2) := Finset.sum_le_sum fun i _ => by
        simp only [wv]; nlinarith [sq_nonneg (σ i τ + Mv P π₀ H (svS σ) l i ω)]
    _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith

/-- **The midpoint inequality at one level**, with `m = (x + x')/2`:
`2F(m) + 2tL(m) + t²q(m) ≤ F(x) + F(x') + 2tL(x') + 2t²q(x') + ¼N_l(x − x') + Ct³`. -/
theorem mid_level (hcvx : ∀ s, ConvexOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s + 1 / 2 * Nq inn r ω)
    (d : ℝ) {l : ℕ} (hl : l ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : S) (x x' : Branch (N → ℝ) r), ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      2 * Xrec P (lfE π₀ H) (r - l) ((2⁻¹ : ℝ) • (x + x')) +
          2 * t * Lf P π₀ H (svS σ) d l ((2⁻¹ : ℝ) • (x + x'), τ) + t ^ 2 * ql P π₀ H σ l ((2⁻¹ : ℝ) • (x + x'), τ) ≤
        Xrec P (lfE π₀ H) (r - l) x + Xrec P (lfE π₀ H) (r - l) x' + 2 * t * Lf P π₀ H (svS σ) d l (x', τ) +
          2 * t ^ 2 * ql P π₀ H σ l (x', τ) + 1 / 4 * Nq inn l (x - x') + C * t ^ 3 := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  have hrl : r - (r - l) = l := by omega
  have hcv := joint_cvx inn h hP hπ₀ hB hσm hσB hcvx (r - l) (by omega)
  rw [hrl] at hcv
  obtain ⟨K', hK', HT⟩ := xrec_taylor h hP hπ₀ (U := √(16 * B * B)) (Real.sqrt_nonneg _) (r - l) (by omega)
  rw [hrl] at HT
  choose CHf hCHf using fun α β => Hm_OB h hP hπ₀ hB hsm hsB hl α β
  set CH := ∑ α, ∑ β, |CHf α β|
  have hCH : ∀ ω α β, |Hm P π₀ H (svS σ) l ω α β| ≤ CH := fun ω α β => ((hCHf α β).2 ω).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun β => |CHf α β|) (fun _ _ => abs_nonneg _) (mem_univ β)).trans
      (Finset.single_le_sum (f := fun α => ∑ β, |CHf α β|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ α))))
  set W := √(16 * B)
  set c := (Fintype.card κ : ℝ) * W * CH
  refine ⟨10 * K' + 2 * (Fintype.card κ) * c ^ 2, by positivity, fun τ x x' t ht => ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  set m := (2⁻¹ : ℝ) • (x + x')
  set w' := wv P π₀ H σ l τ x'
  set w := wv P π₀ H σ l τ m
  set F := Xrec P (lfE π₀ H) (r - l)
  have hw' := wv_bd h hP hπ₀ hB hσm hσB hl τ x'
  have hu := field_bd hB hσm hσB w'
  have huU : ∀ s, |∑ i, w' i * σ i s| ≤ √(16 * B * B) := fun s =>
    (hu.2 s).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hw' hB))
  have hfield : ∀ t : ℝ, Hty H σ (t • w') = Htl H (fun s => ∑ i, w' i * σ i s) t := fun t => by
    funext ω s; simp only [Hty, Htl, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hfield0 : Hty H σ (0 : κ → ℝ) = H := by funext ω s; simp [Hty]
  -- convexity between `(0, x)` and `(2t w', x')`
  have h1 := hcv.2 (Set.mem_univ ((0 : κ → ℝ), x)) (Set.mem_univ ((2 * t) • w', x'))
    (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  have hpt : (2⁻¹ : ℝ) • ((0 : κ → ℝ), x) + (2⁻¹ : ℝ) • ((2 * t) • w', x') = (t • w', m) := by
    ext1
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, smul_smul]; congr 1; ring
    · simp only [Prod.smul_mk, Prod.mk_add_mk, m, smul_add]
  rw [hpt] at h1
  simp only [smul_eq_mul, hfield, hfield0] at h1
  -- the expansions
  have T1 := abs_le.1 (HT _ hu.1 huU (2 * t) ⟨by linarith, by linarith⟩ x')
  have T2 := abs_le.1 (HT _ hu.1 huU t ⟨ht0, by linarith⟩ m)
  rw [mU_field h hP hπ₀ hB hσm hσB, qU_field h hP hπ₀ hB hσm hσB hl] at T1 T2
  have hN := Nq_mid inn l x x'
  -- the algebra in the conditional means
  set M' := fun i => Mv P π₀ H (svS σ) l i x'
  set Mm := fun i => Mv P π₀ H (svS σ) l i m
  have hq := qf_shift (Hm P π₀ H (svS σ) l m) (Hm_symm' h hP hπ₀ hB hsm hsB l m) (hCH m) (Real.sqrt_nonneg (16 * B)) w
    (fun i => Mm i - M' i) (fun α => by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt (le_trans ?_ (wv_bd h hP hπ₀ hB hσm hσB hl τ m))
      exact Finset.single_le_sum (f := fun i => wv P π₀ H σ l τ m i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ α))
    (by
      obtain ⟨b1, -, b3, -⟩ := Hm_bounds h hP hπ₀ hB hsm hsB hl (fun i => Mm i - M' i) m
      exact (mul_nonneg (zt_nonneg _ _) b3).trans b1)
  have hww : (fun α => w α + 2 * (Mm α - M' α)) = w' := by
    funext α; simp only [w, w', wv, Mm, M']; ring
  rw [hww] at hq
  have hL : Lf P π₀ H (svS σ) d l (x', τ) - Lf P π₀ H (svS σ) d l (m, τ) =
      ∑ i, w' i * (M' i - Mm i) + ∑ i, (Mm i - M' i) ^ 2 := by
    simp only [Lf, svS]
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w', wv, M', Mm]; ring
  have hlin : ∑ i, w' i * (M' i - Mm i) = ∑ i, w' i * M' i - ∑ i, w' i * Mm i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hsq : -(2 * (Fintype.card κ) * c ^ 2 * t ^ 3) ≤ 2 * t * ∑ i, (Mm i - M' i) ^ 2 - 4 * c * t ^ 2 * ∑ i, |Mm i - M' i| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : ∑ _i : κ, -(2 * c ^ 2 * t ^ 3) = -(2 * (Fintype.card κ) * c ^ 2 * t ^ 3) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
    rw [← this]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ 2 * t * (|Mm i - M' i| - c * t) ^ 2 := by positivity
    have h2 := sq_abs (Mm i - M' i)
    have e : 2 * t * (|Mm i - M' i| - c * t) ^ 2 =
        2 * t * |Mm i - M' i| ^ 2 - 4 * c * t ^ 2 * |Mm i - M' i| + 2 * c ^ 2 * t ^ 3 := by ring
    rw [e, h2] at h0; linarith
  have hq2 := mul_le_mul_of_nonneg_left hq (sq_nonneg t)
  have hLt : 2 * t * Lf P π₀ H (svS σ) d l (x', τ) - 2 * t * Lf P π₀ H (svS σ) d l (m, τ) =
      2 * t * ∑ i, w' i * M' i - 2 * t * ∑ i, w' i * Mm i + 2 * t * ∑ i, (Mm i - M' i) ^ 2 := by
    rw [← mul_sub, hL, hlin]; ring
  set G1 := Xrec P (lfE π₀ (Htl H (fun s => ∑ i, w' i * σ i s) (2 * t))) (r - l) x'
  set G2 := Xrec P (lfE π₀ (Htl H (fun s => ∑ i, w' i * σ i s) t)) (r - l) m
  have T1b : G1 - F x' - 2 * t * ∑ i, w' i * M' i - (2 * t) ^ 2 / 2 * qf (Hm P π₀ H (svS σ) l x') w' ≤ K' * (2 * t) ^ 3 := T1.2
  have T2a : -(K' * t ^ 3) ≤ G2 - F m - t * ∑ i, w' i * Mm i - t ^ 2 / 2 * qf (Hm P π₀ H (svS σ) l m) w' := T2.1
  have q1 : ql P π₀ H σ l (x', τ) = qf (Hm P π₀ H (svS σ) l x') w' := rfl
  have q2 : ql P π₀ H σ l (m, τ) = qf (Hm P π₀ H (svS σ) l m) w := rfl
  rw [q1, q2]
  have h1' : G2 + 1 / 2 * Nq inn l m ≤ 2⁻¹ * (F x + 1 / 2 * Nq inn l x) + 2⁻¹ * (G1 + 1 / 2 * Nq inn l x') := h1
  have hN' : Nq inn l x + Nq inn l x' = 2 * Nq inn l m + 1 / 2 * Nq inn l (x - x') := hN
  have hq3 : t ^ 2 * qf (Hm P π₀ H (svS σ) l m) w - 4 * c * t ^ 2 * ∑ i, |Mm i - M' i| ≤
      t ^ 2 * qf (Hm P π₀ H (svS σ) l m) w' := by
    refine le_trans (le_of_eq ?_) hq2
    simp only [c, W]; ring
  linarith

/-! ### The whole potential -/

/-- The exponent `H(ω, τ) − δ Σ_l F_l(ω)` of the law of the marks given `R = τ` with respect to the Gaussian measure. -/
def pot (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (τ : S) (ω : Branch (N → ℝ) r) : ℝ :=
  H ω τ - dl r * ∑ l ∈ range (r + 1), Xrec P (lfE π₀ H) (r - l) ω

/-- `𝒜 = δ Σ_{l ∈ I} L_l`. -/
def AI (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (d : ℝ) (I : Finset ℕ)
    (x : Branch (N → ℝ) r × S) : ℝ := dl r * ∑ l ∈ I, Lf P π₀ H (svS σ) d l x

/-- `𝒬 = δ Σ_{l ∈ I} q_l`. -/
def QI (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (I : Finset ℕ)
    (x : Branch (N → ℝ) r × S) : ℝ := dl r * ∑ l ∈ I, ql P π₀ H σ l x

/-- The midpoint inequality for the perturbed potential. -/
theorem pot_mid (hcvx : ∀ s, ConvexOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s + 1 / 2 * Nq inn r ω)
    (hccv : ∀ s, ConcaveOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s) (d : ℝ) {I : Finset ℕ} (hI : I ⊆ range (r + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : S) (x x' : Branch (N → ℝ) r), ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      pot P π₀ H τ x + (pot P π₀ H τ x' - 2 * t * AI P π₀ H σ d I (x', τ) - 2 * t ^ 2 * QI P π₀ H σ I (x', τ)) ≤
        2 * (pot P π₀ H τ ((2⁻¹ : ℝ) • (x + x')) - t * AI P π₀ H σ d I ((2⁻¹ : ℝ) • (x + x'), τ) -
          t ^ 2 / 2 * QI P π₀ H σ I ((2⁻¹ : ℝ) • (x + x'), τ)) + ∑ j, ∑ e, (x - x') j e ^ 2 / 4 + C * t ^ 3 := by
  have hex : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (l ≤ r → ∀ (τ : S) (x x' : Branch (N → ℝ) r), ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      2 * Xrec P (lfE π₀ H) (r - l) ((2⁻¹ : ℝ) • (x + x')) +
          2 * t * Lf P π₀ H (svS σ) d l ((2⁻¹ : ℝ) • (x + x'), τ) + t ^ 2 * ql P π₀ H σ l ((2⁻¹ : ℝ) • (x + x'), τ) ≤
        Xrec P (lfE π₀ H) (r - l) x + Xrec P (lfE π₀ H) (r - l) x' + 2 * t * Lf P π₀ H (svS σ) d l (x', τ) +
          2 * t ^ 2 * ql P π₀ H σ l (x', τ) + 1 / 4 * Nq inn l (x - x') + C * t ^ 3) := fun l => by
    by_cases hl : l ≤ r
    · obtain ⟨C, h1, h2⟩ := mid_level inn h hP hπ₀ hB hσm hσB hcvx d hl
      exact ⟨C, h1, fun _ => h2⟩
    · exact ⟨0, le_rfl, fun h => absurd h hl⟩
  choose C hC0 hC using hex
  have hd := dl_pos r
  refine ⟨dl r * ∑ l ∈ range (r + 1), C l, mul_nonneg hd.le (Finset.sum_nonneg fun _ _ => hC0 _), fun τ x x' t ht => ?_⟩
  set m := (2⁻¹ : ℝ) • (x + x')
  have hH : H x τ + H x' τ ≤ 2 * H m τ := by
    have := (hccv τ).2 (Set.mem_univ x) (Set.mem_univ x') (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
    have hm : m = (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • x' := smul_add _ _ _
    rw [hm]
    simp only [smul_eq_mul] at this
    linarith
  have e1 : ∀ (g : ℕ → ℝ), ∑ l ∈ I, g l = ∑ l ∈ range (r + 1), if l ∈ I then g l else 0 := fun g => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hI]
  have hz : ∑ l ∈ range (r + 1), 1 / 4 * Nq inn l (x - x') ≤ (r + 1) * ∑ j, ∑ e, (x - x') j e ^ 2 / 4 := by
    refine (Finset.sum_le_sum (g := fun _ => ∑ j, ∑ e, (x - x') j e ^ 2 / 4) fun l _ => ?_).trans ?_
    · have := Nq_le inn l (x - x')
      simp only [← Finset.sum_div]; linarith
    · rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; exact le_rfl
  have hsum : ∑ l ∈ range (r + 1), (2 * Xrec P (lfE π₀ H) (r - l) m +
        (2 * t * (if l ∈ I then Lf P π₀ H (svS σ) d l (m, τ) else 0) + t ^ 2 * (if l ∈ I then ql P π₀ H σ l (m, τ) else 0))) ≤
      ∑ l ∈ range (r + 1), (Xrec P (lfE π₀ H) (r - l) x + Xrec P (lfE π₀ H) (r - l) x' +
        (2 * t * (if l ∈ I then Lf P π₀ H (svS σ) d l (x', τ) else 0) +
          2 * t ^ 2 * (if l ∈ I then ql P π₀ H σ l (x', τ) else 0)) + 1 / 4 * Nq inn l (x - x') + C l * t ^ 3) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
    by_cases hli : l ∈ I
    · simp only [if_pos hli]
      have := hC l hlr τ x x' t ht
      rw [show (2⁻¹ : ℝ) • (x + x') = m from rfl] at this
      linarith
    · simp only [if_neg hli]
      have h1 := hC l hlr τ x x' 0 ⟨le_rfl, by norm_num⟩
      have h2 := mul_nonneg (hC0 l) (pow_nonneg ht.1 3)
      rw [show (2⁻¹ : ℝ) • (x + x') = m from rfl] at h1
      simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1 ⊢
      linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← e1] at hsum
  have hsum2 := mul_le_mul_of_nonneg_left hsum hd.le
  have hz2 := mul_le_mul_of_nonneg_left hz hd.le
  have hdr : dl r * ((r : ℝ) + 1) = 1 := by unfold dl; exact inv_mul_cancel₀ (by positivity)
  rw [← mul_assoc, hdr, one_mul, ← Finset.mul_sum] at hz2
  simp only [pot, AI, QI]
  linarith

lemma Lf_OB (d : ℝ) {l : ℕ} (hl : l ≤ r) : OB (|d| + 4 * B) (Lf P π₀ H (svS σ) d l) := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  refine ⟨measurable_const.sub (Finset.measurable_sum _ fun α _ =>
    ((hsm α).sub ((Mv_OB h hP hπ₀ hB hsm (fun x => hσB x.2) hl α).1.comp measurable_fst)).pow_const 2), fun x => ?_⟩
  have h1 := wv_bd h hP hπ₀ hB hσm hσB hl x.2 x.1
  have h2 : ∑ α, (svS σ α x - Mv P π₀ H (svS σ) l α x.1) ^ 2 ≤ 4 * B := by
    have : ∑ i, wv P π₀ H σ l x.2 x.1 i ^ 2 = 4 * ∑ α, (svS σ α x - Mv P π₀ H (svS σ) l α x.1) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [wv, svS]; ring
    linarith
  have h3 : 0 ≤ ∑ α, (svS σ α x - Mv P π₀ H (svS σ) l α x.1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rwa [abs_of_nonneg h3]

lemma ql_OB {l : ℕ} (hl : l ≤ r) : OB (16 * B * B) (ql P π₀ H σ l) := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  have hw : ∀ i, Measurable fun x : Branch (N → ℝ) r × S => wv P π₀ H σ l x.2 x.1 i := fun i =>
    ((hsm i).sub ((Mv_OB h hP hπ₀ hB hsm hsB hl i).1.comp measurable_fst)).const_mul 2
  constructor
  · refine Finset.measurable_sum _ fun α _ => Finset.measurable_sum _ fun β _ => ((hw α).mul ?_).mul (hw β)
    obtain ⟨C, hC⟩ := Hm_OB h hP hπ₀ hB hsm hsB hl α β
    exact hC.1.comp measurable_fst
  · intro x
    obtain ⟨b1, b2, b3, b4⟩ := Hm_bounds h hP hπ₀ hB hsm hsB hl (wv P π₀ H σ l x.2 x.1) x.1
    have h0 : 0 ≤ ql P π₀ H σ l x := (mul_nonneg (zt_nonneg _ _) b3).trans b1
    rw [abs_of_nonneg h0]
    exact (b2.trans b4).trans (mul_le_mul_of_nonneg_right (wv_bd h hP hπ₀ hB hσm hσB hl x.2 x.1) hB)

end Mid

/-- `Σ_{i=1}^r ζ_i (F_i − F_{i−1}) − F_r = −δ Σ_{l=0}^r F_l`: the density of the marks. -/
lemma pot_eq (L : Branch (N → ℝ) r → ℝ) (ω : Branch (N → ℝ) r) :
    lgW P L (Icc 1 r) ω - L ω = -(dl r * ∑ l ∈ range (r + 1), Xrec P L (r - l) ω) := by
  set a : ℕ → ℝ := fun i => Xrec P L (r - i) ω
  have h1 : ∀ n : ℕ, ∑ i ∈ Icc 1 n, (i : ℝ) * (a i - a (i - 1)) = n * a n - ∑ i ∈ range n, a i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, Nat.add_sub_cancel]; push_cast; ring
  have h2 : lgW P L (Icc 1 r) ω = dl r * ∑ i ∈ Icc 1 r, (i : ℝ) * (a i - a (i - 1)) := by
    simp only [lgW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_Icc.1 hi
    simp only [a, zt]
    rw [show r - (i - 1) = r - i + 1 by omega]; ring
  have h3 : L ω = a r := by simp [a, Xrec]
  have hdr : dl r * ((r : ℝ) + 1) = 1 := by unfold dl; exact inv_mul_cancel₀ (by positivity)
  rw [h2, h1, Finset.sum_range_succ, h3]
  linear_combination a r * hdr

/-- Second-order comparison at `t = 0`. -/
lemma var_of_log {V : ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), t ^ 2 * V ≤ C * t ^ 3) : V ≤ 0 := by
  by_contra hV
  push Not at hV
  set t := min (1 / 2) (V / (2 * (C + 1)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have h1 := h t ⟨ht, min_le_left _ _⟩
  have h2 : V ≤ C * t := by
    have : t ^ 2 * V ≤ t ^ 2 * (C * t) := by linarith [show C * t ^ 3 = t ^ 2 * (C * t) by ring]
    exact le_of_mul_le_mul_left this (by positivity)
  have h3 : t ≤ V / (2 * (C + 1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h3
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **Step 2 given `R = τ`**: `Var(𝒜 | R = τ) ≤ E[𝒬 | R = τ]`. -/
theorem var_given {H : Branch (N → ℝ) r → S → ℝ} (h : HOK H K C₀) (hπ₀ : π₀ ≠ 0) (hB : 0 ≤ B)
    (hσm : ∀ i, Measurable (σ i)) (hσB : ∀ s, ∑ i, σ i s ^ 2 ≤ B) {P : ℕ → Measure (N → ℝ)}
    (hPg : P = fun _ => gaussV (E := N) 1) (hP : ExpMom P)
    (hcvx : ∀ s, ConvexOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s + 1 / 2 * Nq inn r ω)
    (hccv : ∀ s, ConcaveOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s) (d : ℝ) {I : Finset ℕ} (hI : I ⊆ range (r + 1))
    (τ : S) :
    ∫ ω, AI P π₀ H σ d I (ω, τ) ^ 2 ∂(brLaw P r).tilted (pot P π₀ H τ) -
        (∫ ω, AI P π₀ H σ d I (ω, τ) ∂(brLaw P r).tilted (pot P π₀ H τ)) ^ 2 ≤
      ∫ ω, QI P π₀ H σ I (ω, τ) ∂(brLaw P r).tilted (pot P π₀ H τ) := by
  have hK := h.hK
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have hpr := brLaw_prob (r := r) hP
  obtain ⟨C, hC, hmid⟩ := pot_mid inn h hP hπ₀ hB hσm hσB hcvx hccv d hI
  have hlip : LipB (KW r K + K + K) (pot P π₀ H τ) := fun ω ω' => by
    have e : ∀ ω, pot P π₀ H τ ω = H ω τ + lgW P (lfE π₀ H) (Icc 1 r) ω - lfE π₀ H ω := fun ω => by
      have := pot_eq (P := P) (lfE π₀ H) ω
      simp only [pot]; linarith
    rw [e, e]
    have a1 := (lgW_lip hK hP hL (Finset.Subset.refl (Icc 1 r))) ω ω'
    have a2 := h.lip τ ω ω'
    have a3 := (abs_le.1 (hL.abs_sub_le ω ω')).1
    linarith
  have i0 : Integrable (fun ω => exp (pot P π₀ H τ ω)) (brLaw P r) := by
    simpa using integrable_exp_mul hP hlip (φ := fun _ => 1) measurable_const (C := 1) (by simp)
  have hZ := integral_exp_pos i0
  have hν : IsProbabilityMeasure ((brLaw P r).tilted (pot P π₀ H τ)) := isProbabilityMeasure_tilted i0
  set ν := (brLaw P r).tilted (pot P π₀ H τ)
  have oA : OB (|dl r| * ∑ l ∈ I, (|d| + 4 * B)) (AI P π₀ H σ d I) :=
    (OB.sum I fun l hl => Lf_OB h hP hπ₀ hB hσm hσB d (by have := Finset.mem_range.1 (hI hl); omega)).const_mul (dl r)
  have oQ : OB (|dl r| * ∑ l ∈ I, (16 * B * B)) (QI P π₀ H σ I) :=
    (OB.sum I fun l hl => ql_OB h hP hπ₀ hB hσm hσB (by have := Finset.mem_range.1 (hI hl); omega)).const_mul (dl r)
  set D := |dl r| * ∑ l ∈ I, (|d| + 4 * B) + |dl r| * ∑ l ∈ I, (16 * B * B)
  have hDA : 0 ≤ |dl r| * ∑ l ∈ I, (|d| + 4 * B) := by positivity
  have hDQ : 0 ≤ |dl r| * ∑ l ∈ I, (16 * B * B) := by positivity
  set A : Branch (N → ℝ) r → ℝ := fun ω => AI P π₀ H σ d I (ω, τ)
  set Q : Branch (N → ℝ) r → ℝ := fun ω => QI P π₀ H σ I (ω, τ)
  have mA : Measurable A := oA.1.comp measurable_prodMk_right
  have mQ : Measurable Q := oQ.1.comp measurable_prodMk_right
  have bA : ∀ ω, |A ω| ≤ D := fun ω => (oA.2 _).trans (by simp only [D]; linarith)
  have bQ : ∀ ω, |Q ω| ≤ D := fun ω => (oQ.2 _).trans (by simp only [D]; linarith)
  have hD : 0 ≤ D := add_nonneg hDA hDQ
  obtain ⟨K', hK', H1⟩ := cum_step (ζ := 1) one_pos le_rfl hD
  -- the perturbed partition functions
  set Zt : ℝ → ℝ := fun t => ∫ ω, exp (pot P π₀ H τ ω - t * A ω - t ^ 2 / 2 * Q ω) ∂brLaw P r
  have mE : ∀ t : ℝ, Measurable fun ω => pot P π₀ H τ ω - t * A ω - t ^ 2 / 2 * Q ω := fun t =>
    (hlip.continuous.measurable.sub (mA.const_mul t)).sub (mQ.const_mul _)
  have iE : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (fun ω => exp (pot P π₀ H τ ω - t * A ω - t ^ 2 / 2 * Q ω)) (brLaw P r) :=
    fun t ht => by
      refine (i0.mul_const (exp (2 * D))).mono' (mE t).exp.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
      refine exp_le_exp.2 ?_
      have a1 := abs_le.1 (bA ω)
      have a2 := abs_le.1 (bQ ω)
      have t2 : t ^ 2 / 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have b1 : -(t * A ω) ≤ D := by nlinarith [ht.1, ht.2]
      have b2 : -(t ^ 2 / 2 * Q ω) ≤ D := by nlinarith [sq_nonneg t]
      linarith
  have hZt : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Zt t := fun t ht => integral_exp_pos (iE t ht)
  -- Prékopa–Leindler
  have hPL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), Zt 0 * Zt (2 * t) ≤ exp (C * t ^ 3) * Zt t ^ 2 := fun t ht => by
    have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have ht2 : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have pl := (pl_gauss.pi (ι := N)).pi (ι := Fin (r + 1))
    have hm : (Measure.pi fun _ : Fin (r + 1) => Measure.pi fun _ : N => ProbabilityTheory.gaussianReal 0 1) =
        brLaw P r := by rw [hPg]; rfl
    rw [hm] at pl
    have := pl (fun ω => ENNReal.ofReal (exp (pot P π₀ H τ ω - 0 * A ω - 0 ^ 2 / 2 * Q ω)))
      (fun ω => ENNReal.ofReal (exp (pot P π₀ H τ ω - (2 * t) * A ω - (2 * t) ^ 2 / 2 * Q ω)))
      (fun ω => ENNReal.ofReal (exp (C * t ^ 3 / 2)) * ENNReal.ofReal (exp (pot P π₀ H τ ω - t * A ω - t ^ 2 / 2 * Q ω)))
      (mE 0).exp.ennreal_ofReal (mE _).exp.ennreal_ofReal ((mE t).exp.ennreal_ofReal.const_mul _) fun x x' => by
        rw [ofexp_mul, ofexp_mul, sq_exp, ofexp_mul]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
        have := hmid τ x x' t ht
        simp only [A, Q]
        linarith
    have hsq : ∀ X : ENNReal, (ENNReal.ofReal (exp (C * t ^ 3 / 2)) * X) ^ 2 = ENNReal.ofReal (exp (C * t ^ 3)) * X ^ 2 :=
      fun X => by rw [mul_pow, sq_exp, show 2 * (C * t ^ 3 / 2) = C * t ^ 3 by ring]
    rw [lintegral_const_mul _ (mE t).exp.ennreal_ofReal, hsq,
      ← ofReal_integral_eq_lintegral_ofReal (iE 0 ⟨le_rfl, zero_le_one⟩) (Eventually.of_forall fun _ => (exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal (iE _ ht2) (Eventually.of_forall fun _ => (exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal (iE t ht1) (Eventually.of_forall fun _ => (exp_pos _).le),
      ← ENNReal.ofReal_mul (hZt 0 ⟨le_rfl, zero_le_one⟩).le, ← ENNReal.ofReal_pow (hZt t ht1).le,
      ← ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this
  have hZ0 : Zt 0 = ∫ ω, exp (pot P π₀ H τ ω) ∂brLaw P r := by simp [Zt]
  -- the expansion of the logarithm
  set V := ∫ ω, A ω ^ 2 ∂ν - (∫ ω, A ω ∂ν) ^ 2 - ∫ ω, Q ω ∂ν
  have hexp : ∀ t ∈ Set.Icc (0 : ℝ) 1, |log (Zt t) - log (Zt 0) + t * ∫ ω, A ω ∂ν - t ^ 2 / 2 * V| ≤ K' * t ^ 3 := fun t ht => by
    have h1 := H1 ν (fun ω => -A ω) (fun ω => -Q ω) (fun ω => -(t * A ω) - t ^ 2 / 2 * Q ω) t ht mA.neg mQ.neg
      ((mA.const_mul t).neg.sub (mQ.const_mul _)) (fun ω => by rw [abs_neg]; exact bA ω)
      (fun ω => by rw [abs_neg]; exact bQ ω) (fun ω => by
        rw [show -(t * A ω) - t ^ 2 / 2 * Q ω - t * -A ω - t ^ 2 / 2 * -Q ω = 0 by ring, abs_zero]
        exact mul_nonneg hD (pow_nonneg ht.1 3))
    have e1 : ∫ ω, exp (1 * (-(t * A ω) - t ^ 2 / 2 * Q ω)) ∂ν = Zt t / Zt 0 := by
      rw [hZ0, integral_tilted, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [smul_eq_mul, one_mul]
      rw [div_mul_eq_mul_div, ← exp_add]; congr 2; ring
    rw [e1, Real.log_div (hZt t ht).ne' (hZt 0 ⟨le_rfl, zero_le_one⟩).ne', integral_neg, integral_neg] at h1
    simp only [neg_sq] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1; simp only [V]; ring
  have hfin : V ≤ 0 := by
    refine var_of_log (C := C + 10 * K') (by positivity) fun t ht => ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
    have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans (by norm_num)⟩
    have ht2 : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have z0 := hZt 0 ⟨le_rfl, zero_le_one⟩
    have h1 := Real.log_le_log (mul_pos z0 (hZt _ ht2)) (hPL t ht')
    rw [Real.log_mul z0.ne' (hZt _ ht2).ne', Real.log_mul (exp_pos _).ne' (pow_pos (hZt t ht1) 2).ne', Real.log_exp,
      Real.log_pow] at h1
    push_cast at h1
    have h2 := (abs_le.1 (hexp t ht1)).2
    have h3 := (abs_le.1 (hexp (2 * t) ht2)).1
    have e : K' * (2 * t) ^ 3 = 8 * (K' * t ^ 3) := by ring
    have e' : (2 * t) ^ 2 / 2 * V = 2 * (t ^ 2 * V) := by ring
    rw [e, e'] at h3
    linarith
  simp only [V] at hfin
  linarith

end BL

end GaussianComparison.Cascade
