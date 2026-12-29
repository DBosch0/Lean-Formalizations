import GaussianComparison.Limit.HierZero
import GaussianComparison.Limit.HierAvg

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

variable {n p a M : ℕ} [NeZero a] [NeZero M]

/-- `E⟨F⟩` over replicas whose blocks split at depth `j`, for the profile `P = (a, b, c)` at time `t`. -/
def hT (NL : Fin a → Mat n 1) (c : Fin M → Mat p 1) (κ : ℕ → ℝ) (β lam : ℝ) (P : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (t : ℝ)
    (j : ℕ) (F : Fin a × Fin M → Fin a × Fin M → ℝ) : ℝ :=
  ∫ X, cascTerm (r := 1) κ (fun ξ => Fnest β (lam / β) (Ufield NL c (fun _ _ => 0) t P.1 P.2.1 P.2.2 X ξ))
    (fun ξ => wt β (lam / β) (Ufield NL c (fun _ _ => 0) t P.1 P.2.1 P.2.2 X ξ)) j F ∂Xlaw n p

lemma measurable_Ufield {Ω : Type*} [MeasurableSpace Ω] (NL : Fin a → Mat n 1)
    {c : Ω → Fin M → Mat p 1} (hc : Measurable c) {P : Ω → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)}
    (h1 : ∀ l, Measurable fun ω => (P ω).1 l) (h2 : ∀ l, Measurable fun ω => (P ω).2.1 l)
    (h3 : ∀ l, Measurable fun ω => (P ω).2.2 l) {t : Ω → ℝ} (ht : Measurable t) (x : Fin a × Fin M) :
    Measurable fun q : (Ω × Matrix (Fin n) (Fin p) ℝ) × HPath n p 1 =>
      Ufield (r := 1) NL (c q.1.1) (fun _ _ => 0) (t q.1.1) (P q.1.1).1 (P q.1.1).2.1 (P q.1.1).2.2 q.1.2 q.2 x := by
  have hent : ∀ (i : Fin M) (j : Fin p) (q : Fin 1),
      Measurable fun x : (Ω × Matrix (Fin n) (Fin p) ℝ) × HPath n p 1 => c x.1.1 i j q := fun i j q =>
    (measurable_mat_entry j q).comp ((measurable_pi_apply i).comp (hc.comp (measurable_fst.comp measurable_fst)))
  have hX : ∀ (i : Fin n) (j : Fin p), Measurable fun x : (Ω × Matrix (Fin n) (Fin p) ℝ) × HPath n p 1 => x.1.2 i j :=
    fun i j => (measurable_mat_entry i j).comp (measurable_snd.comp measurable_fst)
  have hξ : ∀ l e, Measurable fun x : (Ω × Matrix (Fin n) (Fin p) ℝ) × HPath n p 1 => x.2 l e := fun l e =>
    (measurable_pi_apply e).comp ((measurable_pi_apply l).comp measurable_snd)
  have hΩ : Measurable fun x : (Ω × Matrix (Fin n) (Fin p) ℝ) × HPath n p 1 => x.1.1 := measurable_fst.comp measurable_fst
  have hpv : ∀ {g : Ω → ℕ → ℝ}, (∀ l, Measurable fun ω => g ω l) → ∀ l, Measurable fun ω => g ω l - prevV (g ω) l :=
    fun hg l => by
      unfold prevV
      by_cases hl : l = 0
      · simp only [hl, ite_true]; exact (hg 0).sub measurable_const
      · simp only [hl, ite_false]; exact (hg l).sub (hg _)
  simp only [Ufield, frob, Matrix.mul_apply, zPath, gPath, hPath, Matrix.sum_apply, Matrix.smul_apply, Xof,
    Matrix.of_apply, smul_eq_mul]
  refine ((((Measurable.mul (ht.comp hΩ).sqrt ?_).add ?_).add (Measurable.const_mul ?_ _)).add ?_).add_const _
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun q _ =>
      (Finset.measurable_sum _ fun k _ => (hX i k).mul (hent _ k q)).const_mul _
  · exact Finset.measurable_sum _ fun l _ => ((((hpv h3 l).comp hΩ).const_mul _).sqrt).mul (hξ l _)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun q _ =>
      (Finset.measurable_sum _ fun (l : Fin (1 + 1)) _ => (((hpv h1 l).comp hΩ).sqrt).mul (hξ l _)).mul (hent _ i q)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun q _ =>
      (Finset.measurable_sum _ fun (l : Fin (1 + 1)) _ => (((hpv h2 l).comp hΩ).sqrt).mul (hξ l _)).mul_const _

lemma measurable_hT {Ω : Type*} [MeasurableSpace Ω] (NL : Fin a → Mat n 1) (κ : ℕ → ℝ) (β lam : ℝ)
    {c : Ω → Fin M → Mat p 1} (hc : Measurable c) {P : Ω → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)}
    (h1 : ∀ l, Measurable fun ω => (P ω).1 l) (h2 : ∀ l, Measurable fun ω => (P ω).2.1 l)
    (h3 : ∀ l, Measurable fun ω => (P ω).2.2 l) {t : Ω → ℝ} (ht : Measurable t) (j : ℕ)
    {F : Ω → Fin a × Fin M → Fin a × Fin M → ℝ} (hF : ∀ x y, Measurable fun ω => F ω x y) :
    Measurable fun ω => hT NL (c ω) κ β lam (P ω) (t ω) j (F ω) := by
  have h := measurable_cascTerm (r := 1) β (lam / β) κ
    (U := fun (ω : Ω × Matrix (Fin n) (Fin p) ℝ) ξ =>
      Ufield (r := 1) NL (c ω.1) (fun _ _ => 0) (t ω.1) (P ω.1).1 (P ω.1).2.1 (P ω.1).2.2 ω.2 ξ) (measurable_Ufield NL hc h1 h2 h3 ht)
    (F := fun ω => F ω.1) (fun x y => (hF x y).comp measurable_fst) j
  exact (h.stronglyMeasurable.integral_prod_right' (ν := Xlaw n p)).measurable

section Fixed

variable (NL : Fin a → Mat n 1) (c : Fin M → Mat p 1) {κ : ℕ → ℝ} {β lam : ℝ} (P : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (t : ℝ)

lemma measurable_cascX (j : ℕ) (F : Fin a × Fin M → Fin a × Fin M → ℝ) :
    Measurable fun X : Matrix (Fin n) (Fin p) ℝ => cascTerm (r := 1) κ
      (fun ξ => Fnest β (lam / β) (Ufield NL c (fun _ _ => 0) t P.1 P.2.1 P.2.2 X ξ))
      (fun ξ => wt β (lam / β) (Ufield NL c (fun _ _ => 0) t P.1 P.2.1 P.2.2 X ξ)) j F := by
  have hφ : Measurable fun q : Matrix (Fin n) (Fin p) ℝ × HPath n p 1 => (((), q.1), q.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hU : ∀ x, Measurable fun q : Matrix (Fin n) (Fin p) ℝ × HPath n p 1 =>
      Ufield (r := 1) NL c (fun _ _ => 0) t P.1 P.2.1 P.2.2 q.1 q.2 x := fun x => by
    have h := measurable_Ufield (Ω := Unit) (n := n) (p := p) NL (c := fun _ => c) measurable_const (P := fun _ => P)
      (fun _ => measurable_const) (fun _ => measurable_const) (fun _ => measurable_const) (t := fun _ => t)
      measurable_const x
    have h2 := h.comp hφ
    simp only [Function.comp_def] at h2
    exact h2
  exact measurable_cascTerm (r := 1) β (lam / β) κ
    (U := fun X ξ => Ufield (r := 1) NL c (fun _ _ => 0) t P.1 P.2.1 P.2.2 X ξ) hU (F := fun _ => F)
    (fun _ _ => measurable_const) j

lemma integrable_hT (hκ : ∀ l, 1 ≤ l → l ≤ 1 → 0 < κ l) (hβ : 0 < β) (hlam : 0 < lam) {j : ℕ} (hj : j ≤ 1)
    (F : Fin a × Fin M → Fin a × Fin M → ℝ) :
    Integrable (fun X => cascTerm (r := 1) κ
      (fun ξ => Fnest β (lam / β) (Ufield NL c (fun _ _ => 0) t P.1 P.2.1 P.2.2 X ξ))
      (fun ξ => wt β (lam / β) (Ufield NL c (fun _ _ => 0) t P.1 P.2.1 P.2.2 X ξ)) j F) (Xlaw n p) := by
  have hm : lam / β ≠ 0 := (div_pos hlam hβ).ne'
  refine Integrable.of_bound (measurable_cascX NL c P t j F).aestronglyMeasurable (∑ y, ∑ z, |F y z|)
    (Eventually.of_forall fun X => ?_)
  simp only [Ufield_eqS, Real.norm_eq_abs]
  refine cascTerm_le _ _ hβ.ne' hm hκ hj fun y z => ?_
  exact (single_le_sum (f := fun z => |F y z|) (fun _ _ => abs_nonneg _) (mem_univ z)).trans
    (single_le_sum (f := fun y => ∑ z, |F y z|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ y))

lemma hT_le (hκ : ∀ l, 1 ≤ l → l ≤ 1 → 0 < κ l) (hβ : 0 < β) (hlam : 0 < lam) {j : ℕ} (hj : j ≤ 1)
    {F : Fin a × Fin M → Fin a × Fin M → ℝ} {C : ℝ} (hF : ∀ y z, |F y z| ≤ C) : |hT NL c κ β lam P t j F| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := Xlaw n p) (C := C) (f := fun X => cascTerm (r := 1) κ
      (fun ξ => Fnest β (lam / β) (Ufield NL c (fun _ _ => 0) t P.1 P.2.1 P.2.2 X ξ))
      (fun ξ => wt β (lam / β) (Ufield NL c (fun _ _ => 0) t P.1 P.2.1 P.2.2 X ξ)) j F) (Eventually.of_forall fun X => by
    simp only [Ufield_eqS, Real.norm_eq_abs]
    exact cascTerm_le _ _ hβ.ne' (div_pos hlam hβ).ne' hκ hj hF)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h; exact h

lemma hT_one (hκ : ∀ l, 1 ≤ l → l ≤ 1 → 0 < κ l) (hβ : 0 < β) (hlam : 0 < lam) {j : ℕ} (hj : j ≤ 1) :
    hT NL c κ β lam P t j (fun _ _ => 1) = 1 := by
  unfold hT
  simp only [Ufield_eqS, cascTerm_one _ _ hβ.ne' (div_pos hlam hβ).ne' hκ hj]
  simp

lemma hT_smul (x : ℝ) (j : ℕ) (F : Fin a × Fin M → Fin a × Fin M → ℝ) :
    hT NL c κ β lam P t j (fun y z => x * F y z) = x * hT NL c κ β lam P t j F := by
  unfold hT
  simp only [cascTerm_smul]
  rw [integral_const_mul]

lemma hT_add (hκ : ∀ l, 1 ≤ l → l ≤ 1 → 0 < κ l) (hβ : 0 < β) (hlam : 0 < lam) {j : ℕ} (hj : j ≤ 1)
    (F G : Fin a × Fin M → Fin a × Fin M → ℝ) :
    hT NL c κ β lam P t j (fun y z => F y z + G y z) = hT NL c κ β lam P t j F + hT NL c κ β lam P t j G := by
  unfold hT
  rw [← integral_add (integrable_hT NL c P t hκ hβ hlam hj F) (integrable_hT NL c P t hκ hβ hlam hj G)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [Ufield_eqS]
  exact cascTerm_add _ _ hβ.ne' (div_pos hlam hβ).ne' hκ hj F G

/-- The pair average splits into different blocks (weight `κ/λ`) and the same block (weight `1 − κ/λ`). -/
lemma hierPair_split {κ : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hlam : 0 < lam)
    (prof : ℝ → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (F : ℕ → Fin a × Fin M → Fin a × Fin M → ℝ) :
    hierPair (r := 1) NL c (fun _ _ => 0) (two 0 κ) β lam prof t F =
      κ / lam * hT NL c (two 0 κ) β lam (prof t) t 0 (F 0) + (1 - κ / lam) * hT NL c (two 0 κ) β lam (prof t) t 1 (F 1) := by
  have hκ' : ∀ l, 1 ≤ l → l ≤ 1 → 0 < two 0 κ l := fun l h1 h2 => by
    have : l ≠ 0 := by omega
    simpa [two, this] using hκ
  unfold hierPair hT cascPair
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [integral_add ((integrable_hT NL c (prof t) t hκ' hβ hlam (Nat.zero_le 1) (F 0)).const_mul _)
    ((integrable_hT NL c (prof t) t hκ' hβ hlam le_rfl (F 1)).const_mul _), integral_const_mul, integral_const_mul]
  simp [zetaC, two]

end Fixed

/-! ### The endpoint `t = 1` -/

/-- The soft minimum is non-decreasing in the inverse temperature. -/
lemma soft_mono {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) {l1 l2 : ℝ} (h1 : 0 < l1) (h : l1 ≤ l2) :
    -(1 / l1) * log (∑ i, exp (-l1 * v i)) ≤ -(1 / l2) * log (∑ i, exp (-l2 * v i)) := by
  have h2 : 0 < l2 := h1.trans_le h
  have hS : 0 < ∑ i, exp (-l1 * v i) := sum_pos (fun i _ => exp_pos _) univ_nonempty
  set s := log (∑ i, exp (-l1 * v i)) with hs
  have hv : ∀ i, -v i ≤ s / l1 := fun i => by
    rw [le_div_iff₀ h1]
    have := Real.log_le_log (exp_pos _) (single_le_sum (f := fun i => exp (-l1 * v i)) (fun _ _ => (exp_pos _).le) (mem_univ i))
    rw [Real.log_exp] at this; linarith
  have h3 : ∑ i, exp (-l2 * v i) ≤ exp ((l2 - l1) * (s / l1) + s) := by
    rw [exp_add, hs, Real.exp_log hS, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hv i) (sub_nonneg.2 h); linarith
  have h4 := Real.log_le_log (sum_pos (fun i _ => exp_pos _) univ_nonempty) h3
  rw [Real.log_exp, show (l2 - l1) * (s / l1) + s = l2 * (s / l1) by field_simp; ring] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (one_div_pos.2 h2).le
  rw [show 1 / l2 * (l2 * (s / l1)) = 1 / l1 * s by field_simp] at h5
  linarith

/-- The nested free energy is at least the soft minimum of any lower bound of the inner maxima. -/
lemma Fnest_ge {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR] [Nonempty IL] [Nonempty IR]
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (H : IL × IR → ℝ) (ψ : IR → ℝ) (hψ : ∀ R, ∃ L, ψ R ≤ H (L, R)) :
    -(1 / lam) * log (∑ R, exp (-lam * ψ R)) ≤ Fnest β (lam / β) H := by
  unfold Fnest lo
  rw [show β * (lam / β) = lam by field_simp, one_div]
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 (inv_pos.2 hlam).le)
  refine Real.log_le_log (sum_pos (fun i _ => exp_pos _) univ_nonempty) (sum_le_sum fun R _ => exp_le_exp.2 ?_)
  obtain ⟨L, hL⟩ := hψ R
  have h1 : β * H (L, R) ≤ lz β H R := by
    have := Real.log_le_log (exp_pos _) (single_le_sum (f := fun L => exp (β * H (L, R))) (fun _ _ => (exp_pos _).le) (mem_univ L))
    rwa [Real.log_exp] at this
  have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hlam hβ).le
  rw [show lam / β * (β * H (L, R)) = lam * H (L, R) by field_simp] at h2
  have h3 := mul_le_mul_of_nonneg_left hL hlam.le
  linarith

/-- The nested free energy of the original problem on the net against the soft minimum on the sphere, at a smaller
inverse temperature. -/
lemma EF_ge (hn : 0 < n) {NL : Fin a → Mat n 1} {δ : ℝ} (hN : IsNet n (shell n one1) NL δ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (c : Fin M → Mat p 1) {β lam l1 : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hl1 : 0 < l1) (hl : l1 ≤ (1 - δ) * lam)
    (hi : Integrable (fun ω => Fsoft l1 (ω, c)) (gam n p 1)) :
    (1 - δ) * ∫ ω, Fsoft l1 (ω, c) ∂gam n p 1 ≤
      ∫ X, Fnest β (lam / β) (fun x : Fin a × Fin M => uX NL c X x + 0) ∂Xlaw n p := by
  have hδ1 : 0 < 1 - δ := sub_pos.2 hδ.2
  have hm : 0 < lam / β := div_pos hlam hβ
  obtain ⟨hHc, hVi⟩ := Vmm_uX NL c (fun _ _ => 0)
  have hFi := integrable_Fnest hβ hm hHc.aestronglyMeasurable hVi
  have hXc : Measurable (Xc (n := n) (p := p) (k := 1)) := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Xc, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]; fun_prop
  rw [← map_Xc_gam (k := 1)] at hFi ⊢
  rw [integral_map hXc.aemeasurable hFi.aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono (hi.const_mul _) (hFi.comp_measurable hXc) fun ω => ?_
  refine le_trans ?_ (Fnest_ge hβ hlam _ (fun i => (1 - δ) * vR n p ω (c i)) fun i => ?_)
  · have h1 := mul_le_mul_of_nonneg_left (soft_mono (fun i => vR n p ω (c i)) hl1 hl) hδ1.le
    refine h1.trans (le_of_eq ?_)
    have e : ∀ i, -((1 - δ) * lam) * vR n p ω (c i) = -lam * ((1 - δ) * vR n p ω (c i)) := fun i => by ring
    simp only [e]
    field_simp
  · obtain ⟨L, hL⟩ := exists_eq_ciSup_of_finite (f := fun i' => frob (Xc ω * c i) (NL i'))
    refine ⟨L, ((netV_bounds hn hN (Xc ω * c i)).1.trans (le_of_eq hL.symm)).trans (le_of_eq ?_)⟩
    simp only [uX, add_zero]; exact frob_comm _ _

/-! ### The remainder along a self-consistent path -/

/-- The profile of the adaptive interpolation with constant tilt `(A₀, A₁)` and rate `B₀(·)`. -/
def adP (A0 A1 : ℝ) (B : ℝ → ℝ) : ℝ → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) := adProf (fun _ => two A0 A1) fun s => two (B s) 1

lemma measurable_param {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ → ℝ) (hc : ∀ ω, Continuous (f ω))
    (hm : ∀ t, Measurable fun ω => f ω t) : Measurable fun q : Ω × ℝ => f q.1 q.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun s ω => f ω s) hc hm).comp measurable_swap

lemma measurable_adP {Ω : Type*} [MeasurableSpace Ω] (A0 A1 : ℝ) {B : Ω → ℝ → ℝ} (hBm : ∀ t, Measurable fun ω => B ω t)
    (hBc : ∀ ω, Continuous (B ω)) :
    (∀ l, Measurable fun q : Ω × ℝ => (adP A0 A1 (B q.1) q.2).1 l) ∧
      (∀ l, Measurable fun q : Ω × ℝ => (adP A0 A1 (B q.1) q.2).2.1 l) ∧
      ∀ l, Measurable fun q : Ω × ℝ => (adP A0 A1 (B q.1) q.2).2.2 l := by
  have hcts : ∀ (x : ℕ) ω, Continuous fun s => two (B ω s) 1 x := fun x ω => by
    unfold two; split_ifs
    · exact hBc ω
    · exact continuous_const
  have hms : ∀ (x : ℕ) s, Measurable fun ω => two (B ω s) 1 x := fun x s => by
    unfold two; split_ifs
    · exact hBm s
    · exact measurable_const
  have hj : ∀ x : ℕ, Measurable (Function.uncurry fun ω s => two (B ω s) 1 x) := fun x =>
    measurable_param (fun ω s => two (B ω s) 1 x) (hcts x) (hms x)
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
  · have h : Continuous fun t : ℝ => ∫ s in t..1, two A0 A1 l := by
      simp only [intervalIntegral.integral_const]; fun_prop
    exact h.measurable.comp measurable_snd
  · refine measurable_param (fun ω t => ∫ s in t..1, two (B ω s) 1 l) (fun ω => ?_)
      fun t => measurable_interval (hj l) t 1
    · show Continuous fun t : ℝ => ∫ s in t..1, two (B ω s) 1 l
      have h1 : (fun t : ℝ => ∫ s in t..1, two (B ω s) 1 l) = fun t => -∫ s in (1 : ℝ)..t, two (B ω s) 1 l :=
        funext fun t => intervalIntegral.integral_symm _ _
      rw [h1]
      exact (intervalIntegral.continuous_primitive (fun a b => (hcts l ω).intervalIntegrable a b) 1).neg
  · refine measurable_param (fun ω t => ∫ s in (0 : ℝ)..t, two A0 A1 l * two (B ω s) 1 l) (fun ω => ?_)
      fun t => measurable_interval (g := fun ω s => two A0 A1 l * two (B ω s) 1 l) ((hj l).const_mul _) 0 t
    exact intervalIntegral.continuous_primitive
      (fun a b => (continuous_const.mul (hcts l ω)).intervalIntegrable a b) 0

/-- The covariance of the two overlaps over replicas in different blocks, with `B₀(t)` for the mean of `Γ_R`. -/
def covT (NL : Fin a → Mat n 1) (c : Fin M → Mat p 1) (κ : ℕ → ℝ) (β lam A0 A1 : ℝ) (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  hT NL c κ β lam (adP A0 A1 B t) t 0 (fun x y => frob (NL x.1) (NL y.1) / n * (frob (c x.2) (c y.2) / p)) -
    hT NL c κ β lam (adP A0 A1 B t) t 0 (fun x y => frob (NL x.1) (NL y.1) / n) * B t

/-- The same-block part of the bracket. -/
def diaT (NL : Fin a → Mat n 1) (c : Fin M → Mat p 1) (κ : ℕ → ℝ) (β lam A0 A1 : ℝ) (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  hT NL c κ β lam (adP A0 A1 B t) t 1 (fun x y => (frob (NL x.1) (NL y.1) / n - A1) * (frob (c x.2) (c y.2) / p - 1))

lemma measurable_frob_code {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Fin M → Mat p 1} (hc : Measurable c) (i j : Fin M) :
    Measurable fun ω => frob (c ω i) (c ω j) := by
  have hent : ∀ (i : Fin M) (j : Fin p) (q : Fin 1), Measurable fun ω => c ω i j q := fun i j q =>
    (measurable_mat_entry j q).comp ((measurable_pi_apply i).comp hc)
  unfold frob
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun q _ => (hent i k q).mul (hent j k q)

lemma measurable_covT (NL : Fin a → Mat n 1) (κ : ℕ → ℝ) (β lam A0 A1 : ℝ) {B : (Fin M → Mat p 1) → ℝ → ℝ}
    (hBm : ∀ t, Measurable fun c => B c t) (hBc : ∀ c, Continuous (B c)) :
    Measurable (fun q : (Fin M → Mat p 1) × ℝ => covT NL q.1 κ β lam A0 A1 (B q.1) q.2) ∧
      Measurable (fun q : (Fin M → Mat p 1) × ℝ => diaT NL q.1 κ β lam A0 A1 (B q.1) q.2) := by
  obtain ⟨h1, h2, h3⟩ := measurable_adP A0 A1 hBm hBc
  have hB : Measurable fun q : (Fin M → Mat p 1) × ℝ => B q.1 q.2 :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun s c => B c s) hBc hBm).comp measurable_swap
  have hf := measurable_frob_code (Ω := (Fin M → Mat p 1) × ℝ) measurable_fst
  have key := fun (j : ℕ) (F : (Fin M → Mat p 1) × ℝ → Fin a × Fin M → Fin a × Fin M → ℝ)
    (hF : ∀ x y, Measurable fun q => F q x y) => measurable_hT NL κ β lam
    (c := fun q : (Fin M → Mat p 1) × ℝ => q.1) measurable_fst (P := fun q => adP A0 A1 (B q.1) q.2) h1 h2 h3
    (t := fun q => q.2) measurable_snd j hF
  constructor
  · unfold covT
    exact (key 0 (fun q x y => frob (NL x.1) (NL y.1) / n * (frob (q.1 x.2) (q.1 y.2) / p))
      fun x y => ((hf x.2 y.2).div_const _).const_mul _).sub
      ((key 0 (fun q x y => frob (NL x.1) (NL y.1) / n) fun x y => measurable_const).mul hB)
  · unfold diaT
    exact key 1 (fun q x y => (frob (NL x.1) (NL y.1) / n - A1) * (frob (q.1 x.2) (q.1 y.2) / p - 1))
      fun x y => (((hf x.2 y.2).div_const _).sub_const _).const_mul _

lemma ov_le {m : ℕ} (hm : 0 < m) {A B : Mat m 1} (hA : sqn A = m) (hB : sqn B = m) : |frob A B / m| ≤ 1 := by
  have h0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [abs_div, abs_of_pos h0, div_le_one h0]
  have := abs_frob_le_sqrt A B
  rwa [hA, hB, Real.mul_self_sqrt h0.le] at this

section Code

variable {NL : Fin a → Mat n 1} {c : Fin M → Mat p 1} {κ β lam A0 A1 : ℝ} {B : ℝ → ℝ}

lemma two_pos' (hκ : 0 < κ) : ∀ l, 1 ≤ l → l ≤ 1 → 0 < two 0 κ l := fun l h1 h2 => by
  have : l ≠ 0 := by omega
  simpa [two, this] using hκ

lemma covT_le (hn : 0 < n) (hp : 0 < p) (hL : ∀ i, sqn (NL i) = n) (hc : ∀ i, sqn (c i) = p) (hκ : 0 < κ) (hβ : 0 < β)
    (hlam : 0 < lam) (hB : ∀ t, B t ∈ Set.Icc (0 : ℝ) 1) (hA1 : 0 ≤ A1) (t : ℝ) :
    |covT NL c (two 0 κ) β lam A0 A1 B t| ≤ 2 ∧ |diaT NL c (two 0 κ) β lam A0 A1 B t| ≤ 2 * (1 + A1) := by
  have h1 := hT_le NL c (β := β) (lam := lam) (adP A0 A1 B t) t (two_pos' hκ) hβ hlam (Nat.zero_le 1) (C := 1)
    (F := fun x y => frob (NL x.1) (NL y.1) / n * (frob (c x.2) (c y.2) / p)) fun y z => by
      rw [abs_mul]; nlinarith [ov_le hn (hL y.1) (hL z.1), ov_le hp (hc y.2) (hc z.2), abs_nonneg (frob (NL y.1) (NL z.1) / n), abs_nonneg (frob (c y.2) (c z.2) / p)]
  have h2 := hT_le NL c (β := β) (lam := lam) (adP A0 A1 B t) t (two_pos' hκ) hβ hlam (Nat.zero_le 1) (C := 1)
    (F := fun x y => frob (NL x.1) (NL y.1) / n) fun y z => ov_le hn (hL _) (hL _)
  constructor
  · unfold covT
    have h3 : |hT NL c (two 0 κ) β lam (adP A0 A1 B t) t 0 (fun x y => frob (NL x.1) (NL y.1) / n) * B t| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (hB t).1]; exact (mul_le_mul h2 (hB t).2 (hB t).1 zero_le_one).trans (by norm_num)
    exact (abs_sub _ _).trans (by linarith)
  · refine hT_le NL c _ t (two_pos' hκ) hβ hlam le_rfl fun y z => ?_
    have h4 := ov_le hn (hL y.1) (hL z.1)
    have h5 := ov_le hp (hc y.2) (hc z.2)
    rw [abs_mul, mul_comm]
    refine mul_le_mul ((abs_sub _ _).trans ?_) ((abs_sub _ _).trans ?_) (abs_nonneg _) (by norm_num)
    · rw [abs_one]; linarith
    · rw [abs_of_nonneg hA1]; linarith

/-- On a self-consistent path the different-block part of the bracket is the covariance. -/
lemma bracket_split (hκ : 0 < κ) (hβ : 0 < β) (hlam : 0 < lam) (t : ℝ)
    (hself : B t = hT NL c (two 0 κ) β lam (adP A0 A1 B t) t 0 (fun x y => frob (c x.2) (c y.2) / p)) :
    hierPair (r := 1) NL c (fun _ _ => 0) (two 0 κ) β lam (adP A0 A1 B) t
      (brA NL c (fun _ => two A0 A1) (fun s => two (B s) 1) t) =
      κ / lam * covT NL c (two 0 κ) β lam A0 A1 B t + (1 - κ / lam) * diaT NL c (two 0 κ) β lam A0 A1 B t := by
  rw [hierPair_split NL c t hκ hβ hlam]
  congr 1
  congr 1
  set P := adP A0 A1 B t
  have hk := two_pos' hκ
  have e : brA NL c (fun _ => two A0 A1) (fun s => two (B s) 1) t 0 = fun x y =>
      ((frob (NL x.1) (NL y.1) / n * (frob (c x.2) (c y.2) / p) + (-B t) * (frob (NL x.1) (NL y.1) / n)) +
        (-A0) * (frob (c x.2) (c y.2) / p)) + (A0 * B t) * 1 := by
    funext x y; simp only [brA, two, ite_true]; ring
  rw [e, hT_add NL c P t hk hβ hlam (Nat.zero_le 1)
      (fun x y => (frob (NL x.1) (NL y.1) / n * (frob (c x.2) (c y.2) / p) + (-B t) * (frob (NL x.1) (NL y.1) / n)) +
        (-A0) * (frob (c x.2) (c y.2) / p)) (fun x y => (A0 * B t) * 1),
    hT_add NL c P t hk hβ hlam (Nat.zero_le 1)
      (fun x y => frob (NL x.1) (NL y.1) / n * (frob (c x.2) (c y.2) / p) + (-B t) * (frob (NL x.1) (NL y.1) / n))
      (fun x y => (-A0) * (frob (c x.2) (c y.2) / p)),
    hT_add NL c P t hk hβ hlam (Nat.zero_le 1) (fun x y => frob (NL x.1) (NL y.1) / n * (frob (c x.2) (c y.2) / p))
      (fun x y => (-B t) * (frob (NL x.1) (NL y.1) / n)),
    hT_smul NL c P t (A0 * B t) 0 (fun _ _ => 1), hT_one NL c P t hk hβ hlam (Nat.zero_le 1),
    hT_smul NL c P t (-A0) 0 (fun x y => frob (c x.2) (c y.2) / p), hT_smul NL c P t (-B t) 0 (fun x y => frob (NL x.1) (NL y.1) / n),
    ← hself, covT]
  ring

lemma adRates_two (hA0 : 0 ≤ A0) (hA : A0 ≤ A1) (hBc : Continuous B) (hB : ∀ t, B t ∈ Set.Icc (0 : ℝ) 1) :
    AdRates 1 (fun _ => two A0 A1) (fun s => two (B s) 1) where
  cont := fun l => ⟨continuous_const, by
    unfold two; split_ifs
    · exact hBc
    · exact continuous_const⟩
  bdd := ⟨A1 + 1, fun s l => by
    have h1 := hB s
    unfold two; split_ifs
    · rw [abs_of_nonneg hA0, abs_of_nonneg h1.1]; exact ⟨by linarith, by linarith [h1.2]⟩
    · rw [abs_of_nonneg (hA0.trans hA), abs_one]; exact ⟨by linarith, by linarith⟩⟩
  nonneg := fun s l => by
    have h1 := hB s
    unfold two; split_ifs
    · exact ⟨hA0, h1.1⟩
    · exact ⟨hA0.trans hA, zero_le_one⟩
  mono := fun s l hl => by
    have h1 := hB s
    have : l = 0 := by omega
    subst this; simp only [two]; exact ⟨by simpa using hA, by simpa using h1.2⟩
  Br1 := fun s => by simp [two]

/-- The integral term is at most the integrated covariance, up to the same-block part. -/
lemma remainder_le (hn : 0 < n) (hp : 0 < p) (hL : ∀ i, sqn (NL i) = n) (hc : ∀ i, sqn (c i) = p) (hκ : 0 < κ) (hβ : 0 < β)
    (hlam : κ < lam) (hB : ∀ t, B t ∈ Set.Icc (0 : ℝ) 1) (hA1 : 0 ≤ A1)
    (hself : ∀ t ∈ Set.Icc (0 : ℝ) 1, B t =
      hT NL c (two 0 κ) β lam (adP A0 A1 B t) t 0 (fun x y => frob (c x.2) (c y.2) / p))
    (hm1 : Measurable fun t => covT NL c (two 0 κ) β lam A0 A1 B t)
    (hm2 : Measurable fun t => diaT NL c (two 0 κ) β lam A0 A1 B t) :
    lam * n / 2 * ∫ t in (0 : ℝ)..1, hierPair (r := 1) NL c (fun _ _ => 0) (two 0 κ) β lam (adP A0 A1 B) t
      (brA NL c (fun _ => two A0 A1) (fun s => two (B s) 1) t) ≤
      n * (κ / 2 * (∫ t in (0 : ℝ)..1, covT NL c (two 0 κ) β lam A0 A1 B t) + (1 + A1) * (lam - κ)) := by
  have hl0 := hκ.trans hlam
  have hb := covT_le (A0 := A0) hn hp hL hc hκ hβ hl0 hB hA1
  have hi1 : IntervalIntegrable (fun t => covT NL c (two 0 κ) β lam A0 A1 B t) volume 0 1 :=
    (intervalIntegrable_const (c := (2 : ℝ))).mono_fun' hm1.aestronglyMeasurable (ae_of_all _ fun t => (hb t).1)
  have hi2 : IntervalIntegrable (fun t => diaT NL c (two 0 κ) β lam A0 A1 B t) volume 0 1 :=
    (intervalIntegrable_const (c := 2 * (1 + A1))).mono_fun' hm2.aestronglyMeasurable (ae_of_all _ fun t => (hb t).2)
  rw [intervalIntegral.integral_congr (g := fun t => κ / lam * covT NL c (two 0 κ) β lam A0 A1 B t +
      (1 - κ / lam) * diaT NL c (two 0 κ) β lam A0 A1 B t) fun t ht => bracket_split hκ hβ hl0 t (hself t (by
        rwa [Set.uIcc_of_le zero_le_one] at ht)),
    intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have h3 : ∫ t in (0 : ℝ)..1, diaT NL c (two 0 κ) β lam A0 A1 B t ≤ 2 * (1 + A1) := by
    have := intervalIntegral.integral_mono_on zero_le_one hi2 (intervalIntegrable_const (c := 2 * (1 + A1)))
      fun t _ => (abs_le.1 (hb t).2).2
    simpa using this
  have h4 : 0 ≤ lam * n / 2 * (1 - κ / lam) := by
    have : κ / lam ≤ 1 := (div_le_one hl0).2 hlam.le
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact mul_nonneg (by positivity) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have e1 : lam * n / 2 * (1 - κ / lam) * (2 * (1 + A1)) = n * ((1 + A1) * (lam - κ)) := by field_simp
  have e2 : ∀ x : ℝ, lam * n / 2 * (κ / lam * x) = n * (κ / 2 * x) := fun x => by field_simp
  rw [mul_add, e2]
  rw [e1] at h5
  linarith

end Code

/-! ### The bound for a fixed code -/

lemma Psh_net_le (hn : 0 < n) (hp : 0 < p) {NL : Fin a → Mat n 1} {δ : ℝ} (hN : IsNet n (shell n one1) NL δ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {A0 τ2 κ B0 : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ2) {c : Fin M → Mat p 1} (hc : ∀ i, sqn (c i) = p) :
    Psh (n := n) (p := p) 1 (Set.range NL) c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ) ≤
      -κ⁻¹ * (∫ g, log (ZtG (κ * √((n : ℝ) / p)) A0 τ2 g c) ∂gaussPi p) +
        n * (-κ⁻¹ * I2 κ B0 n + κ / 2 * (A0 + τ2 - A0 * B0)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hψ := measurable_netV NL
  obtain ⟨hGi, h1, -⟩ := inner_net (B0 := B0) hn hN hδ hκ (integrable_logZin hn B0 hκ)
  rw [Psh_gen (B0 := B0) (A0 := A0) hp (innerVal_net NL) hψ hκ hτ
    (fun h0 => (logZinG_bounds (B0 := B0) hn hψ hκ hδ (netV_bounds hn hN) h0).1) (measurable_ZinG hψ κ B0) hGi hc]
  have e : ∫ h, log (Zin κ B0 h) ∂gaussPi n = n * I2 κ B0 n := by rw [I2, integral_div]; field_simp
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hκ).le
  linarith

/-- The bound for a fixed code on the sphere: the tilt term of the code, the inner term at `B̄₀ = ∫B₀`, the inner
entropy, the integrated covariance and the same-block part. -/
lemma code_bound (hn : 0 < n) (hp : 0 < p) {NL : Fin a → Mat n 1} {δ : ℝ} (hN : IsNet n (shell n one1) NL δ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {A0 A1 κ β lam l1 : ℝ} (hκ : 0 < κ) (hA0 : 0 ≤ A0) (hA : A0 ≤ A1) (hβ : 0 < β)
    (hlam : κ < lam) (hl1 : 0 < l1) (hl : l1 ≤ (1 - δ) * lam) {c : Fin M → Mat p 1} (hc : ∀ i, sqn (c i) = p)
    (hi : Integrable (fun ω => Fsoft l1 (ω, c)) (gam n p 1)) {B : ℝ → ℝ} (hBc : Continuous B)
    (hB : ∀ t, B t ∈ Set.Icc (0 : ℝ) 1)
    (hself : ∀ t ∈ Set.Icc (0 : ℝ) 1, B t =
      hT NL c (two 0 κ) β lam (adP A0 A1 B t) t 0 (fun x y => frob (c x.2) (c y.2) / p))
    (hm1 : Measurable fun t => covT NL c (two 0 κ) β lam A0 A1 B t)
    (hm2 : Measurable fun t => diaT NL c (two 0 κ) β lam A0 A1 B t) :
    (∫ t in (0 : ℝ)..1, B t) ∈ Set.Icc (0 : ℝ) 1 ∧
    (1 - δ) * ∫ ω, Fsoft l1 (ω, c) ∂gam n p 1 ≤
      -κ⁻¹ * (∫ g, log (ZtG (κ * √((n : ℝ) / p)) A0 (A1 - A0) g c) ∂gaussPi p) +
        n * (-κ⁻¹ * I2 κ (∫ t in (0 : ℝ)..1, B t) n + κ / 2 * (A1 - A0 * ∫ t in (0 : ℝ)..1, B t)) + log a / β +
        n * (κ / 2 * (∫ t in (0 : ℝ)..1, covT NL c (two 0 κ) β lam A0 A1 B t) + (1 + A1) * (lam - κ)) := by
  have hl0 := hκ.trans hlam
  have hBi : IntervalIntegrable B volume 0 1 := hBc.intervalIntegrable _ _
  have hBb : (∫ t in (0 : ℝ)..1, B t) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t _ => (hB t).1, ?_⟩
    have := intervalIntegral.integral_mono_on zero_le_one hBi (intervalIntegrable_const (c := (1 : ℝ))) fun t _ => (hB t).2
    simpa using this
  refine ⟨hBb, ?_⟩
  have hS := setting_net hn hp hN hc
  have h1 := EF_ge hn hN hδ c hβ hl0 hl1 hl hi
  have h2 := hierad_upper hS (fun _ _ => 0) (adRates_two hA0 hA hBc hB) (two_pos' hκ) hβ hl0 fun _ _ => rfl
  have hprof : (adProf (fun _ => two A0 A1) (fun s => two (B s) 1) 0).2.1 = two (∫ t in (0 : ℝ)..1, B t) 1 := by
    funext l
    simp only [adProf, two]
    split_ifs
    · rfl
    · simp
  have hA1 : A0 + (A1 - A0) = A1 := by ring
  have h3 := Psh_net_le (A0 := A0) (B0 := ∫ t in (0 : ℝ)..1, B t) hn hp hN hδ hκ (sub_nonneg.2 hA) hc
  rw [hA1] at h3
  have hL : ∀ i, sqn (NL i) = n := fun i => (mem_shell_one1_iff _).1 (hN.1 i)
  have h4 := remainder_le hn hp hL hc hκ hβ hlam hB (hA0.trans hA) hself hm1 hm2
  rw [hprof, Fintype.card_fin] at h2
  change _ ≤ Psh 1 (Set.range NL) c (fun _ _ => 0) (two A0 A1) _ _ + _ + lam * n / 2 * ∫ t in (0 : ℝ)..1, hierPair (r := 1) NL c (fun _ _ => 0) (two 0 κ) β lam (adP A0 A1 B) t
      (brA NL c (fun _ => two A0 A1) (fun s => two (B s) 1) t) at h2
  linarith

/-- A pair average supported on different blocks. -/
lemma hierPair_zero (NL : Fin a → Mat n 1) (c : Fin M → Mat p 1) {κ β lam : ℝ} (t : ℝ) (hκ : 0 < κ) (hβ : 0 < β)
    (hlam : 0 < lam) (prof : ℝ → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (G : Fin a × Fin M → Fin a × Fin M → ℝ) :
    hierPair (r := 1) NL c (fun _ _ => 0) (two 0 κ) β lam prof t (fun l x y => if l = 0 then G x y else 0) / (κ / lam) =
      hT NL c (two 0 κ) β lam (prof t) t 0 G := by
  rw [hierPair_split NL c t hκ hβ hlam]
  have h := hT_smul NL c (κ := two 0 κ) (β := β) (lam := lam) (prof t) t 0 1 (fun _ _ => 0)
  simp only [zero_mul] at h
  simp only [ite_true, one_ne_zero, ite_false, h, mul_zero, add_zero]
  field_simp

lemma avg_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F T Q : Ω → ℝ}
    {d k N S L q r : ℝ} (hF : Integrable F μ) (hT : Integrable T μ) (hQ : Integrable Q μ)
    (h : ∀ᵐ c ∂μ, d * F c ≤ k * T c + (N * S + L + N * r) + N * q * Q c) :
    d * ∫ c, F c ∂μ ≤ k * (∫ c, T c ∂μ) + N * S + L + N * (q * (∫ c, Q c ∂μ) + r) := by
  have hTi : Integrable (fun c => k * T c + (N * S + L + N * r)) μ := (hT.const_mul k).add (integrable_const _)
  have h1 := integral_mono_ae (hF.const_mul d) (hTi.add (hQ.const_mul (N * q))) h
  rw [integral_const_mul, integral_add' hTi (hQ.const_mul _), integral_add (hT.const_mul k) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at h1
  linarith

/-- The code average of the bound, at finite size. -/
lemma averaged_bound {γ : ℝ} {n p : ℕ → ℕ} (j : ℕ) {a : ℕ} [NeZero a] (hn : 0 < n j) (hp : 0 < p j)
    [NeZero (Mcode γ (p j))] {NL : Fin a → Mat (n j) 1} {δ : ℝ}
    (hN : IsNet (n j) (shell (n j) one1) NL δ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {A0 A1 κ β lam l1 S : ℝ} (hκ : 0 < κ)
    (hA0 : 0 ≤ A0) (hA : A0 ≤ A1) (hβ : 0 < β) (hlam : κ < lam) (hl1 : 0 < l1) (hl : l1 ≤ (1 - δ) * lam)
    {B : (Fin (Mcode γ (p j)) → Mat (p j) 1) → ℝ → ℝ} (hBm : ∀ t, Measurable fun c => B c t)
    (hB : ∀ c, Continuous (B c) ∧ ∀ t, B c t ∈ Set.Icc (0 : ℝ) 1)
    (hself : ∀ᵐ c ∂codeMeas (p j) (Mcode γ (p j)), ∀ t ∈ Set.Icc (0 : ℝ) 1, B c t =
      hT NL c (two 0 κ) β lam (adP A0 A1 (B c) t) t 0 (fun x y => frob (c x.2) (c y.2) / p j))
    (hS : ∀ B0 ∈ Set.Icc (0 : ℝ) 1, -κ⁻¹ * I2 κ B0 (n j) + κ / 2 * (A1 - A0 * B0) ≤ S) :
    (1 - δ) * ∫ x, Fsoft l1 x ∂PureCode.μ γ n p j ≤
      -κ⁻¹ * (p j * I1 γ (κ * √((n j : ℝ) / p j)) A0 (A1 - A0) (p j)) + n j * S + log a / β +
        n j * (κ / 2 * (∫ c, (∫ t in (0 : ℝ)..1, covT NL c (two 0 κ) β lam A0 A1 (B c) t) ∂codeMeas (p j) (Mcode γ (p j))) +
          (1 + A1) * (lam - κ)) := by
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp
  have := isProbabilityMeasure_shellUnif (p j)
  have hF := integrable_Fsoft (γ := γ) (n := n) (p := p) j hp hl1
  have hk0 : 0 ≤ κ * √((n j : ℝ) / p j) := by positivity
  have hprod := integrable_logZtG_prod (M := Mcode γ (p j)) (A0 := A0) hp hk0 (sub_nonneg.2 hA)
  obtain ⟨hm1, hm2⟩ := measurable_covT (p := p j) NL (two 0 κ) β lam A0 A1 hBm fun c => (hB c).1
  set T : (Fin (Mcode γ (p j)) → Mat (p j) 1) → ℝ := fun c =>
    ∫ g, log (ZtG (κ * √((n j : ℝ) / p j)) A0 (A1 - A0) g c) ∂gaussPi (p j) with hT
  have hTi : Integrable T (codeMeas (p j) (Mcode γ (p j))) := hprod.integral_prod_left
  set Q : (Fin (Mcode γ (p j)) → Mat (p j) 1) → ℝ := fun c =>
    ∫ t in (0 : ℝ)..1, covT NL c (two 0 κ) β lam A0 A1 (B c) t with hQ
  have hQm : Measurable Q := measurable_interval (g := fun c t => covT NL c (two 0 κ) β lam A0 A1 (B c) t) hm1 0 1
  have hL : ∀ i, sqn (NL i) = n j := fun i => (mem_shell_one1_iff _).1 (hN.1 i)
  have hQi : Integrable Q (codeMeas (p j) (Mcode γ (p j))) := by
    refine Integrable.of_bound hQm.aestronglyMeasurable 2 ((ae_code_shell hp).mono fun c hc => ?_)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2)
      (f := fun t => covT NL c (two 0 κ) β lam A0 A1 (B c) t) fun t _ =>
        (covT_le hn hp hL hc hκ hβ (hκ.trans hlam) (hB c).2 (hA0.trans hA) t).1
    simpa using h
  have hm1' : ∀ c, Measurable fun t => covT NL c (two 0 κ) β lam A0 A1 (B c) t := fun c => by
    have h := hm1.comp (measurable_prodMk_left (x := c)); simp only [Function.comp_def] at h; exact h
  have hm2' : ∀ c, Measurable fun t => diaT NL c (two 0 κ) β lam A0 A1 (B c) t := fun c => by
    have h := hm2.comp (measurable_prodMk_left (x := c)); simp only [Function.comp_def] at h; exact h
  have hFs : ∀ᵐ c ∂codeMeas (p j) (Mcode γ (p j)), Integrable (fun ω => Fsoft l1 (ω, c)) (gam (n j) (p j) 1) :=
    hF.prod_left_ae
  have hpt : ∀ᵐ c ∂codeMeas (p j) (Mcode γ (p j)), (1 - δ) * ∫ ω, Fsoft l1 (ω, c) ∂gam (n j) (p j) 1 ≤
      -κ⁻¹ * T c + (n j * S + log a / β + n j * ((1 + A1) * (lam - κ))) + n j * (κ / 2) * Q c := by
    filter_upwards [ae_code_shell hp, hFs, hself] with c hc hi hsc
    obtain ⟨h1, h2⟩ := code_bound hn hp hN hδ hκ hA0 hA hβ hlam hl1 hl hc hi (hB c).1 (hB c).2 hsc
      (hm1' c) (hm2' c)
    have h3 := mul_le_mul_of_nonneg_left (hS _ h1) hn0.le
    refine h2.trans ?_
    have e : (n j : ℝ) * (κ / 2 * Q c + (1 + A1) * (lam - κ)) = n j * ((1 + A1) * (lam - κ)) + n j * (κ / 2) * Q c := by ring
    change _ + _ + _ + (n j : ℝ) * (κ / 2 * Q c + (1 + A1) * (lam - κ)) ≤ _
    rw [e]; linarith
  have e1 : ∫ c, ∫ ω, Fsoft l1 (ω, c) ∂gam (n j) (p j) 1 ∂codeMeas (p j) (Mcode γ (p j)) =
      ∫ x, Fsoft l1 x ∂PureCode.μ γ n p j := (integral_prod_symm _ hF).symm
  have e2 : ∫ c, T c ∂codeMeas (p j) (Mcode γ (p j)) = p j * I1 γ (κ * √((n j : ℝ) / p j)) A0 (A1 - A0) (p j) := by
    rw [I1, integral_div, mul_div_assoc', mul_div_cancel_left₀ _ hp0.ne',
      ← integral_integral_swap (f := fun c g => log (ZtG (κ * √((n j : ℝ) / p j)) A0 (A1 - A0) g c)) hprod]
  have hFi : Integrable (fun c => ∫ ω, Fsoft l1 (ω, c) ∂gam (n j) (p j) 1) (codeMeas (p j) (Mcode γ (p j))) :=
    hF.integral_prod_right
  rw [← e1, ← e2]
  change _ ≤ _ + _ + _ + (n j : ℝ) * (κ / 2 * (∫ c, Q c ∂codeMeas (p j) (Mcode γ (p j))) + _)
  exact avg_affine hFi hTi hQi hpt

end HierCode
set_option maxHeartbeats 1800000

open HierCode in
/-- Adaptive bound for a convergent mesh, including constant meshes and equal levels. -/
theorem cor_hierad {α γ κ A0 A1 lam c : ℝ} {n p a : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hκ : kstar α γ ≤ κ) (hA : 0 ≤ A0 ∧ A0 ≤ A1) (hlam : κ < lam) (β δ : ℕ → ℝ)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 - κ / lam) (hδ : Tendsto δ atTop (𝓝 d)) (hβ : Tendsto (fun j => log (3 / δ j) / β j) atTop (𝓝 0))
    (hβpos : ∀ j, 0 < β j)
    (NL : ∀ j, Fin (a j) → Mat (n j) 1) [∀ j, NeZero (a j)]
    (hNL : ∀ j, 0 < δ j ∧ (a j : ℝ) ≤ (3 / δ j) ^ n j ∧ IsNet (n j) (shell (n j) one1) (NL j) (δ j))
    (B0 : ∀ j, (Fin (Mcode γ (p j)) → Mat (p j) 1) → ℝ → ℝ)
    (hB0 : ∀ j code, Continuous (B0 j code) ∧ ∀ t, B0 j code t ∈ Set.Icc (0 : ℝ) 1)
    (hB0m : ∀ j t, Measurable fun code => B0 j code t)
    (hself : ∀ j, ∀ᵐ code ∂codeMeas (p j) (Mcode γ (p j)), ∀ t, t ∈ Set.Icc (0 : ℝ) 1 → B0 j code t =
      hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) lam
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob (code x.2) (code y.2) / p j else 0) / (κ / lam))
    (hcov : LimsupLe (fun j => ∫ code, (∫ t in (0 : ℝ)..1,
      (hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) lam
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob ((NL j) x.1) ((NL j) y.1) / n j * (frob (code x.2) (code y.2) / p j)
          else 0) / (κ / lam) -
       hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) lam
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob ((NL j) x.1) ((NL j) y.1) / n j else 0) / (κ / lam) * B0 j code t))
      ∂codeMeas (p j) (Mcode γ (p j))) c) :
    LimsupLe (fun j => (∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j) / n j)
      (sSup {v | ∃ B0' ∈ Set.Icc (0 : ℝ) 1, v = Pclosed α γ A0 (A1 - A0) B0' κ} + κ * c / 2 +
        (1 + A1) * (lam - κ) + 2 * d) := by
  have hα0 : 0 < α := by linarith
  have hk0 : 0 < kstar α γ := (hier_opt hα hγ).2.2.2.1
  have hκ0 : 0 < κ := hk0.trans_le hκ
  have hl0 := hκ0.trans hlam
  have hτ : 0 ≤ A1 - A0 := sub_nonneg.2 hA.2
  have hdlam : κ < (1 - d) * lam := (div_lt_iff₀ hl0).mp (by linarith)
  have hdlt : d < 1 := by have := div_pos hκ0 hl0; linarith
  set l1 := (κ + (1 - d) * lam) / 2 with hl1d
  have hl1 : kstar α γ < l1 := by simp only [hl1d]; linarith
  have hl10 : 0 < l1 := hk0.trans hl1
  have hl1l : l1 < (1 - d) * lam := by simp only [hl1d]; linarith
  set Ss := sSup {v | ∃ B0' ∈ Set.Icc (0 : ℝ) 1, v = Pclosed α γ A0 (A1 - A0) B0' κ} with hSs
  set J := (if A1 - A0 = 0 then √A0 * vgam γ / √α else Jt α γ A0 (A1 - A0) κ) with hJ
  have hform (B : ℝ) : Pclosed α γ A0 (A1 - A0) B κ = Jin B κ - J + κ / 2 * (A1 - A0 * B) := by
    unfold Pclosed
    rw [hJ]
    split_ifs with h
    · rw [show A1 = A0 by linarith]
    · unfold Pform; ring
  have hbdd : BddAbove {v | ∃ B0' ∈ Set.Icc (0 : ℝ) 1, v = Pclosed α γ A0 (A1 - A0) B0' κ} := by
    refine ⟨1 - J + κ / 2 * A1, ?_⟩
    rintro v ⟨B, hB, rfl⟩
    have hJ1 : Jin B κ ≤ 1 := by
      rcases hB.2.eq_or_lt with h | h
      · rw [h, Jin, ite_eq_left rfl]
      · exact Jin_le_one hB.1 h hκ0
    have h1 : 0 ≤ κ / 2 * (A0 * B) := by have := hA.1; have := hB.1; positivity
    rw [hform]; linarith
  have hJin : ∀ B ∈ Set.Icc (0 : ℝ) 1, Jin B κ - κ * A0 / 2 * B ≤ Ss + J - κ / 2 * A1 := fun B hB => by
    have := le_csSup hbdd ⟨B, hB, rfl⟩
    rw [hform] at this; linarith
  intro ε hε
  set η := ε / (6 + κ) with hη
  have hη0 : 0 < η := by positivity
  have hηe : 6 * η + κ * η = ε := by rw [hη]; field_simp
  have hnt : Tendsto n atTop atTop := by
    have h1 : Tendsto (fun j => (n j : ℝ) / p j * p j) atTop atTop :=
      hs.ratio.pos_mul_atTop hα0 (tendsto_natCast_atTop_atTop.comp hs.tend)
    refine tendsto_natCast_atTop_iff.1 (h1.congr fun j => ?_)
    have : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hs.pos j).2.ne'
    field_simp
  have hkt : Tendsto (fun j => κ * √((n j : ℝ) / p j)) atTop (𝓝 (κ * √α)) :=
    ((Real.continuous_sqrt.tendsto α).comp hs.ratio).const_mul κ
  have hT1 : Tendsto (fun j => I1 γ (κ * √((n j : ℝ) / p j)) A0 (A1 - A0) (p j)) atTop (𝓝 (α * κ * J)) := by
    rcases hτ.eq_or_lt with hz | hτ
    · rw [hJ, if_pos hz.symm, ← hz]
      have ez : α * κ * (√A0 * vgam γ / √α) = -(κ * √α * √A0) * 1 * (-vgam γ) := by
        field_simp
        ring_nf
        rw [sq_sqrt hα0.le]
        ring
      rw [ez]
      have hg : Tendsto (fun j => (∫ g, nrm g ∂gaussPi (p j)) / √(p j)) atTop (𝓝 1) :=
        PureCode.tendsto_of_abs_sub_le
          (PureCode.sqrt_div_tendsto_zero (tendsto_natCast_atTop_atTop.comp hs.tend) C4)
          fun j => (pi_norm_mean (hs.pos j).2 (id : Fin (p j) → Fin (p j)) Function.injective_id).2
      have hT1z : Tendsto (fun j => I1 γ (κ * √((n j : ℝ) / p j)) A0 0 (p j)) atTop
          (𝓝 (-(κ * √α * √A0) * 1 * (-vgam γ))) :=
        (((hkt.mul_const (√A0)).neg.mul hg).mul (qmin_mean hγ hs.tend fun j => (hs.pos j).2)).congr
          fun j => (I1_zero (hs.pos j).2 γ _ A0).symm
      exact hT1z
    rw [hJ, if_neg hτ.ne']
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := I1_lim (γ := γ) hα0 hγ hA.1 hτ hκ0 (half_pos hε)
    filter_upwards [hs.tend.eventually h, (Metric.tendsto_nhds.1 hkt) δ hδ] with j h1 h2
    rw [Real.dist_eq] at h2 ⊢
    exact (h1 _ (by positivity) h2.le).trans_lt (by linarith)
  have hT2 : Tendsto (fun j => -κ⁻¹ * (((n j : ℝ) / p j)⁻¹ * I1 γ (κ * √((n j : ℝ) / p j)) A0 (A1 - A0) (p j))) atTop (𝓝 (-J)) := by
    have := ((hs.ratio.inv₀ hα0.ne').mul hT1).const_mul (-κ⁻¹)
    rwa [show -κ⁻¹ * (α⁻¹ * (α * κ * J)) = -J by field_simp] at this
  have hx := thm_hiersupinf_lim hα hγ hs
  have hx1 : √(sq α γ) < 2 := lt_of_le_of_lt (Real.sqrt_le_one.2 (sq_spec hα hγ).1.2.le) (by norm_num)
  have hd := lem_frozen_b hα hγ hl1 hs
  have hδl : Tendsto (fun j => (1 - δ j) * lam) atTop (𝓝 ((1 - d) * lam)) := by
    have := (hδ.const_sub 1).mul_const lam; simpa using this
  filter_upwards [hx.eventually (gt_mem_nhds hx1), (Metric.tendsto_nhds.1 hd) η hη0, (Metric.tendsto_nhds.1 hδ) (min (η / 2) (1 - d)) (lt_min (by positivity) (by linarith)),
    hδl.eventually (lt_mem_nhds hl1l), (Metric.tendsto_nhds.1 hβ) η hη0, (Metric.tendsto_nhds.1 hT2) η hη0,
    hnt.eventually (I2_unif (c := κ * A0 / 2) hκ0 (by have := hA.1; positivity) hη0 hJin), hcov η hη0]
    with j e1 e2 e3 e4 e5 e6 e7 e8
  have hn := (hs.pos j).1
  have hp := (hs.pos j).2
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp
  have hn1 : (1 : ℝ) ≤ n j := Nat.one_le_cast.2 hn
  have hMz : NeZero (Mcode γ (p j)) := ⟨(Mcode_pos γ (p j)).ne'⟩
  rw [Real.dist_eq, sub_zero] at e2 e5
  rw [Real.dist_eq] at e3 e6
  have hδ0 := (hNL j).1
  have e3 := (abs_lt.mp e3).2
  have hδ1 : δ j < 1 := by linarith [e3.trans_le (min_le_right _ _)]
  have hδ2 : δ j < d + η / 2 := by linarith [e3.trans_le (min_le_left _ _)]
  have hself' : ∀ᵐ code ∂codeMeas (p j) (Mcode γ (p j)), ∀ t ∈ Set.Icc (0 : ℝ) 1, B0 j code t = hT (NL j) code (two 0 κ) (β j) lam
      (adP A0 A1 (B0 j code) t) t 0 (fun x y => frob (code x.2) (code y.2) / p j) := by
    filter_upwards [hself j] with code hsc t ht
    rw [← hierPair_zero (NL j) code t hκ0 (hβpos j) hl0 (adP A0 A1 (B0 j code)) fun x y => frob (code x.2) (code y.2) / p j]
    exact hsc t ht
  have h1 := averaged_bound (γ := γ) (n := n) (p := p) j hn hp (hNL j).2.2 ⟨hδ0, hδ1⟩ hκ0 hA.1 hA.2 (hβpos j) hlam hl10 e4.le
    (hB0m j) (hB0 j) hself' (S := Ss + J + η) fun B hB => by have := e7 B hB; linarith
  have hcovE : ∀ code t, (hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) lam
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob ((NL j) x.1) ((NL j) y.1) / n j * (frob (code x.2) (code y.2) / p j)
          else 0) / (κ / lam) -
       hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) lam
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob ((NL j) x.1) ((NL j) y.1) / n j else 0) / (κ / lam) * B0 j code t) =
      covT (NL j) code (two 0 κ) (β j) lam A0 A1 (B0 j code) t := fun code t => by
    rw [hierPair_zero (NL j) code t hκ0 (hβpos j) hl0 _ fun x y => frob ((NL j) x.1) ((NL j) y.1) / n j * (frob (code x.2) (code y.2) / p j),
      hierPair_zero (NL j) code t hκ0 (hβpos j) hl0 _ fun x y => frob ((NL j) x.1) ((NL j) y.1) / n j]
    rfl
  simp only [hcovE] at e8
  -- the entropy
  have hent : log (a j) / β j ≤ n j * η := by
    have h5 := Real.log_le_log (Nat.cast_pos.2 (NeZero.pos (a j))) (hNL j).2.1
    rw [Real.log_pow] at h5
    have h6 := div_le_div_of_nonneg_right h5 (hβpos j).le
    have h7 := (abs_lt.1 e5).2
    rw [mul_div_assoc] at h6
    exact h6.trans (mul_le_mul_of_nonneg_left h7.le hn0.le)
  -- the soft minimum
  have hFe : ∫ x, Fsoft l1 x ∂PureCode.μ γ n p j = (∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j) -
      ∫ x, (PureCode.v1 γ n p j x - PureCode.softMin γ n p l1 j x) ∂PureCode.μ γ n p j := by
    simp_rw [softMin_eq l1 j hn]
    rw [integral_sub (PureCode.integrable_v1 j hn hp) (integrable_Fsoft j hp hl10)]; ring
  rw [hFe] at h1
  revert h1 e1 e2 e6 e8
  generalize ∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j = E
  generalize ∫ x, (PureCode.v1 γ n p j x - PureCode.softMin γ n p l1 j x) ∂PureCode.μ γ n p j = D
  generalize I1 γ (κ * √((n j : ℝ) / p j)) A0 (A1 - A0) (p j) = I
  generalize (∫ code, (∫ t in (0 : ℝ)..1, covT (NL j) code (two 0 κ) (β j) lam A0 A1 (B0 j code) t) ∂codeMeas (p j) (Mcode γ (p j))) = C
  intro e1 e2 e6 h1 e8
  have h2 : (1 - δ j) * (E / n j - D / n j) ≤ -κ⁻¹ * (((n j : ℝ) / p j)⁻¹ * I) + (Ss + J + η) + η +
      (κ / 2 * C + (1 + A1) * (lam - κ)) := by
    have h3 := div_le_div_of_nonneg_right (h1.trans (add_le_add (add_le_add (le_refl _) hent) (le_refl _))) hn0.le
    refine (le_of_eq ?_).trans (h3.trans (le_of_eq ?_))
    · field_simp
    · field_simp
  have h3 := (abs_lt.1 e6).2
  have h4 := mul_le_mul_of_nonneg_left e8 (half_pos hκ0).le
  have h5 := abs_lt.1 e2
  have h6 : δ j * (E / n j) ≤ 2 * d + η := by nlinarith
  have h7 : (1 - δ j) * (D / n j) ≤ η := by
    have := mul_le_mul_of_nonneg_left h5.2.le (sub_pos.2 hδ1).le
    nlinarith
  show E / n j ≤ _
  nlinarith

end GaussianComparison.Limit
