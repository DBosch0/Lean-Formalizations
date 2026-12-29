/-
Paper V, `thm:matrix_typeall` (c): from part (a), `lem:usc` and `lem:huber`, as in the paper's proof. Paths of `𝒬` are
integrable (their quadratic forms are monotone), so `eq:hyperplane` says `A_*` minimises `𝒫^ν(·,B_*)`.
-/
import GaussianComparison.Cascade.HuberIn
import GaussianComparison.Cascade.Cavity
import GaussianComparison.Cascade.Usc

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m : ℕ}

/-! ### Paths of `𝒬` are integrable -/

lemma QP_qf_mono {q : ℝ → KM k} (hq : q ∈ QP k) (v : Fin k → ℝ) :
    MonotoneOn (fun s => v ⬝ᵥ (q s *ᵥ v)) (Set.Ico (0 : ℝ) 1) := by
  intro s hs t ht hst
  have := (hq.2.1 s hs t ht hst).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at this
  simp only; linarith

lemma QP_qf_bd {q : ℝ → KM k} (hq : q ∈ QP k) {M : ℝ} (hM : ∀ s ∈ Set.Ico (0 : ℝ) 1, (M • (1 : KM k) - q s).PosSemidef)
    (v : Fin k → ℝ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ v ⬝ᵥ (q s *ᵥ v) ∧ v ⬝ᵥ (q s *ᵥ v) ≤ M * (v ⬝ᵥ v) := by
  refine ⟨by simpa using (hq.1 s hs).dotProduct_mulVec_nonneg v, ?_⟩
  have := (hM s hs).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at this
  linarith

lemma polar_entry {A : KM k} (hA : A.IsHermitian) (i j : Fin k) :
    A i j = ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ (A *ᵥ (Pi.single i 1 + Pi.single j 1)) -
      (Pi.single i 1 - Pi.single j 1) ⬝ᵥ (A *ᵥ (Pi.single i 1 - Pi.single j 1))) / 4 := by
  have hs : A j i = A i j := by simpa using hA.apply i j
  have hb : ∀ a b, (Pi.single a 1 : Fin k → ℝ) ⬝ᵥ (A *ᵥ Pi.single b 1) = A a b := fun a b => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, hb]
  rw [hs]; ring

lemma single_add_sq_le (i j : Fin k) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (Pi.single i 1 + σ • Pi.single j 1 : Fin k → ℝ) ⬝ᵥ (Pi.single i 1 + σ • Pi.single j 1) ≤ 4 := by
  have h : ∀ a b : ℝ, (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := fun a b => by nlinarith [sq_nonneg (a - b)]
  calc _ = ∑ a, ((Pi.single i 1 : Fin k → ℝ) a + σ * (Pi.single j 1 : Fin k → ℝ) a) *
        ((Pi.single i 1 : Fin k → ℝ) a + σ * (Pi.single j 1 : Fin k → ℝ) a) := by
          simp [dotProduct, smul_eq_mul]
    _ ≤ ∑ a, (2 * ((Pi.single i 1 : Fin k → ℝ) a * (Pi.single i 1 : Fin k → ℝ) a) +
        2 * ((σ * (Pi.single j 1 : Fin k → ℝ) a) * (σ * (Pi.single j 1 : Fin k → ℝ) a))) :=
          Finset.sum_le_sum fun a _ => h _ _
    _ = 4 := by
      have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
      have e : ∀ a, (σ * (Pi.single j 1 : Fin k → ℝ) a) * (σ * (Pi.single j 1 : Fin k → ℝ) a) =
          (Pi.single j 1 : Fin k → ℝ) a * (Pi.single j 1 : Fin k → ℝ) a := fun a => by
        rw [show (σ * (Pi.single j 1 : Fin k → ℝ) a) * (σ * (Pi.single j 1 : Fin k → ℝ) a) =
          (σ * σ) * ((Pi.single j 1 : Fin k → ℝ) a * (Pi.single j 1 : Fin k → ℝ) a) by ring, hσ2, one_mul]
      simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∀ i : Fin k, ∑ a, (Pi.single i 1 : Fin k → ℝ) a * (Pi.single i 1 : Fin k → ℝ) a = 1 := fun i => by
        simp [Pi.single_apply]
      rw [h1, h1]; norm_num

/-- Entries of a path of `𝒬` are measurable and bounded on `[0,1)`. -/
lemma QP_entry {q : ℝ → KM k} (hq : q ∈ QP k) (i j : Fin k) :
    AEMeasurable (fun s => q s i j) (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
      ∃ C, ∀ s ∈ Set.Ico (0 : ℝ) 1, |q s i j| ≤ C := by
  obtain ⟨M, hM⟩ := hq.2.2.2
  set vp : Fin k → ℝ := Pi.single i 1 + Pi.single j 1
  set vm : Fin k → ℝ := Pi.single i 1 - Pi.single j 1
  have ep : vp = Pi.single i 1 + (1 : ℝ) • Pi.single j 1 := by simp [vp]
  have em : vm = Pi.single i 1 + (-1 : ℝ) • Pi.single j 1 := by simp [vm, sub_eq_add_neg]
  have hpol : ∀ s ∈ Set.Ico (0 : ℝ) 1, q s i j = (vp ⬝ᵥ (q s *ᵥ vp) - vm ⬝ᵥ (q s *ᵥ vm)) / 4 := fun s hs =>
    polar_entry (hq.1 s hs).1 i j
  refine ⟨?_, ⟨2 * |M|, fun s hs => ?_⟩⟩
  · have h1 := aemeasurable_restrict_of_monotoneOn (μ := volume) measurableSet_Ico (QP_qf_mono hq vp)
    have h2 := aemeasurable_restrict_of_monotoneOn (μ := volume) measurableSet_Ico (QP_qf_mono hq vm)
    refine ((h1.sub h2).div_const 4).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    exact (hpol s hs).symm
  · rw [hpol s hs]
    obtain ⟨p0, p1⟩ := QP_qf_bd hq hM vp hs
    obtain ⟨m0, m1⟩ := QP_qf_bd hq hM vm hs
    have hp4 : vp ⬝ᵥ vp ≤ 4 := ep ▸ single_add_sq_le i j 1 (Or.inl rfl)
    have hm4 : vm ⬝ᵥ vm ≤ 4 := em ▸ single_add_sq_le i j (-1) (Or.inr rfl)
    have hp0 : 0 ≤ vp ⬝ᵥ vp := dotProduct_self_star_nonneg (R := ℝ) vp |>.trans_eq' (by simp)
    have hm0 : 0 ≤ vm ⬝ᵥ vm := dotProduct_self_star_nonneg (R := ℝ) vm |>.trans_eq' (by simp)
    have a1 : M * (vp ⬝ᵥ vp) ≤ |M| * 4 := (mul_le_mul_of_nonneg_right (le_abs_self M) hp0).trans
      (mul_le_mul_of_nonneg_left hp4 (abs_nonneg M))
    have a2 : M * (vm ⬝ᵥ vm) ≤ |M| * 4 := (mul_le_mul_of_nonneg_right (le_abs_self M) hm0).trans
      (mul_le_mul_of_nonneg_left hm4 (abs_nonneg M))
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num), abs_le]
    constructor <;> linarith

lemma QP_frob_ii {q q' : ℝ → KM k} (hq : q ∈ QP k) (hq' : q' ∈ QP k) :
    IntervalIntegrable (fun s => frob (q s) (q' s)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, ← integrableOn_Icc_iff_integrableOn_Ioc,
    integrableOn_Icc_iff_integrableOn_Ico]
  unfold frob
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  obtain ⟨m1, C1, h1⟩ := QP_entry hq i j
  obtain ⟨m2, C2, h2⟩ := QP_entry hq' i j
  refine Integrable.of_bound ((m1.mul m2).aestronglyMeasurable) (C1 * C2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (h1 s hs) (h2 s hs) (abs_nonneg _) ((abs_nonneg _).trans (h1 s hs))

lemma ipP_sub {A A' B : ℝ → KM k} (hA : A ∈ QP k) (hA' : A' ∈ QP k) (hB : B ∈ QP k) :
    ipP A B - ipP A' B = ipP B (A - A') := by
  unfold ipP
  rw [← intervalIntegral.integral_sub (QP_frob_ii hA hB) (QP_frob_ii hA' hB)]
  congr 1; funext s
  simp only [Pi.sub_apply, frob, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### `eq:hyperplane` makes `A_*` a minimiser -/

lemma Loss.𝒜_sub (ℓ : Loss k) : ℓ.𝒜 ⊆ QP k := by
  cases ℓ with
  | lip u QL => exact fun A hA => hA.1
  | quad H => exact le_rfl

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {α lam : ℝ} {ℓ : Loss k} {ν : Fin m → ℝ}

lemma hyperplane_min {As Bs : ℝ → KM k} (hAs : As ∈ QP k) (hBs : Bs ∈ QP k)
    (hhyp : Hyperplane α lam V μ ℓ ν As Bs) {A : ℝ → KM k} (hA : A ∈ ℓ.𝒜) :
    Pnu α lam V μ ℓ ν As Bs ≤ Pnu α lam V μ ℓ ν A Bs := by
  have h := hhyp A hA
  have e := ipP_sub (ℓ.𝒜_sub hA) hAs hBs
  have e2 : lam / 2 * ipP A Bs - lam / 2 * ipP As Bs = lam / 2 * ipP Bs (A - As) := by rw [← e]; ring
  unfold Pnu
  linarith

lemma StatPair.mem_𝒜 {C : ℝ} {As Bs : ℝ → KM k} (hst : StatPair α lam V μ ℓ ν C As Bs) : As ∈ ℓ.𝒜 := by
  cases ℓ with
  | lip u QL => exact hst.hA
  | quad H => exact hst.hA.1

lemma Pnu_le_Snu {C : ℝ} {As Bs : ℝ → KM k} (hst : StatPair α lam V μ ℓ ν C As Bs)
    (hhyp : Hyperplane α lam V μ ℓ ν As Bs) :
    ((Pnu α lam V μ ℓ ν As Bs : ℝ) : EReal) ≤ Snu α lam V μ ℓ ν := by
  refine le_trans ?_ (le_iSup₂ (f := fun B _ => ⨅ A ∈ ℓ.𝒜, ((Pnu α lam V μ ℓ ν A B : ℝ) : EReal)) Bs hst.hB)
  exact le_iInf₂ fun A hA => EReal.coe_le_coe_iff.2
    (hyperplane_min (ℓ.𝒜_sub hst.mem_𝒜) hst.hB.1 hhyp hA)

/-! ### Limits -/

lemma typ_mem {p : ℕ} (hp : 0 < p) (c : Fin p → Fin m) : typ c ∈ stdSimplex ℝ (Fin m) := by
  refine ⟨fun x => by unfold typ; positivity, ?_⟩
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold typ
  rw [← Finset.sum_div, div_eq_one_iff_eq hp']
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin p))) (t := (univ : Finset (Fin m)))
    (f := c) fun i _ => mem_univ (c i)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this.symm

lemma IsType.mem {p : ℕ} (hp : 0 < p) {ν' : Fin m → ℝ} (h : IsType p ν') : ν' ∈ stdSimplex ℝ (Fin m) := by
  obtain ⟨c, rfl⟩ := h; exact typ_mem hp c

/-- The lower half of (c) for one loss: part (a) and continuity of `ν ↦ 𝒮^ν` at `ν`. -/
lemma lower_of_cont {S : (Fin m → ℝ) → EReal} {F : ℕ → (Fin m → ℝ) → ℝ} {p : ℕ → ℕ} (hp : ∀ j, 0 < p j)
    (ha : ∀ ε > 0, ∀ᶠ j in atTop, ∀ ν', IsType (p j) ν' → S ν' ≤ ((F j ν' + ε : ℝ) : EReal))
    (hc : ContinuousWithinAt S (stdSimplex ℝ (Fin m)) ν) {s0 : ℝ} (hs0 : S ν = s0) {νp : ℕ → Fin m → ℝ}
    (hνp : ∀ j, IsType (p j) (νp j)) (hlim : Tendsto νp atTop (𝓝 ν)) :
    ∀ ε > 0, ∀ᶠ j in atTop, s0 - ε ≤ F j (νp j) := by
  intro ε hε
  have hT : Tendsto (fun j => S (νp j)) atTop (𝓝 (s0 : EReal)) := by
    rw [← hs0]
    exact hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun j => (hνp j).mem (hp j)⟩)
  filter_upwards [hT.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.2 (by linarith : s0 - ε / 2 < s0))),
    ha (ε / 2) (by positivity)] with j h1 h2
  have := EReal.coe_lt_coe_iff.1 (h1.trans_le (h2 (νp j) (hνp j)))
  linarith

lemma psd_smul_sub_vecMulVec {g : Fin k → ℝ} {c : ℝ} (hg : ∀ a, |g a| ≤ c) :
    (((k : ℝ) * c ^ 2) • (1 : KM k) - vecMulVec g g).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, vecMulVec, Matrix.one_apply, mul_comm, eq_comm]
  · have e : star x ⬝ᵥ ((((k : ℝ) * c ^ 2) • (1 : KM k) - vecMulVec g g) *ᵥ x) =
        (k * c ^ 2) * ∑ i, x i * x i - (∑ i, g i * x i) ^ 2 := by
      have h2 : x ⬝ᵥ (vecMulVec g g *ᵥ x) = (∑ i, g i * x i) ^ 2 := by
        rw [_root_.sq, Finset.sum_mul_sum]
        simp only [dotProduct, Matrix.mulVec, vecMulVec, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, h2]
      rfl
    rw [e]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ g x
    have hgg : ∑ i, g i ^ 2 ≤ k * c ^ 2 := by
      calc ∑ i, g i ^ 2 ≤ ∑ _i : Fin k, c ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
        _ = k * c ^ 2 := by simp
    have hx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : ∑ i, x i * x i = ∑ i, x i ^ 2 := Finset.sum_congr rfl fun i _ => (_root_.sq (x i)).symm
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hgg hx]

/-- A Lipschitz row loss with constant `c` satisfies `Loss.OK` with `Q_L = k c² I`. -/
lemma lip_OK {u : (Fin k → ℝ) → ℝ} {c : NNReal} (hu : LipschitzWith c u) :
    (Loss.lip u (((k : ℝ) * (c : ℝ) ^ 2) • (1 : KM k))).OK := by
  have hg : ∀ y a, |gradU u y a| ≤ c := fun y a => by
    unfold gradU
    have h1 := (fderiv ℝ u y).le_opNorm (Pi.single a 1)
    have h2 := norm_fderiv_le_of_lipschitz ℝ hu (x₀ := y)
    have h3 : ‖(Pi.single a (1 : ℝ) : Fin k → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
    rw [h3, mul_one] at h1
    rw [← Real.norm_eq_abs]; exact h1.trans h2
  refine ⟨⟨c, hu⟩, ?_, Eventually.of_forall fun y => psd_smul_sub_vecMulVec (hg y)⟩
  exact Matrix.PosSemidef.one.smul (by positivity)

/-- The two-sided bound gives convergence. -/
lemma tendsto_of_two {F : ℕ → ℝ} {s0 : ℝ} (hu : ∀ ε > 0, ∀ᶠ j in atTop, F j ≤ s0 + ε)
    (hl : ∀ ε > 0, ∀ᶠ j in atTop, s0 - ε ≤ F j) : Tendsto F atTop (𝓝 s0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hl ((s0 - a) / 2) (by linarith)] with j hj; linarith
  · filter_upwards [hu ((b - s0) / 2) (by linarith)] with j hj; linarith

/-- The statement of `thm:matrix_typeall` (a) for one loss. -/
def TypeAllA (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) (n p : ℕ → ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, ∀ ν', IsType (p j) ν' →
    Snu α lam V μ ℓ ν' ≤ ((Fnu (n j) (p j) lam V μ ℓ.u ν' + ε : ℝ) : EReal)

/-- The conclusion of `lem:usc` for one loss. -/
def UscConcl (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (ℓ : Loss k) : Prop :=
  (∀ ν ∈ stdSimplex ℝ (Fin m), Snu α lam V μ ℓ ν ≠ ⊤ ∧ Snu α lam V μ ℓ ν ≠ ⊥) ∧
    UpperSemicontinuousOn (Snu α lam V μ ℓ) (stdSimplex ℝ (Fin m)) ∧
    ∀ (u : (Fin k → ℝ) → ℝ) (QL : KM k), ℓ = .lip u QL → ∀ ν, IntType ν →
      ContinuousWithinAt (Snu α lam V μ ℓ) (stdSimplex ℝ (Fin m)) ν

/-- The conclusion of `lem:huber`. -/
def HuberConcl (k : ℕ) (H : KM k) (lam : ℝ) : Prop :=
  (∀ T ≥ (1 : ℝ), (∃ c, LipschitzWith c (uTr H T)) ∧ ∀ y, uTr H T y ≤ quadU H y) ∧
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ T ≥ (1 : ℝ), ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ},
      FinSet V μ → UnitV V →
        (∀ n p : ℕ, 0 < n → 0 < p → ∀ ν, IsType p ν →
          0 ≤ Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ∧
          Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ≤ ε T) ∧
        ∀ ν ∈ stdSimplex ℝ (Fin m), ∀ B ∈ QLe (Qty V ν),
          0 ≤ TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ∧
          TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ≤ ε T

/-- **`thm:matrix_typeall` (c)** from part (a), `lem:usc` and `lem:huber` (as hypotheses), as in the paper. -/
theorem thm_matrix_typeall_c_of (hV : FinSet V μ) (hU : UnitV V) {n p : ℕ → ℕ} (hs : Sizes α n p)
    (hA : ∀ ℓ' : Loss k, ℓ'.OK → TypeAllA α lam V μ ℓ' n p) (hUsc : ∀ ℓ' : Loss k, ℓ'.OK → UscConcl α lam V μ ℓ')
    (hHub : ∀ H : KM k, H.PosDef → HuberConcl k H lam) (hℓ : ℓ.OK) (hν : IntType ν)
    {νp : ℕ → Fin m → ℝ} (hνp : ∀ j, IsType (p j) (νp j)) (hlim : Tendsto νp atTop (𝓝 ν)) {C : ℝ}
    {As Bs : ℝ → KM k} (hst : StatPair α lam V μ ℓ ν C As Bs)
    (hub : LimsupLe (fun j => Fnu (n j) (p j) lam V μ ℓ.u (νp j)) (Pnu α lam V μ ℓ ν As Bs))
    (hhyp : Hyperplane α lam V μ ℓ ν As Bs) :
    Tendsto (fun j => ((Fnu (n j) (p j) lam V μ ℓ.u (νp j) : ℝ) : EReal)) atTop (𝓝 (Snu α lam V μ ℓ ν)) := by
  have hp : ∀ j, 0 < p j := fun j => (hs.pos j).2
  have hn : ∀ j, 0 < n j := fun j => (hs.pos j).1
  obtain ⟨hfin, -, -⟩ := hUsc ℓ hℓ
  set s0 := (Snu α lam V μ ℓ ν).toReal
  have hs0 : Snu α lam V μ ℓ ν = s0 := (EReal.coe_toReal (hfin ν hν.1).1 (hfin ν hν.1).2).symm
  have hP : Pnu α lam V μ ℓ ν As Bs ≤ s0 := EReal.coe_le_coe_iff.1 (hs0 ▸ Pnu_le_Snu hst hhyp)
  have hup : ∀ ε > 0, ∀ᶠ j in atTop, Fnu (n j) (p j) lam V μ ℓ.u (νp j) ≤ s0 + ε := fun ε hε => by
    filter_upwards [hub ε hε] with j hj; linarith
  have hlow : ∀ ε > 0, ∀ᶠ j in atTop, s0 - ε ≤ Fnu (n j) (p j) lam V μ ℓ.u (νp j) := by
    cases ℓ with
    | lip u QL =>
      exact lower_of_cont hp (hA _ hℓ) ((hUsc _ hℓ).2.2 u QL rfl ν hν) hs0 hνp hlim
    | quad H =>
      intro η hη
      obtain ⟨hTr, εf, hε0, hεb⟩ := hHub H hℓ
      obtain ⟨T, hT1, hTε⟩ := ((eventually_ge_atTop (1 : ℝ)).and
        (hε0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 3)))).exists
      obtain ⟨c, hc⟩ := (hTr T hT1).1
      set ℓT : Loss k := Loss.lip (uTr H T) (((k : ℝ) * (c : ℝ) ^ 2) • (1 : KM k))
      have hOK : ℓT.OK := lip_OK hc
      obtain ⟨hfT, -, hcT⟩ := hUsc ℓT hOK
      set sT := (Snu α lam V μ ℓT ν).toReal
      have hsT : Snu α lam V μ ℓT ν = sT := (EReal.coe_toReal (hfT ν hν.1).1 (hfT ν hν.1).2).symm
      obtain ⟨hFb, hTb⟩ := hεb T hT1 hV hU
      -- `𝒮^ν` for the truncated loss is at least `𝒮^ν − ε(T)`
      have hcmp : s0 - εf T ≤ sT := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        have hlt : ((s0 - δ : ℝ) : EReal) < Snu α lam V μ (.quad H) ν := by
          rw [hs0]; exact EReal.coe_lt_coe_iff.2 (by linarith)
        obtain ⟨B, hB'⟩ := lt_iSup_iff.1 hlt
        obtain ⟨hB, hBlt⟩ := lt_iSup_iff.1 hB'
        have hinf : ((s0 - δ - εf T : ℝ) : EReal) ≤ ⨅ A ∈ ℓT.𝒜, ((Pnu α lam V μ ℓT ν A B : ℝ) : EReal) := by
          refine le_iInf₂ fun A hA => EReal.coe_le_coe_iff.2 ?_
          have h1 : s0 - δ < Pnu α lam V μ (.quad H) ν A B :=
            EReal.coe_lt_coe_iff.1 (hBlt.trans_le (iInf₂_le A (ℓT.𝒜_sub hA)))
          have h2 := (hTb ν hν.1 B hB).2
          simp only [Pnu, Loss.u] at h1 ⊢
          linarith
        have := hinf.trans (le_iSup₂ (f := fun B _ => ⨅ A ∈ ℓT.𝒜, ((Pnu α lam V μ ℓT ν A B : ℝ) : EReal)) B hB)
        rw [show (⨆ B ∈ QLe (Qty V ν), ⨅ A ∈ ℓT.𝒜, ((Pnu α lam V μ ℓT ν A B : ℝ) : EReal)) =
          Snu α lam V μ ℓT ν from rfl, hsT] at this
        have := EReal.coe_le_coe_iff.1 this
        linarith
      have hlT := lower_of_cont hp (hA ℓT hOK) (hcT _ _ rfl ν hν) hsT hνp hlim (η / 3) (by positivity)
      filter_upwards [hlT] with j hj
      have h1 := (hFb (n j) (p j) (hn j) (hp j) (νp j) (hνp j)).1
      simp only [Loss.u] at hj h1 ⊢
      linarith
  rw [hs0]
  exact (continuous_coe_real_ereal.tendsto _).comp (tendsto_of_two hup hlow)

-- `thm_matrix_typeall_c` is proved in `ProductCor.lean`.

end GaussianComparison.Cascade
