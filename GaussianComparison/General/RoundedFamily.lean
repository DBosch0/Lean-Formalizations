import GaussianComparison.General.Rounded
open Matrix Finset RealInnerProductSpace MeasureTheory GaussianComparison.Annealed
open GaussianComparison.Est (Consts)
namespace GaussianComparison.Bridge
variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Fintype K]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq K]
local notation "Sp" => EuclideanSpace ℝ ((ι ⊕ κ) × K)
local notation "Ix" => (ι ⊕ κ) × K
local notation "nR" => (Fintype.card ι : ℝ)
local notation "pR" => (Fintype.card κ : ℝ)
variable {ΞL ΞR : Type*} [TopologicalSpace ΞL] [TopologicalSpace ΞR] [MeasurableSpace ΞL]
  [MeasurableSpace ΞR] [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR]
  [SecondCountableTopology ΞL] [SecondCountableTopology ΞR]

/-- The population solution is independent of the finite dimension types.
In particular its ratio need not be rational. -/
structure LimitSol (α : ℝ) (FL : RowSide ΞL K) (FR : RowSide ΞR K) (PL : Measure ΞL)
    (PR : Measure ΞR) where
  QL : Matrix K K ℝ
  QR : Matrix K K ℝ
  tL : Cone FL.J
  tR : Cone FR.J
  hQL : QL.PosSemidef
  hQR : QR.PosSemidef
  htL : (tL : Matrix K K ℝ)ᵀ = tL
  htR : (tR : Matrix K K ℝ)ᵀ = tR
  eQL : ∀ a b, ∫ ξ, YQ (FL.withT tL) QR a b ξ ∂PL = QL a b
  eQR : ∀ a b, ∫ ς, YQ (FR.withT tR) (α • QL) a b ς ∂PR = QR a b
  etL : ∀ a b, -∫ ς, Yχ (FR.withT tR) (α • QL) a b ς ∂PR = (tL : Matrix K K ℝ) a b
  etR : ∀ a b, -(α * ∫ ξ, Yχ (FL.withT tL) QR a b ξ ∂PL) = (tR : Matrix K K ℝ) a b
  bound : QL.trace + α⁻¹ * QR.trace ≤
    (FL.μ ^ 2)⁻¹ * ((∫ ξ, ‖FL.g ξ 0‖ ^ 2 ∂PL) + α⁻¹ * ∫ ς, ‖FR.g ς 0‖ ^ 2 ∂PR)

omit [DecidableEq ι] [DecidableEq κ] in
/-- **`prop:fp-exist`, population form**: under `PopHyp`, the population fixed point exists. -/
theorem limitSol_exists {α : ℝ} (ha : 0 < α) {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL}
    {PR : Measure ΞR} (H : PopHyp Q FL FR PL PR) : Nonempty (LimitSol α FL FR PL PR) := by
  let D : FPData ΞL ΞR K := ⟨FL, FR, PL, PR, α⟩
  have HH : FPHyp D := ⟨H.probL, H.probR, ha, H.hJ, H.hμR.trans H.hμL.symm, H.hgL, H.hgR⟩
  have HS : FPSym D :=
    ⟨⟨H.regL.hsym, fun v w => by simp [D, H.regL.hS]⟩, ⟨H.regR.hsym, fun v w => by simp [D, H.regR.hS]⟩⟩
  obtain ⟨x, hxS, hx, hfp, hb⟩ := FPData.fp_exist_sym HH HS
  set v : D.Dset := ⟨x, hx⟩
  have h0 : D.QLo v = gm 0 x := by rw [← hfp]; simp [FPData.Φ, v]
  have h1 : D.QRo v = gm 1 x := by rw [← hfp]; simp [FPData.Φ, v]
  have h2 : -D.χRo v = gm 2 x := by rw [← hfp]; simp [FPData.Φ, v]
  have h3 : -(D.α • D.χLo v) = gm 3 x := by rw [← hfp]; simp [FPData.Φ, v]
  refine ⟨LimitSol.mk (gm 0 x) (gm 1 x) (D.tL v) (D.tR v) hx.1 hx.2.1 hxS.2.1 hxS.2.2
    (fun a b => ?_) (fun a b => ?_) (fun a b => ?_) (fun a b => ?_) ?_⟩
  · simp_rw [YQ_withT]; exact congrFun (congrFun h0 a) b
  · simp_rw [YQ_withT]; exact congrFun (congrFun h1 a) b
  · simp_rw [Yχ_withT]; exact congrFun (congrFun h2 a) b
  · simp_rw [Yχ_withT]; exact congrFun (congrFun h3 a) b
  · have := hb
    simp only [FPData.Bc, D] at this
    exact this

namespace LimitSol
variable {α : ℝ}
variable {Q : Consts ι κ} {FL : RowSide ΞL K} {FR : RowSide ΞR K} {PL : Measure ΞL} {PR : Measure ΞR}
  (S : LimitSol α FL FR PL PR)

/-- `χ⁰_L = E Y^χ_L`. -/
noncomputable def χL : Matrix K K ℝ := Matrix.of fun a b => ∫ ξ, Yχ (FL.withT S.tL) S.QR a b ξ ∂PL
/-- `χ⁰_R = E Y^χ_R`. -/
noncomputable def χR : Matrix K K ℝ := Matrix.of fun a b => ∫ ς, Yχ (FR.withT S.tR) (α • S.QL) a b ς ∂PR

omit [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR] in
lemma χR_eq : S.χR = -(S.tL : Matrix K K ℝ) := by
  ext a b; rw [Matrix.neg_apply, ← S.etL a b, neg_neg]; rfl

omit [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR] in
lemma αχL_eq : α • S.χL = -(S.tR : Matrix K K ℝ) := by
  ext a b; rw [Matrix.neg_apply, ← S.etR a b, neg_neg]; rfl


omit [Fintype K] [DecidableEq ι] [DecidableEq κ] [DecidableEq K] in
private lemma cancel (Q : Consts ι κ) (A : Matrix K K ℝ) :
    Q.α • ((α / Q.α) • A) = α • A := by
  rw [smul_smul, mul_div_cancel₀ _ Q.hα.ne']

variable (ha : 0 < α)
omit [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR] in
include ha in
private lemma chi_symm : S.χLᵀ = S.χL := by
  have h : S.χL = -(α⁻¹ • (S.tR : Matrix K K ℝ)) := by
    rw [← smul_neg, ← S.αχL_eq, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rw [h, transpose_neg, transpose_smul, S.htR]

/-- Finite-size reference. Both right blocks have their exact limiting values. -/
noncomputable def onsData (ha : 0 < α) (H : PopHyp Q FL FR PL PR) (ξ : ι → ΞL) (ς : κ → ΞR) :
    OnsData (H.rowData ξ ς) where
  QL := (α / Q.α) • S.QL
  QR := S.QR
  χL := (α / Q.α) • S.χL
  χR := S.χR
  hQL := S.hQL.smul (div_nonneg ha.le Q.hα.le)
  hχL := by rw [transpose_smul, S.chi_symm ha]
  hQR := S.hQR
  hχR := by rw [S.χR_eq, transpose_neg, S.htL]
  hcL i w := by
    show 0 ≤ ⟪FL.J (mclm (-S.χR) w), w⟫
    rw [S.χR_eq, neg_neg]; exact S.tL.2 w
  hcR j w := by
    show 0 ≤ ⟪FR.J (mclm (-((nR / pR) • ((α / Q.α) • S.χL))) w), w⟫
    rw [np_ratio Q, cancel, S.αχL_eq, neg_neg]; exact S.tR.2 w

variable (H : PopHyp Q FL FR PL PR) (ξ : ι → ΞL) (ς : κ → ΞR)

/-- The frozen model of the inputs `(ξ, ς)` at the population fixed point. -/
noncomputable abbrev mdl : Frozen.Model Sp (NC ι κ K) := (H.rowData ξ ς).model (S.onsData ha H ξ ς)
/-- Its coordinates. -/
noncomputable abbrev crd : Coords (S.mdl ha H ξ ς) (Option Ix) := (H.rowData ξ ς).coords (S.onsData ha H ξ ς)
/-- Its row-separable structure. -/
noncomputable abbrev rsp : RowSep (S.crd ha H ξ ς) := (H.rowData ξ ς).rowSep (S.onsData ha H ξ ς)

theorem mhyps : MHyps (S.crd ha H ξ ς) Q := (H.rowData ξ ς).mhyps _ rfl rfl rfl H.hQ

/-- **Both row shifts agree with the limiting population shifts.** -/
theorem rowInputs : RowInputs (S.rsp ha H ξ ς) (FL.withT S.tL) (FR.withT S.tR) ξ ς where
  hgL i := rfl
  hgR j := rfl
  hfL i := rfl
  hfR j := rfl
  hSL i := by
    ext v a
    simp only [S0r, Ablk, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Sum.elim_inl]
    show -∑ b, S.χR a b * v b = (FL.S + mclm (S.tL : Matrix K K ℝ)) v a
    rw [H.regL.hS, zero_add, mclm_apply, S.χR_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.neg_apply]; ring
  hSR j := by
    ext v a
    simp only [S0r, Ablk, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Sum.elim_inr]
    show -∑ b, ((nR / pR) • ((α / Q.α) • S.χL)) a b * v b = (FR.S + mclm (S.tR : Matrix K K ℝ)) v a
    rw [H.regR.hS, zero_add, mclm_apply, np_ratio Q, cancel, S.αχL_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.neg_apply]; ring
/-- The family of constructed models over the row inputs (all sharing the linear data and the fixed point). -/
noncomputable def family (w₀ : (ι → ΞL) × (κ → ΞR)) :
    IIDFam Q (FL.withT S.tL) (FR.withT S.tR) (Option Ix) (NC ι κ K) where
  m w := S.mdl ha H w.1 w.2
  C w := S.crd ha H w.1 w.2
  R w := S.rsp ha H w.1 w.2
  RI w := S.rowInputs ha H w.1 w.2
  H w := S.mhyps ha H w.1 w.2
  m₀ := S.mdl ha H w₀.1 w₀.2
  C₀ := S.crd ha H w₀.1 w₀.2
  lin := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  hQL _ := rfl
  hQR _ := rfl
  hχL _ := rfl
  hχR _ := rfl

noncomputable def target (i : Fin 4 × K × K) : ℝ :=
  ![S.QL i.2.1 i.2.2, S.QR i.2.1 i.2.2, S.χL i.2.1 i.2.2, S.χR i.2.1 i.2.2] i.1

noncomputable def bias (d : ℝ) := d * max (l1 S.QL) (l1 S.χL)

variable (w₀ : (ι → ΞL) × (κ → ΞR)) {d : ℝ} (hd : 0 ≤ d)
    (hr : |Q.α - α| ≤ d / (Fintype.card κ : ℝ))

omit [OpensMeasurableSpace ΞL] [OpensMeasurableSpace ΞR] [SecondCountableTopology ΞL] [SecondCountableTopology ΞR] in
include hr hd in
private lemma shift (u : ℝ) (hu : |u| ≤ max (l1 S.QL) (l1 S.χL)) :
    |u - α / Q.α * u| ≤ S.bias d / nR := by
  have hp := pR_pos Q
  have hq := Q.hα
  rw [show u - α / Q.α * u = (Q.α - α) * u / Q.α by field_simp,
    abs_div, abs_mul, abs_of_pos hq]
  refine (div_le_div_of_nonneg_right (mul_le_mul hr hu (abs_nonneg _) (div_nonneg hd hp.le)) hq.le).trans ?_
  unfold bias
  rw [Q.hnp]
  exact le_of_eq (by field_simp)

include hr hd in
theorem target_error (i : Fin 4 × K × K) :
    |S.target i - tgt (S.family ha H w₀).C₀ i| ≤ S.bias d / nR := by
  have hn := nR_pos Q
  have hb : 0 ≤ S.bias d := mul_nonneg hd (le_max_of_le_left (by unfold l1; positivity))
  rcases i with ⟨k,a,b⟩
  fin_cases k
  · exact S.shift hd hr _ ((abs_le_l1 S.QL a b).trans (le_max_left _ _))
  · change |S.QR a b - S.QR a b| ≤ _
    rw [sub_self, abs_zero]; positivity
  · exact S.shift hd hr _ ((abs_le_l1 S.χL a b).trans (le_max_right _ _))
  · change |S.χR a b - S.χR a b| ≤ _
    rw [sub_self, abs_zero]; positivity

include hr hd in
theorem start : StartError PL PR (S.bias d) (S.family ha H w₀) := by
  have hb : 0 ≤ S.bias d := mul_nonneg hd (le_max_of_le_left (by unfold l1; positivity))
  have hle : S.bias d / nR ≤ S.bias d * Q.s⁻¹ := by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hb Q.s_pos (by nlinarith [Q.hn, Q.s_sq])
  refine ⟨hb, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · change |(∫ x, YQ (FL.withT S.tL) S.QR a b x ∂PL) - _| ≤ _
    rw [S.eQL]; exact (S.target_error ha H w₀ hd hr (0,a,b)).trans hle
  · exact (S.target_error ha H w₀ hd hr (2,a,b)).trans hle
  · change (∫ x, YQ (FR.withT S.tR) (Q.α • ((α / Q.α) • S.QL)) a b x ∂PR) = _
    rw [cancel]; exact S.eQR a b
  · change (∫ x, Yχ (FR.withT S.tR) (Q.α • ((α / Q.α) • S.QL)) a b x ∂PR) = _
    rw [cancel]; rfl

end LimitSol
end GaussianComparison.Bridge
