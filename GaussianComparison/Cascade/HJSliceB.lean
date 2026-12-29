/-
Paper V, `thm:matrix_hj_slice` (b), from the bound of `thm:conc_k`.

The type measure `typeM` is `μ^{⊗p}` restricted to a type class, so its mass `Z_{p,ν}` is not `1`. Its normalisation
`typeU` is a probability measure, and all the free energies of the two systems differ by the same constant
`(λn)⁻¹ log Z_{p,ν}` (`Sys.F`, `𝖳_out`, `𝔽_n` and `𝒮_{n,r}`). For `typeU` the system is `Good`, the permutations of the
rows form a transitive group that preserves it, and `thm:conc_k` applies. Then:
* the lower bound of `thm:upper_brouwer` (a) and `TypeLim` give `φ(ν) ≥ 𝒮^ν_{n,r} − C(r+1)^{−1/6} − o(1)`;
* `upper_approx` (an approximately convex outer term, no fixed point) gives the upper bound.
The errors are uniform over types, since `tr Q_ν ≤ Σ_x |x|²`.
-/
import GaussianComparison.Cascade.ConcMain
import GaussianComparison.Cascade.UpperApprox
import GaussianComparison.Cascade.HighTA
import GaussianComparison.Cascade.TypeMod
import GaussianComparison.Cascade.TwoPoint

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r m : ℕ}

/-! ### Scaling the reference measure -/

section Shift

/-- Translating a min–max value. -/
lemma supinf_shift {X Y : Type*} {SA : Set X} {SB : Set Y} {P P' : X → Y → ℝ} (hA : SA.Nonempty) (hB : SB.Nonempty)
    {C : ℝ} (hC : ∀ A ∈ SA, ∀ B ∈ SB, |P A B| ≤ C) {c : ℝ} (h : ∀ A ∈ SA, ∀ B ∈ SB, P' A B = P A B + c) :
    sSup ((fun B => sInf ((fun A => P' A B) '' SA)) '' SB) = sSup ((fun B => sInf ((fun A => P A B) '' SA)) '' SB) + c := by
  have hin : ∀ B ∈ SB, sInf ((fun A => P' A B) '' SA) = sInf ((fun A => P A B) '' SA) + c := fun B hB => by
    have e : (fun A => P' A B) '' SA = (OrderIso.addRight c) '' ((fun A => P A B) '' SA) := by
      rw [Set.image_image]; exact Set.image_congr fun A hA => h A hA B hB
    have hbb : BddBelow ((fun A => P A B) '' SA) := ⟨-C, by
      rintro _ ⟨A, hA, rfl⟩; exact neg_le_of_abs_le (hC A hA B hB)⟩
    rw [e, ← (OrderIso.addRight c).map_csInf' (hA.image _) hbb]
    rfl
  have e : (fun B => sInf ((fun A => P' A B) '' SA)) '' SB =
      (OrderIso.addRight c) '' ((fun B => sInf ((fun A => P A B) '' SA)) '' SB) := by
    rw [Set.image_image]; exact Set.image_congr fun B hB => hin B hB
  obtain ⟨A₀, hA₀⟩ := hA
  have hbB : BddAbove ((fun B => sInf ((fun A => P A B) '' SA)) '' SB) := ⟨C, by
    rintro _ ⟨B, hB, rfl⟩
    have hbb : BddBelow ((fun A => P A B) '' SA) := ⟨-C, by
      rintro _ ⟨A, hA, rfl⟩; exact neg_le_of_abs_le (hC A hA B hB)⟩
    exact (csInf_le hbb ⟨A₀, hA₀, rfl⟩).trans (le_of_abs_le (hC A₀ hA₀ B hB))⟩
  rw [e, ← (OrderIso.addRight c).map_csSup' (hB.image _) hbB]
  rfl

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma lfE_smul {M S' : Type*} [MeasurableSpace S'] {π₀ : Measure S'} [NeZero π₀] {H : Branch M r → S' → ℝ}
    (hH : ∀ ω, Integrable (fun s => exp (H ω s)) π₀) {c : ℝ} (hc : 0 < c) :
    lfE (ENNReal.ofReal c • π₀) H = fun ω => lfE π₀ H ω + log c := by
  funext ω
  unfold lfE
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
    Real.log_mul hc.ne' (integral_exp_pos (hH ω)).ne']
  ring

/-- Scaling `π` by `c` shifts `F(t;a,b)` by `−(λn)⁻¹ log c`. -/
lemma F_smul (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) :
    (Sys.mk S.lam (ENNReal.ofReal c • S.π₀) S.Φ).F r s = S.F r s - (S.lam * n)⁻¹ * log c := by
  have := h.prob
  obtain ⟨K, hK, hL⟩ := h.lfE_lip (r := r) hs
  have e : lfE (ENNReal.ofReal c • S.π₀) ((Sys.mk S.lam (ENNReal.ofReal c • S.π₀) S.Φ).H s) =
      fun ω => lfE S.π₀ (S.H s) ω + log c := lfE_smul (r := r) (h.H_int (r := r) s) hc
  unfold Sys.F
  simp only at e ⊢
  rw [e, casc_add_const (expMom_mkL n p k) hK hL]
  ring

/-- `𝖳_out` is the free energy of the zero landscape. -/
lemma Tout_eq_F0 (lam : ℝ) (π₀ : Measure (Mat p k)) (a b : ℕ → KM k) :
    Tout n lam π₀ r a = (Sys.mk lam π₀ fun _ (_ : Mat n k) => (0 : ℝ)).F r (1, a, b) := by
  have e : (fun ω R => -lam * (√((n : ℝ) / p) * trace ((gF a ω)ᵀ * R))) =
      (Sys.mk lam π₀ fun _ (_ : Mat n k) => (0 : ℝ)).H (r := r) (1, a, b) := by
    funext ω R; simp only [Sys.H, zero_add]
  simp only [Tout, Sys.F]
  rw [e]

lemma Tout_smul {lam : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ} (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR)
    {c : ℝ} (hc : 0 < c) (a : ℕ → KM k) :
    Tout n lam (ENNReal.ofReal c • π₀) r a = Tout n lam π₀ r a - (lam * n)⁻¹ * log c := by
  have h0 : (Sys.mk lam π₀ fun _ (_ : Mat n k) => (0 : ℝ)).Good QL QR SR :=
    ⟨h.hn, h.hp, h.hlam, h.hQL, h.hQR, h.outer, h.prob, landscape_zero h.hQL SR⟩
  rw [Tout_eq_F0 _ _ a 0, Tout_eq_F0 _ _ a 0]
  exact F_smul h0 ⟨zero_le_one, le_rfl⟩ hc

/-- Scaling `π` by `c` shifts `𝒮_{n,r}` by `−(λn)⁻¹ log c`. -/
lemma Snr_smul (h : S.Good QL QR SR) (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    (Sys.mk S.lam (ENNReal.ofReal c • S.π₀) S.Φ).Snr r QL QR = S.Snr r QL QR - (S.lam * n)⁻¹ * log c := by
  obtain ⟨C, hC⟩ := h.P_bdd (r := r)
  unfold Sys.Snr
  rw [sub_eq_add_neg]
  refine supinf_shift ⟨_, zero_KA h.hQL⟩ ⟨_, KB_const h.hQR⟩ hC fun A hA B hB => ?_
  unfold Sys.P Sys.T
  rw [F_smul h ⟨zero_le_one, le_rfl⟩ hc]
  simp only
  ring

end Shift

/-! ### Separable landscapes -/

section Sep

/-- The `i`-th row, as a continuous linear map. -/
def rowL (i : Fin n) : Mat n k →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin k → ℝ) i

lemma rowL_apply (i : Fin n) (Y : Mat n k) : rowL i Y = Y i := rfl

lemma convexOn_finsum {E ι : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} (hs : Convex ℝ s) (t : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) : ConvexOn ℝ s fun x => ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma single_row (i j : Fin n) (a : Fin k) :
    (Matrix.single i a (1 : ℝ) : Mat n k) j = if j = i then Pi.single a 1 else 0 := by
  funext b
  by_cases h : j = i
  · subst h; by_cases hb : b = a
    · subst hb; simp [Matrix.single_apply]
    · simp [Matrix.single_apply, Pi.single_apply, hb, Ne.symm hb]
  · simp [Matrix.single_apply, h, Ne.symm h]

variable {u : (Fin k → ℝ) → ℝ}

lemma hasFDerivAt_sepPhi (hu : Differentiable ℝ u) (Y : Mat n k) :
    HasFDerivAt (sepPhi n u) (∑ i, (fderiv ℝ u (Y i)).comp (rowL i)) Y := by
  have : sepPhi n u = fun Y => ∑ i, u (rowL i Y) := rfl
  rw [this]
  exact HasFDerivAt.fun_sum fun i _ => ((hu (Y i)).hasFDerivAt).comp Y (rowL i).hasFDerivAt

lemma gradM_sepPhi (hu : Differentiable ℝ u) (Y : Mat n k) :
    gradM (sepPhi n u) Y = Matrix.of fun i a => gradU u (Y i) a := by
  ext i a
  simp only [gradM, gradU, Matrix.of_apply, (hasFDerivAt_sepPhi hu Y).fderiv, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_comp', Function.comp_apply, rowL_apply, single_row]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj, map_zero]) (by simp), if_pos rfl]

/-- A loss of `thm:matrix_hj_slice` gives a landscape of `thm:highT`. -/
lemma HJLoss.highPhi {QL : KM k} {K : ℝ} (hu : HJLoss QL K u) : HighPhi QL K (sepPhi n u) where
  hK := hu.hK
  conv := convexOn_finsum convex_univ _ fun i _ => hu.conv.comp_linearMap (rowL i).toLinearMap
  smooth := ContDiff.sum fun i _ => hu.smooth.comp (rowL i).contDiff
  hess := by
    have e : (fun Y : Mat n k => K / 2 * frob Y Y - sepPhi n u Y) =
        fun Y => ∑ i, (fun y : Fin k → ℝ => K / 2 * (y ⬝ᵥ y) - u y) (rowL i Y) := by
      funext Y
      simp only [frob, sepPhi, rowL_apply, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    unfold HessLe
    rw [e]
    exact convexOn_finsum convex_univ _ fun i _ => hu.hess.comp_linearMap (rowL i).toLinearMap
  grad Y := by
    have hd : Differentiable ℝ u := hu.smooth.differentiable (by norm_num)
    rw [gradM_sepPhi hd]
    have e : (n : ℝ) • QL - (Matrix.of fun i a => gradU u (Y i) a)ᵀ * (Matrix.of fun i a => gradU u (Y i) a) =
        ∑ i, (QL - vecMulVec (gradU u (Y i)) (gradU u (Y i))) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.sum_apply, Finset.sum_sub_distrib, vecMulVec_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    rw [e]
    exact Matrix.posSemidef_sum _ fun i _ => hu.grad (Y i)

end Sep

/-! ### The normalised type measure -/

section TypeU

variable {V : Fin m → Fin k → ℝ} {μ ν : Fin m → ℝ}

open Classical in
/-- The mass `Z_{p,ν} = μ^{⊗p}(T_{p,ν})` of a type class. -/
def Wty (p : ℕ) (μ ν : Fin m → ℝ) : ℝ := ∑ c ∈ univ.filter (fun c : Fin p → Fin m => typ c = ν), ∏ i, μ (c i)

lemma Wty_pos (hpos : ∀ x, 0 < μ x) (hν : IsType p ν) : 0 < Wty p μ ν := by
  classical
  obtain ⟨c, hc⟩ := hν
  exact Finset.sum_pos (fun c _ => Finset.prod_pos fun i _ => hpos _) ⟨c, by simp [hc]⟩

/-- The uniform measure on a type class: `typeM` normalised. -/
def typeU (p : ℕ) (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) : Measure (Mat p k) :=
  ENNReal.ofReal (Wty p μ ν)⁻¹ • typeM p V μ ν

lemma typeM_eq (hpos : ∀ x, 0 < μ x) (hν : IsType p ν) :
    typeM p V μ ν = ENNReal.ofReal (Wty p μ ν) • typeU p V μ ν := by
  have hW := Wty_pos hpos hν
  rw [typeU, smul_smul, ← ENNReal.ofReal_mul hW.le, mul_inv_cancel₀ hW.ne', ENNReal.ofReal_one, one_smul]

/-- The type class, as a set of matrices. -/
def typeSet (p : ℕ) (V : Fin m → Fin k → ℝ) (ν : Fin m → ℝ) : Set (Mat p k) := rowsV V '' {c | typ c = ν}

open Classical in
lemma typeM_apply (hμ : ∀ x, 0 ≤ μ x) (s : Set (Mat p k)) (hs : MeasurableSet s) :
    typeM p V μ ν s = ∑ c ∈ univ.filter (fun c : Fin p → Fin m => typ c = ν),
      ENNReal.ofReal (∏ i, μ (c i)) * s.indicator 1 (rowsV V c) := by
  rw [typeM, FunLike.coe_sum, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  · rfl

lemma typeM_univ (hμ : ∀ x, 0 ≤ μ x) : typeM p V μ ν Set.univ = ENNReal.ofReal (Wty p μ ν) := by
  classical
  rw [typeM_apply hμ _ MeasurableSet.univ, Wty, ENNReal.ofReal_sum_of_nonneg fun c _ =>
    Finset.prod_nonneg fun i _ => hμ _]
  simp

lemma typeM_compl (hμ : ∀ x, 0 ≤ μ x) : typeM p V μ ν (typeSet p V ν)ᶜ = 0 := by
  classical
  have hm : MeasurableSet (typeSet p V ν)ᶜ :=
    ((Set.toFinite _).image (rowsV V)).measurableSet.compl
  rw [typeM_apply hμ _ hm]
  refine Finset.sum_eq_zero fun c hc => ?_
  have : rowsV V c ∈ typeSet p V ν := ⟨c, (Finset.mem_filter.1 hc).2, rfl⟩
  simp [Set.indicator_of_notMem (Set.notMem_compl_iff.2 this)]

lemma typeU_prob (hpos : ∀ x, 0 < μ x) (hν : IsType p ν) : IsProbabilityMeasure (typeU p V μ ν) := by
  refine ⟨?_⟩
  rw [typeU, Measure.smul_apply, typeM_univ fun x => (hpos x).le, smul_eq_mul, ← ENNReal.ofReal_mul
    (inv_nonneg.2 (Wty_pos hpos hν).le), inv_mul_cancel₀ (Wty_pos hpos hν).ne', ENNReal.ofReal_one]

lemma typeSet_onShell (hp : 0 < p) {R : Mat p k} (hR : R ∈ typeSet p V ν) : OnShell (p : ℝ) (Qty V ν) R := by
  obtain ⟨c, hc, rfl⟩ := hR
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rowsV, Matrix.of_apply, Qty, Matrix.smul_apply,
    Matrix.sum_apply, vecMulVec_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := univ) fun i _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hc]
  have e : ∀ i ∈ univ.filter fun i => c i = x, V (c i) a * V (c i) b = V x a * V x b := fun i hi => by
    rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, typ]
  field_simp

end TypeU

/-! ### The system on a type class -/

section TypeSys

variable {V : Fin m → Fin k → ℝ} {μ ν : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {QL : KM k} {K lam : ℝ}

lemma norm_le_sqrt_frob (M : Mat n k) : ‖M‖ ≤ √(frob M M) := by
  refine (Matrix.norm_le_iff (Real.sqrt_nonneg _)).2 fun i a => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 : M i a ^ 2 ≤ ∑ b, M i b * M i b := by
    rw [_root_.sq]; exact Finset.single_le_sum (f := fun b => M i b * M i b) (fun b _ => mul_self_nonneg _) (mem_univ a)
  have h2 : ∑ b, M i b * M i b ≤ frob M M :=
    Finset.single_le_sum (f := fun j => ∑ b, M j b * M j b)
      (fun j _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _) (mem_univ i)
  linarith

lemma typ_nonneg (c : Fin p → Fin m) (x : Fin m) : 0 ≤ typ c x := by unfold typ; positivity

lemma IsType.nonneg (hν : IsType p ν) (x : Fin m) : 0 ≤ ν x := by
  obtain ⟨c, rfl⟩ := hν; exact typ_nonneg c x

lemma IsType.sum (hp : 0 < p) (hν : IsType p ν) : ∑ x, ν x = 1 := by
  obtain ⟨c, rfl⟩ := hν
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [typ_eq_cnt, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hp']
  exact_mod_cast sum_cnt c

lemma IsType.le_one (hp : 0 < p) (hν : IsType p ν) (x : Fin m) : ν x ≤ 1 := by
  have := hν.sum hp
  rw [← this]
  exact Finset.single_le_sum (f := ν) (fun y _ => hν.nonneg y) (mem_univ x)

lemma trace_Qty_le (hp : 0 < p) (hν : IsType p ν) : trace (Qty V ν) ≤ s2V V := by
  unfold Qty s2V
  rw [trace_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [trace_smul, smul_eq_mul]
  have e : trace (vecMulVec (V x) (V x)) = V x ⬝ᵥ V x := by
    simp [trace, vecMulVec_apply, dotProduct]
  rw [e]
  have h0 : 0 ≤ V x ⬝ᵥ V x := by simp only [dotProduct]; exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
  nlinarith [hν.le_one hp x, hν.nonneg x]

lemma one_sub_rank1_psd (v : Fin k → ℝ) {c : ℝ} (hc : 0 ≤ c) (hcv : c * (v ⬝ᵥ v) ≤ 1) :
    (1 - c • vecMulVec v v).PosSemidef := by
  refine psd_of_quad (fun i j => ?_) fun w => ?_
  · simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.one_apply, smul_eq_mul, eq_comm (a := i),
      mul_comm (v i)]
  · have e1 : ∑ i, ∑ j, w i * (1 - c • vecMulVec v v) i j * w j =
        ∑ i, w i * w i - ∑ i, ∑ j, w i * (c * (v i * v j)) * w j := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.one_apply, smul_eq_mul, mul_sub,
        sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    have e2 : ∑ i, ∑ j, w i * (c * (v i * v j)) * w j = c * (∑ i, v i * w i) ^ 2 := by
      rw [_root_.sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
    have hvv : v ⬝ᵥ v = ∑ i, v i ^ 2 := by simp [dotProduct, _root_.sq]
    have hww : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have : c * (∑ i, v i * w i) ^ 2 ≤ ∑ i, w i ^ 2 := by
      calc c * (∑ i, v i * w i) ^ 2 ≤ c * ((∑ i, v i ^ 2) * ∑ i, w i ^ 2) := mul_le_mul_of_nonneg_left hcs hc
        _ = (c * (v ⬝ᵥ v)) * ∑ i, w i ^ 2 := by rw [hvv]; ring
        _ ≤ 1 * ∑ i, w i ^ 2 := mul_le_mul_of_nonneg_right hcv hww
        _ = _ := one_mul _
    have e3 : ∑ i, w i * w i = ∑ i, w i ^ 2 := by simp [_root_.sq]
    linarith

/-- `λK|x|² ≤ 1` on `Λ` gives `λK Q_ν ⪯ I`. -/
lemma one_sub_Qty_psd (hp : 0 < p) (hν : IsType p ν) (hK : 0 ≤ lam * K) (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) :
    (1 - (lam * K) • Qty V ν).PosSemidef := by
  have e : 1 - (lam * K) • Qty V ν = ∑ x, ν x • (1 - (lam * K) • vecMulVec (V x) (V x)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hν.sum hp, one_smul, Qty, Finset.smul_sum,
      smul_smul, mul_comm (lam * K)]
  rw [e]
  exact Matrix.posSemidef_sum _ fun x _ => (one_sub_rank1_psd (V x) hK (hT x)).smul (hν.nonneg x)

/-- The system on a type class with the normalised measure is `Good`. -/
lemma typeU_good (hn : 0 < n) (hp : 0 < p) (hlam : 0 < lam) (hQL : QL.PosSemidef) (hu : HJLoss QL K u)
    (hV : FinSet V μ) (hν : IsType p ν) :
    (Sys.mk lam (typeU p V μ ν) fun _ => sepPhi n u).Good QL (Qty V ν) (typeSet p V ν) := by
  have hP := typeU_prob (V := V) hV.pos hν
  obtain ⟨c, hc⟩ := hν
  refine ⟨hn, hp, hlam, hQL, Matrix.posSemidef_sum _ fun x _ =>
    (Matrix.posSemidef_vecMulVec_self_star (V x)).smul ( IsType.nonneg (p := p) ⟨c, hc⟩ x), ⟨?_, ⟨_, c, hc, rfl⟩,
    fun R hR => typeSet_onShell hp hR, inferInstance, IsProbabilityMeasure.ne_zero _, ?_⟩, hP,
    hu.highPhi.landscape _⟩
  · exact ((Set.toFinite _).image (rowsV V)).isCompact
  · show (ENNReal.ofReal (Wty p μ ν)⁻¹ • typeM p V μ ν) _ = 0
    rw [Measure.smul_apply, typeM_compl fun x => (hV.pos x).le, smul_zero]

/-- The Lipschitz bound of `logZ_integrable`, from the landscape bounds. -/
lemma sep_lip_bound (hn : 0 < n) (hu : HJLoss QL K u) :
    ∃ a, 0 ≤ a ∧ ∀ Y Y' : Mat n k, |sepPhi n u Y - sepPhi n u Y'| ≤
      a * √(n : ℝ) * √(frob (Y - Y') (Y - Y')) + 0 * √(frob (Y - Y') (Y - Y')) * √(frob (Y + Y') (Y + Y')) := by
  obtain ⟨C, hC, hL⟩ := (hu.highPhi (n := n).landscape (Set.univ : Set (Mat 1 k))).lip
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine ⟨C / √(n : ℝ), by positivity, fun Y Y' => ?_⟩
  have := hL 0 (Set.mem_univ _) Y Y'
  have h2 := mul_le_mul_of_nonneg_left (norm_le_sqrt_frob (Y - Y')) hC
  have e : C / √(n : ℝ) * √(n : ℝ) = C := div_mul_cancel₀ C hsn.ne'
  rw [e]; simp only [zero_mul, add_zero]
  exact this.trans h2

/-- `𝔽_n` for the normalised measure: `F_{n,ν}(λ) + (λn)⁻¹ log Z_{p,ν}`. -/
lemma FF_typeU (hn : 0 < n) (hp : 0 < p) (hlam : 0 < lam) (hu : HJLoss QL K u) (hV : FinSet V μ)
    (hν : IsType p ν) :
    (Sys.mk lam (typeU p V μ ν) fun _ => sepPhi n u).FF =
      Fnu n p lam V μ u ν + (lam * n)⁻¹ * log (Wty p μ ν) := by
  have hW := Wty_pos hV.pos hν
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  obtain ⟨a, ha, hab⟩ := sep_lip_bound hn hu
  have hint := logZ_integrable hn hp hu.smooth.continuous ha le_rfl hab hlam V hV.pos hν
  have e : ∀ ω : Noise n p k → ℝ, log (∫ R, exp (-lam * sepPhi n u (Xc ω * R)) ∂typeU p V μ ν) =
      -log (Wty p μ ν) + log (Zty μ (Eng n lam u V ω) ν) := fun ω => by
    rw [typeU, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hW.le), integral_typeM hμ, smul_eq_mul]
    show log ((Wty p μ ν)⁻¹ * Zty μ (Eng n lam u V ω) ν) = _
    rw [Real.log_mul (inv_ne_zero hW.ne') (Zty_pos hV.pos _ hν).ne', Real.log_inv]
  rw [Fnu_eq hμ]
  simp only [Sys.FF]
  simp_rw [e]
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  ring

/-! ### Permutations of the rows -/

/-- The permutation matrix of `σ`, as an orthogonal matrix. -/
def permO (σ : Equiv.Perm (Fin p)) : Matrix.orthogonalGroup (Fin p) ℝ :=
  ⟨σ.toPEquiv.toMatrix, by
    rw [Matrix.mem_orthogonalGroup_iff, PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply, eq_comm]⟩

lemma permO_mul (σ : Equiv.Perm (Fin p)) (c : Fin p → Fin m) :
    ((permO σ : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * rowsV V c = rowsV V (c ∘ σ) := by
  show σ.toPEquiv.toMatrix * rowsV V c = _
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext i a; rfl

lemma typ_comp (σ : Equiv.Perm (Fin p)) (c : Fin p → Fin m) : typ (c ∘ σ) = typ c := by
  funext x
  unfold typ
  congr 2
  exact Finset.card_bij (fun i _ => σ i) (fun i hi => by simpa using hi) (fun i _ j _ h => σ.injective h)
    fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩

lemma typeM_map_perm (hμ : ∀ x, 0 ≤ μ x) (σ : Equiv.Perm (Fin p)) :
    (typeM p V μ ν).map (fun R => ((permO σ : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * R) =
      typeM p V μ ν := by
  classical
  ext s hs
  have hm := measurable_lmul (k := k) ((permO σ : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ)
  rw [Measure.map_apply hm hs, typeM_apply hμ _ (hm hs), typeM_apply hμ _ hs]
  simp only [Set.indicator, Set.mem_preimage, permO_mul, Pi.one_apply]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_nbij' (fun c => c ∘ σ) (fun c => c ∘ σ.symm) (by simp) (by simp) (fun c _ => by
    funext i; simp) (fun c _ => by funext i; simp) fun c _ => ?_
  rw [typ_comp]
  congr 2
  rw [show ∏ i, μ ((c ∘ σ) i) = ∏ i, μ (c i) from Equiv.prod_comp σ (fun i => μ (c i))]

lemma typeU_map_perm (hμ : ∀ x, 0 ≤ μ x) (σ : Equiv.Perm (Fin p)) :
    (typeU p V μ ν).map (fun R => ((permO σ : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * R) =
      typeU p V μ ν := by
  rw [typeU, Measure.map_smul, typeM_map_perm hμ]
  exact (measurable_lmul _).aemeasurable

lemma exists_perm {c c' : Fin p → Fin m} (hp : 0 < p) (h : typ c = typ c') : ∃ σ : Equiv.Perm (Fin p), c ∘ σ = c' := by
  classical
  have hcard : ∀ x, Fintype.card {i // c' i = x} = Fintype.card {i // c i = x} := fun x => by
    have hx := congrFun h x
    simp only [typ] at hx
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [div_left_inj' hp'] at hx
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact_mod_cast hx.symm
  refine ⟨Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (hcard x), ?_⟩
  funext i
  exact Equiv.ofFiberEquiv_map _ i

/-- The permutations of the rows act transitively on a type class and preserve `typeU`. -/
lemma typeU_symSet (hp : 0 < p) (hμ : ∀ x, 0 ≤ μ x) :
    SymSet (typeSet p V ν) (typeU p V μ ν) (symGrp (typeSet p V ν) (typeU p V μ ν)) := by
  refine symSet_symGrp ?_
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
  obtain ⟨σ, hσ⟩ := exists_perm (c := c) (c' := c') hp (by rw [show typ c = ν from hc, show typ c' = ν from hc'])
  refine ⟨permO σ, ⟨?_, typeU_map_perm hμ σ⟩, by rw [permO_mul, hσ]⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨d ∘ σ, by rw [Set.mem_setOf_eq, typ_comp]; exact hd, (permO_mul σ d).symm⟩
  · rintro _ ⟨d, hd, rfl⟩
    refine ⟨rowsV V (d ∘ σ.symm), ⟨d ∘ σ.symm, by rw [Set.mem_setOf_eq, typ_comp]; exact hd, rfl⟩, ?_⟩
    show _ * _ = _
    rw [permO_mul]
    congr 1; funext i; simp

end TypeSys

/-! ### The error, uniformly over the types -/

section Err

/-- `t²(At)^{−1/3} ≤ b^{5/3} A^{−1/3}` for `0 ≤ t ≤ b`, `A > 0`. -/
lemma tpow_le {A t b : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (htb : t ≤ b) :
    t ^ 2 * (A * t) ^ (-(1 / 3) : ℝ) ≤ b ^ (5 / 3 : ℝ) * A ^ (-(1 / 3) : ℝ) := by
  rcases ht.lt_or_eq with ht | ht
  · rw [Real.mul_rpow hA.le ht.le]
    have e : t ^ 2 * (A ^ (-(1 / 3) : ℝ) * t ^ (-(1 / 3) : ℝ)) = t ^ (5 / 3 : ℝ) * A ^ (-(1 / 3) : ℝ) := by
      rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, mul_comm (A ^ _), ← mul_assoc, ← Real.rpow_add ht]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le htb (by norm_num)) (by positivity)
  · subst ht
    have : (0 : ℝ) ≤ b := le_rfl.trans htb
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity

/-- The error of `thm:upper_brouwer` with `ε = p^{−1/2}` and the bound of `thm:conc_k`, uniformly over `tr Q_R ≤ b`. -/
lemma errB_unif {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {Cc lam b : ℝ} (hCc : 0 ≤ Cc)
    (hlam : 0 < lam) (hb : 0 ≤ b) {QL : KM k} (hQL : QL.PosSemidef) (r : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ j, ∀ QR : KM k, 0 ≤ trace QR → trace QR ≤ b →
      errB (n j) (p j) r QL QR lam (√(p j : ℝ))⁻¹ (Cc * trace QR ^ 2 *
        ((lam ^ 2 * ((n j : ℝ) / p j) * (√(p j : ℝ))⁻¹ * p j * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ))) ≤
      (√(Cc + 10 * √k) + 1) / 2 * lam * trace QL * b * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) + e j := by
  set A : ℕ → ℝ := fun j => lam ^ 2 * ((n j : ℝ) / p j) * (√(p j : ℝ))⁻¹ * p j with hAdef
  have hApos : ∀ j, 0 < A j := fun j => by
    have := (hs.pos j).1; have := (hs.pos j).2
    have : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
    have : (0 : ℝ) < n j := by exact_mod_cast (hs.pos j).1
    simp only [hAdef]; positivity
  set a := trace QL
  have ha : 0 ≤ a := hQL.trace_nonneg
  set e : ℕ → ℝ := fun j => lam * (√(p j : ℝ))⁻¹ * b +
    lam / 2 * a * √((Cc + 5 * √k) * (b ^ (5 / 3 : ℝ) * A j ^ (-(1 / 3) : ℝ))) with hedef
  refine ⟨e, ?_, fun j QR ht htb => ?_⟩
  · -- `A_j → ∞`
    have hT := tendsto_Tterm (k := 1) hα hs hlam (QR := 1) Matrix.PosSemidef.one
    have hAinv : Tendsto (fun j => A j ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
      have e1 : ∀ j, A j ^ (-(1 / 3) : ℝ) = trace (1 : KM 1) ^ 2 *
          (lam ^ 2 * ((n j : ℝ) / p j) * (√(p j : ℝ))⁻¹ * p j * trace (1 : KM 1)) ^ (-(1 / 3) : ℝ) := fun j => by
        simp [hAdef]
      simp_rw [e1]; exact hT
    have hε0 : Tendsto (fun j => (√(p j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hs.tend))
    have h1 : Tendsto (fun j => lam * (√(p j : ℝ))⁻¹ * b) atTop (𝓝 0) := by
      simpa using (hε0.const_mul lam).mul_const b
    have h2 : Tendsto (fun j => lam / 2 * a * √((Cc + 5 * √k) * (b ^ (5 / 3 : ℝ) * A j ^ (-(1 / 3) : ℝ))))
        atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto _).comp ((hAinv.const_mul (b ^ (5 / 3 : ℝ))).const_mul
        (Cc + 5 * √k))).const_mul (lam / 2 * a)
      simpa using this
    have h12 := h1.add h2
    rw [add_zero] at h12
    exact h12
  · have hd : 0 ≤ dl r := by simp only [dl]; positivity
    have hX := tpow_le (hApos j) ht htb
    have hX0 : 0 ≤ trace QR ^ 2 * (A j * trace QR) ^ (-(1 / 3) : ℝ) := by positivity
    have hk : 0 ≤ √(k : ℝ) := Real.sqrt_nonneg _
    have hZ : Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ) ≤
        Cc * b ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * b ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ) := by
      have : trace QR ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht htb 2
      have h1 : 0 ≤ Cc * dl r ^ (1 / 3 : ℝ) := by positivity
      have h2 : 0 ≤ 5 * √(k : ℝ) * (2 * dl r) ^ (1 / 3 : ℝ) := by positivity
      nlinarith
    have hZ0 : 0 ≤ Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ) := by
      positivity
    have hA' : lam ^ 2 * ((n j : ℝ) / p j) * (√(p j : ℝ))⁻¹ * p j * trace QR = A j * trace QR := rfl
    have hθ : Cc * trace QR ^ 2 * ((A j * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)) +
        thetaP (n j) (p j) r QR lam (√(p j : ℝ))⁻¹ =
        (Cc + 5 * √k) * (trace QR ^ 2 * (A j * trace QR) ^ (-(1 / 3) : ℝ)) +
          (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ)) := by
      unfold thetaP
      rw [hA']
      ring
    have herr : errB (n j) (p j) r QL QR lam (√(p j : ℝ))⁻¹ (Cc * trace QR ^ 2 *
        ((A j * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ))) =
        lam * (√(p j : ℝ))⁻¹ * trace QR + lam / 2 * a * (√((Cc + 5 * √k) *
          (trace QR ^ 2 * (A j * trace QR) ^ (-(1 / 3) : ℝ)) + (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) +
            5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ))) + dl r * trace QR) := by
      unfold errB; rw [hθ]
    rw [hA', herr]
    have hs1 : √((Cc + 5 * √k) * (trace QR ^ 2 * (A j * trace QR) ^ (-(1 / 3) : ℝ)) +
        (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ))) ≤
        √((Cc + 5 * √k) * (b ^ (5 / 3 : ℝ) * A j ^ (-(1 / 3) : ℝ))) +
          √(Cc * b ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * b ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ)) :=
      (sqrt_add_le' (by positivity) hZ0).trans (add_le_add
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hX (by positivity))) (Real.sqrt_le_sqrt hZ))
    have hL := errLim_le (k := k) hCc hlam.le ha hb r
    have hε : 0 ≤ lam * (√(p j : ℝ))⁻¹ := by positivity
    have h1 : lam * (√(p j : ℝ))⁻¹ * trace QR ≤ lam * (√(p j : ℝ))⁻¹ * b := mul_le_mul_of_nonneg_left htb hε
    have h2 : dl r * trace QR ≤ dl r * b := mul_le_mul_of_nonneg_left htb hd
    have hc : 0 ≤ lam / 2 * a := by positivity
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hs1 h2) hc
    simp only [hedef]
    nlinarith

end Err

/-! ### The theorem -/

section Main

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {QL : KM k} {K lam α : ℝ}

/-- `TypeLim` as one sequence `τ_j → 0`, uniformly over the types. -/
lemma TypeLim.seq (hm : 0 < m) {φ : (Fin m → ℝ) → ℝ} (hφ : TypeLim α lam V μ u φ) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ ∀ j ν, IsType (p j) ν →
      |Fnu (n j) (p j) lam V μ u ν - φ ν| ≤ τ j := by
  have hne : ∀ j, (Finset.univ : Finset (Fin (p j) → Fin m)).Nonempty := fun j => ⟨fun _ => ⟨0, hm⟩, mem_univ _⟩
  set τ : ℕ → ℝ := fun j => (Finset.univ : Finset (Fin (p j) → Fin m)).sup' (hne j)
    fun c => |Fnu (n j) (p j) lam V μ u (typ c) - φ (typ c)|
  refine ⟨τ, ?_, fun j ν ⟨c, hc⟩ => hc ▸ Finset.le_sup' (fun c => |Fnu (n j) (p j) lam V μ u (typ c) - φ (typ c)|)
    (mem_univ c)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ hs (ε / 2) (by positivity))
  refine ⟨N, fun j hj => ?_⟩
  have h0 : 0 ≤ τ j := (abs_nonneg _).trans (Finset.le_sup' (fun c => |Fnu (n j) (p j) lam V μ u (typ c) -
    φ (typ c)|) (mem_univ fun _ => ⟨0, hm⟩))
  have h1 : τ j ≤ ε / 2 := Finset.sup'_le _ _ fun c _ => hN j hj (typ c) ⟨c, rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- **`thm:matrix_hj_slice` (b)**, given the bound of `thm:conc_k` (as `hconc`, with constant `Cc`). -/
theorem thm_matrix_hj_slice_b_of {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hconc : ∀ {n p r : ℕ} {QL QR : KM k} {SR : Set (Mat p k)} {lam K ε : ℝ} {π₀ : Measure (Mat p k)}
      {Φ : Mat n k → ℝ} {𝒪 : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ)},
      (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR → 1 ≤ r → ε ∈ Set.Ioc (0 : ℝ) 1 → ConvexOn ℝ Set.univ Φ → 0 ≤ K →
      HessLe K Φ → (1 - (lam * K) • QR).PosSemidef → SymSet SR π₀ 𝒪 → ∀ s : State k, SEps r QL QR ε s →
        (Sys.mk lam π₀ fun _ => Φ).Wbr r s ≤ Cc * trace QR ^ 2 *
          ((lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)))
    (hV : FinSet V μ) (hα : 0 < α) (hlam : 0 < lam) (hQL : QL.PosSemidef) (hu : HJLoss QL K u)
    (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) {φ : (Fin m → ℝ) → ℝ} (hφc : ContinuousOn φ (stdSimplex ℝ (Fin m)))
    (hφ : TypeLim α lam V μ u φ) :
    ∃ C > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ r ≥ 1,
      (∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ j ν, IsType (p j) ν →
        (Sys.mk lam (typeM (p j) V μ ν) fun _ => sepPhi (n j) u).Snr r QL (Qty V ν) -
          C * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) - κ j ≤ φ ν) ∧
      ∀ (That : ℕ → (Fin m → ℝ) → (ℕ → KM k) → ℝ) (κ' : ℕ → ℝ), Tendsto κ' atTop (𝓝 0) →
        (∀ j ν, IsType (p j) ν → ConvexOn ℝ (KA r QL) (That j ν) ∧
          ∀ A ∈ KA r QL, |Tout (n j) lam (typeM (p j) V μ ν) r A - That j ν A| ≤ κ' j) →
        ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ j ν, IsType (p j) ν →
          φ ν ≤ (Sys.mk lam (typeM (p j) V μ ν) fun _ => sepPhi (n j) u).Snr r QL (Qty V ν) +
            C * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) + κ j := by
  set b := s2V V
  have hb : 0 ≤ b := s2V_nonneg V
  set C' := (√(Cc + 10 * √k) + 1) / 2 * lam * trace QL * b
  set C := (√(Cc + 10 * √k) + 1) / 2 * lam * (trace QL + 1) * (b + 1)
  have hC'C : C' ≤ C := by
    have h1 : 0 ≤ (√(Cc + 10 * √k) + 1) / 2 * lam := by positivity
    have h2 : trace QL * b ≤ (trace QL + 1) * (b + 1) := by nlinarith [hQL.trace_nonneg]
    calc C' = (√(Cc + 10 * √k) + 1) / 2 * lam * (trace QL * b) := by simp only [C']; ring
      _ ≤ (√(Cc + 10 * √k) + 1) / 2 * lam * ((trace QL + 1) * (b + 1)) := mul_le_mul_of_nonneg_left h2 h1
      _ = C := by simp only [C]; ring
  have hCpos : 0 < C := by have := hQL.trace_nonneg; positivity
  refine ⟨C, hCpos, fun {n p} hs r hr => ?_⟩
  obtain ⟨e, he, hebd⟩ := errB_unif hα hs hCc hlam hb hQL r
  obtain ⟨τ, hτ, hτbd⟩ := TypeLim.seq hV.ne hφ hs
  have hr6 : 0 ≤ ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) := by positivity
  set ε : ℕ → ℝ := fun j => (√(p j : ℝ))⁻¹
  have hεI : ∀ j, ε j ∈ Set.Ioc (0 : ℝ) 1 := fun j => by
    have hp : (1 : ℝ) ≤ p j := by exact_mod_cast (hs.pos j).2
    refine ⟨inv_pos.2 (Real.sqrt_pos.2 (by linarith)), inv_le_one_of_one_le₀ ?_⟩
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hp
  -- the data at one type
  have key : ∀ j ν, IsType (p j) ν →
      (Sys.mk lam (typeU (p j) V μ ν) fun _ => sepPhi (n j) u).Good QL (Qty V ν) (typeSet (p j) V ν) ∧
      (∀ s : State k, SEps r QL (Qty V ν) (ε j) s →
        (Sys.mk lam (typeU (p j) V μ ν) fun _ => sepPhi (n j) u).Wbr r s ≤ Cc * trace (Qty V ν) ^ 2 *
          ((lam ^ 2 * ((n j : ℝ) / p j) * ε j * p j * trace (Qty V ν)) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ))) ∧
      errB (n j) (p j) r QL (Qty V ν) lam (ε j) (Cc * trace (Qty V ν) ^ 2 *
          ((lam ^ 2 * ((n j : ℝ) / p j) * ε j * p j * trace (Qty V ν)) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ))) ≤
        C * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) + e j ∧
      (Sys.mk lam (typeU (p j) V μ ν) fun _ => sepPhi (n j) u).FF =
        Fnu (n j) (p j) lam V μ u ν + (lam * n j)⁻¹ * log (Wty (p j) μ ν) ∧
      (Sys.mk lam (typeM (p j) V μ ν) fun _ => sepPhi (n j) u).Snr r QL (Qty V ν) =
        (Sys.mk lam (typeU (p j) V μ ν) fun _ => sepPhi (n j) u).Snr r QL (Qty V ν) -
          (lam * n j)⁻¹ * log (Wty (p j) μ ν) ∧
      ∀ A, Tout (n j) lam (typeM (p j) V μ ν) r A =
        Tout (n j) lam (typeU (p j) V μ ν) r A - (lam * n j)⁻¹ * log (Wty (p j) μ ν) := by
    intro j ν hν
    have hp := (hs.pos j).2
    have hG := typeU_good (hs.pos j).1 hp hlam hQL hu hV hν
    have hW := Wty_pos hV.pos hν
    have hKl : 0 ≤ lam * K := mul_nonneg hlam.le hu.hK
    have hQ := one_sub_Qty_psd hp hν hKl hT
    have htr0 : 0 ≤ trace (Qty V ν) := hG.hQR.trace_nonneg
    have htrb : trace (Qty V ν) ≤ b := trace_Qty_le hp hν
    have hM := typeM_eq (V := V) hV.pos hν
    have hE : errB (n j) (p j) r QL (Qty V ν) lam (ε j) (Cc * trace (Qty V ν) ^ 2 *
          ((lam ^ 2 * ((n j : ℝ) / p j) * ε j * p j * trace (Qty V ν)) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ))) ≤
        C' * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) + e j := hebd j _ htr0 htrb
    have hC6 := mul_le_mul_of_nonneg_right hC'C hr6
    refine ⟨hG, fun s hs' => hconc hG hr (hεI j) (hu.highPhi (n := n j)).conv hu.hK (hu.highPhi (n := n j)).hess hQ
      (typeU_symSet hp fun x => (hV.pos x).le) s hs',
      hE.trans (by linarith),
      FF_typeU (hs.pos j).1 hp hlam hu hV hν, ?_, fun A => ?_⟩
    · rw [hM]; exact Snr_smul hG hr hW
    · rw [hM]; exact Tout_smul hG hW A
  refine ⟨⟨fun j => e j + τ j, by simpa using he.add hτ, fun j ν hν => ?_⟩, fun That κ' hκ' hThat => ?_⟩
  · obtain ⟨hG, hWb, herr, hFF, hS, -⟩ := key j ν hν
    have h1 := thm_upper_brouwer_a hG hr (hεI j) hWb
    have h2 := abs_le.1 (hτbd j ν hν)
    simp only at h1
    linarith
  · refine ⟨fun j => e j + τ j + 2 * κ' j, by simpa using (he.add hτ).add (hκ'.const_mul 2), fun j ν hν => ?_⟩
    obtain ⟨hG, hWb, herr, hFF, hS, hTo⟩ := key j ν hν
    obtain ⟨hcv, hcl⟩ := hThat j ν hν
    set c0 := (lam * n j)⁻¹ * log (Wty (p j) μ ν)
    have hcv' : ConvexOn ℝ (KA r QL) fun A => That j ν A + c0 := hcv.add (convexOn_const c0 (convex_KA QL))
    have hcl' : ∀ A ∈ KA r QL, |Tout (n j) lam (typeU (p j) V μ ν) r A - (That j ν A + c0)| ≤ κ' j :=
      fun A hA => by
        have := hcl A hA
        rw [hTo A] at this
        rwa [show Tout (n j) lam (typeU (p j) V μ ν) r A - (That j ν A + c0) =
          Tout (n j) lam (typeU (p j) V μ ν) r A - c0 - That j ν A by ring]
    have h1 := upper_approx hG hr (hεI j) hWb hcv' hcl'
    have h2 := abs_le.1 (hτbd j ν hν)
    linarith

/-- **`thm:matrix_hj_slice` (b)**, from `thm_conc_k` and `thm_matrix_hj_slice_b_of`: `φ_λ(ν) ≥ 𝒮^ν_{n,r} − C(r+1)^{−1/6} − o(1)` for `ν ∈ 𝒫_p(Λ)`, with equality up to the
same error if the outer terms are convex on `𝒦_A` up to `o(1)`. -/
theorem thm_matrix_hj_slice_b {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) {α lam K : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) {QL : KM k} (hQL : QL.PosSemidef) {u : (Fin k → ℝ) → ℝ} (hu : HJLoss QL K u)
    (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) {φ : (Fin m → ℝ) → ℝ} (hφc : ContinuousOn φ (stdSimplex ℝ (Fin m)))
    (hφ : TypeLim α lam V μ u φ) :
    ∃ C > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ r ≥ 1,
      (∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ j ν, IsType (p j) ν →
        (Sys.mk lam (typeM (p j) V μ ν) fun _ => sepPhi (n j) u).Snr r QL (Qty V ν) -
          C * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) - κ j ≤ φ ν) ∧
      ∀ (That : ℕ → (Fin m → ℝ) → (ℕ → KM k) → ℝ) (κ' : ℕ → ℝ), Tendsto κ' atTop (𝓝 0) →
        (∀ j ν, IsType (p j) ν → ConvexOn ℝ (KA r QL) (That j ν) ∧
          ∀ A ∈ KA r QL, |Tout (n j) lam (typeM (p j) V μ ν) r A - That j ν A| ≤ κ' j) →
        ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧ ∀ j ν, IsType (p j) ν →
          φ ν ≤ (Sys.mk lam (typeM (p j) V μ ν) fun _ => sepPhi (n j) u).Snr r QL (Qty V ν) +
            C * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) + κ j := by
  obtain ⟨Cc, hCc, hconc⟩ := thm_conc_k k
  exact thm_matrix_hj_slice_b_of hCc.le (fun hG hr hε hc hK hH hpsd hsym s hs =>
    (hconc hG hr hε hc hK hH hpsd hsym s hs).1.trans (hconc hG hr hε hc hK hH hpsd hsym s hs).2) hV hα hlam hQL hu hT
    hφc hφ


end Main

end GaussianComparison.Cascade
