/-
**`lem:nuc_red` (b)** (Paper V, nuclear-norm reduction, limit form).

`E V₁/n = inf_{M ≻ 0} {½tr(M⁻¹) + n⁻¹E min_R Φ_M(XR)} + o(1)`, with `≤` at every size.

**Status: proved** (no `sorry`). The route differs from the paper's in two places:
* the net is over `S = Q_L^{1/2}(YᵀY/n)Q_L^{1/2}` (compact box, finite subcover), with `M_κ = (S+κ²)^{-1/2}`
  chosen at a nearby PSD centre; `tr √S` is only needed to be continuous up to `kκ/2`, which follows from
  `M_κ ⪯ κ⁻¹` (`near_opt`, `net_exists`);
* instead of bounding the expectation on the complement of the good event, the proof picks one `ω` in the
  intersection of the good events (`‖X‖ ≤ √α + 2`, `A(ω) ≤ E A + ηn`, `G_M(ω) ≥ E G_M − η√n` for `M` in the net),
  whose probability tends to one, and compares deterministic quantities at that `ω` (`final_alg`). Only the
  Lipschitz concentration of `V₁` and of `G_M = min_R ‖XRQ_L^{1/2}M^{1/2}‖_F`, plus `E G_M² ≤ (E G_M)² + O(1)`,
  are used; no moment bound on `‖X‖` is needed.
-/
import GaussianComparison.Cascade.Product
import GaussianComparison.Limit.CorSpectral
import GaussianComparison.Limit.RemClassQ
import GaussianComparison.Gaussian.Conc
import GaussianComparison.Static.OffShell

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace GaussianComparison.Cascade

variable {n k : ℕ}

section Frob

variable {a b c : ℕ}

lemma frob_nonneg' (A : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ frob A A := by
  rw [frob_eq_trace]; exact trace_tmul_self_nonneg A

/-- Cauchy–Schwarz for `frob`. -/
lemma abs_frob_le_nF (A B : Matrix (Fin a) (Fin b) ℝ) : |frob A B| ≤ √(frob A A) * √(frob B B) := by
  rw [← Real.sqrt_mul (frob_nonneg' A), Real.le_sqrt (abs_nonneg _) (mul_nonneg (frob_nonneg' A) (frob_nonneg' B)),
    sq_abs, frob_eq_sum_prod, frob_eq_sum_prod, frob_eq_sum_prod]
  simpa [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e : Fin a × Fin b => A e.1 e.2)
    (fun e => B e.1 e.2)

lemma sqrt_frob_add_le' (A B : Matrix (Fin a) (Fin b) ℝ) :
    √(frob (A + B) (A + B)) ≤ √(frob A A) + √(frob B B) := by
  have hA := frob_nonneg' A
  have hB := frob_nonneg' B
  have e : frob (A + B) (A + B) = frob A A + 2 * frob A B + frob B B := by
    simp only [frob, Matrix.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_left (by positivity), e]
  have h := abs_frob_le_nF A B
  nlinarith [abs_le.1 h, Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sqrt_nonneg (frob A A), Real.sqrt_nonneg (frob B B)]

lemma sqrt_frob_mul_le (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    √(frob (A * B) (A * B)) ≤ √(frob A A) * √(frob B B) := by
  rw [← Real.sqrt_mul (frob_nonneg' A)]; exact Real.sqrt_le_sqrt (frob_mul_le A B)

end Frob

/-- `φ(M,S) = ½tr M⁻¹ + ½tr(MS)`. -/
def phiMS (M S : KM k) : ℝ := 1 / 2 * trace M⁻¹ + 1 / 2 * trace (M * S)

/-- The near-optimal `M_κ = (S + κ²)^{-1/2}`: `φ(M_κ,S) ≤ tr √S + kκ/2` and `‖M_κ‖_F² ≤ k/κ²`. -/
lemma near_opt {S : KM k} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    ∃ M : KM k, M.PosDef ∧ frob M M ≤ k / κ ^ 2 ∧ phiMS M S ≤ trace (msq S) + k * κ / 2 := by
  obtain ⟨U, d, hU, hU', hd, rfl⟩ := spec_psd hS
  set e : Fin k → ℝ := fun i => (√(d i + κ ^ 2))⁻¹ with he
  have hsq : ∀ i, 0 < √(d i + κ ^ 2) := fun i => Real.sqrt_pos.2 (by nlinarith [hd i])
  have hepos : ∀ i, 0 < e i := fun i => inv_pos.2 (hsq i)
  refine ⟨U * diagonal e * Uᵀ, conj_diag_pd hU hU' hepos, ?_, ?_⟩
  · have hT : (U * diagonal e * Uᵀ)ᵀ = U * diagonal e * Uᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [frob_eq_trace, hT, conj_diag_mul hU hU', trace_conj_diag hU hU']
    have : ∀ i, (e * e) i ≤ 1 / κ ^ 2 := fun i => by
      simp only [Pi.mul_apply, he]
      rw [← mul_inv, Real.mul_self_sqrt (by nlinarith [hd i]), one_div]
      exact inv_anti₀ (by positivity) (by nlinarith [hd i])
    calc ∑ i, (e * e) i ≤ ∑ _i : Fin k, 1 / κ ^ 2 := Finset.sum_le_sum fun i _ => this i
      _ = k / κ ^ 2 := by simp [div_eq_mul_inv]
  · unfold phiMS
    rw [inv_conj_diag hU hU' (fun i => (hepos i).ne'), conj_diag_mul hU hU', trace_conj_diag hU hU',
      trace_conj_diag hU hU', msq_conj_diag hU hU' hd, trace_conj_diag hU hU']
    have key : ∀ i, 1 / 2 * (e i)⁻¹ + 1 / 2 * (e * d) i ≤ √(d i) + κ / 2 := fun i => by
      simp only [Pi.mul_apply, he, inv_inv]
      have h1 : √(d i + κ ^ 2) ≤ √(d i) + κ := by
        have := sqrt_add_le' (hd i) (sq_nonneg κ)
        rwa [Real.sqrt_sq hκ.le] at this
      have h2 : (√(d i + κ ^ 2))⁻¹ * d i ≤ √(d i) := by
        rw [inv_mul_le_iff₀ (hsq i)]
        have : √(d i) ≤ √(d i + κ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        calc d i = √(d i) * √(d i) := (Real.mul_self_sqrt (hd i)).symm
          _ ≤ √(d i + κ ^ 2) * √(d i) := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      linarith
    calc 1 / 2 * ∑ i, (e i)⁻¹ + 1 / 2 * ∑ i, (e * d) i
        = ∑ i, (1 / 2 * (e i)⁻¹ + 1 / 2 * (e * d) i) := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ i, (√(d i) + κ / 2) := Finset.sum_le_sum fun i _ => key i
      _ = ∑ i, √(d i) + k * κ / 2 := by rw [Finset.sum_add_distrib]; simp; ring

lemma frob_expand (A B : KM k) : frob (A + B) (A + B) = frob A A + 2 * frob A B + frob B B := by
  simp only [frob, Matrix.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sqrt_frob_add_le (A B : KM k) : √(frob (A + B) (A + B)) ≤ √(frob A A) + √(frob B B) := by
  have hA : 0 ≤ frob A A := by rw [frob_eq_trace]; exact trace_tmul_self_nonneg A
  have hB : 0 ≤ frob B B := by rw [frob_eq_trace]; exact trace_tmul_self_nonneg B
  rw [Real.sqrt_le_left (by positivity), frob_expand]
  have h := abs_frob_le_nF A B
  nlinarith [abs_le.1 h, Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sqrt_nonneg (frob A A), Real.sqrt_nonneg (frob B B)]

lemma frob_neg_sub (A B : KM k) : frob (A - B) (A - B) = frob (B - A) (B - A) := by
  simp only [frob, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frob_self_nonneg (A : KM k) : 0 ≤ frob A A := by rw [frob_eq_trace]; exact trace_tmul_self_nonneg A

/-- `|φ(M,S) − φ(M,S')| ≤ ½‖M‖_F‖S − S'‖_F` for symmetric `M`. -/
lemma phiMS_lip {M : KM k} (hM : M.PosDef) (S S' : KM k) :
    |phiMS M S - phiMS M S'| ≤ 1 / 2 * (√(frob M M) * √(frob (S - S') (S - S'))) := by
  have hMT : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.1.eq
  have : phiMS M S - phiMS M S' = 1 / 2 * frob M (S - S') := by
    unfold phiMS
    rw [frob_eq_trace, hMT, Matrix.mul_sub, trace_sub]; ring
  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_le_mul_of_nonneg_left (abs_frob_le_nF _ _) (by norm_num)

lemma trace_msq_le_phi {M S : KM k} (hM : M.PosDef) (hS : S.PosSemidef) : trace (msq S) ≤ phiMS M S :=
  trace_msq_le hM hS

/-- **A finite net of `M`'s** that is `(k+1)κ`-optimal for every PSD `S` with `‖S‖_F ≤ s`. -/
lemma net_exists {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    ∃ N : Finset (KM k), (1 : KM k) ∈ N ∧ (∀ M ∈ N, M.PosDef) ∧
      ∀ S : KM k, S.PosSemidef → frob S S ≤ s ^ 2 → ∃ M ∈ N, phiMS M S ≤ trace (msq S) + (k + 1) * κ := by
  set ρ : ℝ := κ ^ 2 / (2 * √(k : ℝ) + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  set U : KM k → Set (KM k) := fun S0 => {S | frob (S - S0) (S - S0) < ρ ^ 2} with hUdef
  have hUo : ∀ S0, IsOpen (U S0) := fun S0 => by
    refine isOpen_lt ?_ continuous_const
    simp only [frob, Matrix.sub_apply]
    fun_prop
  set K : Set (KM k) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-|s|) |s| with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hUo (fun S _ => Set.mem_iUnion.2 ⟨S, by
    simp only [hUdef, Set.mem_setOf_eq, sub_self]; simp [frob]; positivity⟩)
  classical
  let good : KM k → Prop := fun S0 => ∃ S1 : KM k, S1.PosSemidef ∧ S1 ∈ U S0
  let Mof : KM k → KM k := fun S1 =>
    if h : S1.PosSemidef then Classical.choose (near_opt h hκ) else 1
  have hMof : ∀ S1, S1.PosSemidef → (Mof S1).PosDef ∧ frob (Mof S1) (Mof S1) ≤ k / κ ^ 2 ∧
      phiMS (Mof S1) S1 ≤ trace (msq S1) + k * κ / 2 := fun S1 h => by
    simp only [Mof, dif_pos h]; exact Classical.choose_spec (near_opt h hκ)
  let pick : KM k → KM k := fun S0 => if h : good S0 then Mof (Classical.choose h) else 1
  refine ⟨insert 1 (t.image pick), Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro M hM
    rcases Finset.mem_insert.1 hM with rfl | hM
    · exact PosDef.one
    obtain ⟨S0, -, rfl⟩ := Finset.mem_image.1 hM
    simp only [pick]
    split_ifs with h
    · exact (hMof _ (Classical.choose_spec h).1).1
    · exact PosDef.one
  · intro S hS hSs
    have hSK : S ∈ K := by
      refine fun i _ j _ => ?_
      have : S i j ^ 2 ≤ s ^ 2 := le_trans (by
        simp only [frob]
        calc S i j ^ 2 = S i j * S i j := pow_two _
          _ ≤ ∑ a, S i a * S i a := Finset.single_le_sum (f := fun a => S i a * S i a)
                (fun a _ => mul_self_nonneg _) (Finset.mem_univ j)
          _ ≤ ∑ b, ∑ a, S b a * S b a := Finset.single_le_sum (f := fun b => ∑ a, S b a * S b a)
                (fun b _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _) (Finset.mem_univ i)) hSs
      exact abs_le_of_sq_le_sq' (by rwa [sq_abs]) (abs_nonneg s)
    obtain ⟨S0, hS0t, hSU⟩ := Set.mem_iUnion₂.1 (ht hSK)
    have hg : good S0 := ⟨S, hS, hSU⟩
    set S1 := Classical.choose hg
    obtain ⟨hS1, hS1U⟩ := Classical.choose_spec hg
    obtain ⟨hM1, hM1f, hM1φ⟩ := hMof S1 hS1
    refine ⟨Mof S1, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨S0, hS0t, by simp [pick, dif_pos hg, S1]⟩), ?_⟩
    -- distances
    have hd : √(frob (S - S1) (S - S1)) ≤ 2 * ρ := by
      have h1 := sqrt_frob_add_le (S - S0) (S0 - S1)
      rw [show S - S0 + (S0 - S1) = S - S1 by abel] at h1
      have h2 : √(frob (S - S0) (S - S0)) ≤ ρ := Real.sqrt_le_left hρ0.le |>.2 (le_of_lt hSU) |> fun h => by
        rw [show ρ = √(ρ ^ 2) from (Real.sqrt_sq hρ0.le).symm]; exact Real.sqrt_le_sqrt (le_of_lt hSU)
      have h3 : √(frob (S0 - S1) (S0 - S1)) ≤ ρ := by
        rw [frob_neg_sub, show ρ = √(ρ ^ 2) from (Real.sqrt_sq hρ0.le).symm]
        exact Real.sqrt_le_sqrt (le_of_lt hS1U)
      linarith
    have hnorm : ∀ M : KM k, frob M M ≤ k / κ ^ 2 → √(frob M M) ≤ √(k : ℝ) / κ := fun M h => by
      rw [show √(k : ℝ) / κ = √((k : ℝ) / κ ^ 2) by
        rw [Real.sqrt_div' _ (sq_nonneg κ), Real.sqrt_sq hκ.le]]
      exact Real.sqrt_le_sqrt h
    obtain ⟨MS, hMS, hMSf, hMSφ⟩ := near_opt hS hκ
    have l1 := phiMS_lip hM1 S S1
    have l2 := phiMS_lip hMS S1 S
    rw [frob_neg_sub S1 S] at l2
    have e1 := hnorm _ hM1f
    have e2 := hnorm _ hMSf
    have hT1 := trace_msq_le_phi hMS hS1
    have hsk : 0 ≤ √(k : ℝ) := Real.sqrt_nonneg _
    have hprod : ∀ M : KM k, √(frob M M) ≤ √(k : ℝ) / κ →
        1 / 2 * (√(frob M M) * √(frob (S - S1) (S - S1))) ≤ √(k : ℝ) / κ * ρ := fun M h => by
      have := mul_le_mul h hd (Real.sqrt_nonneg _) (by positivity)
      nlinarith
    have hρk : 2 * (√(k : ℝ) / κ * ρ) ≤ κ := by
      rw [hρ, div_mul_div_comm, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [hκ]
    have := hprod _ e1
    have := hprod _ e2
    nlinarith [abs_le.1 l1, abs_le.1 l2]


section Noise

variable {p : ℕ}

lemma frob_Xc_le (z : Noise n p k → ℝ) : frob (Xc z) (Xc z) ≤ (p : ℝ)⁻¹ * ∑ e, z e ^ 2 := by
  have e1 : frob (Xc z) (Xc z) = (p : ℝ)⁻¹ * ∑ q : Fin n × Fin p, z (Sum.inl q) ^ 2 := by
    rw [frob_eq_sum_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    change (√(p : ℝ))⁻¹ * z _ * ((√(p : ℝ))⁻¹ * z _) = _
    rw [show (√(p : ℝ))⁻¹ * z (Sum.inl q) * ((√(p : ℝ))⁻¹ * z (Sum.inl q)) =
      ((√(p : ℝ))⁻¹) ^ 2 * z (Sum.inl q) ^ 2 by ring, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `‖(X(ω) − X(ω'))R‖_F ≤ √C_R |ω − ω'|` when `‖R‖_F² ≤ pC_R`. -/
lemma nF_XcR_sub_le (hp : 0 < p) {CR : ℝ} {R : Mat p k} (hR : frob R R ≤ p * CR) (x y : Noise n p k → ℝ) :
    √(frob ((Xc x - Xc y) * R) ((Xc x - Xc y) * R)) ≤ √CR * √(∑ e, (x e - y e) ^ 2) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  refine (sqrt_frob_mul_le _ _).trans ?_
  rw [← Xc_sub]
  have h1 : √(frob (Xc (x - y)) (Xc (x - y))) ≤ √((p : ℝ)⁻¹) * √(∑ e, (x e - y e) ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by simpa using frob_Xc_le (x - y))
  have h2 : √(frob R R) ≤ √(p : ℝ) * √CR := by
    rw [← Real.sqrt_mul hpr.le]; exact Real.sqrt_le_sqrt hR
  calc √(frob (Xc (x - y)) (Xc (x - y))) * √(frob R R)
      ≤ (√((p : ℝ)⁻¹) * √(∑ e, (x e - y e) ^ 2)) * (√(p : ℝ) * √CR) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = √CR * √(∑ e, (x e - y e) ^ 2) := by
        rw [Real.sqrt_inv]
        field_simp

end Noise

section Pointwise

variable {p : ℕ}

/-- `S(Y) = Q_L^{1/2}(YᵀY/n)Q_L^{1/2}`. -/
def Sof (n : ℕ) (QL : KM k) (Y : Mat n k) : KM k := msq QL * ((n : ℝ)⁻¹ • (Yᵀ * Y)) * msq QL

lemma Sof_psd (QL : KM k) (Y : Mat n k) : (Sof n QL Y).PosSemidef := by
  have hQT : (msq QL)ᵀ = msq QL := msq_symm QL
  have e : Sof n QL Y = (n : ℝ)⁻¹ • ((Y * msq QL)ᵀ * (Y * msq QL)) := by
    rw [Sof, transpose_mul, hQT]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [e]
  have := posSemidef_conjTranspose_mul_self (Y * msq QL)
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact this.smul (by positivity)

lemma sepPhi_trace (QL M : KM k) (Y : Mat n k) :
    sepPhi n (quadU (HM QL M)) Y = 1 / 2 * trace (M * (msq QL * (Yᵀ * Y) * msq QL)) := by
  have e : sepPhi n (quadU (HM QL M)) Y = 1 / 2 * trace (HM QL M * (Yᵀ * Y)) := by
    set H := HM QL M
    have hi : ∀ i, Y i ⬝ᵥ (H *ᵥ Y i) = (Y * H * Yᵀ) i i := by
      intro i
      simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have h2 : trace (Y * H * Yᵀ) = trace (H * (Yᵀ * Y)) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [sepPhi, quadU, hi, ← mul_sum]
    rw [← h2]; rfl
  rw [e, HM]
  rw [show msq QL * M * msq QL * (Yᵀ * Y) = msq QL * (M * msq QL * (Yᵀ * Y)) by
      simp only [Matrix.mul_assoc], trace_mul_comm,
    show M * msq QL * (Yᵀ * Y) * msq QL = M * (msq QL * (Yᵀ * Y) * msq QL) by simp only [Matrix.mul_assoc]]

/-- `Φ_M(Y) = ½‖Y Q_L^{1/2} M^{1/2}‖_F²`. -/
lemma sepPhi_frob (QL : KM k) {M : KM k} (hM : M.PosSemidef) (Y : Mat n k) :
    sepPhi n (quadU (HM QL M)) Y = 1 / 2 * frob (Y * (msq QL * msq M)) (Y * (msq QL * msq M)) := by
  rw [sepPhi_trace, frob_eq_trace, transpose_mul, transpose_mul, msq_symm, msq_symm]
  congr 1
  rw [show msq M * msq QL * Yᵀ * (Y * (msq QL * msq M)) = msq M * (msq QL * (Yᵀ * Y) * msq QL * msq M) by
      simp only [Matrix.mul_assoc], trace_mul_comm (msq M), Matrix.mul_assoc _ (msq M), msq_mul_self hM,
      trace_mul_comm]

lemma phiMS_Sof (QL : KM k) (M : KM k) (Y : Mat n k) :
    phiMS M (Sof n QL Y) = 1 / 2 * trace M⁻¹ + (n : ℝ)⁻¹ * sepPhi n (quadU (HM QL M)) Y := by
  rw [phiMS, sepPhi_HM, Sof]

lemma Zc_eq (L : Mat n k) (R : Mat p k) (ω : Noise n p k → ℝ) : Zc L R ω = trace (Lᵀ * (Xc ω * R)) := by
  simp only [Zc, Xc, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]

/-- The inner maximum: `max_{L ∈ 𝕊_L(Q_L)} tr(LᵀY) = n tr √S(Y)`. -/
lemma supSet_shell (hn : 0 < n) (hnk : k ≤ n) {QL : KM k} (hQL : QL.PosDef) (R : Mat p k)
    (ω : Noise n p k → ℝ) :
    supSet (shell n QL) (fun L R => Zc L R ω + (fun _ _ => (0 : ℝ)) L R) R =
      n * trace (msq (Sof n QL (Xc ω * R))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨⟨L0, hL0, h0⟩, hub⟩ := (lem_nuc_red_a hn hnk hQL (Xc ω * R)).1
  refine IsGreatest.csSup_eq ⟨⟨L0, hL0, ?_⟩, ?_⟩
  · simp only [Zc_eq, add_zero]
    rw [← Sof] at h0
    rw [← h0, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
  · rintro _ ⟨L, hL, rfl⟩
    have := hub ⟨L, hL, rfl⟩
    simp only [Zc_eq, add_zero]
    rw [← Sof] at this
    exact (inv_mul_le_iff₀ hn').1 this

lemma supSet_nonneg (hn : 0 < n) (hnk : k ≤ n) {QL : KM k} (hQL : QL.PosDef) (R : Mat p k)
    (ω : Noise n p k → ℝ) :
    0 ≤ supSet (shell n QL) (fun L R => Zc L R ω + (fun _ _ => (0 : ℝ)) L R) R := by
  rw [supSet_shell hn hnk hQL]
  have hS := Sof_psd (n := n) QL (Xc ω * R)
  have : 0 ≤ trace (msq (Sof n QL (Xc ω * R))) := by
    have h := trace_msq_le_phi (M := 1) PosDef.one hS
    have hpsd : (msq (Sof n QL (Xc ω * R))).PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef]; exact CFC.sqrt_nonneg _
    exact hpsd.trace_nonneg
  positivity

/-- `G_M(ω) = min_{R ∈ I_R} ‖X(ω) R Q_L^{1/2} M^{1/2}‖_F`. -/
def Gm (SR : Set (Mat p k)) (QL M : KM k) (ω : Noise n p k → ℝ) : ℝ :=
  sInf ((fun R => √(frob (Xc ω * R * (msq QL * msq M)) (Xc ω * R * (msq QL * msq M)))) '' SR)

lemma groundV_eq {SR : Set (Mat p k)} (hc : IsCompact SR) (hne : SR.Nonempty) (QL : KM k) {M : KM k}
    (hM : M.PosSemidef) (ω : Noise n p k → ℝ) :
    groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω = 1 / 2 * Gm SR QL M ω ^ 2 := by
  set h := msq QL * msq M
  set f : Mat p k → ℝ := fun R => √(frob (Xc ω * R * h) (Xc ω * R * h)) with hf
  have hfc : Continuous f := by
    refine Real.continuous_sqrt.comp ?_
    simp only [frob]
    fun_prop
  obtain ⟨R0, hR0, hmin⟩ := hc.exists_isMinOn hne hfc.continuousOn
  have hG : Gm SR QL M ω = f R0 := IsLeast.csInf_eq ⟨⟨R0, hR0, rfl⟩, by
    rintro _ ⟨R, hR, rfl⟩; exact hmin hR⟩
  rw [hG]
  refine IsLeast.csInf_eq ⟨⟨R0, hR0, ?_⟩, ?_⟩
  · simp only [sepPhi_frob QL hM, Matrix.mul_assoc, f, h]
    rw [Real.sq_sqrt (frob_nonneg' _)]
  · rintro _ ⟨R, hR, rfl⟩
    simp only
    rw [sepPhi_frob QL hM, show Xc ω * R * (msq QL * msq M) = Xc ω * (R * (msq QL * msq M)) from Matrix.mul_assoc _ _ _]
    have h1 := hmin hR
    simp only [f, h] at h1
    have h2 : f R0 ^ 2 ≤ frob (Xc ω * R * h) (Xc ω * R * h) := by
      rw [← Real.sq_sqrt (frob_nonneg' (Xc ω * R * h))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    simp only [h, Matrix.mul_assoc] at h2
    linarith

end Pointwise

section Lip

variable {p : ℕ}

/-- `A(ω) = min_{R ∈ I_R} max_{L ∈ 𝕊_L(Q_L)} tr(LᵀX(ω)R)` (the integrand of `EV1` with `f = 0`). -/
def Aof (n : ℕ) (QL : KM k) (SR : Set (Mat p k)) (ω : Noise n p k → ℝ) : ℝ :=
  mmSet (shell n QL) SR (fun L R => Zc L R ω + (fun _ _ => (0 : ℝ)) L R)

lemma shell_nonempty (hn : 0 < n) (hnk : k ≤ n) {QL : KM k} (hQL : QL.PosDef) : (shell n QL : Set (Mat n k)).Nonempty := by
  obtain ⟨⟨L0, hL0, -⟩, -⟩ := (lem_nuc_red_a hn hnk hQL (0 : Mat n k)).1
  exact ⟨L0, hL0⟩

lemma frob_shell {QL : KM k} {L : Mat n k} (hL : L ∈ shell n QL) : frob L L = n * trace QL := by
  rw [frob_eq_trace, show Lᵀ * L = (n : ℝ) • QL from hL, trace_smul, smul_eq_mul]

lemma Aof_lip (hp : 0 < p) (hn : 0 < n) (hnk : k ≤ n) {QL : KM k} (hQL : QL.PosDef) {SR : Set (Mat p k)}
    (hne : SR.Nonempty) {CR : ℝ} (hbd : ∀ R ∈ SR, frob R R ≤ p * CR) (x y : Noise n p k → ℝ) :
    |Aof n QL SR x - Aof n QL SR y| ≤ √(n * trace QL) * √CR * √(∑ e, (x e - y e) ^ 2) := by
  have hCR : 0 ≤ CR := by
    obtain ⟨R, hR⟩ := hne
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp
    have := (frob_nonneg' R).trans (hbd R hR)
    exact nonneg_of_mul_nonneg_right (by linarith) hpr
  have key : ∀ L ∈ shell n QL, ∀ R ∈ SR, ∀ x y : Noise n p k → ℝ,
      |(Zc L R x + 0) - (Zc L R y + 0)| ≤ √(n * trace QL) * √CR * √(∑ e, (x e - y e) ^ 2) := by
    intro L hL R hR x y
    rw [add_zero, add_zero, Zc_eq, Zc_eq, ← trace_sub, ← Matrix.mul_sub, ← Matrix.sub_mul, ← frob_eq_trace]
    refine (abs_frob_le_nF _ _).trans ?_
    rw [frob_shell hL, mul_assoc]
    exact mul_le_mul_of_nonneg_left (nF_XcR_sub_le hp (hbd R hR) x y) (Real.sqrt_nonneg _)
  have hB : ∀ ω : Noise n p k → ℝ, ∃ M, ∀ L ∈ shell n QL, ∀ R ∈ SR, |Zc L R ω + (fun _ _ => (0 : ℝ)) L R| ≤ M :=
    fun ω => ⟨√(n * trace QL) * √CR * √(∑ e, (ω e - 0) ^ 2), fun L hL R hR => by
      have := key L hL R hR ω 0
      have h0 : Zc L R (0 : Noise n p k → ℝ) = 0 := by
        have : Xc (0 : Noise n p k → ℝ) = 0 := by ext i j; simp [Xc, Xof]
        rw [Zc_eq, this]; simp
      simpa [h0] using this⟩
  exact mmSet_euclid_lip (shell_nonempty hn hnk hQL) hne hB
    (fun L hL R hR x y => by simpa using key L hL R hR x y) x y

lemma Gm_eq_mmSet (SR : Set (Mat p k)) (QL M : KM k) (ω : Noise n p k → ℝ) :
    Gm SR QL M ω = mmSet (Set.univ : Set Unit) SR
      (fun _ R => √(frob (Xc ω * R * (msq QL * msq M)) (Xc ω * R * (msq QL * msq M)))) := by
  simp only [Gm, mmSet]
  congr 1
  refine Set.image_congr fun R _ => ?_
  simp [supSet]

lemma Gm_lip (hp : 0 < p) {SR : Set (Mat p k)} (hne : SR.Nonempty) {CR : ℝ} (hbd : ∀ R ∈ SR, frob R R ≤ p * CR)
    (QL M : KM k) (x y : Noise n p k → ℝ) :
    |Gm SR QL M x - Gm SR QL M y| ≤
      √CR * √(frob (msq QL * msq M) (msq QL * msq M)) * √(∑ e, (x e - y e) ^ 2) := by
  set h := msq QL * msq M
  have key : ∀ R ∈ SR, ∀ x y : Noise n p k → ℝ,
      |√(frob (Xc x * R * h) (Xc x * R * h)) - √(frob (Xc y * R * h) (Xc y * R * h))| ≤
        √CR * √(frob h h) * √(∑ e, (x e - y e) ^ 2) := by
    intro R hR x y
    have hd : √(frob ((Xc x - Xc y) * R * h) ((Xc x - Xc y) * R * h)) ≤
        √CR * √(frob h h) * √(∑ e, (x e - y e) ^ 2) := by
      refine (sqrt_frob_mul_le _ _).trans ?_
      have := nF_XcR_sub_le hp (hbd R hR) x y
      calc _ ≤ √CR * √(∑ e, (x e - y e) ^ 2) * √(frob h h) :=
            mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        _ = _ := by ring
    have t1 := sqrt_frob_add_le' ((Xc x - Xc y) * R * h) (Xc y * R * h)
    have t2 := sqrt_frob_add_le' ((Xc y - Xc x) * R * h) (Xc x * R * h)
    rw [show (Xc x - Xc y) * R * h + Xc y * R * h = Xc x * R * h by
      simp only [Matrix.sub_mul]; abel] at t1
    rw [show (Xc y - Xc x) * R * h + Xc x * R * h = Xc y * R * h by
      simp only [Matrix.sub_mul]; abel] at t2
    have e : frob ((Xc y - Xc x) * R * h) ((Xc y - Xc x) * R * h) =
        frob ((Xc x - Xc y) * R * h) ((Xc x - Xc y) * R * h) := by
      rw [show Xc y - Xc x = -(Xc x - Xc y) by abel, Matrix.neg_mul, Matrix.neg_mul]
      simp only [frob, Matrix.neg_apply, neg_mul_neg]
    rw [e] at t2
    rw [abs_le]; constructor <;> linarith
  have hB : ∀ ω : Noise n p k → ℝ, ∃ C, ∀ u ∈ (Set.univ : Set Unit), ∀ R ∈ SR,
      |√(frob (Xc ω * R * h) (Xc ω * R * h))| ≤ C :=
    fun ω => ⟨√CR * √(frob h h) * √(∑ e, (ω e - 0) ^ 2), fun _ _ R hR => by
      have := key R hR ω 0
      have h0 : Xc (0 : Noise n p k → ℝ) = 0 := by ext i j; simp [Xc, Xof]
      simpa [h0, frob] using this⟩
  rw [Gm_eq_mmSet, Gm_eq_mmSet]
  exact mmSet_euclid_lip (Set.univ_nonempty) hne hB (fun _ _ R hR x y => key R hR x y) x y

end Lip

section Conc

open ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma conc_pack {F : (ι → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K) (hF : ∀ x y, |F x - F y| ≤ K * √(∑ i, (x i - y i) ^ 2)) :
    Integrable F (gaussV 1) ∧ Integrable (fun x => F x ^ 2) (gaussV 1) ∧
      ∫ x, F x ^ 2 ∂(gaussV 1) ≤ (∫ x, F x ∂(gaussV 1)) ^ 2 + 4 * K ^ 2 * exp (1 / 2) ∧
      ∀ u ≥ 0, (gaussV (E := ι) 1).real {x | u ≤ F x - ∫ y, F y ∂(gaussV 1)} ≤ exp (-u ^ 2 / (2 * K ^ 2)) ∧
        (gaussV (E := ι) 1).real {x | F x - ∫ y, F y ∂(gaussV 1) ≤ -u} ≤ exp (-u ^ 2 / (2 * K ^ 2)) := by
  obtain ⟨-, hI, ht⟩ := GaussianComparison.Gauss.gaussian_conc_tail_gaussV hK hF
  obtain ⟨hI2, hv⟩ := GaussianComparison.Gauss.gaussian_var_le_gaussV hK hF
  set c := ∫ y, F y ∂(gaussV (E := ι) 1)
  have e : (fun x => F x ^ 2) = fun x => (F x - c) ^ 2 + (2 * c * F x - c ^ 2) := by
    funext x; ring
  have hI' : Integrable (fun x => 2 * c * F x - c ^ 2) (gaussV (E := ι) 1) :=
    (hI.const_mul _).sub (integrable_const _)
  refine ⟨hI, ?_, ?_, ht⟩
  · rw [e]; exact hI2.add hI'
  · rw [e, integral_add hI2 hI', integral_sub (hI.const_mul _) (integrable_const _), integral_const_mul,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hc : ∫ a, F a ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = c := rfl
    rw [hc]
    nlinarith [hv]

end Conc

section Fixed

variable {p : ℕ}

lemma sepPhi_nonneg (QL : KM k) {M : KM k} (hM : M.PosSemidef) (Y : Mat n k) :
    0 ≤ sepPhi n (quadU (HM QL M)) Y := by
  rw [sepPhi_frob QL hM]; have := frob_nonneg' (Y * (msq QL * msq M)); positivity

lemma groundV_le (QL : KM k) {M : KM k} (hM : M.PosSemidef) {SR : Set (Mat p k)} {R : Mat p k} (hR : R ∈ SR)
    (ω : Noise n p k → ℝ) :
    groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω ≤ sepPhi n (quadU (HM QL M)) (Xc ω * R) :=
  csInf_le ⟨0, by rintro _ ⟨R', -, rfl⟩; exact sepPhi_nonneg QL hM _⟩ ⟨R, hR, rfl⟩

lemma Aof_le_supSet (hn : 0 < n) (hnk : k ≤ n) {QL : KM k} (hQL : QL.PosDef) {SR : Set (Mat p k)} {R : Mat p k}
    (hR : R ∈ SR) (ω : Noise n p k → ℝ) :
    Aof n QL SR ω ≤ n * trace (msq (Sof n QL (Xc ω * R))) := by
  rw [← supSet_shell hn hnk hQL R ω]
  exact csInf_le ⟨0, by rintro _ ⟨R', -, rfl⟩; exact supSet_nonneg hn hnk hQL R' ω⟩ ⟨R, hR, rfl⟩

/-- Pointwise upper bound: `A(ω) ≤ (n/2) tr M⁻¹ + min_R Φ_M(XR)`. -/
lemma Aof_le (hn : 0 < n) (hnk : k ≤ n) {QL : KM k} (hQL : QL.PosDef) {SR : Set (Mat p k)} (hne : SR.Nonempty)
    {M : KM k} (hM : M.PosDef) (ω : Noise n p k → ℝ) :
    Aof n QL SR ω ≤ n * (1 / 2 * trace M⁻¹) + groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : Aof n QL SR ω - n * (1 / 2 * trace M⁻¹) ≤ groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨R, hR, rfl⟩
    have h1 := Aof_le_supSet hn hnk hQL hR ω
    have h2 := trace_msq_le_phi hM (Sof_psd (n := n) QL (Xc ω * R))
    rw [phiMS_Sof] at h2
    have h3 : (n : ℝ) * ((n : ℝ)⁻¹ * sepPhi n (quadU (HM QL M)) (Xc ω * R)) =
        sepPhi n (quadU (HM QL M)) (Xc ω * R) := by field_simp
    nlinarith
  linarith

lemma CR_nonneg (hp : 0 < p) {SR : Set (Mat p k)} (hne : SR.Nonempty) {CR : ℝ}
    (hbd : ∀ R ∈ SR, frob R R ≤ p * CR) : 0 ≤ CR := by
  obtain ⟨R, hR⟩ := hne
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have := (frob_nonneg' R).trans (hbd R hR)
  exact nonneg_of_mul_nonneg_right (by linarith) hpr

lemma integral_groundV (hc : IsCompact SR) (hne : SR.Nonempty) (QL : KM k) {M : KM k} (hM : M.PosSemidef) :
    ∫ ω, groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω ∂gam n p k =
      1 / 2 * ∫ ω, Gm SR QL M ω ^ 2 ∂gam n p k := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => groundV_eq hc hne QL hM ω)

/-- **`lem:nuc_red`(b), first half**: `E V₁/n ≤ ½tr M⁻¹ + n⁻¹ E min_R Φ_M(XR)` at every size. -/
lemma nuc_upper (hp : 0 < p) (hn : 0 < n) (hnk : k ≤ n) {QL : KM k} (hQL : QL.PosDef) {SR : Set (Mat p k)}
    (hc : IsCompact SR) (hne : SR.Nonempty) {CR : ℝ} (hbd : ∀ R ∈ SR, frob R R ≤ p * CR) {M : KM k}
    (hM : M.PosDef) : EVsh n p QL SR ≤ nucVal n p QL SR M := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hIA, -⟩ := conc_pack (F := Aof n QL SR) (K := √(n * trace QL) * √CR) (by positivity)
    (Aof_lip hp hn hnk hQL hne hbd)
  obtain ⟨-, hIG2, -⟩ := conc_pack (F := Gm (n := n) SR QL M)
    (K := √CR * √(frob (msq QL * msq M) (msq QL * msq M))) (by positivity) (Gm_lip hp hne hbd QL M)
  have hIg : Integrable (fun ω => groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω) (gam n p k) := by
    refine (hIG2.const_mul (1 / 2)).congr (Eventually.of_forall fun ω => ?_)
    exact (groundV_eq hc hne QL hM.posSemidef ω).symm
  have hmono : ∫ ω, Aof n QL SR ω ∂gam n p k ≤
      ∫ ω, (n * (1 / 2 * trace M⁻¹) + groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω) ∂gam n p k :=
    integral_mono hIA ((integrable_const _).add hIg) fun ω => Aof_le hn hnk hQL hne hM ω
  rw [integral_add (integrable_const _) hIg, integral_const] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  show (∫ ω, Aof n QL SR ω ∂gam n p k) / n ≤ _
  unfold nucVal
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith

end Fixed

section Lower

variable {p : ℕ}

lemma frob_smul' {a b : ℕ} (c : ℝ) (B : Matrix (Fin a) (Fin b) ℝ) : frob (c • B) (c • B) = c ^ 2 * frob B B := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frob_transpose' {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℝ) : frob Bᵀ Bᵀ = frob B B := by
  simp only [frob, transpose_apply]; exact Finset.sum_comm

/-- On `‖X‖ ≤ C`: `‖S(XR)‖_F ≤ ‖Q_L^{1/2}‖_F² · n⁻¹ C² p C_R`. -/
lemma frob_Sof_le (hn : 0 < n) {QL : KM k} {CR C : ℝ} (hC : 0 ≤ C) {R : Mat p k} (hR : frob R R ≤ p * CR)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : Limit.opn X ≤ C) :
    frob (Sof n QL (X * R)) (Sof n QL (X * R)) ≤
      (frob (msq QL) (msq QL) * ((n : ℝ)⁻¹ * (C ^ 2 * (p * CR)))) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Y := X * R
  have hY : frob Y Y ≤ C ^ 2 * (p * CR) := by
    refine (frob_opn_mul X R).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (opn_nonneg X) hX 2) hR (frob_nonneg' R) (sq_nonneg C)
  have h1 : √(frob (Yᵀ * Y) (Yᵀ * Y)) ≤ frob Y Y := by
    refine (sqrt_frob_mul_le _ _).trans ?_
    rw [frob_transpose', Real.mul_self_sqrt (frob_nonneg' Y)]
  have h2 : √(frob (Sof n QL Y) (Sof n QL Y)) ≤
      √(frob (msq QL) (msq QL)) * ((n : ℝ)⁻¹ * frob Y Y) * √(frob (msq QL) (msq QL)) := by
    unfold Sof
    refine (sqrt_frob_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ((sqrt_frob_mul_le _ _).trans ?_) (Real.sqrt_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [frob_smul', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : √(frob (Sof n QL Y) (Sof n QL Y)) ≤ frob (msq QL) (msq QL) * ((n : ℝ)⁻¹ * (C ^ 2 * (p * CR))) := by
    refine h2.trans ?_
    calc √(frob (msq QL) (msq QL)) * ((n : ℝ)⁻¹ * frob Y Y) * √(frob (msq QL) (msq QL))
        = (√(frob (msq QL) (msq QL)) * √(frob (msq QL) (msq QL))) * ((n : ℝ)⁻¹ * frob Y Y) := by ring
      _ = frob (msq QL) (msq QL) * ((n : ℝ)⁻¹ * frob Y Y) := by rw [Real.mul_self_sqrt (frob_nonneg' _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY (by positivity)) (frob_nonneg' _)
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rwa [Real.sq_sqrt (frob_nonneg' _)] at h4

/-- **Deterministic lower bound**: if every `S(XR)` lies in the net's range, some `M` in the net has
`½ tr M⁻¹ + n⁻¹ min_R Φ_M(XR) ≤ A/n + δ`. -/
lemma det_lower (hn : 0 < n) (hnk : k ≤ n) {QL : KM k} (hQL : QL.PosDef) {SR : Set (Mat p k)} (hne : SR.Nonempty)
    {N : Finset (KM k)} (h1N : (1 : KM k) ∈ N) (hNpd : ∀ M ∈ N, M.PosDef) {s δ : ℝ}
    (hnet : ∀ S : KM k, S.PosSemidef → frob S S ≤ s ^ 2 → ∃ M ∈ N, phiMS M S ≤ trace (msq S) + δ)
    (ω : Noise n p k → ℝ) (hS : ∀ R ∈ SR, frob (Sof n QL (Xc ω * R)) (Sof n QL (Xc ω * R)) ≤ s ^ 2) :
    ∃ M ∈ N, 1 / 2 * trace M⁻¹ + (n : ℝ)⁻¹ * groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω ≤
      Aof n QL SR ω / n + δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set F : KM k → ℝ := fun M => 1 / 2 * trace M⁻¹ + (n : ℝ)⁻¹ * groundV SR (fun _ => sepPhi n (quadU (HM QL M))) ω
  obtain ⟨M0, hM0, hmin⟩ := N.exists_min_image F ⟨1, h1N⟩
  refine ⟨M0, hM0, ?_⟩
  have : (n : ℝ) * (F M0 - δ) ≤ Aof n QL SR ω := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨R, hR, rfl⟩
    rw [supSet_shell hn hnk hQL R ω]
    obtain ⟨M, hM, hφ⟩ := hnet _ (Sof_psd QL _) (hS R hR)
    rw [phiMS_Sof] at hφ
    have hg := groundV_le QL (hNpd M hM).posSemidef hR ω
    have hFM : F M ≤ 1 / 2 * trace M⁻¹ + (n : ℝ)⁻¹ * sepPhi n (quadU (HM QL M)) (Xc ω * R) := by
      simp only [F]
      have := mul_le_mul_of_nonneg_left hg (inv_nonneg.2 hn'.le)
      linarith
    have := hmin M hM
    exact mul_le_mul_of_nonneg_left (by linarith) hn'.le
  show F M0 ≤ _
  have h := div_le_div_of_nonneg_right this hn'.le
  rw [mul_div_cancel_left₀ _ hn'.ne'] at h
  linarith

/-- The scalar algebra of the last step. -/
lemma final_alg {t A a n η κ G g D V I : ℝ} (hn : 0 < n) (h1 : t + 1 / 2 * G ^ 2 / n ≤ A / n + κ)
    (h2 : A ≤ a + η * n) (h3 : g - η * √n ≤ G) (hG : 0 ≤ G) (hg : 0 ≤ g) (h5 : G ≤ D * √n)
    (h6 : I ≤ g ^ 2 + V) (hη : 0 ≤ η) :
    t + 1 / 2 * I / n ≤ a / n + η + κ + (D + η) * η + V / (2 * n) := by
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have hsn : √n * √n = n := Real.mul_self_sqrt hn.le
  have hgD : g ≤ (D + η) * √n := by nlinarith
  have hg2 : g ^ 2 ≤ G ^ 2 + 2 * g * (η * √n) := by
    rcases le_or_gt (η * √n) g with h | h
    · have h0 : 0 ≤ g - η * √n := by linarith
      have := mul_le_mul h3 h3 h0 hG
      have h8 := sq_nonneg (η * √n)
      linarith [show (g - η * √n) * (g - η * √n) = g ^ 2 - 2 * g * (η * √n) + (η * √n) ^ 2 by ring,
        show G * G = G ^ 2 by ring]
    · nlinarith [mul_nonneg hη hs.le]
  have hg3 : g ^ 2 ≤ G ^ 2 + 2 * ((D + η) * η) * n := by
    have : 2 * g * (η * √n) ≤ 2 * ((D + η) * √n) * (η * √n) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hη hs.le)
    nlinarith
  have hA : A / n ≤ a / n + η := by
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']; linarith
  have e1 : 1 / 2 * I / n ≤ 1 / 2 * G ^ 2 / n + (D + η) * η + V / (2 * n) := by
    have h7 : 1 / 2 * I / n ≤ 1 / 2 * (G ^ 2 + 2 * ((D + η) * η) * n + V) / n :=
      div_le_div_of_nonneg_right (by nlinarith) hn.le
    have e : 1 / 2 * (G ^ 2 + 2 * ((D + η) * η) * n + V) / n = 1 / 2 * G ^ 2 / n + (D + η) * η + V / (2 * n) := by
      field_simp
    linarith
  linarith

end Lower

lemma exists_good {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (B1 B2 : Set Ω)
    (N : Finset ι) (B3 : ι → Set Ω) (h : μ.real B1 + μ.real B2 + ∑ M ∈ N, μ.real (B3 M) < 1) :
    ∃ ω, ω ∉ B1 ∧ ω ∉ B2 ∧ ∀ M ∈ N, ω ∉ B3 M := by
  by_contra hc
  simp only [not_exists, not_and, not_forall, not_not] at hc
  have hsub : (Set.univ : Set Ω) ⊆ B1 ∪ B2 ∪ ⋃ M ∈ N, B3 M := by
    intro ω _
    by_cases h1 : ω ∈ B1
    · exact Or.inl (Or.inl h1)
    by_cases h2 : ω ∈ B2
    · exact Or.inl (Or.inr h2)
    obtain ⟨M, hM, h3⟩ := hc ω h1 h2
    exact Or.inr (Set.mem_iUnion₂.2 ⟨M, hM, h3⟩)
  have := measureReal_mono (μ := μ) hsub
  rw [probReal_univ] at this
  have h12 := measureReal_union_le (μ := μ) (B1 ∪ B2) (⋃ M ∈ N, B3 M)
  have h1 := measureReal_union_le (μ := μ) B1 B2
  have h3 := measureReal_biUnion_finset_le (μ := μ) N B3
  linarith

set_option maxHeartbeats 2000000 in
/-- The finite net of `lem:nuc_red` (b): for every `ε > 0` there is a finite set `N` of positive definite `M`, independent
of `j`, such that eventually `min_{M ∈ N} nucVal_j(M) ≤ E V₁/n + ε`. This is what lets the limit in `n` pass inside the
infimum over `M` (`cor:matrix_gramshell`). -/
theorem nuc_net {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) (hnk : ∀ j, k ≤ n j) {QL : KM k}
    (hQL : QL.PosDef) {CR : ℝ} {SR : ∀ j, Set (Mat (p j) k)} (hc : ∀ j, IsCompact (SR j)) (hne : ∀ j, (SR j).Nonempty)
    (hbd : ∀ j, ∀ R ∈ SR j, frob R R ≤ p j * CR) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (KM k), (∀ M ∈ N, M.PosDef) ∧ ∀ᶠ j in atTop,
      ∃ M ∈ N, nucVal (n j) (p j) QL (SR j) M ≤ EVsh (n j) (p j) QL (SR j) + ε := by
  have hCR : 0 ≤ CR := CR_nonneg (hs.pos 0).2 (hne 0) (hbd 0)
  set C : ℝ := √α + 2 with hCdef
  have hC : 0 ≤ C := by positivity
  set QQ := frob (msq QL) (msq QL)
  have hQQ : 0 ≤ QQ := frob_nonneg' _
  set s : ℝ := QQ * (2 / α * (C ^ 2 * CR)) with hsdef
  have hs0 : 0 ≤ s := by positivity
  set κ : ℝ := ε / (4 * (k + 1)) with hκdef
  have hκ : 0 < κ := by positivity
  obtain ⟨N, h1N, hNpd, hnet⟩ := net_exists (k := k) hκ s
  refine ⟨N, hNpd, ?_⟩
  have hδ : ((k : ℝ) + 1) * κ = ε / 4 := by rw [hκdef]; field_simp
  set hm : KM k → KM k := fun M => msq QL * msq M with hhm
  set KG : KM k → ℝ := fun M => √CR * √(frob (hm M) (hm M)) + 1 with hKG
  have hKG0 : ∀ M, 0 < KG M := fun M => by positivity
  set V : KM k → ℝ := fun M => 4 * KG M ^ 2 * exp (1 / 2) with hV
  set D : KM k → ℝ := fun M => C * √(CR * (2 / α)) * √(frob (hm M) (hm M)) with hD
  set Dsum := ∑ M ∈ N, D M
  set Vsum := ∑ M ∈ N, V M
  have hD0 : ∀ M, 0 ≤ D M := fun M => by positivity
  have hV0 : ∀ M, 0 ≤ V M := fun M => by positivity
  have hDsum0 : 0 ≤ Dsum := Finset.sum_nonneg fun M _ => hD0 M
  set η : ℝ := min 1 (ε / (4 * (Dsum + 2))) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε / (4 * (Dsum + 2)) := min_le_right _ _
  set cA : ℝ := √(trace QL) * √CR + 1 with hcA
  have hcA0 : 0 < cA := by positivity
  have hnR := tendsto_n_atTop hα hs
  have hexp : ∀ c : ℝ, 0 < c → Tendsto (fun j => exp (-(η ^ 2 / (2 * c ^ 2)) * n j)) atTop (𝓝 0) := fun c hc =>
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by
      have : 0 < η ^ 2 / (2 * c ^ 2) := by positivity
      linarith) hnR)
  have ev1 : ∀ᶠ j in atTop, (p j : ℝ) ≤ 2 / α * n j := by
    have : ∀ᶠ j in atTop, α / 2 < (n j : ℝ) / p j := hs.ratio.eventually (lt_mem_nhds (by linarith))
    filter_upwards [this] with j hj
    have hp : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
    rw [lt_div_iff₀ hp] at hj
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
  have ev2 : ∀ᶠ j in atTop, (gam (n j) (p j) k).real (Xc ⁻¹' badOp (n j) (p j) C) < 1 / 3 := by
    have h := opn_tail_Xlaw hα hs
    unfold ProbTo0 at h
    have h' : Tendsto (fun j => (gam (n j) (p j) k).real (Xc ⁻¹' badOp (n j) (p j) C)) atTop (𝓝 0) := by
      refine h.congr fun j => ?_
      show (Xlaw (n j) (p j)).real (badOp (n j) (p j) C) = _
      rw [← map_Xc_gam (k := k), map_measureReal_apply continuous_Xc.measurable (measurableSet_badOp _ _ _)]
    exact h'.eventually (gt_mem_nhds (by norm_num))
  have ev3 : ∀ᶠ j in atTop, exp (-(η ^ 2 / (2 * cA ^ 2)) * n j) < 1 / 3 :=
    (hexp cA hcA0).eventually (gt_mem_nhds (by norm_num))
  have ev4 : ∀ᶠ j in atTop, ∑ M ∈ N, exp (-(η ^ 2 / (2 * KG M ^ 2)) * n j) < 1 / 3 := by
    have : Tendsto (fun j => ∑ M ∈ N, exp (-(η ^ 2 / (2 * KG M ^ 2)) * n j)) atTop (𝓝 0) := by
      have := tendsto_finsetSum N fun M _ => hexp (KG M) (hKG0 M)
      simpa using this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have ev5 : ∀ᶠ j in atTop, Vsum / (2 * n j) ≤ ε / 4 := by
    have : Tendsto (fun j => Vsum / (2 * n j)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos hnR)
    exact (this.eventually (ge_mem_nhds (by positivity)))
  filter_upwards [ev1, ev2, ev3, ev4, ev5] with j e1 e2 e3 e4 e5
  have hp : 0 < p j := (hs.pos j).2
  have hn : 0 < n j := (hs.pos j).1
  have hpR : (0 : ℝ) < p j := by exact_mod_cast hp
  have hnR' : (0 : ℝ) < n j := by exact_mod_cast hn
  have hsn : 0 < √(n j : ℝ) := Real.sqrt_pos.2 hnR'
  set A := Aof (n j) QL (SR j) with hAdef
  set a := ∫ ω, A ω ∂gam (n j) (p j) k with hadef
  have htrQ : 0 ≤ trace QL := hQL.posSemidef.trace_nonneg
  have lipA : ∀ x y : Noise (n j) (p j) k → ℝ, |A x - A y| ≤ √(n j : ℝ) * cA * √(∑ e, (x e - y e) ^ 2) := by
    intro x y
    refine (Aof_lip hp hn (hnk j) hQL (hne j) (hbd j) x y).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_mul (Nat.cast_nonneg _), hcA, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨-, -, -, htA⟩ := conc_pack (F := A) (K := √(n j : ℝ) * cA) (by positivity) lipA
  have lipG : ∀ M, ∀ x y : Noise (n j) (p j) k → ℝ,
      |Gm (SR j) QL M x - Gm (SR j) QL M y| ≤ KG M * √(∑ e, (x e - y e) ^ 2) := fun M x y =>
    (Gm_lip hp (hne j) (hbd j) QL M x y).trans
      (mul_le_mul_of_nonneg_right (by simp only [hKG, hhm]; linarith) (Real.sqrt_nonneg _))
  have cG := fun M => conc_pack (F := Gm (n := n j) (SR j) QL M) (K := KG M) (hKG0 M).le (lipG M)
  set g : KM k → ℝ := fun M => ∫ ω, Gm (SR j) QL M ω ∂gam (n j) (p j) k with hg
  set B1 : Set (Noise (n j) (p j) k → ℝ) := Xc ⁻¹' badOp (n j) (p j) C
  set B2 : Set (Noise (n j) (p j) k → ℝ) := {x | η * n j ≤ A x - a}
  set B3 : KM k → Set (Noise (n j) (p j) k → ℝ) := fun M => {x | Gm (SR j) QL M x - g M ≤ -(η * √(n j : ℝ))}
  have hP2 : (gam (n j) (p j) k).real B2 ≤ exp (-(η ^ 2 / (2 * cA ^ 2)) * n j) := by
    refine ((htA (η * n j) (by positivity)).1).trans_eq ?_
    congr 1
    field_simp
    rw [Real.sq_sqrt hnR'.le]
  have hP3 : ∀ M, (gam (n j) (p j) k).real (B3 M) ≤ exp (-(η ^ 2 / (2 * KG M ^ 2)) * n j) := by
    intro M
    refine (((cG M).2.2.2 (η * √(n j : ℝ)) (by positivity)).2).trans_eq ?_
    congr 1
    have := (hKG0 M).ne'
    field_simp
    rw [Real.sq_sqrt hnR'.le]
  have hsum : (gam (n j) (p j) k).real B1 + (gam (n j) (p j) k).real B2 +
      ∑ M ∈ N, (gam (n j) (p j) k).real (B3 M) < 1 := by
    have := Finset.sum_le_sum fun M (_ : M ∈ N) => hP3 M
    linarith
  obtain ⟨ω, hω1, hω2, hω3⟩ := exists_good (gam (n j) (p j) k) B1 B2 N B3 hsum
  have hop : Limit.opn (Xc ω) ≤ C := opn_le_of_not_bad hC hω1
  have hS : ∀ R ∈ SR j, frob (Sof (n j) QL (Xc ω * R)) (Sof (n j) QL (Xc ω * R)) ≤ s ^ 2 := by
    intro R hR
    refine (frob_Sof_le hn hC (hbd j R hR) hop).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    refine mul_le_mul_of_nonneg_left ?_ hQQ
    have : (n j : ℝ)⁻¹ * (p j) ≤ 2 / α := by
      rw [inv_mul_le_iff₀ hnR']; linarith
    calc (n j : ℝ)⁻¹ * (C ^ 2 * (p j * CR)) = ((n j : ℝ)⁻¹ * p j) * (C ^ 2 * CR) := by ring
      _ ≤ 2 / α * (C ^ 2 * CR) := mul_le_mul_of_nonneg_right this (by positivity)
  obtain ⟨M', hM'N, hM'⟩ := det_lower hn (hnk j) hQL (hne j) h1N hNpd hnet ω hS
  have hM'pd := hNpd M' hM'N
  rw [groundV_eq (hc j) (hne j) QL hM'pd.posSemidef ω] at hM'
  -- the bound `G ≤ D √n`
  have hG0 : ∀ M (ω' : Noise (n j) (p j) k → ℝ), 0 ≤ Gm (SR j) QL M ω' := fun M ω' =>
    Real.sInf_nonneg (by rintro _ ⟨R, -, rfl⟩; exact Real.sqrt_nonneg _)
  have h5 : Gm (SR j) QL M' ω ≤ D M' * √(n j : ℝ) := by
    obtain ⟨R0, hR0⟩ := hne j
    have h1 : Gm (SR j) QL M' ω ≤ √(frob (Xc ω * R0 * hm M') (Xc ω * R0 * hm M')) :=
      csInf_le ⟨0, by rintro _ ⟨R, -, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨R0, hR0, rfl⟩
    have h2 := sqrt_frob_mul_le (Xc ω * R0) (hm M')
    have h3 : frob (Xc ω * R0) (Xc ω * R0) ≤ C ^ 2 * (CR * (2 / α)) * n j := by
      refine (frob_opn_mul _ _).trans ?_
      have := mul_le_mul (pow_le_pow_left₀ (opn_nonneg _) hop 2) (hbd j R0 hR0) (frob_nonneg' _) (sq_nonneg C)
      refine this.trans ?_
      have : (p j : ℝ) * CR ≤ CR * (2 / α) * n j := by nlinarith
      nlinarith [sq_nonneg C]
    have h4 : √(frob (Xc ω * R0) (Xc ω * R0)) ≤ C * √(CR * (2 / α)) * √(n j : ℝ) := by
      rw [show C * √(CR * (2 / α)) * √(n j : ℝ) = √(C ^ 2 * (CR * (2 / α)) * n j) by
        rw [Real.sqrt_mul (by positivity : 0 ≤ C ^ 2 * (CR * (2 / α))) (n j : ℝ), Real.sqrt_mul (sq_nonneg C),
          Real.sqrt_sq hC]]
      exact Real.sqrt_le_sqrt h3
    calc Gm (SR j) QL M' ω ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ C * √(CR * (2 / α)) * √(n j : ℝ) * √(frob (hm M') (hm M')) :=
        mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
      _ = D M' * √(n j : ℝ) := by simp only [hD]; ring
  have hfin := final_alg (t := 1 / 2 * trace M'⁻¹) (A := A ω) (a := a) (η := η) (κ := ((k : ℝ) + 1) * κ)
    (G := Gm (SR j) QL M' ω) (g := g M') (D := D M') (V := V M')
    (I := ∫ ω, Gm (SR j) QL M' ω ^ 2 ∂gam (n j) (p j) k) hnR'
    (by have : (n j : ℝ)⁻¹ * (1 / 2 * Gm (SR j) QL M' ω ^ 2) = 1 / 2 * Gm (SR j) QL M' ω ^ 2 / n j := by ring
        linarith)
    (by simp only [B2, Set.mem_setOf_eq, not_le] at hω2; linarith)
    (by have := hω3 M' hM'N; simp only [B3, Set.mem_setOf_eq, not_le] at this; linarith)
    (hG0 M' ω) (integral_nonneg fun ω => hG0 M' ω) h5 ((cG M').2.2.1) hη0.le
  have hnuc : nucVal (n j) (p j) QL (SR j) M' = 1 / 2 * trace M'⁻¹ +
      1 / 2 * (∫ ω, Gm (SR j) QL M' ω ^ 2 ∂gam (n j) (p j) k) / n j := by
    unfold nucVal; rw [integral_groundV (hc j) (hne j) QL hM'pd.posSemidef]
  have hE : EVsh (n j) (p j) QL (SR j) = a / n j := rfl
  have hDle : D M' ≤ Dsum := Finset.single_le_sum (fun M _ => hD0 M) hM'N
  have hVle : V M' ≤ Vsum := Finset.single_le_sum (fun M _ => hV0 M) hM'N
  have hV2 : V M' / (2 * n j) ≤ Vsum / (2 * n j) := div_le_div_of_nonneg_right hVle (by positivity)
  have hηD : η + (D M' + η) * η ≤ ε / 4 := by
    have : (D M' + η) * η ≤ (Dsum + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη0.le
    have h2 : (Dsum + 2) * η ≤ ε / 4 :=
      calc (Dsum + 2) * η ≤ (Dsum + 2) * (ε / (4 * (Dsum + 2))) :=
            mul_le_mul_of_nonneg_left hη2 (by positivity)
        _ = ε / 4 := by field_simp
    nlinarith
  refine ⟨M', hM'N, ?_⟩
  rw [hnuc, hE]
  linarith

set_option maxHeartbeats 2000000 in
theorem lem_nuc_red_b {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) (hnk : ∀ j, k ≤ n j) {QL : KM k}
    (hQL : QL.PosDef) {CR : ℝ} {SR : ∀ j, Set (Mat (p j) k)} (hc : ∀ j, IsCompact (SR j)) (hne : ∀ j, (SR j).Nonempty)
    (hbd : ∀ j, ∀ R ∈ SR j, frob R R ≤ p j * CR) :
    (∀ j, ∀ M : KM k, M.PosDef →
      EVsh (n j) (p j) QL (SR j) ≤ nucVal (n j) (p j) QL (SR j) M) ∧
    Tendsto (fun j => EVsh (n j) (p j) QL (SR j) -
      sInf (nucVal (n j) (p j) QL (SR j) '' {M | M.PosDef})) atTop (𝓝 0) := by
  have part1 : ∀ j, ∀ M : KM k, M.PosDef → EVsh (n j) (p j) QL (SR j) ≤ nucVal (n j) (p j) QL (SR j) M :=
    fun j M hM => nuc_upper (hs.pos j).2 (hs.pos j).1 (hnk j) hQL (hc j) (hne j) (hbd j) hM
  refine ⟨part1, ?_⟩
  have hCR : 0 ≤ CR := CR_nonneg (hs.pos 0).2 (hne 0) (hbd 0)
  have hnv0 : ∀ j, ∀ M : KM k, M.PosDef → 0 ≤ nucVal (n j) (p j) QL (SR j) M := by
    intro j M hM
    unfold nucVal
    have h1 : 0 ≤ trace M⁻¹ := hM.inv.posSemidef.trace_nonneg
    have h2 : 0 ≤ ∫ ω, groundV (SR j) (fun _ => sepPhi (n j) (quadU (HM QL M))) ω ∂gam (n j) (p j) k :=
      integral_nonneg fun ω => le_csInf ((hne j).image _)
        (by rintro _ ⟨R, -, rfl⟩; exact sepPhi_nonneg QL hM.posSemidef _)
    positivity
  have hbdd : ∀ j, BddBelow (nucVal (n j) (p j) QL (SR j) '' {M | M.PosDef}) :=
    fun j => ⟨0, by rintro _ ⟨M, hM, rfl⟩; exact hnv0 j M hM⟩
  have hEI : ∀ j, EVsh (n j) (p j) QL (SR j) ≤ sInf (nucVal (n j) (p j) QL (SR j) '' {M | M.PosDef}) :=
    fun j => le_csInf ⟨_, 1, PosDef.one, rfl⟩ (by rintro _ ⟨M, hM, rfl⟩; exact part1 j M hM)
  suffices key : ∀ ε > 0, ∀ᶠ j in atTop,
      sInf (nucVal (n j) (p j) QL (SR j) '' {M | M.PosDef}) ≤ EVsh (n j) (p j) QL (SR j) + ε by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun j => by linarith [hEI j]⟩
    filter_upwards [key (-a / 2) (by linarith)] with j hj
    linarith
  intro ε hε
  obtain ⟨N, hNpd, hev⟩ := nuc_net hα hs hnk hQL hc hne hbd hε
  filter_upwards [hev] with j ⟨M, hMN, hM⟩
  exact (csInf_le (hbdd j) ⟨M, hNpd M hMN, rfl⟩).trans hM

end GaussianComparison.Cascade
