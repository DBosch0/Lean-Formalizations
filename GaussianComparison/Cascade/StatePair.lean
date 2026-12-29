/-
Paper V: averages over two replicas at a state `(t, a, b)` (tools for `sec:interp`; no claim of the paper).

The exponent `S.H s ω R` and the gradient are only controlled for `R` in the outer set `I_R`. `Sys.Hn`, `Rn`, `Sys.Gn`
are the exponent, `R` and `∇Φ_R(Y)` set to zero off `I_R`. This changes no average (`Sys.Good.lev_n`), and `HOK`, `OB`
hold for them. The file also has some matrix inequalities for the Frobenius inner product. Everything here is proved.
-/
import GaussianComparison.Cascade.RecPair
import GaussianComparison.Cascade.Setting

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### Matrix inequalities -/

lemma KM.symm_apply {A : KM k} (h : A.PosSemidef) (i j : Fin k) : A i j = A j i := by
  simpa using (h.isHermitian.apply i j).symm

lemma frob_psd_nonneg {A B : KM k} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ frob A B := by
  have h1 : ∀ {A : KM k}, A.PosSemidef → (CFC.sqrt A)ᵀ * CFC.sqrt A = A := fun {A} hA => by
    have h2 : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
      have := (CFC.sqrt_nonneg A).posSemidef.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [h2]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [← h1 hA, ← h1 hB, frob_gram_gram]
  exact frob_self_nonneg _

lemma MonoT.psd {a : ℕ → KM k} (h : MonoT r a) : ∀ l ≤ r, (a l).PosSemidef
  | 0, _ => h.zero
  | l + 1, hl => by simpa using (h.psd l (by omega)).add (h.step l hl)

/-- If `−Q ⪯ M ⪯ Q` then `‖M‖_F ≤ tr Q`. -/
lemma frob_le_trace {M Q : KM k} (h1 : (Q - M).PosSemidef) (h2 : (Q + M).PosSemidef) :
    frob M M ≤ trace Q ^ 2 := by
  classical
  have hM : M.IsHermitian := by
    have h := (h2.isHermitian.sub h1.isHermitian)
    have e : (Q + M) - (Q - M) = (2 : ℝ) • M := by rw [two_smul]; abel
    rw [e] at h
    have h3 := h.smul (k := (2⁻¹ : ℝ)) (IsSelfAdjoint.all _)
    rwa [smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul] at h3
  set U : Matrix (Fin k) (Fin k) ℝ := (hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU' : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hD : Uᵀ * M * U = diagonal hM.eigenvalues := by
    have h3 : M = U * diagonal hM.eigenvalues * Uᵀ := by
      have := hM.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
    calc Uᵀ * M * U = Uᵀ * (U * diagonal hM.eigenvalues * Uᵀ) * U := by rw [← h3]
      _ = (Uᵀ * U) * diagonal hM.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hpsd : ∀ {A : KM k}, A.PosSemidef → ∀ i, 0 ≤ (Uᵀ * A * U) i i := fun {A} hA i => by
    have := (hA.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hb : ∀ i, |hM.eigenvalues i| ≤ (Uᵀ * Q * U) i i := fun i => by
    have e : hM.eigenvalues i = (Uᵀ * M * U) i i := by rw [hD]; simp
    have a1 := hpsd h1 i
    have a2 := hpsd h2 i
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply] at a1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply] at a2
    rw [e]; exact _root_.abs_le.2 ⟨by linarith, by linarith⟩
  have ht : ∑ i, (Uᵀ * Q * U) i i = trace Q := by
    change trace (Uᵀ * Q * U) = _
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have hf : frob M M = ∑ i, hM.eigenvalues i ^ 2 := by
    have e : trace ((Uᵀ * M * U) * (Uᵀ * M * U)) = trace (M * M) := by
      calc trace ((Uᵀ * M * U) * (Uᵀ * M * U)) = trace (Uᵀ * M * (U * Uᵀ) * M * U) := by simp only [Matrix.mul_assoc]
        _ = trace (Uᵀ * (M * M * U)) := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = trace (M * M * (U * Uᵀ)) := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU', Matrix.mul_one]
    have hMt : Mᵀ = M := by
      have := hM; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [frob_eq_trace, hMt, ← e, hD, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
  rw [hf, ← ht]
  calc ∑ i, hM.eigenvalues i ^ 2 = ∑ i, |hM.eigenvalues i| ^ 2 := by simp only [sq_abs]
    _ ≤ (∑ i, |hM.eigenvalues i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_le_sum fun i _ => hb i) 2

/-- `‖AᵀB‖_F ≤ c q` if `AᵀA ⪯ cQ`, `BᵀB ⪯ cQ`, `tr Q ≤ q`, in normalised form. -/
lemma frob_cg_le {m : ℕ} {c q : ℝ} (hc : 0 < c) {A B : Mat m k} (hA : frob A A ≤ c * q) (hB : frob B B ≤ c * q) :
    frob (cg c A B) (cg c A B) ≤ q ^ 2 := by
  have h1 : frob (Aᵀ * B) (Aᵀ * B) ≤ frob A A * frob B B := by
    have := frob_mul_transpose_le Aᵀ Bᵀ
    rwa [Matrix.transpose_transpose, frob_transpose, frob_transpose] at this
  have h0 : 0 ≤ c * q := (frob_self_nonneg A).trans hA
  rw [cg, frob_smul_left, frob_smul_right]
  have h2 := h1.trans (mul_le_mul hA hB (frob_self_nonneg _) h0)
  have hci : 0 ≤ c⁻¹ := (inv_pos.2 hc).le
  calc c⁻¹ * (c⁻¹ * frob (Aᵀ * B) (Aᵀ * B)) ≤ c⁻¹ * (c⁻¹ * (c * q * (c * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hci) hci
    _ = q ^ 2 := by field_simp

lemma frob_le_of_gram {m : ℕ} {c : ℝ} {A : Mat m k} {Q : KM k} (h : (c • Q - Aᵀ * A).PosSemidef) :
    frob A A ≤ c * trace Q := by
  have := h.trace_nonneg
  rw [trace_sub, trace_smul, smul_eq_mul, ← frob_eq_trace] at this
  linarith

/-! ### Exponent and observables set to zero off the outer set -/

open Classical in
/-- `S.H s ω R` for `R ∈ I_R`, `0` elsewhere. -/
def Sys.Hn (S : Sys n p k) (SR : Set (Mat p k)) (s : State k) (ω : Branch (Noise n p k → ℝ) r) (R : Mat p k) : ℝ :=
  if R ∈ SR then S.H s ω R else 0

open Classical in
/-- `R` for `R ∈ I_R`, `0` elsewhere. -/
def Rn (SR : Set (Mat p k)) (x : Rep n p k r) : Mat p k := if x.2 ∈ SR then x.2 else 0

open Classical in
/-- `∇Φ_R(Y)` for `R ∈ I_R`, `0` elsewhere. -/
def Sys.Gn (S : Sys n p k) (SR : Set (Mat p k)) (s : State k) (x : Rep n p k r) : Mat n k :=
  if x.2 ∈ SR then S.gr s x else 0

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma Sys.Good.HnOK_of (h : S.Good QL QR SR) {s : State k} {K C : ℝ} (hK : 0 ≤ K)
    (hL : ∀ R ∈ SR, LipB (r := r) K fun ω => S.H s ω R) (hC : ∀ R ∈ SR, |S.Φ R 0| ≤ C) :
    HOK (r := r) (S.Hn SR s) K (|S.lam * C|) where
  hK := hK
  meas := by
    have hm : MeasurableSet {x : Rep n p k r | x.2 ∈ SR} := h.outer.cpt.isClosed.measurableSet.preimage measurable_snd
    exact Measurable.ite hm (measurable_H h.land.meas s) measurable_const
  lip R := by
    by_cases hR : R ∈ SR
    · simpa only [Sys.Hn, hR, ite_true] using hL R hR
    · intro ω ω'
      simp only [Sys.Hn, hR, ite_false, zero_add]
      exact mul_nonneg hK (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  bd0 R := by
    by_cases hR : R ∈ SR
    · simp only [Sys.Hn, hR, ite_true, H_zero]
      rw [abs_mul, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hC R hR).trans (le_abs_self _)) (abs_nonneg _)
    · simp only [Sys.Hn, hR, ite_false, abs_zero]; exact abs_nonneg _

lemma Sys.Good.HnOK (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K C, HOK (r := r) (S.Hn SR s) K C := by
  obtain ⟨K, hK, hL⟩ := h.H_lip (r := r) hs
  obtain ⟨C, hC⟩ := h.land.bdd0
  exact ⟨K, _, h.HnOK_of hK hL hC⟩

lemma measurable_mat {m l : ℕ} {X : Type*} [MeasurableSpace X] {f : X → Mat m l}
    (hf : ∀ i j, Measurable fun x => f x i j) : Measurable f :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hf i j

lemma Sys.Good.Rn_OB (h : S.Good QL QR SR) :
    ∃ C, ∀ i j, OB C fun x : Rep n p k r => Rn SR x i j := by
  obtain ⟨C, hC0, hC⟩ := h.outer.bdd
  have hm : MeasurableSet {x : Rep n p k r | x.2 ∈ SR} := h.outer.cpt.isClosed.measurableSet.preimage measurable_snd
  have hR : Measurable fun x : Rep n p k r => Rn SR x := Measurable.ite hm measurable_snd measurable_const
  refine ⟨C, fun i j => ⟨(measurable_pi_apply j).comp ((measurable_pi_apply i).comp hR), fun x => ?_⟩⟩
  by_cases hx : x.2 ∈ SR
  · simp only [Rn, hx, ite_true]
    exact (Matrix.norm_apply_le_norm x.2 (i := i) (j := j)).trans (hC _ hx)
  · simp only [Rn, hx, ite_false, Matrix.zero_apply, abs_zero]; exact hC0

/-- The gradient is a limit of difference quotients, so its truncation is measurable. -/
lemma Sys.Good.measurable_ind_deriv (h : S.Good QL QR SR) (s : State k) {f : Rep n p k r → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {q : ℕ → Rep n p k r → ℝ} (hq : ∀ N, Measurable (q N)) (hql : ∀ x : Rep n p k r, x.2 ∈ SR →
      Tendsto (fun N => q N x) atTop (𝓝 (f x))) (hb : ∀ x : Rep n p k r, x.2 ∈ SR → |f x| ≤ C) (g : Rep n p k r → ℝ)
    (hg : ∀ x, x.2 ∈ SR → g x = f x) (hg0 : ∀ x, x.2 ∉ SR → g x = 0) : OB C g := by
  classical
  have hm : MeasurableSet {x : Rep n p k r | x.2 ∈ SR} := h.outer.cpt.isClosed.measurableSet.preimage measurable_snd
  constructor
  · refine measurable_of_tendsto_metrizable (f := fun N x => if x.2 ∈ SR then q N x else 0)
      (fun N => Measurable.ite hm (hq N) measurable_const) (tendsto_pi_nhds.2 fun x => ?_)
    by_cases hx : x.2 ∈ SR
    · simpa only [hx, ite_true, hg x hx] using hql x hx
    · simp only [hx, ite_false, hg0 x hx]; exact tendsto_const_nhds
  · intro x
    by_cases hx : x.2 ∈ SR
    · rw [hg x hx]; exact hb x hx
    · rw [hg0 x hx, abs_zero]; exact hC

lemma Sys.Good.Gn_OB (h : S.Good QL QR SR) :
    ∃ C, ∀ (s : State k) i j, OB C fun x : Rep n p k r => S.Gn SR s x i j := by
  obtain ⟨C, hC⟩ := h.land.bdd
  refine ⟨max C 0, fun s i j => ?_⟩
  have hY := measurable_Yst (n := n) (p := p) (r := r) s
  refine h.measurable_ind_deriv s (f := fun x => S.gr s x i j) (le_max_right _ _)
    (q := fun N x => ((N : ℝ) + 1) *
      (S.Φ x.2 (Yst s x.1 x.2 + ((N : ℝ) + 1)⁻¹ • Matrix.single i j 1) - S.Φ x.2 (Yst s x.1 x.2)))
    (fun N => ?_) (fun x hx => ?_) (fun x hx => ?_) _ (fun x hx => ?_) (fun x hx => ?_)
  · have h1 : Measurable fun x : Rep n p k r => S.Φ x.2 (Yst s x.1 x.2) := h.land.meas.comp (measurable_snd.prodMk hY)
    have h2 : Measurable fun x : Rep n p k r =>
        S.Φ x.2 (Yst s x.1 x.2 + ((N : ℝ) + 1)⁻¹ • Matrix.single i j 1) :=
      h.land.meas.comp (measurable_snd.prodMk (hY.add_const _))
    exact (h2.sub h1).const_mul _
  · have hd := ((h.land.smooth x.2 hx).differentiable (by norm_num) (Yst s x.1 x.2)).hasFDerivAt
    have hN : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact hd.lim (Matrix.single i j 1) (c := fun N : ℕ => (N : ℝ) + 1) (tendsto_norm_atTop_atTop.comp hN)
  · have hE : ‖(Matrix.single i j 1 : Mat n k)‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).2 fun a' i' => by
      rw [Matrix.single_apply]; split_ifs <;> simp
    have h1 := (hC x.2 hx (Yst s x.1 x.2)).1
    rw [norm_iteratedFDeriv_one] at h1
    have h2 := (fderiv ℝ (S.Φ x.2) (Yst s x.1 x.2)).le_opNorm (Matrix.single i j 1)
    rw [Real.norm_eq_abs] at h2
    refine h2.trans ?_
    calc _ ≤ max C 0 * 1 := mul_le_mul (h1.trans (le_max_left _ _)) hE (norm_nonneg _) (le_max_right _ _)
      _ = _ := mul_one _
  · simp only [Sys.Gn, hx, ite_true]
  · simp only [Sys.Gn, hx, ite_false, Matrix.zero_apply]

lemma Sys.Good.Hn_ae (h : S.Good QL QR SR) (s : State k) :
    ∀ᵐ R ∂S.π₀, ∀ ω : Branch (Noise n p k → ℝ) r, S.H s ω R = S.Hn SR s ω R :=
  h.outer.ae_mem.mono fun R hR ω => by simp only [Sys.Hn, hR, ite_true]

/-- Averages at a state are unchanged by the truncation. -/
lemma Sys.Good.lev_n (h : S.Good QL QR SR) (s : State k) (l : ℕ) {F F' : Rep n p k r → Rep n p k r → ℝ}
    (hF : ∀ x y, x.2 ∈ SR → y.2 ∈ SR → F x y = F' x y) :
    S.lev r s l F = Cascade.lev (mkL n p k) S.π₀ (S.Hn SR s) l F' :=
  lev_congr (h.Hn_ae s) h.outer.ae_mem hF l

lemma Sys.Good.condPair_n (h : S.Good QL QR SR) (s : State k) (l : ℕ) {F F' : Rep n p k r → Rep n p k r → ℝ}
    (hF : ∀ x y, x.2 ∈ SR → y.2 ∈ SR → F x y = F' x y) :
    condPair (mkL n p k) S.π₀ (S.H s) l F = condPair (mkL n p k) S.π₀ (S.Hn SR s) l F' :=
  condPair_congr (h.Hn_ae s) h.outer.ae_mem hF l

/-- `Γ_R¹²`, truncated. -/
def GRn (SR : Set (Mat p k)) (x y : Rep n p k r) : KM k := cg (p : ℝ) (Rn SR x) (Rn SR y)

/-- `Γ_L¹²`, truncated. -/
def Sys.GLn (S : Sys n p k) (SR : Set (Mat p k)) (s : State k) (x y : Rep n p k r) : KM k :=
  cg (n : ℝ) (S.Gn SR s x) (S.Gn SR s y)

lemma GRn_eq {x y : Rep n p k r} (hx : x.2 ∈ SR) (hy : y.2 ∈ SR) : ovRR x y = GRn SR x y := by
  simp only [ovRR, GRn, Rn, hx, hy, ite_true]

lemma Sys.GLn_eq (s : State k) {x y : Rep n p k r} (hx : x.2 ∈ SR) (hy : y.2 ∈ SR) :
    S.ovLL s x y = S.GLn SR s x y := by
  simp only [Sys.ovLL, Sys.GLn, Sys.Gn, hx, hy, ite_true]

lemma cg_PB {X : Type*} [MeasurableSpace X] {m : ℕ} (c : ℝ) {f : X → Mat m k} {C : ℝ}
    (hf : ∀ i j, OB C fun x => f x i j) (i j : Fin k) :
    PB (|c⁻¹| * ∑ _a : Fin m, C * C) fun x y => cg c (f x) (f y) i j := by
  simp only [cg_apply]
  exact (PB.sum univ fun a _ => (hf a i).pair (hf a j)).const_mul _

lemma Sys.Good.GRn_PB (h : S.Good QL QR SR) :
    ∃ C, ∀ i j, PB C fun x y : Rep n p k r => GRn SR x y i j := by
  obtain ⟨C, hC⟩ := h.Rn_OB (r := r)
  exact ⟨_, fun i j => cg_PB (p : ℝ) hC i j⟩

lemma Sys.Good.GLn_PB (h : S.Good QL QR SR) :
    ∃ C, ∀ (s : State k) i j, PB C fun x y : Rep n p k r => S.GLn SR s x y i j := by
  obtain ⟨C, hC⟩ := h.Gn_OB (r := r)
  exact ⟨_, fun s i j => cg_PB (n : ℝ) (hC s) i j⟩

lemma Sys.Good.rho_n (h : S.Good QL QR SR) (s : State k) (l : ℕ) (i j : Fin k) :
    S.rho r s l i j = Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR s) l fun x y => GRn SR x y i j :=
  h.lev_n s l fun x y hx hy => by rw [GRn_eq hx hy]

lemma Sys.Good.ell_n (h : S.Good QL QR SR) (s : State k) (l : ℕ) (i j : Fin k) :
    S.ell r s l i j = Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR s) l fun x y => S.GLn SR s x y i j :=
  h.lev_n s l fun x y hx hy => by rw [S.GLn_eq s hx hy]

lemma Sys.Good.rho_eq (h : S.Good QL QR SR) (s : State k) (l : ℕ) :
    S.rho r s l = Matrix.of fun i j => Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR s) l fun x y => GRn SR x y i j := by
  ext i j; exact h.rho_n s l i j

lemma Sys.Good.ell_eq (h : S.Good QL QR SR) (s : State k) (l : ℕ) :
    S.ell r s l = Matrix.of fun i j => Cascade.lev (r := r) (mkL n p k) S.π₀ (S.Hn SR s) l fun x y =>
      S.GLn SR s x y i j := by
  ext i j; exact h.ell_n s l i j

lemma Sys.Good.trQR (h : S.Good QL QR SR) : 0 ≤ trace QR := h.hQR.trace_nonneg
lemma Sys.Good.trQL (h : S.Good QL QR SR) : 0 ≤ trace QL := h.hQL.trace_nonneg

lemma Sys.Good.frob_Rn (h : S.Good QL QR SR) (x : Rep n p k r) : frob (Rn SR x) (Rn SR x) ≤ p * trace QR := by
  by_cases hx : x.2 ∈ SR
  · simp only [Rn, hx, ite_true]
    rw [frob_eq_trace, show x.2ᵀ * x.2 = (p : ℝ) • QR from h.outer.shell _ hx, trace_smul, smul_eq_mul]
  · simp only [Rn, hx, ite_false]
    have : frob (0 : Mat p k) 0 = 0 := by simp [frob]
    rw [this]; exact mul_nonneg (Nat.cast_nonneg _) h.trQR

lemma Sys.Good.frob_Gn (h : S.Good QL QR SR) (s : State k) (x : Rep n p k r) :
    frob (S.Gn SR s x) (S.Gn SR s x) ≤ n * trace QL := by
  by_cases hx : x.2 ∈ SR
  · simp only [Sys.Gn, hx, ite_true]
    exact frob_le_of_gram (h.land.grad _ hx _)
  · simp only [Sys.Gn, hx, ite_false]
    have : frob (0 : Mat n k) 0 = 0 := by simp [frob]
    rw [this]; exact mul_nonneg (Nat.cast_nonneg _) h.trQL

lemma Sys.Good.frob_GLn (h : S.Good QL QR SR) (s : State k) (x y : Rep n p k r) :
    frob (S.GLn SR s x y) (S.GLn SR s x y) ≤ trace QL ^ 2 :=
  frob_cg_le (by exact_mod_cast h.hn) (h.frob_Gn s x) (h.frob_Gn s y)

lemma Sys.Good.frob_GRn (h : S.Good QL QR SR) (x y : Rep n p k r) :
    frob (GRn SR x y) (GRn SR x y) ≤ trace QR ^ 2 :=
  frob_cg_le (by exact_mod_cast h.hp) (h.frob_Rn x) (h.frob_Rn y)

/-! ### Bilinear averages -/

section Bilin

variable {M T : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace T] {P : ℕ → Measure M} {H : Branch M r → T → ℝ} {K C₀ : ℝ} {π₀ : Measure T} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {l : ℕ} (hl : l ≤ r)

lemma PB.frob {X : Type*} [MeasurableSpace X] {C D : ℝ} {F G : X → X → KM k} (hF : ∀ i j, PB C fun x y => F x y i j)
    (hG : ∀ i j, PB D fun x y => G x y i j) : PB (∑ _i : Fin k, ∑ _j : Fin k, C * D) fun x y => frob (F x y) (G x y) :=
  PB.sum univ fun i _ => PB.sum univ fun j _ => (hF i j).mul (hG i j)

lemma PB.sub_const {X : Type*} [MeasurableSpace X] {C : ℝ} {F : X → X → ℝ} (hF : PB C F) (c : ℝ) :
    PB (C + |(-c)|) fun x y => F x y - c := by
  simpa only [sub_eq_add_neg] using hF.add (PB.const (-c))

include h hP hπ₀ hl in
/-- `E⟨⟨F, A⟩⟩_l = ⟨E⟨F⟩_l, A⟩`. -/
lemma HOK.lev_frob_const {C : ℝ} {F : Branch M r × T → Branch M r × T → KM k} (hF : ∀ i j, PB C fun x y => F x y i j)
    (A : KM k) : lev P π₀ H l (fun x y => frob (F x y) A) =
      frob (Matrix.of fun i j => lev P π₀ H l fun x y => F x y i j) A := by
  have h1 : ∀ i j, PB (C * |A i j|) fun x y => F x y i j * A i j := fun i j => (hF i j).mul (PB.const _)
  have h2 : ∀ i j, lev P π₀ H l (fun x y => F x y i j * A i j) = lev P π₀ H l (fun x y => F x y i j) * A i j :=
    fun i j => by
      simp only [mul_comm _ (A i j)]
      exact h.lev_const_mul hP hπ₀ hl (hF i j) _
  simp only [Static.frob, Matrix.of_apply]
  rw [h.lev_sum hP hπ₀ hl univ fun i _ => PB.sum univ fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.lev_sum hP hπ₀ hl univ fun j _ => h1 i j]
  exact Finset.sum_congr rfl fun j _ => h2 i j

include h hP hπ₀ hl in
/-- `E⟨⟨F − A, G − B⟩⟩_l = E⟨⟨F, G⟩⟩_l − ⟨E⟨F⟩_l, B⟩ − ⟨A, E⟨G⟩_l⟩ + ⟨A, B⟩`. -/
lemma HOK.lev_frob_expand {C D : ℝ} {F G : Branch M r × T → Branch M r × T → KM k}
    (hF : ∀ i j, PB C fun x y => F x y i j) (hG : ∀ i j, PB D fun x y => G x y i j) (A B : KM k) :
    lev P π₀ H l (fun x y => frob (F x y - A) (G x y - B)) =
      lev P π₀ H l (fun x y => frob (F x y) (G x y)) - frob (Matrix.of fun i j => lev P π₀ H l fun x y => F x y i j) B -
        frob A (Matrix.of fun i j => lev P π₀ H l fun x y => G x y i j) + frob A B := by
  have h1 := PB.frob hF hG
  have h2 := PB.frob hF (G := fun _ _ => B) (D := ∑ i, ∑ j, |B i j|) fun i j => ⟨measurable_const, fun _ _ =>
    (Finset.single_le_sum (f := fun j => |B i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |B i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ i))⟩
  have h3 := PB.frob hG (G := fun _ _ => A) (D := ∑ i, ∑ j, |A i j|) fun i j => ⟨measurable_const, fun _ _ =>
    (Finset.single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |A i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ i))⟩
  have e : ∀ x y, frob (F x y - A) (G x y - B) =
      ((frob (F x y) (G x y) + (-1) * frob (F x y) B) + (-1) * frob (G x y) A) + frob A B := fun x y => by
    rw [frob_sub_left, frob_sub_right, frob_sub_right, frob_comm A (G x y)]; ring
  simp only [e]
  rw [h.lev_add hP hπ₀ hl ((h1.add (h2.const_mul _)).add (h3.const_mul _)) (PB.const _),
    h.lev_add hP hπ₀ hl (h1.add (h2.const_mul _)) (h3.const_mul _), h.lev_add hP hπ₀ hl h1 (h2.const_mul _),
    h.lev_const_mul hP hπ₀ hl h2, h.lev_const_mul hP hπ₀ hl h3, h.lev_const hP hπ₀ hl,
    h.lev_frob_const hP hπ₀ hl hF, h.lev_frob_const hP hπ₀ hl hG, frob_comm _ A]
  ring

end Bilin

end GaussianComparison.Cascade
