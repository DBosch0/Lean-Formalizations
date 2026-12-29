/-
Paper V, **`thm:conc_k`** (`thm_conc_k`): concentration of the branch overlaps at high temperature.

The abstract bound `conc_abs` is applied to the observables `(R v)_i/√p`, `v ∈ {e_a, e_a + e_b}`:
* convexity of `H + ½|·|²` in the marks (`Hn_cvx`), from `D²Φ ⪯ K` and `λK‖Q_R‖ ≤ 1`, and concavity of `H` (`Hn_ccv`);
* the symmetry `(X, g, h, R) ↦ (XOᵀ, Og, h, OR)` (`rotZ`), which makes the conditional means independent of `R`;
* `Σ_l Ẽ‖H_l‖_F²` is bounded by `sum_Hm_sq` (the retained outer field), and `j` is chosen by `choose_j`;
* polarisation (`lev_split_sym`), the skew part being thermal (`lem:skew_vanish`).

Everything here is proved.
-/
import GaussianComparison.Cascade.ConcInv
import GaussianComparison.Cascade.LowerW
import GaussianComparison.Cascade.RotMat

open Finset Real MeasureTheory Filter Topology Matrix
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### The rotation of the marks -/

/-- `(X, g, h) ↦ (X Oᵀ, O g, h)` on one Gaussian mark, as a matrix. -/
def rotN (n k : ℕ) (O : Matrix (Fin p) (Fin p) ℝ) : Matrix (Noise n p k) (Noise n p k) ℝ :=
  Matrix.fromBlocks (rmulT (p := n) (k := p) Oᵀ) 0 0 (Matrix.fromBlocks (lmulT (k := k) O) 0 0 1)

lemma rotN_orth {O : Matrix (Fin p) (Fin p) ℝ} (hO : O * Oᵀ = 1) : rotN n k O * (rotN n k O)ᵀ = 1 := by
  have h1 : rmulT (p := n) (k := p) Oᵀ * (rmulT (p := n) (k := p) Oᵀ)ᵀ = 1 :=
    rmulT_orth (by rw [Matrix.transpose_transpose]; exact hO)
  have h2 := lmulT_orth (k := k) hO
  simp only [rotN, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, h1, h2, Matrix.transpose_one, Matrix.mul_one, Matrix.fromBlocks_one]

/-- `(X, g, h) ↦ (X Oᵀ, O g, h)`. -/
def rotZ (O : Matrix (Fin p) (Fin p) ℝ) (z : Noise n p k → ℝ) : Noise n p k → ℝ := rotN n k O *ᵥ z

lemma measurable_rotZ (O : Matrix (Fin p) (Fin p) ℝ) : Measurable (rotZ (n := n) (k := k) O) :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable

lemma rotZ_map {O : Matrix (Fin p) (Fin p) ℝ} (hO : O * Oᵀ = 1) (l : ℕ) :
    (mkL n p k l).map (rotZ O) = mkL n p k l := gaussV_map_lin _ (rotN_orth hO)

lemma rotZ_eq (O : Matrix (Fin p) (Fin p) ℝ) (z : Noise n p k → ℝ) :
    rotZ O z = Sum.elim (rmulT (p := n) (k := p) Oᵀ *ᵥ fun e => z (Sum.inl e))
      (Sum.elim (lmulT (k := k) O *ᵥ fun e => z (Sum.inr (Sum.inl e))) fun e => z (Sum.inr (Sum.inr e))) := by
  rw [rotZ, rotN, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.one_mulVec]
  rfl

lemma Xc_rotZ (O : Matrix (Fin p) (Fin p) ℝ) (z : Noise n p k → ℝ) : Xc (rotZ O z) = Xc z * Oᵀ := by
  have := Xof_rmulT (p := n) (k := p) Oᵀ fun e => z (Sum.inl e)
  rw [Xc, Xc, Matrix.smul_mul, ← this, rotZ_eq]; rfl

lemma gc_rotZ (O : Matrix (Fin p) (Fin p) ℝ) (z : Noise n p k → ℝ) : gc (rotZ O z) = O * gc z := by
  have := Xof_lmulT (k := k) O fun e => z (Sum.inr (Sum.inl e))
  rw [gc, gc, ← this, rotZ_eq]; rfl

lemma hc_rotZ (O : Matrix (Fin p) (Fin p) ℝ) (z : Noise n p k → ℝ) : hc (rotZ O z) = hc z := by
  rw [hc, hc, rotZ_eq]; rfl

lemma H_rot (S : Sys n p k) (hΦ : ∀ R R', S.Φ R = S.Φ R') (s : State k) {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1)
    (ω : Branch (Noise n p k → ℝ) r) (R : Mat p k) : S.H s (mapB (rotZ O) ω) (O * R) = S.H s ω R := by
  have e1 : Yst s (mapB (rotZ O) ω) (O * R) = Yst s ω R := by
    simp only [Yst, mapB, Xc_rotZ, hF, hc_rotZ]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul]
  have e2 : gF s.2.1 (mapB (rotZ O) ω) = O * gF s.2.1 ω := by
    simp only [gF, mapB, gc_rotZ, Matrix.mul_assoc, ← Matrix.mul_sum]
  simp only [Sys.H]
  rw [e1, e2, hΦ (O * R) R, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul]

/-! ### Convexity in the marks -/

/-- The coordinates `(X, h)` of a mark. -/
def innX (n p k : ℕ) : Noise n p k → Prop := Sum.elim (fun _ => True) (Sum.elim (fun _ => False) fun _ => True)

instance : DecidablePred (innX n p k) := Classical.decPred _

lemma Xof_add' {a b : ℕ} (x y : Fin a × Fin b → ℝ) (c d : ℝ) :
    (Xof fun e => c * x e + d * y e) = c • Xof x + d • Xof y := by
  ext i j; simp [Xof]

lemma Yst_comb (s : State k) (R : Mat p k) (x y : Branch (Noise n p k → ℝ) r) (a b : ℝ) :
    Yst s (a • x + b • y) R = a • Yst s x R + b • Yst s y R := by
  have e1 : Xc ((a • x + b • y) 0) = a • Xc (x 0) + b • Xc (y 0) := by
    ext i j; simp [Xc, Xof]; ring
  have e2 : hF s.2.2 (a • x + b • y) = a • hF s.2.2 x + b • hF s.2.2 y := by
    have : ∀ l : Fin (r + 1), hc ((a • x + b • y) l) = a • hc (x l) + b • hc (y l) := fun l => by
      ext i j; simp [hc, Xof]
    simp only [hF, this, Matrix.add_mul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.smul_sum]
  simp only [Yst, e1, e2, Matrix.add_mul, Matrix.smul_mul, smul_add]
  rw [smul_comm (√(1 - s.1)) a, smul_comm (√(1 - s.1)) b]; abel

lemma gF_comb (A : ℕ → KM k) (x y : Branch (Noise n p k → ℝ) r) (a b : ℝ) :
    gF A (a • x + b • y) = a • gF A x + b • gF A y := by
  have : ∀ l : Fin (r + 1), gc ((a • x + b • y) l) = a • gc (x l) + b • gc (y l) := fun l => by
    ext i j; simp [gc, Xof]
  simp only [gF, this, Matrix.add_mul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.smul_sum]

lemma Yst_sub (s : State k) (R : Mat p k) (x y : Branch (Noise n p k → ℝ) r) :
    Yst s (x - y) R = Yst s x R - Yst s y R := by
  have := Yst_comb s R x y 1 (-1)
  simpa [sub_eq_add_neg] using this

lemma trace_affine (A : ℕ → KM k) (R : Mat p k) (c : ℝ) (x y : Branch (Noise n p k → ℝ) r) (a b : ℝ) (_ : a + b = 1) :
    c * trace ((gF A (a • x + b • y))ᵀ * R) = a * (c * trace ((gF A x)ᵀ * R)) + b * (c * trace ((gF A y)ᵀ * R)) := by
  rw [gF_comb]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  ring

lemma quadId_Nq : QuadId fun ω : Branch (Noise n p k → ℝ) r => Nq (innX n p k) r ω := by
  unfold Nq Qi
  refine QuadId.sum _ fun j _ => QuadId.ite (QuadId.sum _ fun e _ => QuadId.ite ?_ _) _
  intro x y a b hab
  obtain rfl : b = 1 - a := by linarith
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma Nq_nonneg (ω : Branch (Noise n p k → ℝ) r) : 0 ≤ Nq (innX n p k) r ω := by
  unfold Nq Qi
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
  · exact le_rfl

lemma Qi_eq (z : Noise n p k → ℝ) : Qi (innX n p k) z =
    frob (Xof fun e => z (Sum.inl e) : Matrix (Fin n) (Fin p) ℝ) (Xof fun e => z (Sum.inl e)) + frob (hc z) (hc z) := by
  unfold Qi
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [innX, Sum.elim_inl, Sum.elim_inr, if_true, if_false, Finset.sum_const_zero, zero_add, frob, hc, Xof,
    Matrix.of_apply, Fintype.sum_prod_type, pow_two]

/-- `λK|Y(R)|² ≤ |(X, h)|²` on the shell, if `λK Q_R ⪯ I`. -/
lemma Yst_frob_le (hp : 0 < p) {QR : KM k} {R : Mat p k} (hR : OnShell (p : ℝ) QR R) {s : State k}
    (ht : s.1 ∈ Set.Icc (0 : ℝ) 1) (hb : MonoT r s.2.2) (hbr : s.2.2 r = s.1 • QR) {κ : ℝ} (hκ : 0 ≤ κ)
    (hc1 : ((1 : KM k) - κ • QR).PosSemidef) (ω : Branch (Noise n p k → ℝ) r) :
    κ * frob (Yst s ω R) (Yst s ω R) ≤ Nq (innX n p k) r ω := by
  set G : Matrix (Fin n) (Fin p) ℝ := Xof fun e => ω 0 (Sum.inl e)
  have e : Yst s ω R = LL s.1 s.2.2 R G fun l => hc (ω l) := by
    simp only [Yst, LL, hF]
    congr 1
    rw [Real.sqrt_div (by linarith [ht.2]), Xc, Matrix.smul_mul, smul_smul, div_eq_mul_inv]
  have h1 := LL_frob_le hp ht hb hbr hR hκ zero_le_one (by rwa [one_smul]) G fun l => hc (ω l)
  rw [e]
  refine h1.trans ?_
  rw [one_mul, Nq]
  have e2 : ∀ j : Fin (r + 1), (if (j : ℕ) ≤ r then Qi (innX n p k) (ω j) else 0) =
      frob (Xof fun e => ω j (Sum.inl e) : Matrix (Fin n) (Fin p) ℝ) (Xof fun e => ω j (Sum.inl e)) +
        frob (hc (ω j)) (hc (ω j)) := fun j => by rw [if_pos (by omega), Qi_eq]
  simp only [e2, Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  exact Finset.single_le_sum (f := fun j : Fin (r + 1) =>
    frob (Xof fun e => ω j (Sum.inl e) : Matrix (Fin n) (Fin p) ℝ) (Xof fun e => ω j (Sum.inl e)))
    (fun j _ => frob_self_nonneg' _) (mem_univ 0)

section Cvx

variable {QR : KM k} {SR : Set (Mat p k)} {lam K : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ} {s : State k}

lemma Hn_ccv (hlam : 0 ≤ lam) (hΦ : ConvexOn ℝ Set.univ Φ) (R : Mat p k) :
    ConcaveOn ℝ Set.univ fun ω : Branch (Noise n p k → ℝ) r => (Sys.mk lam π₀ fun _ => Φ).Hn SR s ω R := by
  by_cases hR : R ∈ SR
  · have h1 := (convexOn_comp_affine hΦ (T := fun ω : Branch (Noise n p k → ℝ) r => Yst s ω R)
      fun x y a b _ => Yst_comb s R x y a b).smul hlam
    have h2 : ConvexOn ℝ Set.univ fun ω : Branch (Noise n p k → ℝ) r =>
      (lam * √((n : ℝ) / p)) * trace ((gF s.2.1 ω)ᵀ * R) := convexOn_of_affine fun x y a b hab => trace_affine _ R _ x y a b hab
    refine (h1.add h2).neg.congr fun ω _ => ?_
    simp only [Pi.neg_apply, Pi.add_apply, Sys.Hn, hR, if_true, Sys.H, smul_eq_mul]; ring
  · refine (concaveOn_const (0 : ℝ) convex_univ).congr fun ω _ => ?_
    simp [Sys.Hn, hR]

lemma Hn_cvx (hp : 0 < p) (hsh : ∀ R ∈ SR, OnShell (p : ℝ) QR R) (hlam : 0 ≤ lam) (hK : 0 ≤ K) (hH : HessLe K Φ)
    (hc1 : ((1 : KM k) - (lam * K) • QR).PosSemidef) (ht : s.1 ∈ Set.Icc (0 : ℝ) 1) (hb : MonoT r s.2.2)
    (hbr : s.2.2 r = s.1 • QR) (R : Mat p k) :
    ConvexOn ℝ Set.univ fun ω : Branch (Noise n p k → ℝ) r =>
      (Sys.mk lam π₀ fun _ => Φ).Hn SR s ω R + 1 / 2 * Nq (innX n p k) r ω := by
  by_cases hR : R ∈ SR
  · have h1 := (convexOn_comp_affine hH (T := fun ω : Branch (Noise n p k → ℝ) r => Yst s ω R)
      fun x y a b _ => Yst_comb s R x y a b).smul hlam
    have h2 : ConvexOn ℝ Set.univ fun ω : Branch (Noise n p k → ℝ) r =>
      (-(lam * √((n : ℝ) / p))) * trace ((gF s.2.1 ω)ᵀ * R) :=
      convexOn_of_affine fun x y a b hab => trace_affine _ R _ x y a b hab
    have hq : QuadId fun ω : Branch (Noise n p k → ℝ) r => 1 / 2 * Nq (innX n p k) r ω -
        1 / 2 * ((lam * K) * frob (Yst s ω R) (Yst s ω R)) :=
      (quadId_Nq.const_mul _).sub (((quadId_frob.comp' (T := fun ω : Branch (Noise n p k → ℝ) r => Yst s ω R)
        (fun x y a b _ => Yst_comb s R x y a b) fun x y => Yst_sub s R x y).const_mul _).const_mul _)
    have h3 := hq.convexOn fun ω => by
      have := Yst_frob_le hp (hsh R hR) ht hb hbr (mul_nonneg hlam hK) hc1 ω
      linarith
    refine ((h1.add h2).add h3).congr fun ω _ => ?_
    simp only [Pi.add_apply, Sys.Hn, hR, if_true, Sys.H, smul_eq_mul]; ring
  · have := (quadId_Nq (n := n) (p := p) (k := k) (r := r)).const_mul (1 / 2)
    refine (this.convexOn fun ω => mul_nonneg (by norm_num) (Nq_nonneg ω)).congr fun ω _ => ?_
    simp [Sys.Hn, hR]

end Cvx

/-! ### The observables -/

/-- The entries of the outer variable, extended by a fixed point of the outer set. -/
def svP (SR : Set (Mat p k)) (R0 : Mat p k) (α : Fin p × Fin k) (x : Rep n p k r) : ℝ := prj SR R0 x.2 α.1 α.2

/-- `(R v)_i/√p`. -/
def sgv (SR : Set (Mat p k)) (R0 : Mat p k) (v : Fin k → ℝ) (i : Fin p) (R : Mat p k) : ℝ :=
  (√(p : ℝ))⁻¹ * (prj SR R0 R *ᵥ v) i

lemma sgv_cmb (SR : Set (Mat p k)) (R0 : Mat p k) (v : Fin k → ℝ) :
    svS (N := Noise n p k) (r := r) (sgv SR R0 v) = cmb (svP SR R0) fun b => (√(p : ℝ))⁻¹ * v b := by
  funext i x
  simp only [svS, sgv, cmb, svP, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma sgv_gram (SR : Set (Mat p k)) (R0 : Mat p k) (v : Fin k → ℝ) (R R' : Mat p k) :
    ∑ i, sgv SR R0 v i R * sgv SR R0 v i R' = qv v (cg (p : ℝ) (prj SR R0 R) (prj SR R0 R')) := by
  rw [qv_cg, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [sgv]
  rw [← this]; ring

section App

variable {QL QR : KM k} {SR : Set (Mat p k)} {S : Sys n p k}

lemma cg_shell (hp : 0 < p) {R : Mat p k} (hR : OnShell (p : ℝ) QR R) : cg (p : ℝ) R R = QR := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rw [cg, show Rᵀ * R = (p : ℝ) • QR from hR, smul_smul, inv_mul_cancel₀ hp', one_smul]

lemma sgv_sq (h : S.Good QL QR SR) {R0 : Mat p k} (hR0 : R0 ∈ SR) (v : Fin k → ℝ) (R : Mat p k) :
    ∑ i, sgv SR R0 v i R ^ 2 = dvQ QR v := by
  have e := sgv_gram SR R0 v R R
  rw [cg_shell h.hp (h.outer.shell _ (prj_mem hR0 R))] at e
  simp only [pow_two]; exact e

lemma svP_sq (h : S.Good QL QR SR) {R0 : Mat p k} (hR0 : R0 ∈ SR) (x : Rep n p k r) :
    ∑ α, svP SR R0 α x ^ 2 ≤ p * trace QR := by
  have hx := prj_mem hR0 x.2
  have h1 := th_hsB h (n := n) (r := r) (x.1, prj SR R0 x.2)
  have e : ∀ α, svP SR R0 α x = thSv (n := n) (r := r) SR α (x.1, prj SR R0 x.2) := fun α => by
    simp only [svP, thSv, Rn, hx, if_true]
  simpa only [e] using h1

lemma measurable_svP (h : S.Good QL QR SR) (R0 : Mat p k) (α : Fin p × Fin k) :
    Measurable (svP (n := n) (r := r) SR R0 α) := by
  have h1 : Measurable fun x : Rep n p k r => prj SR R0 x.2 := (measurable_prj h.outer.cpt R0).comp measurable_snd
  exact (measurable_pi_apply α.2).comp ((measurable_pi_apply α.1).comp h1)

lemma measurable_sgv (h : S.Good QL QR SR) (R0 : Mat p k) (v : Fin k → ℝ) (i : Fin p) : Measurable (sgv SR R0 v i) := by
  have h1 := measurable_prj h.outer.cpt R0
  have h2 : Measurable fun R : Mat p k => (√(p : ℝ))⁻¹ * ∑ b, prj SR R0 R i b * v b :=
    (Finset.measurable_sum _ fun b _ =>
      ((measurable_pi_apply b).comp ((measurable_pi_apply i).comp h1)).mul_const _).const_mul _
  exact h2

/-- `H_l` depends on the observables `π`-almost everywhere only. -/
lemma Hm_svP (h : S.Good QL QR SR) (R0 : Mat p k) (s : State k) (l : ℕ) :
    Hm (mkL n p k) S.π₀ (S.Hn (r := r) SR s) (svP SR R0) l = Hm (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l := by
  have e0 : ∀ R ∈ SR, ∀ (ω : Branch (Noise n p k → ℝ) r) α, svP SR R0 α (ω, R) = thSv SR α (ω, R) := fun R hR ω α => by
    simp only [svP, thSv, Rn, prj, hR, if_true]
  have e1 : ∀ m α, Mv (mkL n p k) S.π₀ (S.Hn (r := r) SR s) (svP SR R0) m α =
      Mv (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) m α := fun m α =>
    condB_congr (Eventually.of_forall fun _ _ => rfl) (h.outer.ae_mem.mono fun R hR ω => e0 R hR ω α) m
  have e2 : ∀ m α β, Qv (mkL n p k) S.π₀ (S.Hn (r := r) SR s) (svP SR R0) m α β =
      Qv (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) m α β := fun m α β =>
    condB_congr (Eventually.of_forall fun _ _ => rfl) (h.outer.ae_mem.mono fun R hR ω => by
      simp only [e0 R hR ω]) m
  funext ω α β
  simp only [Hm, MMv, e1, e2]

/-- `δ Σ_l Ẽ‖H_l‖_F² ≤ p² (tr Q_R)² (1/(λ²αεp tr Q_R) + 2δ)`. -/
lemma sum_HtA (h : S.Good QL QR SR) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {s : State k} (hs : SEps r QL QR ε s)
    (hQ : 0 < trace QR) :
    dl r * ∑ l ∈ range (r + 1), tlt (mkL n p k) (lfE S.π₀ (S.Hn (r := r) SR s))
        (fun ω => ∑ α, ∑ β, Hm (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l ω α β ^ 2) ≤
      p ^ 2 * trace QR ^ 2 * ((S.lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR)⁻¹ + 2 * dl r) := by
  haveI := h.prob
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs.t
  have hlam := h.hlam
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.hn
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.hp
  have hε0 := hε.1
  have hd := dl_pos r
  set μ := S.lam ^ 2 * ((n : ℝ) / p) * ε
  have hμ : 0 < μ := by positivity
  have hlow : ∀ j, 1 ≤ j → j ≤ r → ∀ w : Fin p × Fin k → ℝ,
      (μ * dl r) * ∑ γ, w γ ^ 2 ≤ ∑ κ, (∑ γ, w γ * thTt S s j γ κ) ^ 2 := fun j hj hjr w => by
    have h1 := hs.ainc (j - 1) (by omega)
    rw [Nat.sub_add_cancel hj] at h1
    have := thTt_low S s (mul_nonneg hε0.le hd.le) hj h1 w
    refine le_trans (le_of_eq ?_) this
    simp only [μ]; ring
  have key := sum_Hm_sq hH expMom_gauss h.outer.nz (mul_nonneg hp.le hQ.le) (th_hsm h) (th_hsB h) (v := fun _ α => vg α)
    (gl := fun _ α z => z (Sum.inr (Sum.inl α))) (Tt := thTt S s) (fun j _ α => ibpDir_gauss _)
    (fun j γ => continuous_apply _) (fun j γ z => norm_le_pi_norm z _)
    (fun j γ α z t => by simp [vg, Pi.single_apply])
    (fun j _ α => dirD_Hn S SR s j α) (fun j _ α γ => dirD_thSv SR j α γ) (mul_pos hμ hd) hlow (thTt_symm S s)
  refine (mul_le_mul_of_nonneg_left key hd.le).trans (le_of_eq ?_)
  field_simp
  ring

/-- The symmetry hypothesis of `conc_abs`. -/
lemma sgv_mean_inv {lam : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ} {𝒪 : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ)}
    (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hsym : SymSet SR π₀ 𝒪) {s : State k} (ht : s.1 ∈ Set.Icc (0 : ℝ) 1)
    {R0 : Mat p k} (hR0 : R0 ∈ SR) (v : Fin k → ℝ) (d : ℝ) {I : Finset ℕ} (hI : I ⊆ range (r + 1)) :
    ∃ ā : ℝ, ∀ᵐ τ ∂π₀, ∫ ω, AI (mkL n p k) π₀ ((Sys.mk lam π₀ fun _ => Φ).Hn SR s) (sgv SR R0 v) d I (ω, τ)
      ∂(brLaw (mkL n p k) r).tilted (pot (mkL n p k) π₀ ((Sys.mk lam π₀ fun _ => Φ).Hn SR s) τ) = ā := by
  set S : Sys n p k := Sys.mk lam π₀ fun _ => Φ
  haveI : IsProbabilityMeasure π₀ := h.prob
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) ht
  refine ⟨∫ ω, AI (mkL n p k) π₀ (S.Hn SR s) (sgv SR R0 v) d I (ω, R0)
    ∂(brLaw (mkL n p k) r).tilted (pot (mkL n p k) π₀ (S.Hn SR s) R0), h.outer.ae_mem.mono fun τ hτ => ?_⟩
  obtain ⟨O, hO, hOτ⟩ := hsym.trans R0 hR0 τ hτ
  set o : Matrix (Fin p) (Fin p) ℝ := (O : Matrix (Fin p) (Fin p) ℝ)
  have ho1 : o * oᵀ = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).1 O.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have ho2 : oᵀ * o = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 O.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hmem : ∀ R, o * R ∈ SR ↔ R ∈ SR := fun R => by
    refine ⟨fun hR => ?_, fun hR => hsym.acts O hO R hR⟩
    have h1 := hsym.acts O⁻¹ (𝒪.inv_mem hO) _ hR
    have e : ((O⁻¹ : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) = oᵀ := by
      simp [Matrix.star_eq_conjTranspose, o]
    rwa [e, ← Matrix.mul_assoc, ho2, Matrix.one_mul] at h1
  have hg : Measurable fun R : Mat p k => o * R := (continuous_const.matrix_mul continuous_id).measurable
  have hHg : ∀ (ω : Branch (Noise n p k → ℝ) r) (R : Mat p k), S.Hn SR s (mapB (rotZ o) ω) (o * R) = S.Hn SR s ω R :=
    fun ω R => by
      simp only [Sys.Hn, H_rot S (fun _ _ => rfl) s ho2]
      by_cases hR : R ∈ SR
      · rw [if_pos hR, if_pos ((hmem R).2 hR)]
      · rw [if_neg hR, if_neg fun h' => hR ((hmem R).1 h')]
  have hσO : ∀ R ∈ SR, ∀ i, sgv SR R0 v i (o * R) = ∑ j, o i j * sgv SR R0 v j R := fun R hR i => by
    simp only [sgv, prj, hmem, hR, if_true]
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have hO' : ∀ i j, ∑ a, o a i * o a j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun ho2 i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have := AI_mean_inv hH expMom_gauss h.outer.nz (by simpa [dvQ] using h.hQR.dotProduct_mulVec_nonneg v : 0 ≤ dvQ QR v) (measurable_sgv h R0 v) (fun R => (sgv_sq h hR0 v R).le)
    (measurable_rotZ o) (rotZ_map ho1) hg (hsym.inv O hO) hHg hO' h.outer.ae_mem hσO d hI hR0
  rw [← this, hOτ]

/-- `(1/a + 2δ)^{1/3} ≤ 2 (a^{−1/3} + δ^{1/3})`. -/
lemma cube_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a⁻¹ + 2 * b) ^ (1 / 3 : ℝ) ≤ 2 * (a ^ (-(1 / 3) : ℝ) + b ^ (1 / 3 : ℝ)) := by
  have h1 := Real.rpow_add_le_add_rpow (inv_nonneg.2 ha.le) (by positivity : (0 : ℝ) ≤ 2 * b) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)
  have h2 : (a⁻¹) ^ (1 / 3 : ℝ) = a ^ (-(1 / 3) : ℝ) := by rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  have h3 : (2 * b) ^ (1 / 3 : ℝ) = 2 ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hb.le
  have h4 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h5 : 0 ≤ b ^ (1 / 3 : ℝ) := by positivity
  have h6 : 0 ≤ a ^ (-(1 / 3) : ℝ) := by positivity
  rw [h2, h3] at h1
  nlinarith [mul_le_mul_of_nonneg_right h4 h5]

variable {lam K ε : ℝ} {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ} {𝒪 : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ)}

set_option maxHeartbeats 1000000 in
/-- **`eq:Wv` with the choice of `j`**: the fluctuations of `vᵀΓ_R v` about constants, for one direction. -/
lemma conc_dir (h : (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hΦ : ConvexOn ℝ Set.univ Φ) (hK : 0 ≤ K) (hH : HessLe K Φ) (hc1 : ((1 : KM k) - (lam * K) • QR).PosSemidef)
    (hsym : SymSet SR π₀ 𝒪) {s : State k} (hs : SEps r QL QR ε s) (hQ : 0 < trace QR) (v : Fin k → ℝ)
    (hv : ∑ b, v b ^ 2 ≤ 2) (hd4 : dvQ QR v ≤ 4 * trace QR) :
    ∃ c : ℕ → ℝ, dl r * ∑ l ∈ range (r + 1), (Sys.mk lam π₀ fun _ => Φ).lev r s l
        (fun x y => (qv v (ovRR x y) - c l) ^ 2) ≤
      31744 * trace QR ^ 2 * ((lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)) := by
  set S : Sys n p k := Sys.mk lam π₀ fun _ => Φ with hS
  haveI : IsProbabilityMeasure π₀ := h.prob
  obtain ⟨R0, hR0⟩ := h.outer.ne
  obtain ⟨A, C₀, hHO⟩ := h.HnOK (r := r) hs.t
  have hP : ExpMom (mkL n p k) := expMom_gauss
  have hπ : π₀ ≠ 0 := h.outer.nz
  have hlam : 0 < lam := h.hlam
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.hn
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.hp
  have hε0 := hε.1
  have hd := dl_pos r
  set q := trace QR
  set d := dvQ QR v
  have hd0 : 0 ≤ d := by simpa [d, dvQ] using h.hQR.dotProduct_mulVec_nonneg v
  set μ := lam ^ 2 * ((n : ℝ) / p) * ε * p * q
  have hμ : 0 < μ := by positivity
  set σ := sgv SR R0 v
  have hσm : ∀ i, Measurable (σ i) := measurable_sgv h R0 v
  have hσd : ∀ R, ∑ i, σ i R ^ 2 = d := sgv_sq h hR0 v
  have hσB : ∀ R, ∑ i, σ i R ^ 2 ≤ d := fun R => (hσd R).le
  set c := cL (mkL n p k) π₀ (S.Hn (r := r) SR s) σ d
  have hsm := svS_meas (r := r) hHO hP hπ hd0 hσm hσB
  have hsB : ∀ x : Rep n p k r, ∑ α, svS σ α x ^ 2 ≤ d := fun x => hσB x.2
  refine ⟨c, ?_⟩
  -- pass to the truncated system
  have e1 : ∀ l, S.lev r s l (fun x y => (qv v (ovRR x y) - c l) ^ 2) =
      Cascade.lev (mkL n p k) π₀ (S.Hn (r := r) SR s) l (fun x y => (∑ i, svS σ i x * svS σ i y - c l) ^ 2) := fun l =>
    h.lev_n s l fun x y hx hy => by
      have := sgv_gram SR R0 v x.2 y.2
      rw [prj_of hx, prj_of hy] at this
      simp only [svS, σ]
      rw [this]; rfl
  simp only [e1]
  set W := dl r * ∑ l ∈ range (r + 1),
    Cascade.lev (mkL n p k) π₀ (S.Hn (r := r) SR s) l (fun x y => (∑ i, svS σ i x * svS σ i y - c l) ^ 2)
  -- the trivial bound
  have hc : ∀ l ≤ r, |c l| ≤ 3 * d := fun l hl => by
    have oL := Lf_OB hHO hP hπ hd0 hσm hσB d hl
    have hb := fun x : Rep n p k r => (Lf_bounds hHO hP hπ hsm hsB (fun x => hσd x.2)
      (fun a ha ω => sum_Mv_sq_le hHO hP hπ hd0 hsm hsB ha ω) hl hl x).2
    have h1 := TT_mono hHO hP hπ oL (OB.const (3 * d)) (g := fun _ => 3 * d) fun x => by linarith [(hb x).2]
    have h2 := TT_mono hHO hP hπ (OB.const (-(3 * d))) oL (f := fun _ => -(3 * d)) fun x => by linarith [(hb x).1]
    rw [TT_const hHO hP hπ] at h1 h2
    exact abs_le.2 ⟨h2, h1⟩
  have hov : ∀ x y : Rep n p k r, |∑ i, svS σ i x * svS σ i y| ≤ d := fun x y => by
    have hx := hσd x.2; have hy := hσd y.2
    have h1 : 0 ≤ ∑ i, (σ i x.2 - σ i y.2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i, (σ i x.2 + σ i y.2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e3 : ∑ i, (σ i x.2 - σ i y.2) ^ 2 = d + d - 2 * ∑ i, svS σ i x * svS σ i y := by
      rw [← hx]; nth_rewrite 2 [hx]; rw [← hy, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [svS]; ring
    have e4 : ∑ i, (σ i x.2 + σ i y.2) ^ 2 = d + d + 2 * ∑ i, svS σ i x * svS σ i y := by
      rw [← hx]; nth_rewrite 2 [hx]; rw [← hy, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [svS]; ring
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have oS := fun i => sv_OB hHO hP hπ hd0 hsm hsB i
  have oov : PB (∑ _i : Fin p, √d * √d) fun x y : Rep n p k r => ∑ i, svS σ i x * svS σ i y :=
    PB.sum univ fun i _ => (oS i).pair (oS i)
  have hW0 : W ≤ 256 * q ^ 2 := by
    have h1 : ∀ l ∈ range (r + 1), Cascade.lev (mkL n p k) π₀ (S.Hn (r := r) SR s) l
        (fun x y => (∑ i, svS σ i x * svS σ i y - c l) ^ 2) ≤ 16 * d ^ 2 := fun l hl => by
      have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
      have o1 := oov.sub_const (c l)
      have o2 := o1.mul o1
      have h2 := hHO.lev_mono hP hπ hlr o2 (PB.const (16 * d ^ 2)) fun x y => by
        have a1 := abs_le.1 (hov x y); have a2 := abs_le.1 (hc l hlr)
        nlinarith
      rw [hHO.lev_const hP hπ hlr] at h2
      simpa only [pow_two] using h2
    have h2 : W ≤ dl r * ∑ _l ∈ range (r + 1), 16 * d ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) hd.le
    rw [dl_sum_const] at h2
    nlinarith
  -- the block bound
  set sb := μ⁻¹ + 2 * dl r
  have hsb : 0 < sb := by positivity
  have hWj : ∀ j : ℕ, 1 ≤ j → 2 * j ≤ r + 1 → W ≤ 16 * q ^ 2 * (26 / j + 9 * j ^ 2 * sb) := fun j hj hjN => by
    have h1 := conc_abs hHO hP hπ hσm (innX n p k) hd0 hσd rfl
      (Hn_cvx h.hp h.outer.shell hlam.le hK hH hc1 hs.t hs.b hs.br) (Hn_ccv hlam.le hΦ)
      (fun I hI => sgv_mean_inv h hsym hs.t hR0 v d hI) hj hjN
    have hu : ∑ b, ((√(p : ℝ))⁻¹ * v b) ^ 2 = (p : ℝ)⁻¹ * ∑ b, v b ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [mul_pow, inv_pow, Real.sq_sqrt hp.le]
    have h2 : ∀ l ∈ range (r + 1), HtA (mkL n p k) π₀ (S.Hn (r := r) SR s) σ l ≤ ((p : ℝ)⁻¹ * ∑ b, v b ^ 2) ^ 2 *
        tlt (mkL n p k) (lfE π₀ (S.Hn (r := r) SR s))
          (fun ω => ∑ α, ∑ β, Hm (mkL n p k) π₀ (S.Hn SR s) (thSv SR) l ω α β ^ 2) := fun l hl => by
      have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
      have h3 := HtA_comb_le hHO hP hπ (mul_nonneg hp.le hQ.le) (measurable_svP h R0) (svP_sq h hR0)
        (fun b => (√(p : ℝ))⁻¹ * v b) hlr hd0 (fun x => by
          rw [← sgv_cmb]; exact hsB x)
      rw [hu, ← sgv_cmb, Hm_svP h R0 s l] at h3
      exact h3
    have h4 := Finset.sum_le_sum h2
    rw [← Finset.mul_sum] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 hd.le
    have h6 := sum_HtA h hε hs hQ
    set Z := ∑ l ∈ range (r + 1), tlt (mkL n p k) (lfE π₀ (S.Hn (r := r) SR s))
          (fun ω => ∑ α, ∑ β, Hm (mkL n p k) π₀ (S.Hn SR s) (thSv SR) l ω α β ^ 2)
    have hZ0 : 0 ≤ dl r * Z := mul_nonneg hd.le (Finset.sum_nonneg fun l _ => tlt_nonneg_of _ fun ω =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hv0 : 0 ≤ ∑ b, v b ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h7 : dl r * ∑ l ∈ range (r + 1), HtA (mkL n p k) π₀ (S.Hn (r := r) SR s) σ l ≤ 4 * q ^ 2 * sb := by
      calc _ ≤ ((p : ℝ)⁻¹) ^ 2 * (∑ b, v b ^ 2) ^ 2 * (dl r * Z) := h5.trans (le_of_eq (by ring))
        _ ≤ ((p : ℝ)⁻¹) ^ 2 * 2 ^ 2 * (p ^ 2 * q ^ 2 * sb) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv 2) (by positivity)) h6 hZ0 (by positivity)
        _ = 4 * q ^ 2 * sb := by field_simp; ring
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have h8 : 26 * d ^ 2 / j ≤ 26 * (16 * q ^ 2) / j := by
      refine div_le_div_of_nonneg_right ?_ hj0.le
      nlinarith
    calc W ≤ 26 * d ^ 2 / j + 9 * j ^ 2 * (dl r * ∑ l ∈ range (r + 1), HtA (mkL n p k) π₀ (S.Hn (r := r) SR s) σ l) := h1
      _ ≤ 26 * (16 * q ^ 2) / j + 9 * j ^ 2 * (4 * q ^ 2 * sb) := add_le_add h8 (mul_le_mul_of_nonneg_left h7 (by positivity))
      _ ≤ 26 * (16 * q ^ 2) / j + 9 * j ^ 2 * (16 * q ^ 2 * sb) := by
        have : 0 ≤ q ^ 2 * sb := by positivity
        gcongr; linarith
      _ = _ := by ring
  have key := ConcBlocks.choose_j (N := r + 1) (Nat.succ_pos r) (by positivity : (0 : ℝ) ≤ 256 * q ^ 2)
    (by positivity : (0 : ℝ) ≤ 16 * q ^ 2) hsb (by
      have : (2 : ℝ) / ((r + 1 : ℕ) : ℝ) = 2 * dl r := by unfold dl; push_cast; rfl
      rw [this]; simp only [sb]; linarith [inv_pos.2 hμ]) hW0 hWj
  rw [max_eq_left (by nlinarith [sq_nonneg q])] at key
  have h9 := cube_split hμ hd
  calc W ≤ 62 * (256 * q ^ 2) * sb ^ (1 / 3 : ℝ) := key
    _ ≤ 62 * (256 * q ^ 2) * (2 * (μ ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = _ := by ring

lemma vab_sq (e : Fin k × Fin k) : ∑ b, vab e b ^ 2 ≤ 2 := by
  unfold vab
  split_ifs with h
  · simp [Pi.single_apply]
  · have : ∀ b, (Pi.single e.1 (1 : ℝ) + Pi.single e.2 1 : Fin k → ℝ) b ^ 2 =
        (if b = e.1 then 1 else 0) + (if b = e.2 then 1 else 0) := fun b => by
      simp only [Pi.add_apply, Pi.single_apply]
      by_cases h1 : b = e.1
      · have h2 : b ≠ e.2 := fun h2 => h (h1.symm.trans h2)
        simp [h1, h]
      · by_cases h2 : b = e.2
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp only [this, Finset.sum_add_distrib]; norm_num

/-- The mean minimises the mean square. -/
lemma lev_center {M T : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace T] {P : ℕ → Measure M} {ϖ : Measure T} [IsFiniteMeasure ϖ] {H : Branch M r → T → ℝ} {A C₀ : ℝ}
    (hH : HOK H A C₀) (hP : ExpMom P) (hπ : ϖ ≠ 0) {l : ℕ} (hl : l ≤ r) {D : ℝ} {F : Branch M r × T → Branch M r × T → ℝ}
    (hF : PB D F) {m : ℝ} (hm : lev P ϖ H l F = m) (c : ℝ) :
    lev P ϖ H l (fun x y => (F x y - m) ^ 2) ≤ lev P ϖ H l (fun x y => (F x y - c) ^ 2) := by
  have h1 : PB _ fun x y => (F x y - m) * (F x y - m) := (hF.sub_const m).mul (hF.sub_const m)
  have e : (fun x y => (F x y - c) ^ 2) =
      fun x y => ((F x y - m) * (F x y - m) + (2 * (m - c)) * F x y) + (c ^ 2 - m ^ 2) := by
    funext x y; ring
  have e2 : (fun x y => (F x y - m) ^ 2) = fun x y => (F x y - m) * (F x y - m) := by funext x y; ring
  rw [e, e2, hH.lev_add hP hπ hl (h1.add (hF.const_mul _)) (PB.const _), hH.lev_add hP hπ hl h1 (hF.const_mul _),
    hH.lev_const_mul hP hπ hl hF, hH.lev_const hP hπ hl, hm]
  nlinarith [sq_nonneg (m - c)]

set_option maxHeartbeats 1000000 in
/-- `W ≤ (9/4) k² M + θ_p`, if every direction `e_a`, `e_a + e_b` has fluctuations at most `M`. -/
lemma W_le_dirs (h : S.Good QL QR SR) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {s : State k} (hs : SEps r QL QR ε s) {M : ℝ}
    (hM : ∀ e : Fin k × Fin k, ∃ c : ℕ → ℝ, dl r * ∑ l ∈ range (r + 1), S.lev r s l
      (fun x y => (qv (vab e) (ovRR x y) - c l) ^ 2) ≤ M) :
    S.W r s ≤ 9 / 4 * k ^ 2 * M + thetaP n p r QR S.lam ε := by
  haveI := h.prob
  obtain ⟨A, C₀, hH⟩ := h.HnOK (r := r) hs.t
  have hP : ExpMom (mkL n p k) := expMom_gauss
  have hπ := h.outer.nz
  have hd := dl_pos r
  have hBn : (0 : ℝ) ≤ p * trace QR := mul_nonneg (Nat.cast_nonneg _) h.trQR
  obtain ⟨D, hD⟩ := h.GRn_PB (r := r)
  have hqP : ∀ v : Fin k → ℝ, PB (∑ i, ∑ j, |v i * v j| * D) fun x y : Rep n p k r => qv v (GRn SR x y) := fun v => by
    have := PB.sum univ (F := fun i (x y : Rep n p k r) => ∑ j, v i * v j * GRn SR x y i j)
      (C := fun i => ∑ j, |v i * v j| * D) fun i _ => PB.sum univ fun j _ => (hD i j).const_mul (v i * v j)
    simpa only [qv_eq] using this
  -- the mean of the quadratic form
  have hmean : ∀ (v : Fin k → ℝ), ∀ l ≤ r, Cascade.lev (mkL n p k) S.π₀ (S.Hn (r := r) SR s) l
      (fun x y => qv v (GRn SR x y)) = qv v (S.rho r s l) := fun v l hl => by
    simp only [qv_eq]
    rw [hH.lev_sum hP hπ hl univ (F := fun i (x y : Rep n p k r) => ∑ j, v i * v j * GRn SR x y i j)
      (C := fun i => ∑ j, |v i * v j| * D) fun i _ => PB.sum univ fun j _ => (hD i j).const_mul (v i * v j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hH.lev_sum hP hπ hl univ (F := fun j (x y : Rep n p k r) => v i * v j * GRn SR x y i j)
      (C := fun j => |v i * v j| * D) fun j _ => (hD i j).const_mul (v i * v j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hH.lev_const_mul hP hπ hl (hD i j), h.rho_n]
  set V : Fin k × Fin k → ℕ → ℝ := fun e l => Cascade.lev (mkL n p k) S.π₀ (S.Hn (r := r) SR s) l
    (fun x y => qv (vab e) (GRn SR x y - S.rho r s l) ^ 2)
  set Sk : ℕ → ℝ := fun l => Cascade.lev (mkL n p k) S.π₀ (S.Hn (r := r) SR s) l
    (fun x y => frob (skewPart (GRn SR x y)) (skewPart (GRn SR x y)))
  have hV : ∀ e, dl r * ∑ l ∈ range (r + 1), V e l ≤ M := fun e => by
    obtain ⟨c, hc⟩ := hM e
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => ?_) hd.le) hc
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
    rw [h.lev_n s l (F' := fun x y => (qv (vab e) (GRn SR x y) - c l) ^ 2) fun x y hx hy => by rw [GRn_eq hx hy]]
    simp only [V, qv_sub]
    exact lev_center hH hP hπ hlr (hqP (vab e)) (hmean (vab e) l hlr) (c l)
  have hSk : dl r * ∑ l ∈ range (r + 1), Sk l ≤ thetaP n p r QR S.lam ε := by
    have h1 := skew_le_thermal hH hP hπ hBn (th_hsm h) (th_hsB h) (P := mkL n p k)
    rw [← th_pairB h s] at h1
    refine le_trans (le_of_eq ?_) (h1.trans (th_thermal h hε hs))
    simp only [pairB, Sk, GRn_eq_GmS]
  have hlev : ∀ l ∈ range (r + 1), S.lev r s l (fun x y => frob (ovRR x y - S.rho r s l) (ovRR x y - S.rho r s l)) ≤
      (∑ a, ∑ b, 3 / 4 * (V (a, b) l + V (a, a) l + V (b, b) l)) + Sk l := fun l hl => by
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
    rw [h.lev_n s l (F' := fun x y => frob (GRn SR x y - S.rho r s l) (GRn SR x y - S.rho r s l)) fun x y hx hy => by
      rw [GRn_eq hx hy]]
    exact lev_split_sym hH hP hπ hlr hD (h.rho_symm hs.t hlr)
  have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlev) hd.le
  have e3 : dl r * ∑ l ∈ range (r + 1), ((∑ a, ∑ b, 3 / 4 * (V (a, b) l + V (a, a) l + V (b, b) l)) + Sk l) =
      (∑ a, ∑ b, 3 / 4 * (dl r * ∑ l ∈ range (r + 1), V (a, b) l + dl r * ∑ l ∈ range (r + 1), V (a, a) l +
        dl r * ∑ l ∈ range (r + 1), V (b, b) l)) + dl r * ∑ l ∈ range (r + 1), Sk l := by
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  rw [e3] at h2
  refine h2.trans (add_le_add ?_ hSk)
  calc _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, 3 / 4 * (M + M + M) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have := hV (a, b); have := hV (a, a); have := hV (b, b); linarith
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end App

/-- **`thm:conc_k`** (overlap concentration at high temperature): `Φ` convex and independent of `R`, `D²Φ ⪯ K`,
`λK‖Q_R‖_op ≤ 1`, and a transitive orthogonal group preserving `π`. Then on `𝔖_ε`
`W_br ≤ W ≤ C_k (tr Q_R)² [(λ²αεp tr Q_R)^{−1/3} + δ^{1/3}]`, `α = n/p`. -/
theorem thm_conc_k_explicit (k : ℕ) : ∀ {n p r : ℕ} {QL QR : KM k} {SR : Set (Mat p k)} {lam K ε : ℝ}
    {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ} {𝒪 : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ)},
    (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR → 1 ≤ r → ε ∈ Set.Ioc (0 : ℝ) 1 → ConvexOn ℝ Set.univ Φ → 0 ≤ K →
    HessLe K Φ → (1 - (lam * K) • QR).PosSemidef → SymSet SR π₀ 𝒪 → ∀ s : State k, SEps r QL QR ε s →
      (Sys.mk lam π₀ fun _ => Φ).Wbr r s ≤ (Sys.mk lam π₀ fun _ => Φ).W r s ∧
      (Sys.mk lam π₀ fun _ => Φ).W r s ≤ (71424 * (k : ℝ) ^ 2 + 10 * √k + 1) * trace QR ^ 2 *
        ((lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)) := by
  intro n p r QL QR SR lam K ε π₀ Φ 𝒪 h hr hε hΦ hK hH hc1 hsym s hs
  set S : Sys n p k := Sys.mk lam π₀ fun _ => Φ
  refine ⟨(lem_skew_vanish_theta h hε hs).1, ?_⟩
  have hd := dl_pos r
  set X := (lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)
  have hlam : 0 < lam := h.hlam
  have hε0 := hε.1
  have hq := h.trQR
  have hX : 0 ≤ X := by positivity
  have hth : thetaP n p r QR S.lam ε ≤ 10 * √k * trace QR ^ 2 * X := by
    have h1 : (2 * dl r) ^ (1 / 3 : ℝ) ≤ 2 * dl r ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hd.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h2 : (0 : ℝ) ≤ (lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR) ^ (-(1 / 3) : ℝ) := by positivity
    calc thetaP n p r QR S.lam ε ≤ 5 * √k * trace QR ^ 2 * (2 * X) :=
          mul_le_mul_of_nonneg_left (by simp only [X]; linarith) (by positivity)
      _ = _ := by ring
  have hdirs : ∀ e : Fin k × Fin k, ∃ c : ℕ → ℝ, dl r * ∑ l ∈ range (r + 1), S.lev r s l
      (fun x y => (qv (vab e) (ovRR x y) - c l) ^ 2) ≤ 31744 * trace QR ^ 2 * X := fun e => by
    rcases hq.lt_or_eq with hQ | hQ
    · exact conc_dir h hr hε hΦ hK hH hc1 hsym hs hQ (vab e) (vab_sq e) (dvQ_le h.hQR e).2
    · refine ⟨fun _ => 0, le_of_eq ?_⟩
      have hz : ∀ R ∈ SR, R = 0 := fun R hR => by
        have h1 := h.frob_Rn (r := r) ((0 : Branch (Noise n p k → ℝ) r), R)
        simp only [Rn, hR, if_true] at h1
        rw [← hQ, mul_zero] at h1
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (R i b)).1
          (le_antisymm h1 (frob_self_nonneg' R))
        ext i b
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (R i b)).1 (h2 i (mem_univ i)) b (mem_univ b)
        simpa using h3
      haveI := h.prob
      obtain ⟨A, C₀, hHO⟩ := h.HnOK (r := r) hs.t
      have h0 : ∀ l ∈ range (r + 1), S.lev r s l (fun x y => (qv (vab e) (ovRR x y) - (fun _ => (0 : ℝ)) l) ^ 2) = 0 :=
        fun l hl => by
          have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
          rw [h.lev_n s l (F' := fun _ _ => 0) fun x y hx hy => by
            simp [ovRR, cg, hz _ hx, hz _ hy, qv]]
          exact hHO.lev_const expMom_gauss h.outer.nz hlr 0
      rw [Finset.sum_eq_zero h0, ← hQ]; simp
  have := W_le_dirs h hε hs hdirs
  have h3 : 0 ≤ trace QR ^ 2 * X := by positivity
  calc S.W r s ≤ 9 / 4 * k ^ 2 * (31744 * trace QR ^ 2 * X) + thetaP n p r QR S.lam ε := this
    _ ≤ 9 / 4 * k ^ 2 * (31744 * trace QR ^ 2 * X) + 10 * √k * trace QR ^ 2 * X := by linarith
    _ ≤ (71424 * k ^ 2 + 10 * √k + 1) * trace QR ^ 2 * X := by nlinarith

theorem thm_conc_k (k : ℕ) : ∃ C > 0, ∀ {n p r : ℕ} {QL QR : KM k} {SR : Set (Mat p k)} {lam K ε : ℝ}
    {π₀ : Measure (Mat p k)} {Φ : Mat n k → ℝ} {𝒪 : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ)},
    (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR → 1 ≤ r → ε ∈ Set.Ioc (0 : ℝ) 1 → ConvexOn ℝ Set.univ Φ → 0 ≤ K →
    HessLe K Φ → (1 - (lam * K) • QR).PosSemidef → SymSet SR π₀ 𝒪 → ∀ s : State k, SEps r QL QR ε s →
      (Sys.mk lam π₀ fun _ => Φ).Wbr r s ≤ (Sys.mk lam π₀ fun _ => Φ).W r s ∧
      (Sys.mk lam π₀ fun _ => Φ).W r s ≤ C * trace QR ^ 2 *
        ((lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)) := by
  exact ⟨71424 * k ^ 2 + 10 * √k + 1, by positivity, @thm_conc_k_explicit k⟩

end GaussianComparison.Cascade
