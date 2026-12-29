/-
Paper V, `app:cavity`: the rescaling of the old columns.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavVal
import GaussianComparison.Cascade.HJSliceA

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-- `v(h) = −h_0`. -/
def vO (_ : Unit) (h : Fin 1 → ℝ) : ℝ := -h 0

lemma vOOK : VOK vO 1 0 where
  lip _ := LipschitzWith.of_dist_le_mul fun h h' => by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    unfold vO
    rw [neg_sub_neg, abs_sub_comm]
    simpa using norm_le_pi_norm (h - h') 0
  v0 _ := by simp [vO]

lemma mono_one {b : ℕ → KM 1} (h0 : 0 ≤ b 0 0 0) (h : ∀ l < r, b l 0 0 ≤ b (l + 1) 0 0) : MonoT r b := by
  have hp : ∀ {M : KM 1}, 0 ≤ M 0 0 → M.PosSemidef := fun {M} hM => by
    have e : M = diagonal fun _ => M 0 0 := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    rw [e]; exact Matrix.PosSemidef.diagonal fun _ => hM
  exact ⟨hp h0, fun l hl => hp (by rw [Matrix.sub_apply]; linarith [h l hl])⟩

lemma psd_one {M : KM 1} (hM : 0 ≤ M 0 0) : M.PosSemidef := by
  have e : M = diagonal fun _ => M 0 0 := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  rw [e]; exact Matrix.PosSemidef.diagonal fun _ => hM

/-- `Σ_l ζ_l (b_l − b_{l−1}) = b_r − δ Σ_l b_l`. -/
lemma sum_zt (b : ℕ → ℝ) (r N : ℕ) : ∑ l ∈ range (N + 1), zt r l * (b l - if l = 0 then 0 else b (l - 1)) = ((N : ℝ) + 1) * dl r * b N - dl r * ∑ l ∈ range (N + 1), b l := by
  induction N with
  | zero => simp [zt]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (N + 1), if_neg (by omega), Nat.add_sub_cancel]
    unfold zt; push_cast; ring

/-- **The value of a scalar linear field.** -/
lemma FV_old {b : ℕ → KM 1} {bd : KM 1} (hb : MonoT r b) (hd : (bd - b r).PosSemidef) (f : Unit → ℝ) :
    FV r (Measure.dirac ()) vO f b bd = f () + 1 / 2 * (bd 0 0 - dl r * ∑ l ∈ range (r + 1), b l 0 0) := by
  have hP := expMom_gauss (E := Fin 1)
  set D := bd - b r
  set w : Fin 1 → ℝ := fun _ => 1
  have e1 : ∀ (ω : Branch (Fin 1 → ℝ) r) (ν : Fin 1 → ℝ), exp (TinLip.Hk 1 (vO ()) bd r b ω ν) = exp (wq b ω 0) * exp ((msq D *ᵥ w) ⬝ᵥ ν) := fun ω ν => by
    unfold TinLip.Hk vO
    rw [← exp_add]; congr 1
    simp [w, dotProduct, mulVec, D]
  have e2 : ∀ ω : Branch (Fin 1 → ℝ) r, lfE (Measure.dirac ()) (Hb (r := r) vO f b bd) ω = (f () + 1 / 2 * D 0 0) + linB (fun l => msq (b l - prevM b l) *ᵥ w) ω := fun ω => by
    unfold lfE Hb
    rw [integral_dirac, Real.log_exp]
    unfold lfE
    simp only [e1]
    rw [integral_const_mul, gauss_lin, ← exp_add, Real.log_exp]
    have h2 : (msq D *ᵥ w) ⬝ᵥ (msq D *ᵥ w) = D 0 0 := by
      have : (msq D *ᵥ w) ⬝ᵥ (msq D *ᵥ w) = w ⬝ᵥ (D *ᵥ w) := by
        conv_rhs => rw [← msq_mul_self hd]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w, ← Matrix.mulVec_transpose, msq_transpose]
      rw [this]; simp [w, dotProduct, mulVec]
    have h3 : wq b ω 0 = linB (fun l => msq (b l - prevM b l) *ᵥ w) ω := by
      unfold wq linB
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ => by simp [w, dotProduct, mulVec]
    rw [h2, h3]; ring
  have e3 : FV r (Measure.dirac ()) vO f b bd = casc (r := r) (gK 1) (fun ω => (f () + 1 / 2 * D 0 0) + linB (fun l => msq (b l - prevM b l) *ᵥ w) ω) := by
    unfold FV; rw [funext e2]
  rw [e3]
  have h0 : LipB (r := r) (M := Fin 1 → ℝ) 0 fun _ => f () + 1 / 2 * D 0 0 := fun ω ω' => by simp
  have h1 := casc_lin (r := r) le_rfl h0 fun l => msq (b l - prevM b l) *ᵥ w
  rw [h1, casc_const hP]
  have h4 : ∀ l : Fin (r + 1), (msq (b l - prevM b l) *ᵥ w) ⬝ᵥ (msq (b l - prevM b l) *ᵥ w) = b l 0 0 - if (l : ℕ) = 0 then 0 else b (l - 1) 0 0 := fun l => by
    have hpsd := hb.incr_psd (Nat.lt_succ_iff.1 l.2)
    have : (msq (b l - prevM b l) *ᵥ w) ⬝ᵥ (msq (b l - prevM b l) *ᵥ w) = w ⬝ᵥ ((b l - prevM b l) *ᵥ w) := by
      conv_rhs => rw [← msq_mul_self hpsd]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w, ← Matrix.mulVec_transpose, msq_transpose]
    rw [this]; unfold prevM; split_ifs <;> simp [w, dotProduct, mulVec]
  simp only [h4]
  rw [← Finset.sum_div, Finset.sum_range fun l => b l 0 0]
  have h5 := sum_zt (fun l => b l 0 0) r r
  rw [Finset.sum_range, Finset.sum_range fun l => b l 0 0] at h5
  rw [h5]
  have h6 : ((r : ℝ) + 1) * dl r = 1 := by unfold dl; field_simp
  rw [h6]
  have h7 : D 0 0 = bd 0 0 - b r 0 0 := Matrix.sub_apply _ _ _ _
  rw [h7]; ring

/-! ### The exponent of the rescaling -/

/-- The perturbation of the rows: `ηΣ_j g'_{ij} R_j`. -/
def DO (B : CavB k m) (η : ℝ) (q : (Fin p → Fin m) × Unit) (a : Fin k) : ℕ →₀ ℝ := rowφ B η q.1 a

/-- The coefficients of the effective scalar field. -/
def φO (B : CavB k m) (s η : ℝ) (x : ℕ × (ℕ × ℕ → ℝ)) (c : Cf r p m) (_ : Fin 1) : (ℕ × ℕ) ⊕ Unit →₀ ℝ :=
  sumF (rwF x.1 fun i => ∑ a, (-B.lam * B.G (B.y s x.2 c.2 i) a) • rowφ B η c.2 a) 0

/-- The effective deterministic part. -/
def θO (B : CavB k m) (s : ℝ) (x : ℕ × (ℕ × ℕ → ℝ)) (q : Cf r p m × Unit) : ℝ := -(B.lam / 2) * frob (RH B s x q.1.2) (Gam B q.1.2 q.1.2)

lemma DO_dot [hB : Fact B.OK] {η : ℝ} (hη : η ^ 2 * p = s ^ 2) (c c' : Fin p → Fin m) (a b : Fin k) : lc (rowφ B η c a) (rowφ B η c' b) = s ^ 2 * Gam B c c' a b := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h
    have : s ^ 2 = 0 := by rw [← hη]; simp
    rw [rowφ_dot, this]; simp
  · rw [rowφ_Gam h, hη]

/-- **The approximate exponent of the rescaling.** -/
lemma Wa_old [hB : Fact B.OK] {η : ℝ} (hη : η ^ 2 * p = s ^ 2) (q : ((ℕ × (ℕ × ℕ → ℝ)) × TX (CI k p T)) × YY ℕ Unit) (c : Cf r p m × Unit) :
    Wa B.lam B.G B.Hs (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DO B η) (fun _ _ => 0) (fun _ => 0) q c =
      Wt' vO (θO B s q.1.1) (fun c => φO B s η q.1.1 c.1) (Sum.elim q.2.1 q.2.2) c := by
  have h1 : lc (Sum.elim q.2.1 q.2.2) (φO B s η q.1.1 c.1 0) = -B.lam * ∑ i ∈ range q.1.1.1, B.G (B.y s q.1.1.2 c.1.2 i) ⬝ᵥ dl' (DO B η (c.1.2, c.2)) (rw' q.2.1 i) := by
    unfold φO
    rw [lc_sumF, lc_rwF, map_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    unfold dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]; unfold dl' DO; ring
  have h2 : ∑ i ∈ range q.1.1.1, hC B.Hs (DO B η (c.1.2, c.2)) (B.y s q.1.1.2 c.1.2 i) = 1 / 2 * frob (RH B s q.1.1 c.1.2) (Gam B c.1.2 c.1.2) := by
    unfold hC frob
    rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold RH DO
    simp only [DO_dot hη, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold Wa Wt' SA wR vO
  dsimp only
  rw [h1, Finset.sum_add_distrib, h2, map_zero]
  unfold θO; ring

/-- The covariance of the scalar field. -/
lemma φO_dot [hB : Fact B.OK] {η : ℝ} (hη : η ^ 2 * p = s ^ 2) (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Cf r p m) (a b : Fin 1) :
    lc (φO B s η x c a) (φO B s η x c' b) = B.lam ^ 2 * frob (RG B s x c.2 c'.2) (Gam B c.2 c'.2) := by
  unfold φO
  rw [sumF_dot, rwF_dot]
  have h0 : lc (⇑(0 : Unit →₀ ℝ)) (0 : Unit →₀ ℝ) = 0 := map_zero _
  rw [h0, add_zero]
  have h1 : ∀ i, lc (⇑(∑ a, (-B.lam * B.G (B.y s x.2 c.2 i) a) • rowφ B η c.2 a)) (∑ a, (-B.lam * B.G (B.y s x.2 c'.2 i) a) • rowφ B η c'.2 a) =
      ∑ a, ∑ b, B.lam ^ 2 * (s ^ 2 * (B.G (B.y s x.2 c.2 i) a * B.G (B.y s x.2 c'.2 i) b) * Gam B c.2 c'.2 a b) := fun i => by
    have := dt_sum_left (Finset.univ : Finset (Fin k)) (fun a => (-B.lam * B.G (B.y s x.2 c.2 i) a) • rowφ B η c.2 a) (∑ a, (-B.lam * B.G (B.y s x.2 c'.2 i) a) • rowφ B η c'.2 a)
    unfold dt at this
    rw [this]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 := dt_sum_right (Finset.univ : Finset (Fin k)) ((-B.lam * B.G (B.y s x.2 c.2 i) a) • rowφ B η c.2 a) fun b => (-B.lam * B.G (B.y s x.2 c'.2 i) b) • rowφ B η c'.2 b
    unfold dt at h2
    rw [h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h3 := dt_smul_left (rowφ B η c.2 a) ((-B.lam * B.G (B.y s x.2 c'.2 i) b) • rowφ B η c'.2 b) (-B.lam * B.G (B.y s x.2 c.2 i) a)
    rw [dt_smul_right (rowφ B η c.2 a) (rowφ B η c'.2 b) (-B.lam * B.G (B.y s x.2 c'.2 i) b)] at h3
    unfold dt at h3
    refine h3.trans ?_
    rw [DO_dot hη]; ring
  simp only [h1]
  unfold frob RG
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]

/-! ### The distance from the limit -/

lemma frob_n1 {A M : KM k} {A₀ : ℝ} (hA : ∀ a b, |A a b| ≤ A₀) : |frob A M| ≤ A₀ * n1 M := by
  unfold frob n1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA a b) (abs_nonneg _))

lemma frob_near {A A' M M' : KM k} {A₀ : ℝ} (hM : ∀ a b, |M a b| ≤ 1) (hA : ∀ a b, |A' a b| ≤ A₀) {x : ℝ} (hx : 0 ≤ x) :
    |frob A M - x * frob A' M'| ≤ n1 (A - x • A') + x * A₀ * n1 (M - M') := by
  have e : frob A M - x * frob A' M' = frob M (A - x • A') + x * frob A' (M - M') := by
    unfold frob
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have := frob_n1 (M := A - x • A') hM; linarith
  · rw [abs_mul, abs_of_nonneg hx, mul_assoc]; exact mul_le_mul_of_nonneg_left (frob_n1 hA) hx

/-- The limits. -/
def bO (B : CavB k m) (ℓ ρ : ℕ → KM k) (l : ℕ) : KM 1 := Matrix.of fun _ _ => B.lam ^ 2 * B.α * frob (ℓ l) (ρ l)
def bdO (B : CavB k m) (Sb Qd : KM k) : KM 1 := Matrix.of fun _ _ => B.lam ^ 2 * B.α * frob Sb Qd
def fO (B : CavB k m) (Hb' Qd : KM k) (_ : Unit) : ℝ := -(B.lam / 2) * (B.α * frob Hb' Qd)

variable [hB : Fact B.OK]

/-- The constant of `DD_old`. -/
def cD2 (B : CavB k m) : ℝ := (B.lam ^ 2 + B.lam / 2) * (1 + B.α * B.L ^ 2 + B.α * B.L)

lemma eI_nonneg {ℓ : ℕ → KM k} {Sb Hb' : KM k} (ω : OX k p T) : 0 ≤ av2 (Gs B r T z s p ω) (fun c c' => n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1))) ∧
    0 ≤ ∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • Sb) ∂Gs B r T z s p ω ∧ 0 ≤ ∫ c, n1 (RH B s ω.1 c.2 - B.α • Hb') ∂Gs B r T z s p ω :=
  ⟨integral_nonneg fun c => integral_nonneg fun c' => n1_nonneg _, integral_nonneg fun c => n1_nonneg _, integral_nonneg fun c => n1_nonneg _⟩

lemma DD_old {η : ℝ} (hη : η ^ 2 * p = s ^ 2) (hp : 0 < p) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') {ρ : ℕ → KM k} {Qd : KM k}
    (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {ω : OX k p T} (hω : IsProbabilityMeasure (Gs B r T z s p ω)) :
    DD (Gs B r T z s p ω) (Measure.dirac ()) (θO B s ω.1) (φO B s η ω.1) (fO B Hb' Qd) (bO B ℓ ρ) (bdO B Sb Qd) ≤
      cD2 B * (eCI B r T z s p ℓ Sb Hb' ω + epsI B r T z s p ρ Qd ω) := by
  have hl := hB.out.hlam
  have hα := hB.out.hα
  have hL0 := hB.out.hu.L0
  set G := Gs B r T z s p ω
  have hG := Gam_abs (B := B) hp
  have gρ : ∀ (c c' : Fin p → Fin m) {l : ℕ}, l ≤ r → |n1 (Gam B c c' - ρ l)| ≤ k ^ 2 * 2 := fun c c' l hl' => by
    rw [abs_of_nonneg (n1_nonneg _)]
    refine n1_le fun a b => ?_
    rw [Matrix.sub_apply]; refine (abs_sub _ _).trans ?_
    have := hG c c' a b; have := hL.b l hl' a b; linarith
  have gQ : ∀ (c : Fin p → Fin m), |n1 (Gam B c c - Qd)| ≤ k ^ 2 * 2 := fun c => by
    rw [abs_of_nonneg (n1_nonneg _)]
    refine n1_le fun a b => ?_
    rw [Matrix.sub_apply]; refine (abs_sub _ _).trans ?_
    have := hG c c a b; have := hL.bd a b; linarith
  have b0 : 0 ≤ k ^ 2 * (B.L ^ 2 * (s ^ 2 * ω.1.1) + B.α * B.L ^ 2) := by positivity
  -- the off-diagonal part
  have h1 : av2 G (fun c c' => ∑ d, ∑ d', |lc (φO B s η ω.1 c d) (φO B s η ω.1 c' d') - bO B ℓ ρ (meet c.1 c'.1) d d'|) ≤
      B.lam ^ 2 * av2 G (fun c c' => n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1))) + B.lam ^ 2 * (B.α * B.L ^ 2) * av2 G (fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) := by
    have a1 : ∀ c c' : Cf r p m, |n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1))| ≤ _ := fun c c' => n1_RG hR ω.1 c.2 c'.2 (meet_le c.1 c'.1)
    have a2 : ∀ c c' : Cf r p m, |n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))| ≤ _ := fun c c' => gρ c.2 c'.2 (meet_le c.1 c'.1)
    rw [← av2_lin b0 (by positivity) a1 a2]
    have a3 : ∀ c c' : Cf r p m, ∑ d, ∑ d', |lc (φO B s η ω.1 c d) (φO B s η ω.1 c' d') - bO B ℓ ρ (meet c.1 c'.1) d d'| ≤
        B.lam ^ 2 * n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1)) + B.lam ^ 2 * (B.α * B.L ^ 2) * n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1)) := fun c c' => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [φO_dot hη]
      have := frob_near (A := RG B s ω.1 c.2 c'.2) (A' := ℓ (meet c.1 c'.1)) (M := Gam B c.2 c'.2) (M' := ρ (meet c.1 c'.1)) (hG _ _) (hR.bℓ _ (meet_le c.1 c'.1)) hα.le
      have e : B.lam ^ 2 * frob (RG B s ω.1 c.2 c'.2) (Gam B c.2 c'.2) - B.lam ^ 2 * B.α * frob (ℓ (meet c.1 c'.1)) (ρ (meet c.1 c'.1)) =
          B.lam ^ 2 * (frob (RG B s ω.1 c.2 c'.2) (Gam B c.2 c'.2) - B.α * frob (ℓ (meet c.1 c'.1)) (ρ (meet c.1 c'.1))) := by ring
      show |B.lam ^ 2 * frob (RG B s ω.1 c.2 c'.2) (Gam B c.2 c'.2) - B.lam ^ 2 * B.α * frob (ℓ (meet c.1 c'.1)) (ρ (meet c.1 c'.1))| ≤ _
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := mul_le_mul_of_nonneg_left this (sq_nonneg B.lam); linarith
    have a4 : ∀ c c' : Cf r p m, |B.lam ^ 2 * n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1)) + B.lam ^ 2 * (B.α * B.L ^ 2) * n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))| ≤
        B.lam ^ 2 * (k ^ 2 * (B.L ^ 2 * (s ^ 2 * ω.1.1) + B.α * B.L ^ 2)) + B.lam ^ 2 * (B.α * B.L ^ 2) * (k ^ 2 * 2) := fun c c' => by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (a1 c c') (sq_nonneg _)
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ B.lam ^ 2 * (B.α * B.L ^ 2) by positivity)]; exact mul_le_mul_of_nonneg_left (a2 c c') (by positivity)
    exact av2_le (by positivity) (fun c c' => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      exact (a3 c c').trans ((le_abs_self _).trans (a4 c c'))) a4 a3
  have i1 := av1_int (G := G) (A := k ^ 2 * (B.L ^ 2 * (s ^ 2 * ω.1.1) + B.α * B.L ^ 2)) fun c : Cf r p m => n1_RS hR ω.1 c.2
  have i2 := av1_int (G := G) (A := k ^ 2 * 2) fun c : Cf r p m => gQ c.2
  have i3 := av1_int (G := G) (A := k ^ 2 * (B.L * (s ^ 2 * ω.1.1) + B.α * B.L)) fun c : Cf r p m => n1_RH hR ω.1 c.2
  have h2 : ∫ c, ∑ d, ∑ d', |lc (φO B s η ω.1 c d) (φO B s η ω.1 c d') - bdO B Sb Qd d d'| ∂G ≤
      B.lam ^ 2 * ∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • Sb) ∂G + B.lam ^ 2 * (B.α * B.L ^ 2) * ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂G := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun c => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      ((i1.const_mul _).add (i2.const_mul _)) (Eventually.of_forall fun c => ?_)
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [φO_dot hη]
    have := frob_near (A := RG B s ω.1 c.2 c.2) (A' := Sb) (M := Gam B c.2 c.2) (M' := Qd) (hG _ _) hR.bS hα.le
    have e : B.lam ^ 2 * frob (RG B s ω.1 c.2 c.2) (Gam B c.2 c.2) - B.lam ^ 2 * B.α * frob Sb Qd =
        B.lam ^ 2 * (frob (RG B s ω.1 c.2 c.2) (Gam B c.2 c.2) - B.α * frob Sb Qd) := by ring
    show |B.lam ^ 2 * frob (RG B s ω.1 c.2 c.2) (Gam B c.2 c.2) - B.lam ^ 2 * B.α * frob Sb Qd| ≤ _
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg B.lam); linarith
  have h3 : ∫ c, ∫ x, |θO B s ω.1 (c, x) - fO B Hb' Qd x| ∂Measure.dirac () ∂G ≤
      B.lam / 2 * ∫ c, n1 (RH B s ω.1 c.2 - B.α • Hb') ∂G + B.lam / 2 * (B.α * B.L) * ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂G := by
    simp only [integral_dirac]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i3.const_mul _) (i2.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun c => abs_nonneg _) ((i3.const_mul _).add (i2.const_mul _)) (Eventually.of_forall fun c => ?_)
    have := frob_near (A := RH B s ω.1 c.2) (A' := Hb') (M := Gam B c.2 c.2) (M' := Qd) (hG _ _) hR.bH hα.le
    have e : θO B s ω.1 (c, ()) - fO B Hb' Qd () = -(B.lam / 2) * (frob (RH B s ω.1 c.2) (Gam B c.2 c.2) - B.α * frob Hb' Qd) := by unfold θO fO; ring
    dsimp only
    rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ B.lam / 2 by positivity); linarith
  obtain ⟨p1, p2, p3⟩ := eI_nonneg (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) (ℓ := ℓ) (Sb := Sb) (Hb' := Hb') ω
  have p4 : 0 ≤ av2 G fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1)) := integral_nonneg fun c => integral_nonneg fun c' => n1_nonneg _
  have p5 : 0 ≤ ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂G := integral_nonneg fun c => n1_nonneg _
  unfold DD
  refine (add_le_add h1 (add_le_add h2 h3)).trans ?_
  unfold eCI epsI cD2
  set x1 := av2 G fun c c' => n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓ (meet c.1 c'.1))
  set x2 := ∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • Sb) ∂G
  set x3 := ∫ c, n1 (RH B s ω.1 c.2 - B.α • Hb') ∂G
  set x4 := av2 G fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))
  set x5 := ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂G
  set A := B.lam ^ 2
  set A' := B.lam / 2
  set M := B.α * B.L ^ 2
  set M' := B.α * B.L
  have hA : 0 ≤ A := sq_nonneg _
  have hA' : 0 ≤ A' := by positivity
  have hM : 0 ≤ M := by positivity
  have hM' : 0 ≤ M' := by positivity
  have q1 : A * x1 ≤ (A + A') * (1 + M + M') * x1 := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA hM, mul_nonneg hA hM', mul_nonneg hA' hM, mul_nonneg hA' hM']) p1
  have q2 : A * x2 ≤ (A + A') * (1 + M + M') * x2 := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA hM, mul_nonneg hA hM', mul_nonneg hA' hM, mul_nonneg hA' hM']) p2
  have q3 : A' * x3 ≤ (A + A') * (1 + M + M') * x3 := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA hM, mul_nonneg hA hM', mul_nonneg hA' hM, mul_nonneg hA' hM']) p3
  have q4 : A * M * x4 ≤ (A + A') * (1 + M + M') * x4 := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA hM, mul_nonneg hA hM', mul_nonneg hA' hM, mul_nonneg hA' hM']) p4
  have q5 : (A * M + A' * M') * x5 ≤ (A + A') * (1 + M + M') * x5 := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA hM, mul_nonneg hA hM', mul_nonneg hA' hM, mul_nonneg hA' hM']) p5
  linarith

lemma frob_abs {A M : KM k} {A₀ : ℝ} (h0 : 0 ≤ A₀) (hA : ∀ a b, |A a b| ≤ A₀) (hM : ∀ a b, |M a b| ≤ 1) : |frob A M| ≤ k ^ 2 * A₀ := by
  have h1 := frob_n1 (M := M) hA
  have h2 : n1 M ≤ k ^ 2 * 1 := n1_le hM
  have := mul_le_mul_of_nonneg_left h2 h0; linarith

lemma limOK_old {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') {ρ : ℕ → KM k} {Qd : KM k} (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) :
    LimOK r (max (B.lam / 2 * (B.α * (k ^ 2 * B.L))) (B.lam ^ 2 * B.α * (k ^ 2 * B.L ^ 2))) (fO B Hb' Qd) (bO B ℓ ρ) (bdO B Sb Qd) := by
  have hl := hB.out.hlam
  have hα := hB.out.hα
  have hL0 := hB.out.hu.L0
  have h3 : 0 ≤ B.lam ^ 2 * B.α := by positivity
  have hsub : ∀ {A A' M M' : KM k}, (A' - A).PosSemidef → (M' - M).PosSemidef → A.PosSemidef → M'.PosSemidef → frob A M ≤ frob A' M' := fun {A A' M M'} h1 h2 h3 h4 => by
    have a1 := frob_psd_nonneg h1 h4
    have a2 := frob_psd_nonneg h3 h2
    have e : frob A' M' = frob A M + frob (A' - A) M' + frob A (M' - M) := by
      unfold frob; simp only [← Finset.sum_add_distrib, Matrix.sub_apply]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    linarith
  have hℓp := MonoT.psd hR.mono
  have hρp := MonoT.psd hL.mono
  have hQp : Qd.PosSemidef := by have := hL.psd.add (hρp r le_rfl); simpa using this
  refine ⟨fun x => le_max_of_le_left ?_, mono_one ?_ fun l hl' => ?_, psd_one ?_, fun l hl' i j => le_max_of_le_right ?_, fun i j => le_max_of_le_right ?_⟩
  · unfold fO
    rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (frob_abs hL0 hR.bH hL.bd) hα.le) (by positivity)
  · exact mul_nonneg h3 (frob_psd_nonneg hR.mono.1 hL.mono.1)
  · exact mul_le_mul_of_nonneg_left (hsub (hR.mono.2 l hl') (hL.mono.2 l hl') (hℓp l hl'.le) (hρp _ hl')) h3
  · rw [Matrix.sub_apply]; exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (hsub hR.psd hL.psd (hℓp r le_rfl) hQp) h3)
  · show |B.lam ^ 2 * B.α * frob (ℓ l) (ρ l)| ≤ _
    rw [abs_mul, abs_of_nonneg h3]; exact mul_le_mul_of_nonneg_left (frob_abs (by positivity) (hR.bℓ l hl') (hL.b l hl')) h3
  · show |B.lam ^ 2 * B.α * frob Sb Qd| ≤ _
    rw [abs_mul, abs_of_nonneg h3]; exact mul_le_mul_of_nonneg_left (frob_abs (by positivity) hR.bS hL.bd) h3

lemma trueOK_old {η : ℝ} (hη : η ^ 2 * p = s ^ 2) (hr : 1 ≤ r) (hp : 0 < p) (hs : SOK s p) (hs1 : s ^ 2 ≤ 1) :
    TrueOK (r := r) (I := CI k p T) (S := Fin p → Fin m) (X := Unit) (Ω₀ := ℕ × (ℕ × ℕ → ℝ)) (J := (ℕ × ℕ) ⊕ Unit) (K := 1) 1 0 (B.Q p) (fun ω => θO B s ω.1) (fun ω q => φO B s η ω.1 q.1)
      (fun ω => 0 + B.lam / 2 * (k ^ 2 * B.L) * (s ^ 2 * ω.1.1)) (fun ω => 0 + B.lam ^ 2 * (k ^ 2 * B.L ^ 2) * (s ^ 2 * ω.1.1))
      (cT B 1 (1 : NNReal) 0 0 (B.lam / 2 * (k ^ 2 * B.L)) 0 (B.lam ^ 2 * (k ^ 2 * B.L ^ 2))) := by
  have hl := hB.out.hlam
  have hα := hB.out.hα
  have hL := hB.out.hu.L0
  obtain ⟨c1, c2, -, -⟩ := cE_gen (B := B) (I := CI k p T) (K := 1) hs hs1 (1 : NNReal) 0 (a₀ := 0) (a₁ := B.lam / 2 * (k ^ 2 * B.L)) (b₀ := 0)
    (b₁ := B.lam ^ 2 * (k ^ 2 * B.L ^ 2)) (by positivity) (by positivity)
  refine ⟨fun q => ?_, fun q a => ?_, fun ω q => ?_, fun ω q a => ?_, c1, c2⟩
  · have h1 : Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => θO B s x q := by
      unfold θO frob
      exact (Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => (meas_RH _ a b).mul_const _).const_mul _
    exact h1.comp measurable_fst
  · have e : ∀ q' : OX k p T × (((ℕ × ℕ) ⊕ Unit) → ℝ), lc q'.2 (φO B s η q'.1.1 q.1 a) =
        ∑ i ∈ range q'.1.1.1, ∑ a, (-B.lam * B.G (B.y s q'.1.1.2 q.1.2 i) a) * lc (rw' (fun j => q'.2 (Sum.inl j)) i) (rowφ B η q.1.2 a) := fun q' => by
      have : q'.2 = Sum.elim (fun j => q'.2 (Sum.inl j)) fun j => q'.2 (Sum.inr j) := by funext j; rcases j with j | j <;> rfl
      conv_lhs => rw [this]
      unfold φO
      rw [lc_sumF, lc_rwF, map_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
    simp only [e]
    have h2 : Measurable fun x : ℕ × (OX k p T × (((ℕ × ℕ) ⊕ Unit) → ℝ)) =>
        ∑ i ∈ range x.1, ∑ a, (-B.lam * B.G (B.y s x.2.1.1.2 q.1.2 i) a) * lc (rw' (fun j => x.2.2 (Sum.inl j)) i) (rowφ B η q.1.2 a) :=
      measurable_from_prod_countable_right fun n => Finset.measurable_fun_sum (range n) fun i _ => Finset.measurable_fun_sum _ fun a _ => by
        have h3 : Measurable fun g : ℕ × ℕ → ℝ => B.G (B.y s g q.1.2 i) a := (measurable_pi_apply a).comp (hB.out.hu.cG.measurable.comp (measurable_y B s _ i))
        have h4 : Measurable fun x : OX k p T × (((ℕ × ℕ) ⊕ Unit) → ℝ) => B.G (B.y s x.1.1.2 q.1.2 i) a := h3.comp (f := fun x : OX k p T × (((ℕ × ℕ) ⊕ Unit) → ℝ) => x.1.1.2) (by fun_prop)
        have h5 : Measurable fun x : OX k p T × (((ℕ × ℕ) ⊕ Unit) → ℝ) => lc (rw' (fun j => x.2 (Sum.inl j)) i) (rowφ B η q.1.2 a) :=
          (measurable_lc _).comp (f := fun x : OX k p T × (((ℕ × ℕ) ⊕ Unit) → ℝ) => rw' (fun j => x.2 (Sum.inl j)) i) (by unfold rw'; fun_prop)
        exact (h4.const_mul _).mul h5
    exact h2.comp (f := fun q' : OX k p T × (((ℕ × ℕ) ⊕ Unit) → ℝ) => (q'.1.1.1, q')) (by fun_prop)
  · unfold θO
    have h1 := frob_abs (A₀ := B.L * (s ^ 2 * ω.1.1)) (by positivity) (RH_abs (B := B) (s := s) ω.1 q.1.2) (Gam_abs (B := B) hp q.1.2 q.1.2)
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ B.lam / 2 by positivity); linarith
  · rw [φO_dot hη]
    have h1 := (le_abs_self _).trans (frob_abs (A₀ := B.L ^ 2 * (s ^ 2 * ω.1.1)) (by positivity) (RG_abs (B := B) (s := s) ω.1 q.1.2 q.1.2) (Gam_abs (B := B) hp q.1.2 q.1.2))
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg B.lam); linarith

/-- The limit of the rescaling increment. -/
def vOld (B : CavB k m) (r : ℕ) (ℓ : ℕ → KM k) (Sb Hb' : KM k) (ρ : ℕ → KM k) (Qd : KM k) : ℝ :=
  -(B.lam / 2) * (B.α * frob Hb' Qd) + 1 / 2 * (B.lam ^ 2 * B.α * frob Sb Qd - dl r * ∑ l ∈ range (r + 1), B.lam ^ 2 * B.α * frob (ℓ l) (ρ l))

/-- **The rescaling in the limit.** -/
theorem old_col (B : CavB k m) [hB : Fact B.OK] {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ P₀ : ℕ,
    ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ} {s η : ℝ} (hz : Z3 z) (hp : 0 < p) (hP : P₀ ≤ p) (hs : s ^ 2 * ((p : ℝ) + 1) = 1) (hη : η ^ 2 * p = s ^ 2)
    {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') {ρ : ℕ → KM k} {Qd : KM k} (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {Dt : ℝ}
    (hD : ∫ ω, (eCI B r T z s p ℓ Sb Hb' ω + epsI B r T z s p ρ Qd ω) ∂PO B T p ≤ Dt),
    Integrable (fun q => log (XX (GX r (muP p B.μ) (Measure.dirac ()) (hBx B r z s) (B.wf r T z) q.1)
      (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DO B η) (fun _ _ => 0) (fun _ => 0) q))) ((PO B T p).prod (QY ℕ Unit)) ∧
    |∫ q, log (XX (GX r (muP p B.μ) (Measure.dirac ()) (hBx B r z s) (B.wf r T z) q.1)
      (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DO B η) (fun _ _ => 0) (fun _ => 0) q)) ∂(PO B T p).prod (QY ℕ Unit) -
        vOld B r ℓ Sb Hb' ρ Qd| ≤ ε + K₀ * Dt := by
  have hl := hB.out.hlam
  have hα := hB.out.hα
  have hL0 := hB.out.hu.L0
  obtain ⟨K₀, hK₀, key⟩ := inc_step (vOOK) (Ψ₁ := fun _ => 1) (Ψ₂ := fun _ => 1) (by simp) (by simp)
    (cT B 1 (1 : NNReal) 0 0 (B.lam / 2 * (k ^ 2 * B.L)) 0 (B.lam ^ 2 * (k ^ 2 * B.L ^ 2)))
    (max (B.lam / 2 * (B.α * (k ^ 2 * B.L))) (B.lam ^ 2 * B.α * (k ^ 2 * B.L ^ 2))) (half_pos hε)
  set C := cI B 0 0
  have hC : 0 ≤ C := cI_nonneg _ _
  set t₀ := 256 * (C + 1) / ε
  have ht : 0 < t₀ := by positivity
  obtain ⟨P₀, hP₀⟩ := τp_small (2 * t₀ * cJ B + K₀ * 0) (show 0 < ε / 4 by positivity)
  have hcD : 0 ≤ cD2 B := by unfold cD2; positivity
  refine ⟨K₀ * cD2 B, by positivity, P₀, ?_⟩
  intro t r hr T z p s η hz hp hP hs hη ℓ Sb Hb' hR ρ Qd hL Dt hD
  obtain ⟨hs2, hs0, hs1, hsi⟩ := scale_facts hs
  have h := incOK_gen (B := B) (r := r) (p := p) (X := Unit) (J₁ := ℕ) (J₂ := Unit) hs2 hs0 hs1 (D := DO B η) (fun q a => by
      unfold DO
      rw [DO_dot hη]
      have := (le_abs_self _).trans (Gam_abs (B := B) hp q.1 q.1 a a)
      have := mul_le_mul_of_nonneg_left this (sq_nonneg s); linarith) (X₀ := fun _ _ => 0) (fun _ => measurable_const) (CX := 0) (fun _ q => by simp)
      (χ := fun _ => 0) (V₀ := 0) (fun q => (map_zero _).le)
  have iE := (eCI_int (B := B) (T := T) (z := z) hR hs2 hs1).add (epsI_int (B := B) (r := r) (T := T) (z := z) (s := s) hp hL.b hL.bd)
  have hDD : ∫ ω : OX k p T, DD (GS (r := r) (muP p B.μ) (hBx B r z s ω.1) (B.wf r T z) ω.2) (Measure.dirac ()) (θO B s ω.1) (φO B s η ω.1) (fO B Hb' Qd) (bO B ℓ ρ) (bdO B Sb Qd)
      ∂(B.Q p).prod (treeLaw (Pg (CI k p T))) ≤ cD2 B * Dt + 0 * τp p := by
    refine (integral_mono_of_nonneg (g := fun ω => cD2 B * (eCI B r T z s p ℓ Sb Hb' ω + epsI B r T z s p ρ Qd ω)) (Eventually.of_forall fun ω => ?_)
      (iE.const_mul _) ?_).trans ?_
    · unfold DD av2; positivity
    · filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
      exact DD_old hη hp hR hL hω
    · rw [integral_const_mul, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left hD hcD
  obtain ⟨-, -, j3, j4⟩ := cE_gen (B := B) (I := CI k p T) (K := 1) hs2 hs1 (1 : NNReal) 0 (a₀ := 0) (a₁ := B.lam / 2 * (k ^ 2 * B.L)) (b₀ := 0)
    (b₁ := B.lam ^ 2 * (k ^ 2 * B.L ^ 2)) (by positivity) (by positivity)
  have hmc : ∀ (c c' : Cf r p m) (a a' : Fin 1), Measurable fun ω : OX k p T => lc (φO B s η ω.1 c a) (φO B s η ω.1 c' a') := fun c c' a a' => by
    simp only [φO_dot hη]
    have : Measurable fun x : ℕ × (ℕ × ℕ → ℝ) => frob (RG B s x c.2 c'.2) (Gam B c.2 c'.2) := by
      unfold frob; exact Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => (meas_RG _ _ a b).mul_const _
    exact (this.const_mul _).comp measurable_fst
  have hTr := trueOK_old (B := B) (T := T) hη hr hp hs2 hs1
  have hLim := limOK_old hR hL
  have hW : ∀ (q : ((ℕ × (ℕ × ℕ → ℝ)) × TX (CI k p T)) × YY ℕ Unit) (c : Cf r p m × Unit), _ := Wa_old (B := B) (T := T) hη
  have K1 := key hr (π₀ := muP p B.μ) (πX := Measure.dirac ()) (h₀ := hBx B r z s) (fun c => meas_hBx hr c) (B.wf r T z) h (θ := fun ω => θO B s ω.1) (φ := fun ω => φO B s η ω.1)
    (Θ := fun ω => 0 + B.lam / 2 * (k ^ 2 * B.L) * (s ^ 2 * ω.1.1)) (V := fun ω => 0 + B.lam ^ 2 * (k ^ 2 * B.L ^ 2) * (s ^ 2 * ω.1.1)) hW hTr j3 j4 hmc hLim
    (Dt := cD2 B * Dt + 0 * τp p) hDD (t := t₀) ht
  obtain ⟨k1, k2, -⟩ := K1
  have hτ := hP₀ p hP
  obtain ⟨-, -, -, τ0, τ1, -⟩ := pow34 hp
  have τ1' : s ^ 2 ≤ τp p := by rw [hsi]; exact τ1
  have err : 4 * (t₀ / 2 * (cJ B * s ^ 2) + 8 * C / t₀) + (ε / 2 + K₀ * (cD2 B * Dt + 0 * τp p)) ≤ ε + K₀ * cD2 B * Dt := arith_new (D := 0) (a := cD2 B) (Dt := Dt) hε hC (cJ_nonneg (B := B)) τ1' hτ
  have e0 : 0 ≤ t₀ / 2 * (cJ B * s ^ 2) + 8 * C / t₀ := by have := cJ_nonneg (B := B); positivity
  have eF : FV r (Measure.dirac ()) vO (fO B Hb' Qd) (bO B ℓ ρ) (bdO B Sb Qd) = vOld B r ℓ Sb Hb' ρ Qd := FV_old hLim.mono hLim.psd _
  rw [eF] at k2
  exact ⟨k1, k2.trans (le_trans (by linarith) err)⟩

end GaussianComparison.Cascade.Cav
