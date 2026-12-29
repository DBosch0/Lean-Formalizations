/-
Paper V, `app:cavity`: connecting the overlap bounds (`CavE`), the row averages (`CavRowC`), and the limit matrices
`ℓB`, `SbB`, `HbB` with their `RowLim`, `QL`, and trace bounds.
-/
import GaussianComparison.Cascade.CavE

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise Topology NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-! ### `LimOK` for `(rhB, Qty B.V nuB)` -/

section LimRh

variable [hB : Fact B.OK]

lemma Qty_simplex_abs {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) (a b : Fin k) :
    |Qty B.V ν a b| ≤ 1 := by
  unfold Qty
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x : Fin m, |ν x * (B.V x a * B.V x b)|
      ≤ ∑ x : Fin m, ν x * 1 := Finset.sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (hν.1 x), abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_one₀ (V_abs hB.out x a) (abs_nonneg _) (V_abs hB.out x b)) (hν.1 x)
    _ = 1 := by simp [hν.2]

lemma Qty_Gam_self (hp : 0 < p) (c : Fin p → Fin m) : Gam B c c = Qty B.V (typ c) := by
  ext a b
  unfold Gam Qty
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  exact avg_typ hp c fun x => B.V x a * B.V x b

lemma Qty_near {ν ν' : Fin m → ℝ} (a b : Fin k) :
    |Qty B.V ν a b - Qty B.V ν' a b| ≤ ∑ x, |ν x - ν' x| := by
  unfold Qty
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_mul]; exact mul_le_one₀ (V_abs hB.out x a) (abs_nonneg _) (V_abs hB.out x b))

lemma rhB_abs (hr : 1 ≤ r) (hp : 0 < p) {l : ℕ} (hl : l ≤ r) (a b : Fin k) :
    |rhB B r T z s p l a b| ≤ 1 := by
  have := muP_prob (B := B) hB.out.hV p
  have hd := dl_pos r
  have h1 : κl B r T z s p (fun _ _ => (1 : ℝ)) l = 1 := by
    rw [(κl_lev hr (A := 1) (fun _ _ => by simp) hl).2]
    have e : ∀ x, lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) l (fun _ _ => (1 : ℝ)) = 1 := fun x => by
      obtain ⟨K, C, hK⟩ := H_HOK B r T z s (p := p) x
      exact hK.lev_const expMom_Pg muP_ne hl (1 : ℝ)
    simp_rw [e, integral_const, probReal_univ, one_smul]
  unfold rhB
  rw [Matrix.of_apply, ← h1]
  unfold κl
  rw [abs_mul, abs_of_pos (inv_pos.2 hd)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hd).le
  have i1 : Integrable (fun q : Cf r p m × Cf r p m => if meet q.1.1 q.2.1 = l then Gam B q.1.2 q.2.2 a b else 0) (P2 B r T z s p) :=
    bdd_int (A := 1) fun q => by split_ifs; exacts [Gam_abs hp _ _ _ _, by simp]
  have i2 : Integrable (fun q : Cf r p m × Cf r p m => if meet q.1.1 q.2.1 = l then (1 : ℝ) else 0) (P2 B r T z s p) :=
    bdd_int (A := 1) fun q => by split_ifs <;> simp
  exact abs_integral_le_integral_abs.trans (integral_mono i1.abs i2 fun q => by
    split_ifs; exacts [Gam_abs hp _ _ _ _, by simp])

lemma Qty_nuB_eq_tlt (hr : 1 ≤ r) (hp : 0 < p) (a b : Fin k) :
    Integrable (fun x => tlt (Pg (CI k p T)) (lfE (muP p B.μ) (B.H r T z s (p := p) x))
      (av (muP p B.μ) (B.H r T z s (p := p) x) fun u => Gam B u.2 u.2 a b)) (B.Q p) ∧
    Qty B.V (nuB B r T z s p) a b =
      ∫ x, tlt (Pg (CI k p T)) (lfE (muP p B.μ) (B.H r T z s (p := p) x))
        (av (muP p B.μ) (B.H r T z s (p := p) x) fun u => Gam B u.2 u.2 a b) ∂B.Q p := by
  have h1 : Qty B.V (nuB B r T z s p) a b = ∫ q, Gam B q.1.2 q.1.2 a b ∂P2 B r T z s p := by
    have e1 : ∀ q : Cf r p m × Cf r p m, Gam B q.1.2 q.1.2 a b = ∑ x : Fin m, typ q.1.2 x * (B.V x a * B.V x b) := fun q => by
      rw [Qty_Gam_self hp]; unfold Qty; simp [vecMulVec_apply]
    simp_rw [e1]
    rw [integral_finsetSum _ fun x _ => (bdd_int fun q : Cf r p m × Cf r p m => typ_abs q.1.2 x).mul_const _]
    unfold Qty; simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_mul_const, nuB_P2 hr]
  have h2 := κl_lev (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) hr
    (F := fun c _ => Gam B c c a b) (A := 1) (fun c _ => Gam_abs hp c c a b) (l := r) le_rfl
  have e2 : κl B r T z s p (fun c _ => Gam B c c a b) r = ∫ q, Gam B q.1.2 q.1.2 a b ∂P2 B r T z s p := by
    rw [h2.2]
    have h3 : ∀ x, lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) r (fun u _ => Gam B u.2 u.2 a b) =
        tlt (Pg (CI k p T)) (lfE (muP p B.μ) (B.H r T z s (p := p) x))
          (av (muP p B.μ) (B.H r T z s (p := p) x) fun u => Gam B u.2 u.2 a b) := fun x => by
      obtain ⟨K, C, hK⟩ := H_HOK B r T z s (p := p) x
      exact lev_one expMom_Pg (muP_ne (B := B)) hK le_rfl
        ⟨(measurable_of_countable fun c : Fin p → Fin m => Gam B c c a b).comp measurable_snd, fun u => Gam_abs hp u.2 u.2 a b⟩
    -- also via `PP_tree` for `F _ c _ = Gam B c c a b`
    have h4 := PP_tree (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) hr
      (F := fun _ c _ => Gam B c c a b) (A := 1) (fun _ c _ => Gam_abs hp c c a b)
    rw [h4.2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e3 : ∀ l ≤ r, lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) l (fun u _ => Gam B u.2 u.2 a b) =
        tlt (Pg (CI k p T)) (lfE (muP p B.μ) (B.H r T z s (p := p) x))
          (av (muP p B.μ) (B.H r T z s (p := p) x) fun u => Gam B u.2 u.2 a b) := fun l hl => by
      obtain ⟨K, C, hK⟩ := H_HOK B r T z s (p := p) x
      exact lev_one expMom_Pg (muP_ne (B := B)) hK hl
        ⟨(measurable_of_countable fun c : Fin p → Fin m => Gam B c c a b).comp measurable_snd, fun u => Gam_abs hp u.2 u.2 a b⟩
    have hsum : ∑ l ∈ range (r + 1), lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) l (fun u _ => Gam B u.2 u.2 a b) =
        ∑ _l ∈ range (r + 1), tlt (Pg (CI k p T)) (lfE (muP p B.μ) (B.H r T z s (p := p) x))
          (av (muP p B.μ) (B.H r T z s (p := p) x) fun u => Gam B u.2 u.2 a b) :=
      Finset.sum_congr rfl fun l hl => e3 l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
    change lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) r (fun u _ => Gam B u.2 u.2 a b) =
      dl r * ∑ l ∈ range (r + 1), lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) l (fun u _ => Gam B u.2 u.2 a b)
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    have hdl : dl r * ((r : ℝ) + 1) = 1 := by unfold dl; field_simp
    have : dl r * ↑(r + 1) = 1 := by push_cast; exact hdl
    rw [this, one_mul, h3 x]
  have e4 : (fun x => lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) r fun u _ => Gam B u.2 u.2 a b) =
      fun x => tlt (Pg (CI k p T)) (lfE (muP p B.μ) (B.H r T z s (p := p) x))
        (av (muP p B.μ) (B.H r T z s (p := p) x) fun u => Gam B u.2 u.2 a b) := funext fun x => by
    obtain ⟨K, C, hK⟩ := H_HOK B r T z s (p := p) x
    exact lev_one expMom_Pg (muP_ne (B := B)) hK le_rfl
      ⟨(measurable_of_countable fun c : Fin p → Fin m => Gam B c c a b).comp measurable_snd, fun u => Gam_abs hp u.2 u.2 a b⟩
  rw [e4] at h2
  exact ⟨h2.1, by rw [h1, ← e2, h2.2]⟩

/-- `(rhB, Qty B.V nuB)` satisfies `LimOK r 1 0`. -/
theorem limOK_rhB (hr : 1 ≤ r) (hp : 0 < p) :
    LimOK r 1 (fun _ : Unit => (0 : ℝ)) (rhB B r T z s p) (Qty B.V (nuB B r T z s p)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hgl : ∀ x, MonoT r (fun l => Matrix.of fun a b => lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) l
      fun u v => Gam B u.2 v.2 a b) ∧
    ((Matrix.of fun a b => tlt (Pg (CI k p T)) (lfE (muP p B.μ) (B.H r T z s (p := p) x))
        (av (muP p B.μ) (B.H r T z s (p := p) x) fun u => Gam B u.2 u.2 a b)) -
      Matrix.of fun a b => lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) r
        fun u v => Gam B u.2 v.2 a b).PosSemidef := fun x => by
    obtain ⟨K, C, hK⟩ := H_HOK B r T z s (p := p) x
    have hf : ∀ (j : Fin p) (a : Fin k), OB 1 fun u : Branch (CI k p T → ℝ) r × (Fin p → Fin m) => B.V (u.2 j) a :=
      fun j a => ⟨(measurable_of_countable fun c : Fin p → Fin m => B.V (c j) a).comp measurable_snd, fun u => V_abs hB.out _ _⟩
    exact gram_lev hK expMom_Pg (muP_ne (B := B)) (f := fun u => Matrix.of fun j a => B.V (u.2 j) a) hp' hf
  have hM_int : ∀ l ≤ r, ∀ a b, Integrable (fun x => lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) l
      fun u v => Gam B u.2 v.2 a b) (B.Q p) := fun l hl a b =>
    (κl_lev hr (fun c c' => Gam_abs hp c c' a b) hl).1
  have hM_eq : ∀ l ≤ r, ∀ a b, rhB B r T z s p l a b =
      ∫ x, lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) l fun u v => Gam B u.2 v.2 a b ∂B.Q p := fun l hl a b => by
    unfold rhB; rw [Matrix.of_apply]; exact (κl_lev hr (fun c c' => Gam_abs hp c c' a b) hl).2
  have hQ_int := fun a b => (Qty_nuB_eq_tlt (B := B) (r := r) (T := T) (z := z) (s := s) hr hp a b).1
  have hQ_eq := fun a b => (Qty_nuB_eq_tlt (B := B) (r := r) (T := T) (z := z) (s := s) hr hp a b).2
  have psd_int : ∀ {M : (ℕ × (ℕ × ℕ → ℝ)) → KM k} {M0 : KM k},
      (∀ x, (M x).PosSemidef) → (∀ a b, Integrable (fun x => M x a b) (B.Q p)) →
      (∀ a b, M0 a b = ∫ x, M x a b ∂B.Q p) → M0.PosSemidef := fun {M M0} hP hI hE => by
    refine psd_of_quad (fun a b => ?_) (fun v => ?_)
    · rw [hE a b, hE b a]
      exact integral_congr_ae (Eventually.of_forall fun x => (hP x).isHermitian.apply b a)
    · simp_rw [hE]
      have e : ∑ a, ∑ b, v a * (∫ x, M x a b ∂B.Q p) * v b = ∫ x, (∑ a, ∑ b, v a * M x a b * v b) ∂B.Q p := by
        rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ((hI a b).const_mul _).mul_const _]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun b _ => ((hI a b).const_mul _).mul_const _]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_mul_const, integral_const_mul]
      rw [e]
      refine integral_nonneg fun x => ?_
      have := Matrix.PosSemidef.dotProduct_mulVec_nonneg (hP x) v
      simpa [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm] using this
  refine ⟨fun _ => by simp, ⟨?_, fun l hl => ?_⟩, ?_, fun l hl a b => rhB_abs hr hp hl a b,
    fun a b => Qty_simplex_abs (nuB_simplex hr hp) a b⟩
  · exact psd_int (fun x => (hgl x).1.1) (hM_int 0 (Nat.zero_le r)) (hM_eq 0 (Nat.zero_le r))
  · exact psd_int (fun x => (hgl x).1.2 l hl) (fun a b => (hM_int (l + 1) hl a b).sub (hM_int l hl.le a b))
      (fun a b => by rw [Matrix.sub_apply, hM_eq (l + 1) hl a b, hM_eq l hl.le a b, ← integral_sub (hM_int (l + 1) hl a b) (hM_int l hl.le a b)]; rfl)
  · exact psd_int (fun x => (hgl x).2) (fun a b => (hQ_int a b).sub (hM_int r le_rfl a b))
      (fun a b => by rw [Matrix.sub_apply, hQ_eq a b, hM_eq r le_rfl a b, ← integral_sub (hQ_int a b) (hM_int r le_rfl a b)]; rfl)

/-- `epsO` bound from conditional variances (`sync_B`) and type deviation (`eTI`). -/
theorem epsO_of_dev (hr : 1 ≤ r) (hp : 0 < p) {e1 e2 : ℝ}
    (h1 : ∀ d : Dir k, dl r * ∑ l ∈ range (r + 1), condVarK (PO B T p) (Gs B r T z s p) (fun _ => B.Kr d) l ≤ e1)
    (h2 : ∫ ω, eTI B r T z s p (nuB B r T z s p) ω ∂PO B T p ≤ e2) :
    epsO B r T z s p (rhB B r T z s p) (Qty B.V (nuB B r T z s p)) ≤
      k ^ 2 * (2 * (2 * (B.CK * (√e1 + 2 * e2)) + √(thB B r p)) + e2) := by
  have hL := limOK_rhB (B := B) (r := r) (T := T) (z := z) (s := s) hr hp
  set ρ := rhB B r T z s p
  set Qd := Qty B.V (nuB B r T z s p)
  have i1 : Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ω) fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) (PO B T p) := by
    refine (integrable_const ((k : ℝ) ^ 2 * 2)).mono' (meas_avG (fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1)))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine av2_abs (by positivity) fun c c' => ?_
    rw [abs_of_nonneg (n1_nonneg _)]
    exact n1_le fun a b => by rw [Matrix.sub_apply]; exact (abs_sub _ _).trans (by linarith [Gam_abs (B := B) hp c.2 c'.2 a b, hL.b _ (meet_le c.1 c'.1) a b])
  have i2 : Integrable (fun ω : OX k p T => ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂Gs B r T z s p ω) (PO B T p) := by
    have hm2 : Measurable fun ω : OX k p T => ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂Gs B r T z s p ω :=
      meas_avg (F := fun (_ : OX k p T) (c : Cf r p m) => n1 (Gam B c.2 c.2 - Qd)) meas_Gs (fun _ => measurable_const)
    refine (integrable_const ((k : ℝ) ^ 2 * 2)).mono' hm2.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact avg_le (by positivity) fun c => by
      rw [abs_of_nonneg (n1_nonneg _)]
      exact n1_le fun a b => by rw [Matrix.sub_apply]; exact (abs_sub _ _).trans (by linarith [Gam_abs (B := B) hp c.2 c.2 a b, hL.bd a b])
  have e_split : epsO B r T z s p ρ Qd =
      (∫ ω, av2 (Gs B r T z s p ω) (fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) ∂PO B T p) +
      (∫ ω, ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂Gs B r T z s p ω ∂PO B T p) := integral_add i1 i2
  rw [e_split]
  -- Part 1: off-diagonal overlaps via `Gam_small`
  have hpart1 : ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) ∂PO B T p ≤
      k ^ 2 * (2 * (2 * (B.CK * (√e1 + 2 * e2)) + √(thB B r p))) := by
    rw [← PP_int hr (F := fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) (A := k ^ 2 * 2) fun c c' => by
      rw [abs_of_nonneg (n1_nonneg _)]
      exact n1_le fun a b => by rw [Matrix.sub_apply]; exact (abs_sub _ _).trans (by linarith [Gam_abs (B := B) hp c.2 c'.2 a b, hL.b _ (meet_le c.1 c'.1) a b])]
    unfold n1
    rw [integral_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun b _ =>
      bdd_int (A := 2) fun q : Cf r p m × Cf r p m => by
        rw [abs_abs, Matrix.sub_apply]
        exact (abs_sub _ _).trans (by linarith [Gam_abs (B := B) hp q.1.2 q.2.2 a b, hL.b _ (meet_le q.1.1 q.2.1) a b])]
    calc ∑ a : Fin k, ∫ q, ∑ b : Fin k, |(Gam B q.1.2 q.2.2 - ρ (meet q.1.1 q.2.1)) a b| ∂P2 B r T z s p
        = ∑ a : Fin k, ∑ b : Fin k, ∫ q, |(Gam B q.1.2 q.2.2 - ρ (meet q.1.1 q.2.1)) a b| ∂P2 B r T z s p :=
          Finset.sum_congr rfl fun a _ => integral_finsetSum Finset.univ fun b _ =>
            bdd_int (A := 2) fun q : Cf r p m × Cf r p m => by
              rw [abs_abs, Matrix.sub_apply]
              exact (abs_sub _ _).trans (by linarith [Gam_abs (B := B) hp q.1.2 q.2.2 a b, hL.b _ (meet_le q.1.1 q.2.1) a b])
      _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, (2 * (2 * (B.CK * (√e1 + 2 * e2)) + √(thB B r p))) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Gam_small hr hp h1 h2 a b
      _ = _ := by simp; ring
  -- Part 2: diagonal overlaps via `Qty_near`
  have hpart2 : ∫ ω, ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂Gs B r T z s p ω ∂PO B T p ≤ k ^ 2 * e2 := by
    have hpt : ∀ ω, ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂Gs B r T z s p ω ≤ k ^ 2 * eTI B r T z s p (nuB B r T z s p) ω := fun ω => by
      unfold eTI
      rw [← integral_const_mul]
      have hG1 : Integrable (fun c : Cf r p m => n1 (Gam B c.2 c.2 - Qd)) (Gs B r T z s p ω) :=
        av1_int (G := Gs B r T z s p ω) (A := (k : ℝ) ^ 2 * 2) fun c => by
          rw [abs_of_nonneg (n1_nonneg _)]
          exact n1_le fun a b => by rw [Matrix.sub_apply]; exact (abs_sub _ _).trans (by linarith [Gam_abs (B := B) hp c.2 c.2 a b, hL.bd a b])
      have hG2 : Integrable (fun c : Cf r p m => (k : ℝ) ^ 2 * ∑ x, |typ c.2 x - nuB B r T z s p x|) (Gs B r T z s p ω) :=
        (av1_int (G := Gs B r T z s p ω) (A := m) fun c => eTI_bd (simplex_01 (nuB_simplex hr hp)) c.2).const_mul _
      refine integral_mono hG1 hG2 fun c => ?_
      rw [Qty_Gam_self hp]
      exact n1_le fun a b => by rw [Matrix.sub_apply]; exact Qty_near (B := B) a b
    calc _ ≤ ∫ ω, k ^ 2 * eTI B r T z s p (nuB B r T z s p) ω ∂PO B T p :=
          integral_mono i2 ((eTI_int (simplex_01 (nuB_simplex hr hp))).const_mul _) hpt
      _ = k ^ 2 * ∫ ω, eTI B r T z s p (nuB B r T z s p) ω ∂PO B T p := integral_const_mul _ _
      _ ≤ k ^ 2 * e2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

end LimRh

/-! ### Row limit matrices `ℓB`, `SbB`, `HbB` -/

section RowMats

variable [hB : Fact B.OK]

/-- Level averages `ℓ_l` of one row's gradient outer product `∇u(y¹)∇u(y²)ᵀ`. -/
def ℓB (B : CavB k m) (r : ℕ) (ρ : ℕ → KM k) (Qd : KM k) (l : ℕ) : KM k :=
  if B.L = 0 then 0 else Matrix.of fun a b =>
    B.L ^ 2 * FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) l

/-- Single-replica average `Σ̄` of `∇u(y)∇u(y)ᵀ`. -/
def SbB (B : CavB k m) (r : ℕ) (ρ : ℕ → KM k) (Qd : KM k) : KM k :=
  if B.L = 0 then 0 else Matrix.of fun a b =>
    B.L ^ 2 * FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) r

/-- Single-replica average `H̄` of `D²u(y)`. -/
def HbB (B : CavB k m) (r : ℕ) (ρ : ℕ → KM k) (Qd : KM k) : KM k :=
  if B.L = 0 then 0 else Matrix.of fun a b =>
    B.L * FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) r

/-- `nav` for a single row (`X = Unit`, `v = lam * u`). -/
private abbrev navR (B : CavB k m) (r : ℕ) (ρ : ℕ → KM k) (Qd : KM k) (Ψ : (Fin k → ℝ) → ℝ)
    (q : Branch (Fin k → ℝ) r × Unit) : ℝ :=
  nav (r := r) (fun (_ : Unit) h => B.lam * B.u h) ρ Qd (fun _ => Ψ) q

private abbrev HbR (B : CavB k m) (r : ℕ) (ρ : ℕ → KM k) (Qd : KM k) : Branch (Fin k → ℝ) r → Unit → ℝ :=
  Hb (r := r) (fun (_ : Unit) h => B.lam * B.u h) (fun _ => 0) ρ Qd

private lemma navR_scale (ρ : ℕ → KM k) (Qd : KM k) (c : ℝ) (Ψ : (Fin k → ℝ) → ℝ) (q : Branch (Fin k → ℝ) r × Unit) :
    navR B r ρ Qd (fun h => c * Ψ h) q = c * navR B r ρ Qd Ψ q := by
  unfold navR nav
  have e : ∀ ν, c * Ψ (wq ρ q.1 + msq (Qd - ρ r) *ᵥ ν) * exp (TinLip.Hk 1 (B.lam * B.u ·) Qd r ρ q.1 ν) =
      c * (Ψ (wq ρ q.1 + msq (Qd - ρ r) *ᵥ ν) * exp (TinLip.Hk 1 (B.lam * B.u ·) Qd r ρ q.1 ν)) := fun ν => by ring
  simp_rw [e, integral_const_mul, mul_div_assoc]

private lemma navR_one (ρ : ℕ → KM k) (Qd : KM k) (q : Branch (Fin k → ℝ) r × Unit) :
    navR B r ρ Qd (fun _ => 1) q = 1 := by
  unfold navR nav
  simp only [one_mul]
  have hi := TinExt.int_leaf ((rowVOK (B := B)).lip ()) zero_le_one Qd ρ q.1
  exact div_self (integral_exp_pos hi).ne'

private lemma leaf_var_nonneg (ρ : ℕ → KM k) (Qd : KM k) (hLp : 0 < B.L) (v : Fin k → ℝ)
    (u : Branch (Fin k → ℝ) r × Unit) :
    0 ≤ ∑ a, ∑ b, (v a * v b) * (navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u -
      navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u) := by
  have hL2p : 0 < B.L ^ 2 := sq_pos_of_pos hLp
  set γ := gaussV (E := Fin k) 1
  set H0 : (Fin k → ℝ) → ℝ := TinLip.Hk 1 (B.lam * B.u ·) Qd r ρ u.1
  have hi := TinExt.int_leaf ((rowVOK (B := B)).lip ()) zero_le_one Qd ρ u.1
  have hZ : 0 < ∫ ν, exp (H0 ν) ∂γ := integral_exp_pos hi
  have : IsProbabilityMeasure (γ.tilted H0) := isProbabilityMeasure_tilted hi
  set g : (Fin k → ℝ) → ℝ := fun ν => ∑ a, v a * (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a / B.L)
  have hc_y : Continuous fun ν : Fin k → ℝ => wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν := by fun_prop
  have hcG : ∀ a, Continuous fun h => B.G h a / B.L := fun a => ((continuous_apply a).comp hB.out.hu.cG).div_const _
  have hbG : ∀ a h, |B.G h a / B.L| ≤ 1 := fun a h => by
    rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a
  have hcG2 : ∀ a b, Continuous fun h => B.G h a * B.G h b / B.L ^ 2 := fun a b =>
    (((continuous_apply a).comp hB.out.hu.cG).mul ((continuous_apply b).comp hB.out.hu.cG)).div_const _
  have hbG2 : ∀ a b h, |B.G h a * B.G h b / B.L ^ 2| ≤ 1 := fun a b h => by
    rw [abs_div, abs_of_pos hL2p, div_le_one hL2p, abs_mul, pow_two]
    exact mul_le_mul (hB.out.hu.bG h a) (hB.out.hu.bG h b) (abs_nonneg _) hB.out.hu.L0
  have hnav_t : ∀ {Ψ : (Fin k → ℝ) → ℝ}, Continuous Ψ → (∀ h, |Ψ h| ≤ 1) →
      navR B r ρ Qd Ψ u = ∫ ν, Ψ (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) ∂γ.tilted H0 := fun {Ψ} hΨ bΨ => by
    unfold navR nav
    rw [integral_tilted_eq, div_eq_inv_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ν => mul_comm _ _)
  have hg_cont : Continuous g := continuous_finsetSum Finset.univ fun a _ => continuous_const.mul ((hcG a).comp hc_y)
  have hg_bd : ∀ ν, |g ν| ≤ ∑ a, |v a| := fun ν =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hbG a _))
  have hsq_le : (∫ ν, g ν ∂γ.tilted H0) ^ 2 ≤ ∫ ν, g ν ^ 2 ∂γ.tilted H0 :=
    _root_.GaussianComparison.Annealed.ES.sq_integral_le
      (MemLp.of_bound hg_cont.aestronglyMeasurable (∑ a, |v a|) (Eventually.of_forall hg_bd))
  have hm1 : ∫ ν, g ν ∂γ.tilted H0 = ∑ a, v a * navR B r ρ Qd (fun h => B.G h a / B.L) u := by
    have hi_a : ∀ a, Integrable (fun ν => v a * (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a / B.L)) (γ.tilted H0) := fun a =>
      (integrable_const |v a|).mono' (continuous_const.mul ((hcG a).comp hc_y)).aestronglyMeasurable
        (Eventually.of_forall fun ν => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hbG a _))
    rw [integral_finsetSum Finset.univ fun a _ => hi_a a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, hnav_t (hcG a) (hbG a)]
  have hm2 : ∫ ν, g ν ^ 2 ∂γ.tilted H0 =
      ∑ a, ∑ b, (v a * v b) * navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u := by
    have e : (fun ν => g ν ^ 2) = fun ν => ∑ a, ∑ b, (v a * v b) *
        (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a * B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b / B.L ^ 2) := by
      funext ν; simp only [g, pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hi_ab : ∀ a b, Integrable (fun ν => (v a * v b) *
        (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a * B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b / B.L ^ 2)) (γ.tilted H0) := fun a b =>
      (integrable_const |v a * v b|).mono' (continuous_const.mul ((hcG2 a b).comp hc_y)).aestronglyMeasurable
        (Eventually.of_forall fun ν => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hbG2 a b _))
    rw [e, integral_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun b _ => hi_ab a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum Finset.univ fun b _ => hi_ab a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, hnav_t (hcG2 a b) (hbG2 a b)]
  have hsub : (∑ a, ∑ b, (v a * v b) * (navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u -
      navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u)) =
      (∫ ν, g ν ^ 2 ∂γ.tilted H0) - (∫ ν, g ν ∂γ.tilted H0) ^ 2 := by
    rw [hm2, hm1]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hsub]
  exact sub_nonneg.2 hsq_le

/-- `ℓB`, `SbB`, `HbB` satisfy `RowLim B r`. -/
theorem rowLim_B (hr : 1 ≤ r) {ρ : ℕ → KM k} {Qd : KM k} :
    RowLim B r (ℓB B r ρ Qd) (SbB B r ρ Qd) (HbB B r ρ Qd) := by
  by_cases hL0 : B.L = 0
  · refine ⟨⟨by simp only [ℓB, if_pos hL0]; exact Matrix.PosSemidef.zero,
      fun _ _ => by simp only [ℓB, if_pos hL0, sub_self]; exact Matrix.PosSemidef.zero⟩,
      by simp only [ℓB, SbB, if_pos hL0, sub_self]; exact Matrix.PosSemidef.zero,
      fun _ _ _ _ => by simp [ℓB, hL0], fun _ _ => by simp [SbB, hL0], fun _ _ => by simp [HbB, hL0]⟩
  have hLp : 0 < B.L := lt_of_le_of_ne hB.out.hu.L0 (Ne.symm hL0)
  have hL2p : 0 < B.L ^ 2 := sq_pos_of_pos hLp
  obtain ⟨K, C, hK⟩ := Hb_HOK (r := r) (rowVOK (B := B)) (fun _ => 0) ρ Qd
  have hπ : (Measure.dirac () : Measure Unit) ≠ 0 := IsProbabilityMeasure.ne_zero _
  have hcG : ∀ a, Continuous fun h => B.G h a / B.L := fun a => ((continuous_apply a).comp hB.out.hu.cG).div_const _
  have hbG : ∀ a h, |B.G h a / B.L| ≤ 1 := fun a h => by
    rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a
  have hcG2 : ∀ a b, Continuous fun h => B.G h a * B.G h b / B.L ^ 2 := fun a b =>
    (((continuous_apply a).comp hB.out.hu.cG).mul ((continuous_apply b).comp hB.out.hu.cG)).div_const _
  have hbG2 : ∀ a b h, |B.G h a * B.G h b / B.L ^ 2| ≤ 1 := fun a b h => by
    rw [abs_div, abs_of_pos hL2p, div_le_one hL2p, abs_mul, pow_two]
    exact mul_le_mul (hB.out.hu.bG h a) (hB.out.hu.bG h b) (abs_nonneg _) hB.out.hu.L0
  have hcH : ∀ a b, Continuous fun h => B.Hs h a b / B.L := fun a b =>
    ((continuous_apply_apply a b).comp hB.out.hu.cH).div_const _
  have hbH : ∀ a b h, |B.Hs h a b / B.L| ≤ 1 := fun a b h => by
    rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bH h a b
  -- Gram matrix of `nav (G / L)` via `gram_lev`
  have hnavG : ∀ a, OB 1 (navR B r ρ Qd fun h => B.G h a / B.L) := fun a =>
    nav_OB (rowVOK (B := B)) ρ Qd (fun _ => hcG a) (fun _ => hbG a)
  have hgl := gram_lev (N := 1) hK expMom_gauss hπ (f := fun q => Matrix.of fun (_ : Fin 1) a =>
    navR B r ρ Qd (fun h => B.G h a / B.L) q) one_pos (fun _ a => hnavG a)
  have e_ℓ : ∀ l, ℓB B r ρ Qd l = B.L ^ 2 • Matrix.of fun a b =>
      lev (gK k) (Measure.dirac ()) (HbR B r ρ Qd) l fun u v =>
        (1 : ℝ)⁻¹ * ∑ _j : Fin 1, navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) v := fun l => by
    ext a b
    simp only [ℓB, if_neg hL0, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, inv_one, one_mul, Finset.univ_unique,
      Finset.sum_singleton]
    rfl
  -- Monotonicity of `ℓB`
  have hmono : MonoT r (ℓB B r ρ Qd) := by
    refine ⟨?_, fun l hl => ?_⟩
    · rw [e_ℓ 0]; exact hgl.1.1.smul hL2p.le
    · rw [e_ℓ (l + 1), e_ℓ l, ← smul_sub]; exact (hgl.1.2 l hl).smul hL2p.le
  -- `SbB - ℓB r` PSD: split into `(SbB - M_top) + (M_top - ℓB r)`
  have hS_eq : ∀ a b, SbB B r ρ Qd a b = B.L ^ 2 * tlt (gK k) (lfE (Measure.dirac ()) (HbR B r ρ Qd))
      (av (Measure.dirac ()) (HbR B r ρ Qd) (navR B r ρ Qd fun h => B.G h a * B.G h b / B.L ^ 2)) := fun a b => by
    simp only [SbB, if_neg hL0, Matrix.of_apply]
    congr 1
    unfold FLr FL
    have e1 : ∀ u v : Branch (Fin k → ℝ) r × Unit,
        navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u * navR B r ρ Qd (fun _ => 1) v =
          navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u := fun u v => by rw [navR_one, mul_one]
    simp_rw [show ∀ u v, nav (fun (_ : Unit) h => B.lam * B.u h) ρ Qd (fun _ h => B.G h a * B.G h b / B.L ^ 2) u *
      nav (fun (_ : Unit) h => B.lam * B.u h) ρ Qd (fun _ _ => 1) v =
      navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u from e1]
    exact lev_one expMom_gauss hπ hK le_rfl (nav_OB (rowVOK (B := B)) ρ Qd (fun _ => hcG2 a b) (fun _ => hbG2 a b))
  set Mtop : KM k := B.L ^ 2 • Matrix.of fun a b =>
    tlt (gK k) (lfE (Measure.dirac ()) (HbR B r ρ Qd))
      (av (Measure.dirac ()) (HbR B r ρ Qd) fun u => (1 : ℝ)⁻¹ * ∑ _j : Fin 1,
        navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u)
  have h1 : (Mtop - ℓB B r ρ Qd r).PosSemidef := by
    rw [e_ℓ r]; simp only [Mtop, ← smul_sub]; exact hgl.2.smul hL2p.le
  -- Leaf covariance PSD: `SbB - Mtop ⪰ 0`
  have h2 : (SbB B r ρ Qd - Mtop).PosSemidef := by
    refine psd_of_quad (fun a b => ?_) (fun v => ?_)
    · simp only [Matrix.sub_apply, hS_eq, Mtop, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, inv_one, one_mul,
        Finset.univ_unique, Finset.sum_singleton]
      congr 1
      · congr 5; funext h; ring
      · congr 4; funext u; ring
    · -- Express quadratic form as `B.L^2 * tlt (av (leaf variance ≥ 0))`
      have hnav_g2 : ∀ a b, OB 1 (navR B r ρ Qd fun h => B.G h a * B.G h b / B.L ^ 2) := fun a b =>
        nav_OB (rowVOK (B := B)) ρ Qd (fun _ => hcG2 a b) (fun _ => hbG2 a b)
      have hnav_prod : ∀ a b, OB 1 fun u => navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u :=
        fun a b => ⟨(hnavG a).meas.mul (hnavG b).meas, fun u => by
          rw [abs_mul]; exact mul_le_one₀ ((hnavG a).bd u) (abs_nonneg _) ((hnavG b).bd u)⟩
      have hdiff_ob : ∀ a b, OB 2 fun u =>
          navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u -
          navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u := fun a b =>
        ⟨(hnav_g2 a b).meas.sub (hnav_prod a b).meas, fun u =>
          (abs_sub _ _).trans (by linarith [(hnav_g2 a b).bd u, (hnav_prod a b).bd u])⟩
      have heq_ab : ∀ a b, (SbB B r ρ Qd - Mtop) a b = B.L ^ 2 *
          tlt (gK k) (lfE (Measure.dirac ()) (HbR B r ρ Qd))
            (av (Measure.dirac ()) (HbR B r ρ Qd) fun u =>
              navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u -
              navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u) := fun a b => by
        simp only [Matrix.sub_apply, hS_eq, Mtop, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, inv_one, one_mul,
          Finset.univ_unique, Finset.sum_singleton, ← mul_sub]
        congr 1
        rw [← lev_one expMom_gauss hπ hK le_rfl (hnav_g2 a b), ← lev_one expMom_gauss hπ hK le_rfl (hnav_prod a b),
          ← lev_one expMom_gauss hπ hK le_rfl (hdiff_ob a b)]
        have p1 : PB 1 (fun (u _ : Branch (Fin k → ℝ) r × Unit) => navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u) :=
          ⟨(hnav_g2 a b).meas.comp measurable_fst, fun u _ => (hnav_g2 a b).bd u⟩
        have p2 : PB 1 (fun (u _ : Branch (Fin k → ℝ) r × Unit) => navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u) :=
          ⟨(hnav_prod a b).meas.comp measurable_fst, fun u _ => (hnav_prod a b).bd u⟩
        have hsub := hK.lev_add expMom_gauss hπ le_rfl p1 (p2.const_mul (-1))
        rw [hK.lev_const_mul expMom_gauss hπ le_rfl p2 (-1)] at hsub
        simpa [sub_eq_add_neg] using hsub.symm
      -- Now sum over `a, b` with `v a * v b`
      have hquad : ∑ a, ∑ b, v a * (SbB B r ρ Qd - Mtop) a b * v b = B.L ^ 2 *
          tlt (gK k) (lfE (Measure.dirac ()) (HbR B r ρ Qd))
            (av (Measure.dirac ()) (HbR B r ρ Qd) fun u =>
              ∑ a, ∑ b, (v a * v b) * (navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u -
                navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u)) := by
        simp_rw [heq_ab]
        have h1' : ∀ a b, PB 2 (fun (u _ : Branch (Fin k → ℝ) r × Unit) =>
            navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u -
            navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u) := fun a b =>
          ⟨(hdiff_ob a b).meas.comp measurable_fst, fun u _ => (hdiff_ob a b).bd u⟩
        have hq := quad_lev hK expMom_gauss hπ le_rfl h1' v
        have eL : ∀ a b, tlt (gK k) (lfE (Measure.dirac ()) (HbR B r ρ Qd))
            (av (Measure.dirac ()) (HbR B r ρ Qd) fun u =>
              navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u -
              navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u) =
            lev (gK k) (Measure.dirac ()) (HbR B r ρ Qd) r fun u _ =>
              navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u -
              navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u := fun a b =>
          (lev_one expMom_gauss hπ hK le_rfl (hdiff_ob a b)).symm
        simp_rw [eL]
        have hsum_ob : OB (∑ a, ∑ b, |v a * v b| * 2) fun u =>
            ∑ a, ∑ b, (v a * v b) * (navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u -
              navR B r ρ Qd (fun h => B.G h a / B.L) u * navR B r ρ Qd (fun h => B.G h b / B.L) u) := by
          refine ⟨Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => (hdiff_ob a b).meas.const_mul _,
            fun u => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hdiff_ob a b).bd u) (abs_nonneg _)))⟩
        rw [← lev_one expMom_gauss hπ hK le_rfl hsum_ob, ← hq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hquad]
      refine mul_nonneg hL2p.le ?_
      -- Tilted average of a non-negative observable is non-negative
      refine integral_nonneg fun ω => mul_nonneg ?_ ?_
      · exact Finset.prod_nonneg fun i _ => Real.exp_nonneg _
      · unfold av
        exact integral_nonneg fun s => leaf_var_nonneg ρ Qd hLp v (ω, s)
  have hpsd : (SbB B r ρ Qd - ℓB B r ρ Qd r).PosSemidef := by
    have e : SbB B r ρ Qd - ℓB B r ρ Qd r = (SbB B r ρ Qd - Mtop) + (Mtop - ℓB B r ρ Qd r) := by abel
    rw [e]; exact h2.add h1
  -- Entry bounds from `FL_abs`
  have hfl_b : ∀ {Ψ₁ Ψ₂ : (Fin k → ℝ) → ℝ}, Continuous Ψ₁ → Continuous Ψ₂ → (∀ h, |Ψ₁ h| ≤ 1) → (∀ h, |Ψ₂ h| ≤ 1) →
      ∀ l ≤ r, |FLr B r ρ Qd Ψ₁ Ψ₂ l| ≤ 1 := fun {Ψ₁ Ψ₂} h1 h2 b1 b2 l hl =>
    FL_abs (rowVOK (B := B)) hr _ _ _ (fun _ => h1) (fun _ => h2) (fun _ => b1) (fun _ => b2) hl
  refine ⟨hmono, hpsd, fun l hl a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · simp only [ℓB, if_neg hL0, Matrix.of_apply, abs_mul, abs_of_pos hL2p]
    exact mul_le_of_le_one_right hL2p.le (hfl_b (hcG a) (hcG b) (hbG a) (hbG b) l hl)
  · simp only [SbB, if_neg hL0, Matrix.of_apply, abs_mul, abs_of_pos hL2p]
    exact mul_le_of_le_one_right hL2p.le (hfl_b (hcG2 a b) continuous_const (hbG2 a b) (fun _ => by simp) r le_rfl)
  · simp only [HbB, if_neg hL0, Matrix.of_apply, abs_mul, abs_of_pos hLp]
    exact mul_le_of_le_one_right hLp.le (hfl_b (hcH a b) continuous_const (hbH a b) (fun _ => by simp) r le_rfl)

/-- If `∇u(y)∇u(y)ᵀ ⪯ Q_L` everywhere, then `SbB ⪯ Q_L`. -/
theorem SbB_le_QL (hr : 1 ≤ r) {ρ : ℕ → KM k} {Qd QL : KM k} (hQL : QL.PosSemidef)
    (hG : ∀ y, (QL - vecMulVec (B.G y) (B.G y)).PosSemidef) :
    (QL - SbB B r ρ Qd).PosSemidef := by
  by_cases hL0 : B.L = 0
  · simp [SbB, hL0, hQL]
  have hLp : 0 < B.L := lt_of_le_of_ne hB.out.hu.L0 (Ne.symm hL0)
  have hL2p : 0 < B.L ^ 2 := sq_pos_of_pos hLp
  obtain ⟨K, C, hK⟩ := Hb_HOK (r := r) (rowVOK (B := B)) (fun _ => 0) ρ Qd
  have hπ : (Measure.dirac () : Measure Unit) ≠ 0 := IsProbabilityMeasure.ne_zero _
  have hcG2 : ∀ a b, Continuous fun h => B.G h a * B.G h b / B.L ^ 2 := fun a b =>
    (((continuous_apply a).comp hB.out.hu.cG).mul ((continuous_apply b).comp hB.out.hu.cG)).div_const _
  have hbG2 : ∀ a b h, |B.G h a * B.G h b / B.L ^ 2| ≤ 1 := fun a b h => by
    rw [abs_div, abs_of_pos hL2p, div_le_one hL2p, abs_mul, pow_two]
    exact mul_le_mul (hB.out.hu.bG h a) (hB.out.hu.bG h b) (abs_nonneg _) hB.out.hu.L0
  have hS_eq : ∀ a b, SbB B r ρ Qd a b = B.L ^ 2 * tlt (gK k) (lfE (Measure.dirac ()) (HbR B r ρ Qd))
      (av (Measure.dirac ()) (HbR B r ρ Qd) (navR B r ρ Qd fun h => B.G h a * B.G h b / B.L ^ 2)) := fun a b => by
    simp only [SbB, if_neg hL0, Matrix.of_apply]
    congr 1
    unfold FLr FL
    have e1 : ∀ u v : Branch (Fin k → ℝ) r × Unit,
        navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u * navR B r ρ Qd (fun _ => 1) v =
          navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u := fun u v => by rw [navR_one, mul_one]
    simp_rw [show ∀ u v, nav (fun (_ : Unit) h => B.lam * B.u h) ρ Qd (fun _ h => B.G h a * B.G h b / B.L ^ 2) u *
      nav (fun (_ : Unit) h => B.lam * B.u h) ρ Qd (fun _ _ => 1) v =
      navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u from e1]
    exact lev_one expMom_gauss hπ hK le_rfl (nav_OB (rowVOK (B := B)) ρ Qd (fun _ => hcG2 a b) (fun _ => hbG2 a b))
  refine psd_of_quad (fun a b => ?_) (fun v => ?_)
  · simp only [Matrix.sub_apply, hS_eq]
    have hsym : QL a b = QL b a := by simpa using hQL.isHermitian.apply b a
    rw [hsym]
    congr 1; congr 1; congr 1; congr 1; congr 1; funext h; ring
  · -- `∑ v_a v_b QL_{ab} - ∑ v_a v_b SbB_{ab}` as a tilted average of `nav (vᵀ (QL - G Gᵀ) v) ≥ 0`
    have hnav_g2 : ∀ a b, OB 1 (navR B r ρ Qd fun h => B.G h a * B.G h b / B.L ^ 2) := fun a b =>
      nav_OB (rowVOK (B := B)) ρ Qd (fun _ => hcG2 a b) (fun _ => hbG2 a b)
    set qv := ∑ a, ∑ b, v a * QL a b * v b
    have h1 : qv = tlt (gK k) (lfE (Measure.dirac ()) (HbR B r ρ Qd)) (av (Measure.dirac ()) (HbR B r ρ Qd) fun _ => qv) := by
      rw [← lev_one expMom_gauss hπ hK le_rfl (OB.const qv), hK.lev_const expMom_gauss hπ le_rfl qv]
    set Sfn : Branch (Fin k → ℝ) r × Unit → ℝ := fun u =>
      ∑ a, ∑ b, (v a * v b * B.L ^ 2) * navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u
    have hsum_ob : OB (∑ a, ∑ b, |v a * v b * B.L ^ 2| * 1) Sfn :=
      ⟨Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => (hnav_g2 a b).meas.const_mul _,
        fun u => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hnav_g2 a b).bd u) (abs_nonneg _)))⟩
    have h2 : ∑ a, ∑ b, v a * SbB B r ρ Qd a b * v b =
        tlt (gK k) (lfE (Measure.dirac ()) (HbR B r ρ Qd)) (av (Measure.dirac ()) (HbR B r ρ Qd) Sfn) := by
      have p1 : ∀ a b, PB 1 (fun (u _ : Branch (Fin k → ℝ) r × Unit) => navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u) :=
        fun a b => ⟨(hnav_g2 a b).meas.comp measurable_fst, fun u _ => (hnav_g2 a b).bd u⟩
      have hq := quad_lev hK expMom_gauss hπ le_rfl p1 v
      have eL : ∀ a b, tlt (gK k) (lfE (Measure.dirac ()) (HbR B r ρ Qd))
          (av (Measure.dirac ()) (HbR B r ρ Qd) (navR B r ρ Qd fun h => B.G h a * B.G h b / B.L ^ 2)) =
          lev (gK k) (Measure.dirac ()) (HbR B r ρ Qd) r fun u _ =>
            navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u := fun a b =>
        (lev_one expMom_gauss hπ hK le_rfl (hnav_g2 a b)).symm
      rw [← lev_one expMom_gauss hπ hK le_rfl hsum_ob]
      have hsc : lev (gK k) (Measure.dirac ()) (HbR B r ρ Qd) r (fun u _ => Sfn u) =
          B.L ^ 2 * lev (gK k) (Measure.dirac ()) (HbR B r ρ Qd) r (fun u _ =>
            ∑ a, ∑ b, (v a * v b) * navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u) := by
        have e : (fun (u _ : Branch (Fin k → ℝ) r × Unit) => Sfn u) =
            fun u _ => B.L ^ 2 * ∑ a, ∑ b, (v a * v b) * navR B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) u := by
          funext u _; simp only [Sfn]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [e]; exact hK.lev_const_mul expMom_gauss hπ le_rfl (quad_PB p1 v) (B.L ^ 2)
      rw [hsc, ← hq]
      simp_rw [hS_eq, eL]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have heq : ∑ a, ∑ b, v a * (QL - SbB B r ρ Qd) a b * v b = qv - ∑ a, ∑ b, v a * SbB B r ρ Qd a b * v b := by
      simp only [qv, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [heq, h1, h2]
    -- Show `tlt (av (qv - sum)) ≥ 0` since pointwise `sum ≤ qv`
    have hpt : ∀ u : Branch (Fin k → ℝ) r × Unit, Sfn u ≤ qv := fun u => by
      set γ := gaussV (E := Fin k) 1
      set w : (Fin k → ℝ) → ℝ := fun ν => exp (TinLip.Hk 1 (B.lam * B.u ·) Qd r ρ u.1 ν)
      have hi := TinExt.int_leaf ((rowVOK (B := B)).lip ()) zero_le_one Qd ρ u.1
      set Z := ∫ ν, w ν ∂γ
      have hZ : 0 < Z := integral_exp_pos hi
      have hc_y : Continuous fun ν : Fin k → ℝ => wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν := by fun_prop
      have hg2_int : ∀ a b, Integrable (fun ν => (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a *
          B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b / B.L ^ 2) * w ν) γ := fun a b =>
        hi.bdd_mul ((hcG2 a b).comp hc_y).aestronglyMeasurable (c := 1) (Eventually.of_forall fun ν => hbG2 a b _)
      have hsum_eq : Sfn u * Z =
          ∫ ν, (∑ a, ∑ b, v a * (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a * B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b) * v b) * w ν ∂γ := by
        have e : (fun ν => (∑ a, ∑ b, v a * (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a * B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b) * v b) * w ν) =
            fun ν => ∑ a, ∑ b, (v a * v b * B.L ^ 2) *
              ((B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a * B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b / B.L ^ 2) * w ν) := by
          funext ν; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by field_simp [hL2p.ne']
        rw [e, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hg2_int a b).const_mul _]
        simp only [Sfn, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun b _ => (hg2_int a b).const_mul _]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul, navR, nav]
        change (v a * v b * B.L ^ 2) * ((∫ ν, (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a * B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b / B.L ^ 2) * w ν ∂γ) / Z) * Z =
          (v a * v b * B.L ^ 2) * ∫ ν, (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a * B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b / B.L ^ 2) * w ν ∂γ
        field_simp [hZ.ne']
      have hle_Z : Sfn u * Z ≤ qv * Z := by
        rw [hsum_eq, show qv * Z = ∫ ν, qv * w ν ∂γ from (integral_const_mul qv w).symm]
        refine integral_mono ?_ (hi.const_mul qv) fun ν => ?_
        · have e : (fun ν => (∑ a, ∑ b, v a * (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a * B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b) * v b) * w ν) =
              fun ν => ∑ a, ∑ b, (v a * v b * B.L ^ 2) *
                ((B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a * B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b / B.L ^ 2) * w ν) := by
            funext ν; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by field_simp [hL2p.ne']
          rw [e]; exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hg2_int a b).const_mul _
        · refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          have hpos := Matrix.PosSemidef.dotProduct_mulVec_nonneg (hG (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν)) v
          simp only [star_trivial] at hpos
          have heq' : v ⬝ᵥ ((QL - vecMulVec (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν)) (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν))) *ᵥ v) =
              qv - ∑ a, ∑ b, v a * (B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) a * B.G (wq ρ u.1 + msq (Qd - ρ r) *ᵥ ν) b) * v b := by
            simp only [qv, dotProduct, mulVec, Matrix.sub_apply, vecMulVec_apply, sub_mul, mul_sub,
              Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          linarith [hpos, heq']
      exact le_of_mul_le_mul_right hle_Z hZ
    have hF_pb : PB (∑ a, ∑ b, |v a * v b * B.L ^ 2| * 1) (fun (u _ : Branch (Fin k → ℝ) r × Unit) => Sfn u) :=
      ⟨hsum_ob.meas.comp measurable_fst, fun u _ => hsum_ob.bd u⟩
    have hG_pb : PB |qv| (fun (_ _ : Branch (Fin k → ℝ) r × Unit) => qv) := ⟨measurable_const, fun _ _ => le_rfl⟩
    have hmono := hK.lev_mono expMom_gauss hπ le_rfl hF_pb hG_pb (fun u _ => hpt u)
    rw [lev_one expMom_gauss hπ hK le_rfl hsum_ob, lev_one expMom_gauss hπ hK le_rfl (OB.const qv)] at hmono
    linarith

/-! ### Uniform trace bound for quadratic-dominated losses via FKG -/

/-- Chebyshev/FKG negative correlation for `min (u y) T` and `e^{-λ u y}` under any probability measure. -/
private lemma fkg_exp_min {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {u : X → ℝ} (hu : Measurable u) {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) (hu0 : ∀ x, 0 ≤ u x)
    (hi : Integrable (fun x => exp (-lam * u x)) P) :
    ∫ x, min (u x) T * exp (-lam * u x) ∂P ≤ (∫ x, min (u x) T ∂P) * ∫ x, exp (-lam * u x) ∂P := by
  have hm : Measurable fun x => min (u x) T := hu.min measurable_const
  have hb : ∀ x, |min (u x) T| ≤ T := fun x => abs_le.2 ⟨by linarith [le_min (hu0 x) hT], min_le_right _ _⟩
  have h1 : Integrable (fun x => min (u x) T) P := (integrable_const T).mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  have h2 : Integrable (fun x => min (u x) T * exp (-lam * u x)) P := hi.bdd_mul hm.aestronglyMeasurable (c := T) (Eventually.of_forall hb)
  -- Integrate `(min(u x, T) - min(u y, T)) * (exp(-lam * u x) - exp(-lam * u y)) ≤ 0` over `P × P`
  have hpt : ∀ p : X × X, (min (u p.1) T - min (u p.2) T) * (exp (-lam * u p.1) - exp (-lam * u p.2)) ≤ 0 := fun ⟨x, y⟩ => by
    rcases le_total (u x) (u y) with h | h
    · have a : min (u x) T ≤ min (u y) T := min_le_min_right T h
      have b : exp (-lam * u y) ≤ exp (-lam * u x) := exp_le_exp.2 (by nlinarith)
      nlinarith
    · have a : min (u y) T ≤ min (u x) T := min_le_min_right T h
      have b : exp (-lam * u x) ≤ exp (-lam * u y) := exp_le_exp.2 (by nlinarith)
      nlinarith
  have h1_fst : Integrable (fun p : X × X => min (u p.1) T * exp (-lam * u p.1)) (P.prod P) := h2.comp_fst P
  have h1_snd : Integrable (fun p : X × X => min (u p.2) T * exp (-lam * u p.2)) (P.prod P) := h2.comp_snd P
  have h1_cr1 : Integrable (fun p : X × X => min (u p.1) T * exp (-lam * u p.2)) (P.prod P) := h1.mul_prod hi
  have h1_cr2 : Integrable (fun p : X × X => exp (-lam * u p.1) * min (u p.2) T) (P.prod P) := hi.mul_prod h1
  have hneg : ∫ p : X × X, (min (u p.1) T - min (u p.2) T) * (exp (-lam * u p.1) - exp (-lam * u p.2)) ∂P.prod P ≤ 0 :=
    integral_nonpos hpt
  have hexp : ∫ p : X × X, (min (u p.1) T - min (u p.2) T) * (exp (-lam * u p.1) - exp (-lam * u p.2)) ∂P.prod P =
      2 * (∫ x, min (u x) T * exp (-lam * u x) ∂P) - 2 * ((∫ x, min (u x) T ∂P) * ∫ x, exp (-lam * u x) ∂P) := by
    have e : (fun p : X × X => (min (u p.1) T - min (u p.2) T) * (exp (-lam * u p.1) - exp (-lam * u p.2))) =
        fun p => ((min (u p.1) T * exp (-lam * u p.1) - min (u p.1) T * exp (-lam * u p.2)) -
          exp (-lam * u p.1) * min (u p.2) T) + min (u p.2) T * exp (-lam * u p.2) := by funext p; ring
    have iA : ∫ p : X × X, min (u p.1) T * exp (-lam * u p.1) ∂P.prod P = ∫ x, min (u x) T * exp (-lam * u x) ∂P := by
      simpa using MeasureTheory.integral_fun_fst (μ := P) (ν := P) (f := fun x => min (u x) T * exp (-lam * u x))
    have iB : ∫ p : X × X, min (u p.2) T * exp (-lam * u p.2) ∂P.prod P = ∫ x, min (u x) T * exp (-lam * u x) ∂P := by
      simpa using MeasureTheory.integral_fun_snd (μ := P) (ν := P) (f := fun x => min (u x) T * exp (-lam * u x))
    have iC : ∫ p : X × X, min (u p.1) T * exp (-lam * u p.2) ∂P.prod P = (∫ x, min (u x) T ∂P) * ∫ x, exp (-lam * u x) ∂P :=
      integral_prod_mul (fun x => min (u x) T) (fun x => exp (-lam * u x))
    have iD : ∫ p : X × X, exp (-lam * u p.1) * min (u p.2) T ∂P.prod P = (∫ x, exp (-lam * u x) ∂P) * ∫ x, min (u x) T ∂P :=
      integral_prod_mul (fun x => exp (-lam * u x)) (fun x => min (u x) T)
    rw [e,
      integral_add (f := fun p : X × X => (min (u p.1) T * exp (-lam * u p.1) - min (u p.1) T * exp (-lam * u p.2)) - exp (-lam * u p.1) * min (u p.2) T)
        (g := fun p : X × X => min (u p.2) T * exp (-lam * u p.2)) ((h1_fst.sub h1_cr1).sub h1_cr2) h1_snd,
      integral_sub (f := fun p : X × X => min (u p.1) T * exp (-lam * u p.1) - min (u p.1) T * exp (-lam * u p.2))
        (g := fun p : X × X => exp (-lam * u p.1) * min (u p.2) T) (h1_fst.sub h1_cr1) h1_cr2,
      integral_sub (f := fun p : X × X => min (u p.1) T * exp (-lam * u p.1))
        (g := fun p : X × X => min (u p.1) T * exp (-lam * u p.2)) h1_fst h1_cr1,
      iA, iB, iC, iD]
    ring
  linarith

private lemma gaussV_coord_cov (i j : Fin k) :
    Integrable (fun z : Fin k → ℝ => z i * z j) (gaussV (E := Fin k) 1) ∧
    ∫ z : Fin k → ℝ, z i * z j ∂gaussV (E := Fin k) 1 = if i = j then 1 else 0 := by
  have hlp2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := ProbabilityTheory.memLp_id_gaussianReal 2
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := hlp2.integrable one_le_two
  have hsq : Integrable (fun x : ℝ => x * x) (gaussianReal 0 1) := by simpa [pow_two] using hlp2.integrable_sq
  have h_g0 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by simp
  have h_g2 : ∫ x : ℝ, x * x ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h; simpa [pow_two] using h
  by_cases hij : i = j
  · subst hij
    have hmp := measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i
    refine ⟨(hmp.integrable_comp hsq.aestronglyMeasurable).2 hsq, ?_⟩
    rw [if_pos rfl]
    have e : ∫ z : Fin k → ℝ, z i * z i ∂gaussV (E := Fin k) 1 = ∫ x : ℝ, x * x ∂gaussianReal 0 1 :=
      mp_int hmp (g := fun x : ℝ => x * x) hsq.aestronglyMeasurable
    rw [e, h_g2]
  · have hind : IndepFun (fun z : Fin k → ℝ => z i) (fun z : Fin k → ℝ => z j) (gaussV (E := Fin k) 1) :=
      (iIndepFun_pi (X := fun _ (x : ℝ) => x) fun _ => aemeasurable_id).indepFun hij
    have hmi := measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i
    have hmj := measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j
    have hi' := (hmi.integrable_comp hid.aestronglyMeasurable).2 hid
    have hj' := (hmj.integrable_comp hid.aestronglyMeasurable).2 hid
    refine ⟨hind.integrable_mul hi' hj', ?_⟩
    rw [if_neg hij, hind.integral_fun_mul_eq_mul_integral hi'.aestronglyMeasurable hj'.aestronglyMeasurable]
    have e : ∫ z : Fin k → ℝ, z i ∂gaussV (E := Fin k) 1 = ∫ x : ℝ, x ∂gaussianReal 0 1 :=
      mp_int hmi (g := id) hid.aestronglyMeasurable
    rw [e, h_g0, zero_mul]

private lemma brLaw_coord_cov (l l' : Fin (r + 1)) (j j' : Fin k) :
    Integrable (fun ω : Branch (Fin k → ℝ) r => ω l j * ω l' j') (brLaw (gK k) r) ∧
    ∫ ω : Branch (Fin k → ℝ) r, ω l j * ω l' j' ∂brLaw (gK k) r = if l = l' ∧ j = j' then 1 else 0 := by
  have : IsProbabilityMeasure (brLaw (gK k) r) := by unfold brLaw; infer_instance
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := (ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two
  have h_g0 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by simp
  by_cases hll : l = l'
  · subst hll
    have hmp := measurePreserving_eval (fun _ : Fin (r + 1) => gaussV (E := Fin k) 1) l
    have hgg := gaussV_coord_cov j j'
    refine ⟨(hmp.integrable_comp (g := fun z : Fin k → ℝ => z j * z j') hgg.1.aestronglyMeasurable).2 hgg.1, ?_⟩
    have e : ∫ ω : Branch (Fin k → ℝ) r, ω l j * ω l j' ∂brLaw (gK k) r = ∫ z : Fin k → ℝ, z j * z j' ∂gaussV (E := Fin k) 1 :=
      mp_int hmp (g := fun z : Fin k → ℝ => z j * z j') hgg.1.aestronglyMeasurable
    rw [e, hgg.2]; simp
  · have hind0 : IndepFun (fun ω : Branch (Fin k → ℝ) r => ω l) (fun ω => ω l') (brLaw (gK k) r) :=
      (iIndepFun_pi (X := fun (_ : Fin (r + 1)) (v : Fin k → ℝ) => v) fun _ => aemeasurable_id).indepFun hll
    have hind : IndepFun (fun ω : Branch (Fin k → ℝ) r => ω l j) (fun ω => ω l' j') (brLaw (gK k) r) :=
      hind0.comp (measurable_pi_apply j) (measurable_pi_apply j')
    have hml := (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j).comp
      (measurePreserving_eval (fun _ : Fin (r + 1) => gaussV (E := Fin k) 1) l)
    have hml' := (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j').comp
      (measurePreserving_eval (fun _ : Fin (r + 1) => gaussV (E := Fin k) 1) l')
    have hi1 := (hml.integrable_comp hid.aestronglyMeasurable).2 hid
    have hi2 := (hml'.integrable_comp hid.aestronglyMeasurable).2 hid
    refine ⟨hind.integrable_mul hi1 hi2, ?_⟩
    rw [if_neg (by simp [hll]), hind.integral_fun_mul_eq_mul_integral hi1.aestronglyMeasurable hi2.aestronglyMeasurable]
    have e : ∫ ω : Branch (Fin k → ℝ) r, ω l j ∂brLaw (gK k) r = ∫ x : ℝ, x ∂gaussianReal 0 1 :=
      mp_int hml (g := id) hid.aestronglyMeasurable
    rw [e, h_g0, zero_mul]

private lemma wq_mean_cov {ρ : ℕ → KM k} (hρ : MonoT r ρ) (a b : Fin k) :
    Integrable (fun ω : Branch (Fin k → ℝ) r => wq ρ ω a) (brLaw (gK k) r) ∧
    ∫ ω : Branch (Fin k → ℝ) r, wq ρ ω a ∂brLaw (gK k) r = 0 ∧
    Integrable (fun ω : Branch (Fin k → ℝ) r => wq ρ ω a * wq ρ ω b) (brLaw (gK k) r) ∧
    ∫ ω : Branch (Fin k → ℝ) r, wq ρ ω a * wq ρ ω b ∂brLaw (gK k) r = ρ r a b := by
  have : IsProbabilityMeasure (brLaw (gK k) r) := by unfold brLaw; infer_instance
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := (ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two
  have h_g0 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by simp
  have h1 : Integrable (fun ω : Branch (Fin k → ℝ) r => wq ρ ω a) (brLaw (gK k) r) := by
    unfold wq; simp_rw [Finset.sum_apply, mulVec, dotProduct]
    refine integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ => ?_
    have hmp := (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j).comp
      (measurePreserving_eval (fun _ : Fin (r + 1) => gaussV (E := Fin k) 1) l)
    exact ((hmp.integrable_comp hid.aestronglyMeasurable).2 hid).const_mul _
  have h2 : ∫ ω : Branch (Fin k → ℝ) r, wq ρ ω a ∂brLaw (gK k) r = 0 := by
    unfold wq; simp_rw [Finset.sum_apply, mulVec, dotProduct]
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ => by
      have hmp := (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j).comp
        (measurePreserving_eval (fun _ : Fin (r + 1) => gaussV (E := Fin k) 1) l)
      exact ((hmp.integrable_comp hid.aestronglyMeasurable).2 hid).const_mul _]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [integral_finsetSum _ fun j _ => by
      have hmp := (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j).comp
        (measurePreserving_eval (fun _ : Fin (r + 1) => gaussV (E := Fin k) 1) l)
      exact ((hmp.integrable_comp hid.aestronglyMeasurable).2 hid).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul]
    have hmp := (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j).comp
      (measurePreserving_eval (fun _ : Fin (r + 1) => gaussV (E := Fin k) 1) l)
    have e : ∫ ω : Branch (Fin k → ℝ) r, ω l j ∂brLaw (gK k) r = ∫ x : ℝ, x ∂gaussianReal 0 1 :=
      mp_int hmp (g := id) hid.aestronglyMeasurable
    rw [e, h_g0, mul_zero]
  have hexp : (fun ω : Branch (Fin k → ℝ) r => wq ρ ω a * wq ρ ω b) =
      fun ω => ∑ l : Fin (r + 1), ∑ l' : Fin (r + 1), ∑ j : Fin k, ∑ j' : Fin k,
        (msq (incr ρ l) a j * msq (incr ρ l') b j') * (ω l j * ω l' j') := by
    funext ω; unfold wq
    simp only [Finset.sum_apply, mulVec, dotProduct]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ => by unfold incr; ring
  have hi_all : Integrable (fun ω : Branch (Fin k → ℝ) r => wq ρ ω a * wq ρ ω b) (brLaw (gK k) r) := by
    rw [hexp]
    exact integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => (brLaw_coord_cov l l' j j').1.const_mul _
  refine ⟨h1, h2, hi_all, ?_⟩
  rw [hexp, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => (brLaw_coord_cov l l' j j').1.const_mul _]
  have hsum : ∀ l : Fin (r + 1), ∫ ω, (∑ l' : Fin (r + 1), ∑ j : Fin k, ∑ j' : Fin k,
      (msq (incr ρ l) a j * msq (incr ρ l') b j') * (ω l j * ω l' j')) ∂brLaw (gK k) r = incr ρ l a b := fun l => by
    rw [integral_finsetSum _ fun l' _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun j' _ => (brLaw_coord_cov l l' j j').1.const_mul _]
    calc ∑ l' : Fin (r + 1), ∫ ω, (∑ j : Fin k, ∑ j' : Fin k,
            (msq (incr ρ l) a j * msq (incr ρ l') b j') * (ω l j * ω l' j')) ∂brLaw (gK k) r
        = ∑ l' : Fin (r + 1), ∑ j : Fin k, ∑ j' : Fin k,
            (msq (incr ρ l) a j * msq (incr ρ l') b j') * (if l = l' ∧ j = j' then 1 else 0) := by
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => (brLaw_coord_cov l l' j j').1.const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun j' _ => (brLaw_coord_cov l l' j j').1.const_mul _]
          exact Finset.sum_congr rfl fun j' _ => by rw [integral_const_mul, (brLaw_coord_cov l l' j j').2]
      _ = ∑ j : Fin k, msq (incr ρ l) a j * msq (incr ρ l) b j := by
          rw [Finset.sum_eq_single l]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hj'; simp [hj'.symm]
            · intro hj; exact (hj (Finset.mem_univ _)).elim
          · intro l' _ hl'; exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => by simp [hl'.symm]
          · intro hl; exact (hl (Finset.mem_univ _)).elim
      _ = incr ρ l a b := msq_row (hρ.incr_psd (Nat.lt_succ_iff.1 l.2)) a b
  simp_rw [hsum]
  rw [Fin.sum_univ_eq_sum_range (fun l => incr ρ l a b)]
  refine (Finset.sum_congr rfl fun l hl => ?_).trans (sum_incr_le ρ (le_refl r) a b)
  rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]

private lemma nu_mean_cov {D : KM k} (hD : D.PosSemidef) (a b : Fin k) :
    Integrable (fun ν : Fin k → ℝ => (msq D *ᵥ ν) a) (gaussV (E := Fin k) 1) ∧
    ∫ ν : Fin k → ℝ, (msq D *ᵥ ν) a ∂gaussV (E := Fin k) 1 = 0 ∧
    Integrable (fun ν : Fin k → ℝ => (msq D *ᵥ ν) a * (msq D *ᵥ ν) b) (gaussV (E := Fin k) 1) ∧
    ∫ ν : Fin k → ℝ, (msq D *ᵥ ν) a * (msq D *ᵥ ν) b ∂gaussV (E := Fin k) 1 = D a b := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := (ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two
  have h_g0 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by simp
  have h1 : Integrable (fun ν : Fin k → ℝ => (msq D *ᵥ ν) a) (gaussV (E := Fin k) 1) := by
    unfold mulVec dotProduct
    refine integrable_finsetSum _ fun j _ => ?_
    have hmp := measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j
    exact ((hmp.integrable_comp hid.aestronglyMeasurable).2 hid).const_mul _
  have h2 : ∫ ν : Fin k → ℝ, (msq D *ᵥ ν) a ∂gaussV (E := Fin k) 1 = 0 := by
    unfold mulVec dotProduct
    rw [integral_finsetSum _ fun j _ => by
      have hmp := measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j
      exact ((hmp.integrable_comp hid.aestronglyMeasurable).2 hid).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul]
    have hmp := measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j
    have e : ∫ ν : Fin k → ℝ, ν j ∂gaussV (E := Fin k) 1 = ∫ x : ℝ, x ∂gaussianReal 0 1 :=
      mp_int hmp (g := id) hid.aestronglyMeasurable
    rw [e, h_g0, mul_zero]
  have hexp : (fun ν : Fin k → ℝ => (msq D *ᵥ ν) a * (msq D *ᵥ ν) b) =
      fun ν => ∑ j : Fin k, ∑ j' : Fin k, (msq D a j * msq D b j') * (ν j * ν j') := by
    funext ν; unfold mulVec dotProduct
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ => by dsimp only; ring
  have hi_all : Integrable (fun ν : Fin k → ℝ => (msq D *ᵥ ν) a * (msq D *ᵥ ν) b) (gaussV (E := Fin k) 1) := by
    rw [hexp]; exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => (gaussV_coord_cov j j').1.const_mul _
  refine ⟨h1, h2, hi_all, ?_⟩
  rw [hexp, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => (gaussV_coord_cov j j').1.const_mul _]
  calc ∑ j : Fin k, ∫ ν, (∑ j' : Fin k, (msq D a j * msq D b j') * (ν j * ν j')) ∂gaussV (E := Fin k) 1
      = ∑ j : Fin k, ∑ j' : Fin k, (msq D a j * msq D b j') * (if j = j' then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun j' _ => (gaussV_coord_cov j j').1.const_mul _]
        exact Finset.sum_congr rfl fun j' _ => by rw [integral_const_mul, (gaussV_coord_cov j j').2]
    _ = ∑ j : Fin k, msq D a j * msq D b j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj'.symm]
        · intro hj; exact (hj (Finset.mem_univ _)).elim
    _ = D a b := msq_row hD a b

/-- Second moment of the Gaussian row vector `yF(ω, ν) = wq ρ ω + msq (Qd - ρ r) *ᵥ ν`. -/
private lemma yF_quad_expect {ρ : ℕ → KM k} {Qd H : KM k} (hρ : MonoT r ρ) (hQd : (Qd - ρ r).PosSemidef)
    (hH : H.PosSemidef) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∫⁻ ω : Branch (Fin k → ℝ) r, ∫⁻ ν : Fin k → ℝ,
      ENNReal.ofReal (1 / 2 * ((wq ρ ω + msq (Qd - ρ r) *ᵥ ν) ⬝ᵥ (H *ᵥ (wq ρ ω + msq (Qd - ρ r) *ᵥ ν))) + c₀)
      ∂gaussV (E := Fin k) 1 ∂brLaw (gK k) r =
      ENNReal.ofReal (1 / 2 * frob H Qd + c₀) := by
  have : IsProbabilityMeasure (brLaw (gK k) r) := by unfold brLaw; infer_instance
  have hinner : ∀ ω : Branch (Fin k → ℝ) r,
      ∫⁻ ν : Fin k → ℝ,
        ENNReal.ofReal (1 / 2 * ((wq ρ ω + msq (Qd - ρ r) *ᵥ ν) ⬝ᵥ (H *ᵥ (wq ρ ω + msq (Qd - ρ r) *ᵥ ν))) + c₀)
        ∂gaussV (E := Fin k) 1 =
      ENNReal.ofReal (1 / 2 * (wq ρ ω ⬝ᵥ (H *ᵥ wq ρ ω)) + (1 / 2 * frob H (Qd - ρ r) + c₀)) := by
    intro ω
    set w := wq ρ ω
    have hnn : ∀ ν : Fin k → ℝ, 0 ≤ 1 / 2 * ((w + msq (Qd - ρ r) *ᵥ ν) ⬝ᵥ (H *ᵥ (w + msq (Qd - ρ r) *ᵥ ν))) + c₀ := fun ν =>
      add_nonneg (mul_nonneg (by norm_num) (by
        have := Matrix.PosSemidef.dotProduct_mulVec_nonneg hH (w + msq (Qd - ρ r) *ᵥ ν)
        simpa [dotProduct, mulVec] using this)) hc₀
    have hexp : (fun ν : Fin k → ℝ => 1 / 2 * ((w + msq (Qd - ρ r) *ᵥ ν) ⬝ᵥ (H *ᵥ (w + msq (Qd - ρ r) *ᵥ ν))) + c₀) =
        fun ν => (1 / 2 * (w ⬝ᵥ (H *ᵥ w)) + c₀) +
          (1 / 2) * (∑ a : Fin k, ∑ b : Fin k,
            ((H a b * w a) * (msq (Qd - ρ r) *ᵥ ν) b + (H a b * w b) * (msq (Qd - ρ r) *ᵥ ν) a +
              H a b * ((msq (Qd - ρ r) *ᵥ ν) a * (msq (Qd - ρ r) *ᵥ ν) b))) := by
      funext ν; simp only [dotProduct, mulVec, Pi.add_apply]
      have h1 : ∑ x : Fin k, (w x + ∑ j : Fin k, msq (Qd - ρ r) x j * ν j) *
            ∑ j : Fin k, H x j * (w j + ∑ j' : Fin k, msq (Qd - ρ r) j j' * ν j') =
          (∑ x : Fin k, w x * ∑ j : Fin k, H x j * w j) +
          ∑ x : Fin k, ∑ j : Fin k,
            ((H x j * w x) * (∑ j' : Fin k, msq (Qd - ρ r) j j' * ν j') +
             (H x j * w j) * (∑ j' : Fin k, msq (Qd - ρ r) x j' * ν j') +
              H x j * ((∑ j' : Fin k, msq (Qd - ρ r) x j' * ν j') *
                       (∑ j' : Fin k, msq (Qd - ρ r) j j' * ν j'))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1]; ring
    have hi_term : ∀ a b : Fin k,
        Integrable (fun ν : Fin k → ℝ =>
          (H a b * w a) * (msq (Qd - ρ r) *ᵥ ν) b + (H a b * w b) * (msq (Qd - ρ r) *ᵥ ν) a +
            H a b * ((msq (Qd - ρ r) *ᵥ ν) a * (msq (Qd - ρ r) *ᵥ ν) b)) (gaussV (E := Fin k) 1) := fun a b =>
      (((nu_mean_cov hQd b b).1.const_mul _).add ((nu_mean_cov hQd a a).1.const_mul _)).add
        ((nu_mean_cov hQd a b).2.2.1.const_mul _)
    have hi_sum : Integrable (fun ν : Fin k → ℝ => ∑ a : Fin k, ∑ b : Fin k,
        ((H a b * w a) * (msq (Qd - ρ r) *ᵥ ν) b + (H a b * w b) * (msq (Qd - ρ r) *ᵥ ν) a +
          H a b * ((msq (Qd - ρ r) *ᵥ ν) a * (msq (Qd - ρ r) *ᵥ ν) b))) (gaussV (E := Fin k) 1) :=
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi_term a b
    have hi_all : Integrable (fun ν : Fin k → ℝ =>
        1 / 2 * ((w + msq (Qd - ρ r) *ᵥ ν) ⬝ᵥ (H *ᵥ (w + msq (Qd - ρ r) *ᵥ ν))) + c₀) (gaussV (E := Fin k) 1) := by
      rw [hexp]; exact (integrable_const _).add (hi_sum.const_mul _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi_all (Eventually.of_forall hnn)]
    congr 1
    rw [hexp, integral_add (integrable_const _) (hi_sum.const_mul _), integral_const, integral_const_mul]
    simp only [probReal_univ, one_smul]
    rw [integral_finsetSum (f := fun a ν => ∑ b : Fin k,
        ((H a b * w a) * (msq (Qd - ρ r) *ᵥ ν) b + (H a b * w b) * (msq (Qd - ρ r) *ᵥ ν) a +
          H a b * ((msq (Qd - ρ r) *ᵥ ν) a * (msq (Qd - ρ r) *ᵥ ν) b))) Finset.univ
        fun a _ => integrable_finsetSum _ fun b _ => hi_term a b]
    have hval : (∑ a : Fin k, ∫ ν, ∑ b : Fin k,
        ((H a b * w a) * (msq (Qd - ρ r) *ᵥ ν) b + (H a b * w b) * (msq (Qd - ρ r) *ᵥ ν) a +
          H a b * ((msq (Qd - ρ r) *ᵥ ν) a * (msq (Qd - ρ r) *ᵥ ν) b)) ∂gaussV (E := Fin k) 1) =
        frob H (Qd - ρ r) := by
      unfold frob
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum (f := fun b ν =>
          (H a b * w a) * (msq (Qd - ρ r) *ᵥ ν) b + (H a b * w b) * (msq (Qd - ρ r) *ᵥ ν) a +
            H a b * ((msq (Qd - ρ r) *ᵥ ν) a * (msq (Qd - ρ r) *ᵥ ν) b)) Finset.univ fun b _ => hi_term a b]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 := (nu_mean_cov hQd b b).1.const_mul (H a b * w a)
      have h2 := (nu_mean_cov hQd a a).1.const_mul (H a b * w b)
      have h3 := (nu_mean_cov hQd a b).2.2.1.const_mul (H a b)
      rw [integral_add (f := fun ν => (H a b * w a) * (msq (Qd - ρ r) *ᵥ ν) b + (H a b * w b) * (msq (Qd - ρ r) *ᵥ ν) a)
            (g := fun ν => H a b * ((msq (Qd - ρ r) *ᵥ ν) a * (msq (Qd - ρ r) *ᵥ ν) b)) (h1.add h2) h3,
        integral_add (f := fun ν => (H a b * w a) * (msq (Qd - ρ r) *ᵥ ν) b)
            (g := fun ν => (H a b * w b) * (msq (Qd - ρ r) *ᵥ ν) a) h1 h2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        (nu_mean_cov hQd b b).2.1, (nu_mean_cov hQd a a).2.1, (nu_mean_cov hQd a b).2.2.2]
      ring
    rw [hval]; ring
  simp_rw [hinner]
  have hfr_nn : 0 ≤ frob H (Qd - ρ r) := frob_psd_nonneg hH hQd
  have hnn_w : ∀ ω : Branch (Fin k → ℝ) r,
      0 ≤ 1 / 2 * (wq ρ ω ⬝ᵥ (H *ᵥ wq ρ ω)) + (1 / 2 * frob H (Qd - ρ r) + c₀) := fun ω =>
    add_nonneg (mul_nonneg (by norm_num) (by
      have := Matrix.PosSemidef.dotProduct_mulVec_nonneg hH (wq ρ ω)
      simpa [dotProduct, mulVec] using this)) (by linarith)
  have hexp_w : (fun ω : Branch (Fin k → ℝ) r =>
      1 / 2 * (wq ρ ω ⬝ᵥ (H *ᵥ wq ρ ω)) + (1 / 2 * frob H (Qd - ρ r) + c₀)) =
      fun ω => (1 / 2) * (∑ a : Fin k, ∑ b : Fin k, H a b * (wq ρ ω a * wq ρ ω b)) +
        (1 / 2 * frob H (Qd - ρ r) + c₀) := by
    funext ω; simp only [dotProduct, mulVec]; congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have hi_wsum : Integrable (fun ω : Branch (Fin k → ℝ) r =>
      ∑ a : Fin k, ∑ b : Fin k, H a b * (wq ρ ω a * wq ρ ω b)) (brLaw (gK k) r) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (wq_mean_cov hρ a b).2.2.1.const_mul _
  have hi_w : Integrable (fun ω : Branch (Fin k → ℝ) r =>
      1 / 2 * (wq ρ ω ⬝ᵥ (H *ᵥ wq ρ ω)) + (1 / 2 * frob H (Qd - ρ r) + c₀)) (brLaw (gK k) r) := by
    rw [hexp_w]; exact (hi_wsum.const_mul _).add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi_w (Eventually.of_forall hnn_w)]
  congr 1
  rw [hexp_w, integral_add (hi_wsum.const_mul _) (integrable_const _), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  rw [integral_finsetSum (f := fun a ω => ∑ b : Fin k, H a b * (wq ρ ω a * wq ρ ω b)) Finset.univ
      fun a _ => integrable_finsetSum _ fun b _ => (wq_mean_cov hρ a b).2.2.1.const_mul _]
  have hval_w : (∑ a : Fin k, ∫ ω, ∑ b : Fin k, H a b * (wq ρ ω a * wq ρ ω b) ∂brLaw (gK k) r) =
      frob H (ρ r) := by
    unfold frob
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum (f := fun b ω => H a b * (wq ρ ω a * wq ρ ω b)) Finset.univ
        fun b _ => (wq_mean_cov hρ a b).2.2.1.const_mul _]
    exact Finset.sum_congr rfl fun b _ => by rw [integral_const_mul, (wq_mean_cov hρ a b).2.2.2]
  rw [hval_w]
  have hadd : frob H (ρ r) + frob H (Qd - ρ r) = frob H Qd := by
    unfold frob; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by simp [Matrix.sub_apply]; ring
  linarith

/-- Uniform trace bound on `SbB`: if `|∇u(y)|² ≤ M u(y)`, `0 ≤ u(y) ≤ ½ yᵀ H y + c₀`, then
`tr(SbB) ≤ M (½ ⟨H, Qd⟩_F + c₀)` — completely independent of `α, λ, r, T, m, V, μ, ν`. -/
theorem SbB_tr_le (hr : 1 ≤ r) {ρ : ℕ → KM k} {Qd H : KM k} (hρ : MonoT r ρ) (hQd : (Qd - ρ r).PosSemidef)
    (hH : H.PosSemidef) {M c₀ : ℝ} (hM : 0 < M) (hc₀ : 0 ≤ c₀) (hu0 : ∀ y, 0 ≤ B.u y)
    (hGu : ∀ y, B.G y ⬝ᵥ B.G y ≤ M * B.u y) (huQ : ∀ y, B.u y ≤ 1 / 2 * (y ⬝ᵥ (H *ᵥ y)) + c₀) :
    trace (SbB B r ρ Qd) ≤ M * (1 / 2 * frob H Qd + c₀) := by
  by_cases hL0 : B.L = 0
  · have hQ_psd : Qd.PosSemidef := by have := hQd.add (MonoT.psd hρ r le_rfl); simpa using this
    have hfr : 0 ≤ frob H Qd := frob_psd_nonneg hH hQ_psd
    simp only [SbB, if_pos hL0, trace_zero]
    positivity
  have hLp : 0 < B.L := lt_of_le_of_ne hB.out.hu.L0 (Ne.symm hL0)
  have hL2p : 0 < B.L ^ 2 := sq_pos_of_pos hLp
  obtain ⟨K, C, hK⟩ := Hb_HOK (r := r) (rowVOK (B := B)) (fun _ => 0) ρ Qd
  have hπ : (Measure.dirac () : Measure Unit) ≠ 0 := IsProbabilityMeasure.ne_zero _
  set T : ℝ := k * B.L ^ 2 / M
  have hT : 0 ≤ T := by positivity
  -- `G(y) · G(y) ≤ M * min(u(y), T)` everywhere
  have hGT : ∀ y, B.G y ⬝ᵥ B.G y ≤ M * min (B.u y) T := fun y => by
    rw [mul_min_of_nonneg _ _ hM.le]
    refine le_min (hGu y) ?_
    have hMT : M * T = k * B.L ^ 2 := by simp only [T]; field_simp [hM.ne']
    rw [hMT]
    calc B.G y ⬝ᵥ B.G y = ∑ a : Fin k, B.G y a * B.G y a := rfl
      _ ≤ ∑ _a : Fin k, B.L ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [pow_two]; exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hB.out.hu.bG y a) (hB.out.hu.bG y a) (abs_nonneg _) hB.out.hu.L0)
      _ = k * B.L ^ 2 := by simp
  -- Step 1: `tr(SbB) ≤ M * oneB (gK k) (gaussV 1) H_row (fun (ω, ν) => min (B.u (y ω ν)) T)`
  set Hrow : Branch (Fin k → ℝ) r → (Fin k → ℝ) → ℝ := TinLip.Hk 1 (fun h => B.lam * B.u h) Qd r ρ
  set yF : Branch (Fin k → ℝ) r → (Fin k → ℝ) → Fin k → ℝ := fun ω ν => wq ρ ω + msq (Qd - ρ r) *ᵥ ν
  have htr_le : trace (SbB B r ρ Qd) ≤ M * oneB (gK k) (gaussV (E := Fin k) 1) Hrow (fun p => min (B.u (yF p.1 p.2)) T) := by
    have hcG2 : ∀ a, Continuous fun h => B.G h a * B.G h a / B.L ^ 2 := fun a =>
      (((continuous_apply a).comp hB.out.hu.cG).mul ((continuous_apply a).comp hB.out.hu.cG)).div_const _
    have hbG2 : ∀ a h, |B.G h a * B.G h a / B.L ^ 2| ≤ 1 := fun a h => by
      rw [abs_div, abs_of_pos hL2p, div_le_one hL2p, abs_mul, pow_two]
      exact mul_le_mul (hB.out.hu.bG h a) (hB.out.hu.bG h a) (abs_nonneg _) hB.out.hu.L0
    have hnav_g2 : ∀ a, OB 1 (navR B r ρ Qd fun h => B.G h a * B.G h a / B.L ^ 2) := fun a =>
      nav_OB (rowVOK (B := B)) ρ Qd (fun _ => hcG2 a) (fun _ => hbG2 a)
    have hdiag : ∀ a, SbB B r ρ Qd a a = B.L ^ 2 *
        tlt (gK k) (lfE (Measure.dirac ()) (HbR B r ρ Qd))
          (av (Measure.dirac ()) (HbR B r ρ Qd) (navR B r ρ Qd fun h => B.G h a * B.G h a / B.L ^ 2)) := fun a => by
      simp only [SbB, if_neg hL0, Matrix.of_apply]
      congr 1; unfold FLr FL
      have e1 : ∀ u v : Branch (Fin k → ℝ) r × Unit,
          navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) u * navR B r ρ Qd (fun _ => 1) v =
            navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) u := fun u v => by rw [navR_one, mul_one]
      simp_rw [show ∀ u v, nav (fun (_ : Unit) h => B.lam * B.u h) ρ Qd (fun _ h => B.G h a * B.G h a / B.L ^ 2) u *
        nav (fun (_ : Unit) h => B.lam * B.u h) ρ Qd (fun _ _ => 1) v =
        navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) u from e1]
      exact lev_one expMom_gauss hπ hK le_rfl (hnav_g2 a)
    have hlf : lfE (Measure.dirac ()) (HbR B r ρ Qd) = lfE (gaussV (E := Fin k) 1) Hrow := by
      funext ω; unfold lfE HbR Hb; rw [MeasureTheory.integral_dirac, zero_add, Real.log_exp]; rfl
    have htr_eq : trace (SbB B r ρ Qd) =
        tlt (gK k) (lfE (gaussV (E := Fin k) 1) Hrow)
          (fun ω => ∑ a, B.L ^ 2 * navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) (ω, ())) := by
      unfold trace Matrix.diag
      simp_rw [hdiag, hlf]
      have hav : ∀ (a : Fin k),
          av (Measure.dirac ()) (HbR B r ρ Qd) (navR B r ρ Qd fun h => B.G h a * B.G h a / B.L ^ 2) =
            fun ω => navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) (ω, ()) := fun a => funext fun ω => by
        unfold av
        rw [integral_tilted_eq, MeasureTheory.integral_dirac, MeasureTheory.integral_dirac, ← mul_assoc,
          inv_mul_cancel₀ (exp_pos _).ne', one_mul]
      simp_rw [hav]
      have hlip := hK.lfE_lip hπ; rw [hlf] at hlip
      have hwt_int : ∀ a, Integrable (fun ω => (∏ i ∈ Icc 1 r, Wt (gK k) (lfE (gaussV (E := Fin k) 1) Hrow) i ω) *
          (B.L ^ 2 * navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) (ω, ()))) (brLaw (gK k) r) := fun a => by
        have hm : Measurable fun ω => B.L ^ 2 * navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) (ω, ()) :=
          ((hnav_g2 a).meas.comp (measurable_id.prodMk measurable_const)).const_mul _
        exact tlt_integrable hK.hK expMom_gauss hlip hm (C := B.L ^ 2) fun ω => by
          rw [abs_mul, abs_of_pos hL2p]; exact mul_le_of_le_one_right hL2p.le ((hnav_g2 a).bd (ω, ()))
      unfold tlt
      have e_in : ∀ (a : Fin k) (ω : Branch (Fin k → ℝ) r),
          B.L ^ 2 * ((∏ i ∈ Icc 1 r, Wt (gK k) (lfE (gaussV (E := Fin k) 1) Hrow) i ω) *
            navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) (ω, ())) =
          (∏ i ∈ Icc 1 r, Wt (gK k) (lfE (gaussV (E := Fin k) 1) Hrow) i ω) *
            (B.L ^ 2 * navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) (ω, ())) := fun a ω => by ring
      simp_rw [← integral_const_mul, e_in]
      rw [← integral_finsetSum _ fun a _ => hwt_int a]
      exact integral_congr_ae (Eventually.of_forall fun ω => (Finset.mul_sum _ _ _).symm)
    rw [htr_eq]
    unfold oneB
    rw [← integral_const_mul]
    have hlip := hK.lfE_lip hπ; rw [hlf] at hlip
    have hi1 : Integrable (fun ω => (∏ i ∈ Icc 1 r, Wt (gK k) (lfE (gaussV (E := Fin k) 1) Hrow) i ω) *
        ∑ a, B.L ^ 2 * navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) (ω, ())) (brLaw (gK k) r) := by
      have hm : Measurable fun ω => ∑ a, B.L ^ 2 * navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) (ω, ()) :=
        Finset.measurable_fun_sum _ fun a _ => ((hnav_g2 a).meas.comp (measurable_id.prodMk measurable_const)).const_mul _
      exact tlt_integrable hK.hK expMom_gauss hlip hm (C := k * B.L ^ 2) fun ω => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _a : Fin k, B.L ^ 2 := Finset.sum_le_sum fun a _ => by
              rw [abs_mul, abs_of_pos hL2p]; exact mul_le_of_le_one_right hL2p.le ((hnav_g2 a).bd (ω, ()))
          _ = k * B.L ^ 2 := by simp
    have hi2 : Integrable (fun ω => M * ((∏ i ∈ Icc 1 r, Wt (gK k) (lfE (gaussV (E := Fin k) 1) Hrow) i ω) *
        ∫ ν, min (B.u (yF ω ν)) T ∂(gaussV (E := Fin k) 1).tilted (Hrow ω))) (brLaw (gK k) r) := by
      have hH_meas : Measurable (Function.uncurry Hrow) := by
        unfold Function.uncurry Hrow TinLip.Hk
        have hc : Continuous fun q : Branch (Fin k → ℝ) r × (Fin k → ℝ) => wq ρ q.1 + msq (Qd - ρ r) *ᵥ q.2 := by
          unfold wq; fun_prop
        exact (continuous_const.mul ((continuous_const.mul hB.out.hu.cont).comp hc)).measurable
      have hG_meas : Measurable (Function.uncurry fun ω ν => min (B.u (yF ω ν)) T) := by
        unfold Function.uncurry yF
        have hc : Continuous fun q : Branch (Fin k → ℝ) r × (Fin k → ℝ) => wq ρ q.1 + msq (Qd - ρ r) *ᵥ q.2 := by
          unfold wq; fun_prop
        exact ((hB.out.hu.cont.comp hc).min continuous_const).measurable
      have hm := measurable_leaf_avg (gaussV (E := Fin k) 1) hH_meas hG_meas
      have hi2' := tlt_integrable hK.hK expMom_gauss hlip hm (C := T) fun ω => by
        have hprob : IsProbabilityMeasure ((gaussV (E := Fin k) 1).tilted (Hrow ω)) :=
          isProbabilityMeasure_tilted (TinExt.int_leaf ((rowVOK (B := B)).lip ()) zero_le_one Qd ρ ω)
        refine (norm_integral_le_of_norm_le (G := ℝ) (integrable_const T) (Eventually.of_forall fun ν => ?_)).trans (by simp)
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hu0 (yF ω ν)) hT)]; exact min_le_right _ _
      exact hi2'.const_mul M
    refine integral_mono hi1 hi2 fun ω => ?_
    rw [← mul_assoc, mul_comm M, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => exp_nonneg _)
    -- Compare leaf integrals at fixed `ω`
    set γ := gaussV (E := Fin k) 1
    set w : (Fin k → ℝ) → ℝ := fun ν => exp (Hrow ω ν)
    have hi := TinExt.int_leaf ((rowVOK (B := B)).lip ()) zero_le_one Qd ρ ω
    set Z := ∫ ν, w ν ∂γ
    have hZ : 0 < Z := integral_exp_pos hi
    have hc_y : Continuous fun ν : Fin k → ℝ => yF ω ν := by unfold yF; fun_prop
    have hg2_int : ∀ a, Integrable (fun ν => (B.G (yF ω ν) a * B.G (yF ω ν) a / B.L ^ 2) * w ν) γ := fun a =>
      hi.bdd_mul ((hcG2 a).comp hc_y).aestronglyMeasurable (c := 1) (Eventually.of_forall fun ν => hbG2 a _)
    have hlhs : (∑ a, B.L ^ 2 * navR B r ρ Qd (fun h => B.G h a * B.G h a / B.L ^ 2) (ω, ())) * Z =
        ∫ ν, (B.G (yF ω ν) ⬝ᵥ B.G (yF ω ν)) * w ν ∂γ := by
      have e : (fun ν => (B.G (yF ω ν) ⬝ᵥ B.G (yF ω ν)) * w ν) =
          fun ν => ∑ a, B.L ^ 2 * ((B.G (yF ω ν) a * B.G (yF ω ν) a / B.L ^ 2) * w ν) := by
        funext ν; unfold dotProduct; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by field_simp [hL2p.ne']
      rw [e, integral_finsetSum _ fun a _ => (hg2_int a).const_mul _, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_const_mul, navR, nav]
      change B.L ^ 2 * ((∫ ν, (B.G (yF ω ν) a * B.G (yF ω ν) a / B.L ^ 2) * w ν ∂γ) / Z) * Z =
        B.L ^ 2 * ∫ ν, (B.G (yF ω ν) a * B.G (yF ω ν) a / B.L ^ 2) * w ν ∂γ
      field_simp [hZ.ne']
    have hrhs : M * (∫ ν, min (B.u (yF ω ν)) T ∂γ.tilted (Hrow ω)) * Z =
        ∫ ν, (M * min (B.u (yF ω ν)) T) * w ν ∂γ := by
      rw [integral_tilted_eq]
      change M * (Z⁻¹ * ∫ ν, w ν * min (B.u (yF ω ν)) T ∂γ) * Z = _
      rw [show M * (Z⁻¹ * ∫ ν, w ν * min (B.u (yF ω ν)) T ∂γ) * Z = M * ∫ ν, w ν * min (B.u (yF ω ν)) T ∂γ by field_simp [hZ.ne'],
        ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ν => by ring)
    refine le_of_mul_le_mul_right ?_ hZ
    rw [hlhs, hrhs]
    refine integral_mono ?_ (hi.bdd_mul ((continuous_const.mul ((hB.out.hu.cont.comp hc_y).min continuous_const))).aestronglyMeasurable
      (c := M * T) (Eventually.of_forall fun ν => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hM, abs_of_nonneg (le_min (hu0 _) hT)]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le)) fun ν =>
      mul_le_mul_of_nonneg_right (hGT (yF ω ν)) (exp_pos _).le
    · have e : (fun ν => (B.G (yF ω ν) ⬝ᵥ B.G (yF ω ν)) * w ν) =
          fun ν => ∑ a, B.L ^ 2 * ((B.G (yF ω ν) a * B.G (yF ω ν) a / B.L ^ 2) * w ν) := by
        funext ν; unfold dotProduct; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by field_simp [hL2p.ne']
      rw [e]; exact integrable_finsetSum _ fun a _ => (hg2_int a).const_mul _
  -- Step 2: `oneB ... (min (B.u (yF)) T) ≤ 1 / 2 * frob H Qd + c₀` via `oneB_eq_repE`, FKG, and `lintegral_rpc`
  have hH_meas : Measurable (Function.uncurry Hrow) := by
    unfold Function.uncurry Hrow TinLip.Hk
    have hc : Continuous fun q : Branch (Fin k → ℝ) r × (Fin k → ℝ) => wq ρ q.1 + msq (Qd - ρ r) *ᵥ q.2 := by
      unfold wq; fun_prop
    exact (continuous_const.mul ((continuous_const.mul hB.out.hu.cont).comp hc)).measurable
  have hG_meas : Measurable (Function.uncurry fun ω ν => min (B.u (yF ω ν)) T) := by
    unfold Function.uncurry yF
    have hc : Continuous fun q : Branch (Fin k → ℝ) r × (Fin k → ℝ) => wq ρ q.1 + msq (Qd - ρ r) *ᵥ q.2 := by
      unfold wq; fun_prop
    exact ((hB.out.hu.cont.comp hc).min continuous_const).measurable
  have hfin : RecFin (gK k) (gaussV (E := Fin k) 1) Hrow := by
    have hl : ∀ ν, LipB (1 * (B.lam * B.L).toNNReal * TinLip.BM r ρ ρ) fun ω => Hrow ω ν := fun ν ω ω' => by
      have h1 := ((rowVOK (B := B)).lip ()).dist_le_mul (wq ρ ω + msq (Qd - ρ r) *ᵥ ν) (wq ρ ω' + msq (Qd - ρ r) *ᵥ ν)
      rw [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub, TinExt.wq_sub] at h1
      have h2 := TinExt.norm_wq_le ρ (ω - ω')
      have h3 : |B.lam * B.u (wq ρ ω + msq (Qd - ρ r) *ᵥ ν) - B.lam * B.u (wq ρ ω' + msq (Qd - ρ r) *ᵥ ν)| ≤
          ((B.lam * B.L).toNNReal : ℝ) * (TinLip.BM r ρ ρ * ∑ l, ‖ω l - ω' l‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _))
      show -1 * (B.lam * B.u _) ≤ -1 * (B.lam * B.u _) + _
      have := neg_le_of_abs_le h3
      linarith
    have hK0 : 0 ≤ 1 * (B.lam * B.L).toNNReal * TinLip.BM r ρ ρ := by
      have : 0 ≤ TinLip.BM r ρ ρ := Finset.sum_nonneg fun _ _ => add_nonneg (TinLip.sA_nonneg _) (TinLip.sA_nonneg _)
      positivity
    exact recFin_of_lip hK0 expMom_gauss (IsProbabilityMeasure.ne_zero _)
      (fun ω => TinExt.int_leaf ((rowVOK (B := B)).lip ()) zero_le_one Qd ρ ω)
      (Eventually.of_forall hl)
  have h1rep := (oneB_eq_repE hr (gK k) (gaussV (E := Fin k) 1) (IsProbabilityMeasure.ne_zero _) hH_meas hG_meas hT
    (fun ω ν => abs_le.2 ⟨by linarith [le_min (hu0 (yF ω ν)) hT], min_le_right _ _⟩) hfin).symm
  -- Apply FKG for almost every `x` under `treeLaw (gK k)`
  have hgood := (treeMeas_good_ae hr (gK k) (gaussV (E := Fin k) 1) (IsProbabilityMeasure.ne_zero _) hH_meas hfin).2
  have : IsProbabilityMeasure (markLaw (gK k)) := by unfold markLaw; infer_instance
  have htree_prob : ∀ᵐ x ∂treeLaw (gK k), IsProbabilityMeasure (treeMeas r x.1 (gaussV (E := Fin k) 1)) := by
    filter_upwards [(measurePreserving_fst (μ := expLaw) (ν := markLaw (gK k))).quasiMeasurePreserving.ae (rpcW_sum ruelleFact hr)] with x hx
    refine ⟨?_⟩
    unfold treeMeas
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.sum_apply _ MeasurableSet.univ, measure_univ, mul_one]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact hx.2
  have hfkg_ae : ∀ᵐ x ∂treeLaw (gK k),
      ∫ c, min (B.u (yF (br x.2 c.1) c.2)) T ∂gibbsT (gaussV (E := Fin k) 1) Hrow x ≤
        ∫ c, min (B.u (yF (br x.2 c.1) c.2)) T ∂treeMeas r x.1 (gaussV (E := Fin k) 1) := by
    filter_upwards [hgood, htree_prob] with x hg hp
    have hc_y : ∀ γ : Leaf r, Continuous (yF (br x.2 γ)) := fun γ => by
      show Continuous fun ν : Fin k → ℝ => wq ρ (br x.2 γ) + msq (Qd - ρ r) *ᵥ ν
      refine continuous_const.add (continuous_pi fun a => ?_)
      show Continuous fun ν : Fin k → ℝ => ∑ b : Fin k, msq (Qd - ρ r) a b * ν b
      exact continuous_finsetSum Finset.univ fun b _ => continuous_const.mul (continuous_apply b)
    have hu_m : Measurable fun c : Leaf r × (Fin k → ℝ) => B.u (yF (br x.2 c.1) c.2) :=
      measurable_from_prod_countable_right fun γ => (hB.out.hu.cont.comp (hc_y γ)).measurable
    have hH_eq : (fun c : Leaf r × (Fin k → ℝ) => Hrow (br x.2 c.1) c.2) =
        fun c => -B.lam * B.u (yF (br x.2 c.1) c.2) := by
      funext c; unfold Hrow TinLip.Hk yF; ring
    have hi_e : Integrable (fun c : Leaf r × (Fin k → ℝ) => exp (-B.lam * B.u (yF (br x.2 c.1) c.2)))
        (treeMeas r x.1 (gaussV (E := Fin k) 1)) := by
      have : (fun c : Leaf r × (Fin k → ℝ) => exp (-B.lam * B.u (yF (br x.2 c.1) c.2))) =
          fun c => exp (Hrow (br x.2 c.1) c.2) := funext fun c => by rw [congrFun hH_eq c]
      rw [this]; exact hg.1
    have hZ_pos : 0 < ∫ c, exp (-B.lam * B.u (yF (br x.2 c.1) c.2)) ∂treeMeas r x.1 (gaussV (E := Fin k) 1) := by
      have : (fun c : Leaf r × (Fin k → ℝ) => exp (-B.lam * B.u (yF (br x.2 c.1) c.2))) =
          fun c => exp (Hrow (br x.2 c.1) c.2) := funext fun c => by rw [congrFun hH_eq c]
      rw [this]; exact hg.2.1
    unfold gibbsT
    rw [hH_eq, integral_tilted_eq, ← div_eq_inv_mul, div_le_iff₀' hZ_pos]
    have e : ∫ c, exp (-B.lam * B.u (yF (br x.2 c.1) c.2)) * min (B.u (yF (br x.2 c.1) c.2)) T ∂treeMeas r x.1 (gaussV (E := Fin k) 1) =
        ∫ c, min (B.u (yF (br x.2 c.1) c.2)) T * exp (-B.lam * B.u (yF (br x.2 c.1) c.2)) ∂treeMeas r x.1 (gaussV (E := Fin k) 1) :=
      integral_congr_ae (Eventually.of_forall fun c => mul_comm _ _)
    rw [e, mul_comm]
    exact fkg_exp_min hu_m hB.out.hlam hT (fun c => hu0 _) hi_e
  -- Bound `∫ x, ∫ c, min(u, T) ∂treeMeas ≤ 1/2 * frob H Qd + c₀` using `lintegral_rpc`
  have hone_le : oneB (gK k) (gaussV (E := Fin k) 1) Hrow (fun p => min (B.u (yF p.1 p.2)) T) ≤ 1 / 2 * frob H Qd + c₀ := by
    change oneB (gK k) (gaussV (E := Fin k) 1) Hrow (Function.uncurry fun ω ν => min (B.u (yF ω ν)) T) ≤ _
    rw [h1rep]
    have hL_nn : ∀ x : (List ℕ → ℝ) × (List ℕ → Fin k → ℝ),
        0 ≤ ∫ c, min (B.u (yF (br x.2 c.1) c.2)) T ∂gibbsT (gaussV (E := Fin k) 1) Hrow x := fun x =>
      integral_nonneg fun c => le_min (hu0 _) hT
    have hR_nn : ∀ x : (List ℕ → ℝ) × (List ℕ → Fin k → ℝ),
        0 ≤ ∫ c, min (B.u (yF (br x.2 c.1) c.2)) T ∂treeMeas r x.1 (gaussV (E := Fin k) 1) := fun x =>
      integral_nonneg fun c => le_min (hu0 _) hT
    -- Use ENNReal lintegral via `lintegral_rpc`
    have hlin : ∫⁻ x, ENNReal.ofReal (∫ c, min (B.u (yF (br x.2 c.1) c.2)) T ∂gibbsT (gaussV (E := Fin k) 1) Hrow x) ∂treeLaw (gK k) ≤
        ENNReal.ofReal (1 / 2 * frob H Qd + c₀) := by
      calc ∫⁻ x, ENNReal.ofReal (∫ c, min (B.u (yF (br x.2 c.1) c.2)) T ∂gibbsT (gaussV (E := Fin k) 1) Hrow x) ∂treeLaw (gK k)
          ≤ ∫⁻ x, ENNReal.ofReal (∫ c, min (B.u (yF (br x.2 c.1) c.2)) T ∂treeMeas r x.1 (gaussV (E := Fin k) 1)) ∂treeLaw (gK k) :=
            lintegral_mono_ae (hfkg_ae.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
        _ ≤ ∫⁻ x, ∑' γ : Leaf r, ENNReal.ofReal (rpcW x.1 γ) *
              ∫⁻ ν, ENNReal.ofReal (min (B.u (yF (br x.2 γ) ν)) T) ∂gaussV (E := Fin k) 1 ∂treeLaw (gK k) := by
            refine lintegral_mono_ae (htree_prob.mono fun x hx => ?_)
            have hc_y : ∀ γ : Leaf r, Continuous (yF (br x.2 γ)) := fun γ => by
              show Continuous fun ν : Fin k → ℝ => wq ρ (br x.2 γ) + msq (Qd - ρ r) *ᵥ ν
              refine continuous_const.add (continuous_pi fun a => ?_)
              show Continuous fun ν : Fin k → ℝ => ∑ b : Fin k, msq (Qd - ρ r) a b * ν b
              exact continuous_finsetSum Finset.univ fun b _ => continuous_const.mul (continuous_apply b)
            have hGm_x : Measurable fun c : Leaf r × (Fin k → ℝ) => min (B.u (yF (br x.2 c.1) c.2)) T :=
              measurable_from_prod_countable_right fun γ =>
                ((hB.out.hu.cont.comp (hc_y γ)).min continuous_const).measurable
            rw [ofReal_integral_eq_lintegral_ofReal
              ((integrable_const T).mono' hGm_x.aestronglyMeasurable
                (Eventually.of_forall fun c => by rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hu0 _) hT)]; exact min_le_right _ _))
              (Eventually.of_forall fun c => le_min (hu0 _) hT)]
            unfold treeMeas
            rw [lintegral_prod (f := fun c : Leaf r × (Fin k → ℝ) => ENNReal.ofReal (min (B.u (yF (br x.2 c.1) c.2)) T))
              (ENNReal.measurable_ofReal.comp hGm_x).aemeasurable, lintegral_sum_measure]
            refine ENNReal.tsum_le_tsum fun γ => ?_
            rw [lintegral_smul_measure, lintegral_dirac' γ (f := fun γ' => ∫⁻ ν, ENNReal.ofReal (min (B.u (yF (br x.2 γ') ν)) T) ∂gaussV (E := Fin k) 1)
              (measurable_of_countable _), smul_eq_mul]
        _ = ∫⁻ ω, ∫⁻ ν, ENNReal.ofReal (min (B.u (yF ω ν)) T) ∂gaussV (E := Fin k) 1 ∂brLaw (gK k) r := by
            exact lintegral_rpc ruelleFact hr (gK k) (fun _ => inferInstance)
              (g := fun ω => ∫⁻ ν, ENNReal.ofReal (min (B.u (yF ω ν)) T) ∂gaussV (E := Fin k) 1)
              (ENNReal.measurable_ofReal.comp hG_meas).lintegral_prod_right'
        _ ≤ ∫⁻ ω, ∫⁻ ν, ENNReal.ofReal (1 / 2 * (yF ω ν ⬝ᵥ (H *ᵥ yF ω ν)) + c₀) ∂gaussV (E := Fin k) 1 ∂brLaw (gK k) r :=
            lintegral_mono fun ω => lintegral_mono fun ν => ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (huQ (yF ω ν)))
        _ = ENNReal.ofReal (1 / 2 * frob H Qd + c₀) := yF_quad_expect hρ hQd hH hc₀
    have hL_int : Integrable (fun x => ∫ c, min (B.u (yF (br x.2 c.1) c.2)) T ∂gibbsT (gaussV (E := Fin k) 1) Hrow x) (treeLaw (gK k)) := by
      have hG1 := (aestronglyMeasurable_G12 hr (gK k) (gaussV (E := Fin k) 1) (IsProbabilityMeasure.ne_zero _) hH_meas hG_meas hT
        (fun ω ν => abs_le.2 ⟨by linarith [le_min (hu0 (yF ω ν)) hT], min_le_right _ _⟩) hfin 0).1
      have hH0 : Hpert Hrow (fun ω ν => min (B.u (yF ω ν)) T) 0 = Hrow := by funext ω ν; simp [Hpert]
      have heq : (fun x => ∫ c, min (B.u (yF (br x.2 c.1) c.2)) T ∂gibbsT (gaussV (E := Fin k) 1) Hrow x) =
          G1gen (gaussV (E := Fin k) 1) Hrow (fun ω ν => min (B.u (yF ω ν)) T) 0 := by
        funext x; simp [G1gen, hH0]
      refine (integrable_const T).mono' (by rw [heq]; exact hG1) ?_
      filter_upwards [hgood] with x hg
      have hprob : IsProbabilityMeasure (gibbsT (gaussV (E := Fin k) 1) Hrow x) :=
        gibbsT_prob_of_good hg.1 hg.2.1
      refine (norm_integral_le_of_norm_le (G := ℝ) (integrable_const T) (Eventually.of_forall fun c => ?_)).trans (by simp)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hu0 _) hT)]; exact min_le_right _ _
    have hof := ofReal_integral_eq_lintegral_ofReal hL_int (Eventually.of_forall hL_nn)
    rw [← hof] at hlin
    have hQ_psd : Qd.PosSemidef := by have := hQd.add (MonoT.psd hρ r le_rfl); simpa using this
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by norm_num) (frob_psd_nonneg hH hQ_psd)) hc₀)).1 hlin
  exact htr_le.trans (mul_le_mul_of_nonneg_left hone_le hM.le)

end RowMats

/-! ### Bounding `eCI` from `epsO` via `row_conc` -/

section ECI

variable [hB : Fact B.OK]

lemma eCI_of_epsO (B : CavB k m) [hB : Fact B.OK] {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ P₀ : ℕ, ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ}
      (hz : Z3 z) (hp : 0 < p) (hP : P₀ ≤ p) {ρ : ℕ → KM k} {Qd : KM k}
      (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {D : ℝ} (hD0 : 0 ≤ D)
      (hD : epsO B r T z (scP (p + 1)) p ρ Qd ≤ D),
      ∫ ω, eCI B r T z (scP (p + 1)) p (ℓB B r ρ Qd) (SbB B r ρ Qd) (HbB B r ρ Qd) ω ∂PO B T p ≤
        ε + K₀ * (D + ((p : ℝ) + 1)⁻¹) := by
  by_cases hL0 : B.L = 0
  · -- When `L = 0`, `G = 0`, `Hs = 0`, `ℓB = 0`, `SbB = 0`, `HbB = 0`, so `eCI = 0`!
    refine ⟨0, le_rfl, 1, fun {t r} hr T z {p} hz hp hP {ρ Qd} hL {D} hD0 hD => ?_⟩
    have hG0 : ∀ y a, B.G y a = 0 := fun y a => abs_nonpos_iff.1 (by simpa [hL0] using hB.out.hu.bG y a)
    have hH0 : ∀ y a b, B.Hs y a b = 0 := fun y a b => abs_nonpos_iff.1 (by simpa [hL0] using hB.out.hu.bH y a b)
    have he : ∀ ω, eCI B r T z (scP (p + 1)) p (ℓB B r ρ Qd) (SbB B r ρ Qd) (HbB B r ρ Qd) ω = 0 := fun ω => by
      have e1 : ∀ c c' : Fin p → Fin m, RG B (scP (p + 1)) ω.1 c c' = 0 := fun c c' => by ext a b; simp [RG, hG0]
      have e2 : ∀ c : Fin p → Fin m, RH B (scP (p + 1)) ω.1 c = 0 := fun c => by ext a b; simp [RH, hH0]
      simp [eCI, ℓB, SbB, HbB, hL0, e1, e2, n1, av2]
    simp_rw [he, integral_zero]; linarith
  have hLp : 0 < B.L := lt_of_le_of_ne hB.out.hu.L0 (Ne.symm hL0)
  have hL2p : 0 < B.L ^ 2 := sq_pos_of_pos hLp
  have hα := hB.out.hα
  -- Apply `row_conc` to all `3 * k^2` pairs of test functions `(G_a/L, G_b/L)`, `(G_a G_b / L^2, 1)`, `(Hs_ab / L, 1)`
  set N3 : ℝ := 3 * (k : ℝ) ^ 2 * (B.α * max (B.L ^ 2) B.L) + 1
  have hN3 : 0 < N3 := by positivity
  set ε₁ : ℝ := ε / N3
  have hε₁ : 0 < ε₁ := div_pos hε hN3
  have hrc1 : ∀ a b : Fin k, ∃ K₀ ≥ 0, ∃ P₀ : ℕ, ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ} {s : ℝ}
      (hz : Z3 z) (hp : 0 < p) (hP : P₀ ≤ p) (hs : SOK s p) {ρ : ℕ → KM k} {Qd : KM k}
      (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {Dt : ℝ},
      epsO B r T z s p ρ Qd + 2 * k ^ 2 * (1 - s ^ 2 * p) ≤ Dt →
      ∫ ω : OX k p T, av2 (Gs B r T z s p ω) (fun c c' =>
        |Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
          FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)|) ∂PO B T p ≤ ε₁ + K₀ * Dt := fun a b => by
    obtain ⟨K₀, hK₀, P₀, h⟩ := row_conc B (Ψ₁ := fun h => B.G h a / B.L) (Ψ₂ := fun h => B.G h b / B.L)
      (((continuous_apply a).comp hB.out.hu.cG).div_const _) (((continuous_apply b).comp hB.out.hu.cG).div_const _)
      (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a)
      (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h b) hε₁
    exact ⟨K₀, hK₀, P₀, fun {t r} hr T z {p s} hz hp hP hs {ρ Qd} hL {Dt} hD => (h hr T z hz hp hP hs hL hD).2⟩
  have hrc2 : ∀ a b : Fin k, ∃ K₀ ≥ 0, ∃ P₀ : ℕ, ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ} {s : ℝ}
      (hz : Z3 z) (hp : 0 < p) (hP : P₀ ≤ p) (hs : SOK s p) {ρ : ℕ → KM k} {Qd : KM k}
      (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {Dt : ℝ},
      epsO B r T z s p ρ Qd + 2 * k ^ 2 * (1 - s ^ 2 * p) ≤ Dt →
      ∫ ω : OX k p T, av2 (Gs B r T z s p ω) (fun c c' =>
        |Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
          FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)|) ∂PO B T p ≤ ε₁ + K₀ * Dt := fun a b => by
    obtain ⟨K₀, hK₀, P₀, h⟩ := row_conc B (Ψ₁ := fun h => B.G h a * B.G h b / B.L ^ 2) (Ψ₂ := fun _ => 1)
      ((((continuous_apply a).comp hB.out.hu.cG).mul ((continuous_apply b).comp hB.out.hu.cG)).div_const _) continuous_const
      (fun h => by rw [abs_div, abs_of_pos hL2p, div_le_one hL2p, abs_mul, pow_two]; exact mul_le_mul (hB.out.hu.bG h a) (hB.out.hu.bG h b) (abs_nonneg _) hB.out.hu.L0)
      (fun _ => by simp) hε₁
    exact ⟨K₀, hK₀, P₀, fun {t r} hr T z {p s} hz hp hP hs {ρ Qd} hL {Dt} hD => (h hr T z hz hp hP hs hL hD).2⟩
  have hrc3 : ∀ a b : Fin k, ∃ K₀ ≥ 0, ∃ P₀ : ℕ, ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ} {s : ℝ}
      (hz : Z3 z) (hp : 0 < p) (hP : P₀ ≤ p) (hs : SOK s p) {ρ : ℕ → KM k} {Qd : KM k}
      (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {Dt : ℝ},
      epsO B r T z s p ρ Qd + 2 * k ^ 2 * (1 - s ^ 2 * p) ≤ Dt →
      ∫ ω : OX k p T, av2 (Gs B r T z s p ω) (fun c c' =>
        |Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
          FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)|) ∂PO B T p ≤ ε₁ + K₀ * Dt := fun a b => by
    obtain ⟨K₀, hK₀, P₀, h⟩ := row_conc B (Ψ₁ := fun h => B.Hs h a b / B.L) (Ψ₂ := fun _ => 1)
      (((continuous_apply_apply a b).comp hB.out.hu.cH).div_const _) continuous_const
      (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bH h a b)
      (fun _ => by simp) hε₁
    exact ⟨K₀, hK₀, P₀, fun {t r} hr T z {p s} hz hp hP hs {ρ Qd} hL {Dt} hD => (h hr T z hz hp hP hs hL hD).2⟩
  choose K1 hK1 P1 h1 using hrc1
  choose K2 hK2 P2 h2 using hrc2
  choose K3 hK3 P3 h3 using hrc3
  set Kmax : ℝ := ∑ a : Fin k, ∑ b : Fin k, (K1 a b + K2 a b + K3 a b)
  have hKmax : 0 ≤ Kmax := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by linarith [hK1 a b, hK2 a b, hK3 a b]
  set Pmax : ℕ := (Finset.univ.sup fun q : Fin k × Fin k => max (P1 q.1 q.2) (max (P2 q.1 q.2) (P3 q.1 q.2)))
  -- Total constant absorbing `2 * k^2` factor from `1 - s^2 * p = (p+1)^{-1}` and the `(p+1)^{-1}` scaling gap
  set Cscale : ℝ := B.α * max (B.L ^ 2) B.L
  set Kfin : ℝ := Cscale * Kmax * max 1 (2 * (k : ℝ) ^ 2) + 3 * (k : ℝ) ^ 2 * Cscale
  refine ⟨Kfin, by positivity, Pmax, fun {t r} hr T z {p} hz hp hP {ρ Qd} hL {D} hD0 hD => ?_⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨s1, -⟩ := scP_facts hp
  set s := scP (p + 1)
  obtain ⟨hs2, -, hs1, hsi⟩ := scale_facts s1
  have h1sp : 1 - s ^ 2 * p = ((p : ℝ) + 1)⁻¹ := by
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    rw [hsi]; field_simp [hp1]; ring
  have hDt : epsO B r T z s p ρ Qd + 2 * k ^ 2 * (1 - s ^ 2 * p) ≤ D + 2 * k ^ 2 * ((p : ℝ) + 1)⁻¹ := by
    rw [h1sp]; linarith
  have hR := rowLim_B (B := B) (r := r) (ρ := ρ) (Qd := Qd) hr
  -- Note: for `FLr _ (fun _ => 1)`, its value is independent of `l ≤ r`!
  have hFL_indep : ∀ {Ψ : (Fin k → ℝ) → ℝ}, Continuous Ψ → (∀ h, |Ψ h| ≤ 1) → ∀ l ≤ r,
      FLr B r ρ Qd Ψ (fun _ => 1) l = FLr B r ρ Qd Ψ (fun _ => 1) r := fun {Ψ} hΨ bΨ l hl => by
    obtain ⟨K, C, hK⟩ := Hb_HOK (r := r) (rowVOK (B := B)) (fun _ => 0) ρ Qd
    have hπ : (Measure.dirac () : Measure Unit) ≠ 0 := IsProbabilityMeasure.ne_zero _
    have hob := nav_OB (r := r) (rowVOK (B := B)) ρ Qd (fun _ => hΨ) (fun _ => bΨ)
    unfold FLr FL
    have e1 : ∀ u v : Branch (Fin k → ℝ) r × Unit,
        nav (fun (_ : Unit) h => B.lam * B.u h) ρ Qd (fun _ => Ψ) u *
        nav (fun (_ : Unit) h => B.lam * B.u h) ρ Qd (fun _ _ => 1) v = navR B r ρ Qd Ψ u := fun u v => by
      change navR B r ρ Qd Ψ u * navR B r ρ Qd (fun _ => 1) v = _; rw [navR_one, mul_one]
    simp_rw [e1]
    rw [lev_one expMom_gauss hπ hK hl hob, lev_one expMom_gauss hπ hK le_rfl hob]
  -- Compare `RG/RH` with `B.α * L^2 * Xr`
  have hs_gap : ∀ (ω : OX k p T) (a b : Fin k) (c c' : Fin p → Fin m),
      |(RG B s ω.1 c c' - B.α • ℓB B r ρ Qd (meet (0 : Leaf r) (0 : Leaf r))) a b| ≥ 0 := fun _ _ _ _ _ => abs_nonneg _
  -- Integrability of `eCI` and `n`
  have hQ_n : Integrable (fun ω : OX k p T => (ω.1.1 : ℝ) / (B.α * p)) (PO B T p) ∧
      ∫ ω : OX k p T, (ω.1.1 : ℝ) / (B.α * p) ∂PO B T p = 1 := by
    have mp : MeasurePreserving (fun ω : OX k p T => ω.1.1) (PO B T p) (poissonMeasure (B.α * p).toNNReal) :=
      measurePreserving_fst.comp measurePreserving_fst
    obtain ⟨i1, e1, -⟩ := pois_mom (N := (B.α * p).toNNReal)
    have hN : ((B.α * p).toNNReal : ℝ) = B.α * p := N_eq hB.out p
    have i' := i1.div_const (B.α * p)
    refine ⟨(mp.integrable_comp i'.aestronglyMeasurable).2 i', ?_⟩
    rw [mp_int mp i'.aestronglyMeasurable, integral_div, e1, hN, div_self (by positivity)]
  -- Bound the three terms of `eCI` entry by entry
  have hRG_eq : ∀ (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Fin p → Fin m) (a b : Fin k),
      RG B s x c c' a b = (B.α * B.L ^ 2) * Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) x c c' -
        ((p : ℝ) + 1)⁻¹ * (B.α * B.L ^ 2) * Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) x c c' := fun x c c' a b => by
    unfold RG Xr
    simp only [Matrix.of_apply, hsi]
    have e : ∑ i ∈ range x.1, (B.G (B.y s x.2 c i) a / B.L) * (B.G (B.y s x.2 c' i) b / B.L) =
        (B.L ^ 2)⁻¹ * ∑ i ∈ range x.1, B.G (B.y s x.2 c i) a * B.G (B.y s x.2 c' i) b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by field_simp [hLp.ne']
    rw [e]
    have hNp : B.α * p ≠ 0 := by positivity
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hNp, hp1, hL2p.ne']; ring
  have hRGs_eq : ∀ (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Fin p → Fin m) (a b : Fin k),
      RG B s x c c a b = (B.α * B.L ^ 2) * Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) x c c' -
        ((p : ℝ) + 1)⁻¹ * (B.α * B.L ^ 2) * Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) x c c' := fun x c c' a b => by
    unfold RG Xr
    simp only [Matrix.of_apply, hsi, mul_one]
    have e : ∑ i ∈ range x.1, (B.G (B.y s x.2 c i) a * B.G (B.y s x.2 c i) b / B.L ^ 2) =
        (B.L ^ 2)⁻¹ * ∑ i ∈ range x.1, B.G (B.y s x.2 c i) a * B.G (B.y s x.2 c i) b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by field_simp [hL2p.ne']
    rw [e]
    have hNp : B.α * p ≠ 0 := by positivity
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hNp, hp1, hL2p.ne']; ring
  have hRH_eq : ∀ (x : ℕ × (ℕ × ℕ → ℝ)) (c c' : Fin p → Fin m) (a b : Fin k),
      RH B s x c a b = (B.α * B.L) * Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) x c c' -
        ((p : ℝ) + 1)⁻¹ * (B.α * B.L) * Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) x c c' := fun x c c' a b => by
    unfold RH Xr
    simp only [Matrix.of_apply, hsi, mul_one]
    have e : ∑ i ∈ range x.1, (B.Hs (B.y s x.2 c i) a b / B.L) =
        B.L⁻¹ * ∑ i ∈ range x.1, B.Hs (B.y s x.2 c i) a b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by field_simp [hLp.ne']
    rw [e]
    have hNp : B.α * p ≠ 0 := by positivity
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hNp, hp1, hLp.ne']; ring
  -- Combine into a pointwise bound on `eCI`
  have hP1 : ∀ a b, P1 a b ≤ p := fun a b => ((le_max_left _ _).trans (Finset.le_sup (f := fun q : Fin k × Fin k => max (P1 q.1 q.2) (max (P2 q.1 q.2) (P3 q.1 q.2))) (Finset.mem_univ (a, b)))).trans hP
  have hP2 : ∀ a b, P2 a b ≤ p := fun a b => (((le_max_left _ _).trans (le_max_right _ _)).trans (Finset.le_sup (f := fun q : Fin k × Fin k => max (P1 q.1 q.2) (max (P2 q.1 q.2) (P3 q.1 q.2))) (Finset.mem_univ (a, b)))).trans hP
  have hP3 : ∀ a b, P3 a b ≤ p := fun a b => (((le_max_right _ _).trans (le_max_right _ _)).trans (Finset.le_sup (f := fun q : Fin k × Fin k => max (P1 q.1 q.2) (max (P2 q.1 q.2) (P3 q.1 q.2))) (Finset.mem_univ (a, b)))).trans hP
  set f1 : Fin k → Fin k → OX k p T → ℝ := fun a b ω => av2 (Gs B r T z s p ω) fun c c' =>
    |Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
      FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)|
  set f2 : Fin k → Fin k → OX k p T → ℝ := fun a b ω => av2 (Gs B r T z s p ω) fun c c' =>
    |Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
      FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)|
  set f3 : Fin k → Fin k → OX k p T → ℝ := fun a b ω => av2 (Gs B r T z s p ω) fun c c' =>
    |Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
      FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)|
  have hi_f1 : ∀ a b, Integrable (f1 a b) (PO B T p) := fun a b => by
    obtain ⟨K₀, -, P₀, h⟩ := row_conc B (Ψ₁ := fun h => B.G h a / B.L) (Ψ₂ := fun h => B.G h b / B.L)
      (((continuous_apply a).comp hB.out.hu.cG).div_const _) (((continuous_apply b).comp hB.out.hu.cG).div_const _)
      (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a)
      (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h b) one_pos
    -- Actually, `row_conc` requires `P₀ ≤ p`, so prove integrability directly via `Xr_abs` + `hQ_n`!
    have hmG := meas_Gs (B := B) (r := r) (T := T) (z := z) (s := s) (p := p)
    have hm : Measurable (f1 a b) := meas_av2 hmG fun c c' =>
      (((meas_Xr (((continuous_apply a).comp hB.out.hu.cG).div_const _) (((continuous_apply b).comp hB.out.hu.cG).div_const _) c.2 c'.2).comp measurable_fst).sub_const _).abs
    refine (hQ_n.1.add (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine av2_abs (A := (ω.1.1 : ℝ) / (B.α * p) + 1) (by positivity) fun c c' => ?_
    rw [abs_abs]
    refine (abs_sub _ _).trans (add_le_add (Xr_abs (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a)
      (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h b) (by positivity) ω.1 c.2 c'.2)
      (FL_abs (rowVOK (B := B)) hr _ _ _ (fun _ => ((continuous_apply a).comp hB.out.hu.cG).div_const _)
        (fun _ => ((continuous_apply b).comp hB.out.hu.cG).div_const _)
        (fun _ h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a)
        (fun _ h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h b) (meet_le _ _)))
  have hi_f2 : ∀ a b, Integrable (f2 a b) (PO B T p) := fun a b => by
    have hmG := meas_Gs (B := B) (r := r) (T := T) (z := z) (s := s) (p := p)
    have hc := (((continuous_apply a).comp hB.out.hu.cG).mul ((continuous_apply b).comp hB.out.hu.cG)).div_const (B.L ^ 2)
    have hb : ∀ h, |B.G h a * B.G h b / B.L ^ 2| ≤ 1 := fun h => by
      rw [abs_div, abs_of_pos hL2p, div_le_one hL2p, abs_mul, pow_two]; exact mul_le_mul (hB.out.hu.bG h a) (hB.out.hu.bG h b) (abs_nonneg _) hB.out.hu.L0
    have hm : Measurable (f2 a b) := meas_av2 hmG fun c c' =>
      (((meas_Xr hc continuous_const c.2 c'.2).comp measurable_fst).sub_const _).abs
    refine (hQ_n.1.add (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine av2_abs (A := (ω.1.1 : ℝ) / (B.α * p) + 1) (by positivity) fun c c' => ?_
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (Xr_abs hb (fun _ => by simp) (by positivity) ω.1 c.2 c'.2)
      (FL_abs (rowVOK (B := B)) hr _ _ _ (fun _ => hc) (fun _ => continuous_const) (fun _ => hb) (fun _ _ => by simp) (meet_le _ _)))
  have hi_f3 : ∀ a b, Integrable (f3 a b) (PO B T p) := fun a b => by
    have hmG := meas_Gs (B := B) (r := r) (T := T) (z := z) (s := s) (p := p)
    have hc := ((continuous_apply_apply a b).comp hB.out.hu.cH).div_const B.L
    have hb : ∀ h, |B.Hs h a b / B.L| ≤ 1 := fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bH h a b
    have hm : Measurable (f3 a b) := meas_av2 hmG fun c c' =>
      (((meas_Xr hc continuous_const c.2 c'.2).comp measurable_fst).sub_const _).abs
    refine (hQ_n.1.add (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine av2_abs (A := (ω.1.1 : ℝ) / (B.α * p) + 1) (by positivity) fun c c' => ?_
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (Xr_abs hb (fun _ => by simp) (by positivity) ω.1 c.2 c'.2)
      (FL_abs (rowVOK (B := B)) hr _ _ _ (fun _ => hc) (fun _ => continuous_const) (fun _ => hb) (fun _ _ => by simp) (meet_le _ _)))
  have hdom : ∀ᵐ ω ∂PO B T p, eCI B r T z s p (ℓB B r ρ Qd) (SbB B r ρ Qd) (HbB B r ρ Qd) ω ≤
      Cscale * (∑ a : Fin k, ∑ b : Fin k, (f1 a b ω + f2 a b ω + f3 a b ω)) +
      3 * (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := by
    filter_upwards [Gs_prob (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
    set G := Gs B r T z s p ω
    have hL2_le : B.α * B.L ^ 2 ≤ Cscale := mul_le_mul_of_nonneg_left (le_max_left _ _) hα.le
    have hL1_le : B.α * B.L ≤ Cscale := mul_le_mul_of_nonneg_left (le_max_right _ _) hα.le
    have h1_term : av2 G (fun c c' => n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓB B r ρ Qd (meet c.1 c'.1))) ≤
        Cscale * (∑ a : Fin k, ∑ b : Fin k, f1 a b ω) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := by
      have hpt : ∀ c c' : Cf r p m, n1 (RG B s ω.1 c.2 c'.2 - B.α • ℓB B r ρ Qd (meet c.1 c'.1)) ≤
          Cscale * ∑ a : Fin k, ∑ b : Fin k, |Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)| +
          (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := fun c c' => by
        unfold n1
        rw [Finset.mul_sum]
        have hk2 : (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) =
            ∑ _a : Fin k, ∑ _b : Fin k, Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := by simp; ring
        rw [hk2, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hRG_eq]
        simp only [ℓB, if_neg hL0, Matrix.of_apply]
        have e : B.α * B.L ^ 2 * Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
            ((p : ℝ) + 1)⁻¹ * (B.α * B.L ^ 2) * Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
            B.α * (B.L ^ 2 * FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)) =
            (B.α * B.L ^ 2) * (Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
              FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)) -
            ((p : ℝ) + 1)⁻¹ * (B.α * B.L ^ 2) * Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 := by ring
        rw [e]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_right hL2_le (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
          have hxr := Xr_abs (B := B) (s := s) (Ψ₁ := fun h => B.G h a / B.L) (Ψ₂ := fun h => B.G h b / B.L)
            (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a)
            (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h b) (by positivity) ω.1 c.2 c'.2
          have h1' : ((p : ℝ) + 1)⁻¹ * (B.α * B.L ^ 2) ≤ Cscale * ((p : ℝ) + 1)⁻¹ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hL2_le (by positivity)
          exact mul_le_mul h1' hxr (abs_nonneg _) (by positivity)
      have hb_rhs : ∀ c c' : Cf r p m, |Cscale * ∑ a : Fin k, ∑ b : Fin k,
          |Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)| +
          (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p))| ≤
          Cscale * (k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1)) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := fun c c' => by
        rw [abs_of_nonneg (by positivity)]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
        calc _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, ((ω.1.1 : ℝ) / (B.α * p) + 1) := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              (abs_sub _ _).trans (add_le_add (Xr_abs (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a)
                (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h b) (by positivity) ω.1 c.2 c'.2)
                (FL_abs (rowVOK (B := B)) hr _ _ _ (fun _ => ((continuous_apply a).comp hB.out.hu.cG).div_const _)
                  (fun _ => ((continuous_apply b).comp hB.out.hu.cG).div_const _)
                  (fun _ h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a)
                  (fun _ h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h b) (meet_le _ _)))
          _ = _ := by simp; ring
      set A1 : ℝ := max (k ^ 2 * (B.L ^ 2 * (s ^ 2 * ω.1.1) + B.α * B.L ^ 2))
        (Cscale * (k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1)) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)))
      have hA1 : 0 ≤ A1 := le_trans (by positivity) (le_max_left _ _)
      have hle := av2_le (G := G) hA1
        (fun c c' => (n1_RG hR ω.1 c.2 c'.2 (meet_le _ _)).trans (le_max_left _ _))
        (fun c c' => (hb_rhs c c').trans (le_max_right _ _)) hpt
      have hbd1 : ∀ (a b : Fin k) (c c' : Cf r p m),
          |(|Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)|)| ≤
          (ω.1.1 : ℝ) / (B.α * p) + 1 := fun a b c c' => by
        rw [abs_abs]
        exact (abs_sub _ _).trans (add_le_add (Xr_abs (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a)
          (fun h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h b) (by positivity) ω.1 c.2 c'.2)
          (FL_abs (rowVOK (B := B)) hr _ _ _ (fun _ => ((continuous_apply a).comp hB.out.hu.cG).div_const _)
            (fun _ => ((continuous_apply b).comp hB.out.hu.cG).div_const _)
            (fun _ h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h a)
            (fun _ h => by rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bG h b) (meet_le _ _)))
      have hbd_sum1 : ∀ c c' : Cf r p m, |(∑ a : Fin k, ∑ b : Fin k,
          |Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)|)| ≤
          k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1) := fun c c' => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)]
        calc _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, ((ω.1.1 : ℝ) / (B.α * p) + 1) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by simpa [abs_abs] using hbd1 a b c c'
          _ = _ := by simp; ring
      have heval1 : av2 G (fun c c' => Cscale * ∑ a : Fin k, ∑ b : Fin k,
            |Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
              FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)| +
            (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p))) =
          Cscale * (∑ a : Fin k, ∑ b : Fin k, f1 a b ω) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := by
        have hlin := av2_lin (G := G) (a := Cscale) (b := 1)
          (F' := fun _ _ => (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)))
          (A := k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1))
          (A' := (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p))) (by positivity) (by positivity)
          hbd_sum1 (fun _ _ => by rw [abs_of_nonneg (by positivity)])
        simp only [one_mul] at hlin
        rw [hlin, av2_const]
        congr 1
        have hs1' := av2_sum (G := G) Finset.univ (a := 1) (A := k * ((ω.1.1 : ℝ) / (B.α * p) + 1)) (by positivity)
          (F := fun a c c' => ∑ b : Fin k, |Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)|) fun a c c' => by
          rw [abs_of_nonneg (Finset.sum_nonneg fun b _ => abs_nonneg _)]
          calc _ ≤ ∑ _b : Fin k, ((ω.1.1 : ℝ) / (B.α * p) + 1) := Finset.sum_le_sum fun b _ => by simpa [abs_abs] using hbd1 a b c c'
            _ = _ := by simp; ring
        simp only [one_mul] at hs1'
        rw [hs1']
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        have hs2' := av2_sum (G := G) Finset.univ (a := 1) (A := (ω.1.1 : ℝ) / (B.α * p) + 1) (by positivity)
          (F := fun b c c' => |Xr B s (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a / B.L) (fun h => B.G h b / B.L) (meet c.1 c'.1)|) (hbd1 a)
        simpa [one_mul, f1] using hs2'
      linarith
    -- Term 2: `RG_diag` (`f2`)
    have h2_term : ∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • SbB B r ρ Qd) ∂G ≤
        Cscale * (∑ a : Fin k, ∑ b : Fin k, f2 a b ω) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := by
      have hc2 : ∀ a b, Continuous fun h => B.G h a * B.G h b / B.L ^ 2 := fun a b =>
        (((continuous_apply a).comp hB.out.hu.cG).mul ((continuous_apply b).comp hB.out.hu.cG)).div_const _
      have hb2 : ∀ a b h, |B.G h a * B.G h b / B.L ^ 2| ≤ 1 := fun a b h => by
        rw [abs_div, abs_of_pos hL2p, div_le_one hL2p, abs_mul, pow_two]
        exact mul_le_mul (hB.out.hu.bG h a) (hB.out.hu.bG h b) (abs_nonneg _) hB.out.hu.L0
      have hav_eq : ∫ c, n1 (RG B s ω.1 c.2 c.2 - B.α • SbB B r ρ Qd) ∂G =
          av2 G fun c _ => n1 (RG B s ω.1 c.2 c.2 - B.α • SbB B r ρ Qd) := by
        unfold av2; simp [integral_const]
      rw [hav_eq]
      have hpt : ∀ c c' : Cf r p m, n1 (RG B s ω.1 c.2 c.2 - B.α • SbB B r ρ Qd) ≤
          Cscale * ∑ a : Fin k, ∑ b : Fin k, |Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)| +
          (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := fun c c' => by
        unfold n1; rw [Finset.mul_sum]
        have hk2 : (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) =
            ∑ _a : Fin k, ∑ _b : Fin k, Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := by simp; ring
        rw [hk2, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hRGs_eq ω.1 c.2 c'.2 a b]
        simp only [SbB, if_neg hL0, Matrix.of_apply]
        rw [← hFL_indep (hc2 a b) (hb2 a b) (meet c.1 c'.1) (meet_le _ _)]
        have e : B.α * B.L ^ 2 * Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
            ((p : ℝ) + 1)⁻¹ * (B.α * B.L ^ 2) * Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
            B.α * (B.L ^ 2 * FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)) =
            (B.α * B.L ^ 2) * (Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
              FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)) -
            ((p : ℝ) + 1)⁻¹ * (B.α * B.L ^ 2) * Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 := by ring
        rw [e]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_right hL2_le (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
          have hxr := Xr_abs (B := B) (s := s) (Ψ₁ := fun h => B.G h a * B.G h b / B.L ^ 2) (Ψ₂ := fun _ => 1)
            (hb2 a b) (fun _ => by simp) (by positivity) ω.1 c.2 c'.2
          have h1' : ((p : ℝ) + 1)⁻¹ * (B.α * B.L ^ 2) ≤ Cscale * ((p : ℝ) + 1)⁻¹ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hL2_le (by positivity)
          exact mul_le_mul h1' hxr (abs_nonneg _) (by positivity)
      have hbd2 : ∀ (a b : Fin k) (c c' : Cf r p m),
          |(|Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)|)| ≤
          (ω.1.1 : ℝ) / (B.α * p) + 1 := fun a b c c' => by
        rw [abs_abs]
        exact (abs_sub _ _).trans (add_le_add (Xr_abs (hb2 a b) (fun _ => by simp) (by positivity) ω.1 c.2 c'.2)
          (FL_abs (rowVOK (B := B)) hr _ _ _ (fun _ => hc2 a b) (fun _ => continuous_const)
            (fun _ => hb2 a b) (fun _ _ => by simp) (meet_le _ _)))
      have hbd_sum2 : ∀ c c' : Cf r p m, |(∑ a : Fin k, ∑ b : Fin k,
          |Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)|)| ≤
          k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1) := fun c c' => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)]
        calc _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, ((ω.1.1 : ℝ) / (B.α * p) + 1) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by have := hbd2 a b c c'; rwa [abs_abs] at this
          _ = _ := by simp; ring
      have hb_rhs2 : ∀ c c' : Cf r p m, |Cscale * ∑ a : Fin k, ∑ b : Fin k,
          |Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)| +
          (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p))| ≤
          Cscale * (k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1)) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := fun c c' => by
        rw [abs_of_nonneg (by positivity)]
        have hsum_le2 : ∑ a : Fin k, ∑ b : Fin k,
            |Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
              FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)| ≤
            k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1) :=
          (le_abs_self _).trans (hbd_sum2 c c')
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_le2 (by positivity)) le_rfl
      have h_lhs2 : ∀ c : Cf r p m, |n1 (RG B s ω.1 c.2 c.2 - B.α • SbB B r ρ Qd)| ≤ k ^ 2 * (B.L ^ 2 * (s ^ 2 * ω.1.1) + B.α * B.L ^ 2) := fun c => by
        rw [abs_of_nonneg (n1_nonneg _)]
        refine n1_le fun a b => ?_
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · unfold RG; rw [Matrix.of_apply, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hsum_g : |∑ i ∈ range ω.1.1, B.G (B.y s ω.1.2 c.2 i) a * B.G (B.y s ω.1.2 c.2 i) b| ≤ ω.1.1 * B.L ^ 2 := by
            calc |∑ i ∈ range ω.1.1, B.G (B.y s ω.1.2 c.2 i) a * B.G (B.y s ω.1.2 c.2 i) b|
                ≤ ∑ i ∈ range ω.1.1, |B.G (B.y s ω.1.2 c.2 i) a * B.G (B.y s ω.1.2 c.2 i) b| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i ∈ range ω.1.1, B.L ^ 2 := Finset.sum_le_sum fun i _ => by
                  rw [abs_mul, pow_two]; exact mul_le_mul (hB.out.hu.bG _ a) (hB.out.hu.bG _ b) (abs_nonneg _) hB.out.hu.L0
              _ = ω.1.1 * B.L ^ 2 := by simp
          calc s ^ 2 * |∑ i ∈ range ω.1.1, B.G (B.y s ω.1.2 c.2 i) a * B.G (B.y s ω.1.2 c.2 i) b|
              ≤ s ^ 2 * (ω.1.1 * B.L ^ 2) := mul_le_mul_of_nonneg_left hsum_g (sq_nonneg _)
            _ = B.L ^ 2 * (s ^ 2 * ω.1.1) := by ring
        · rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left (hR.bS a b) hα.le
      set A2 : ℝ := max (k ^ 2 * (B.L ^ 2 * (s ^ 2 * ω.1.1) + B.α * B.L ^ 2))
        (Cscale * (k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1)) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)))
      have hle2 := av2_le (G := G) (le_trans (by positivity) (le_max_left _ _))
        (fun c _ => (h_lhs2 c).trans (le_max_left _ _))
        (fun c c' => (hb_rhs2 c c').trans (le_max_right _ _)) hpt
      have heval2 : av2 G (fun c c' => Cscale * ∑ a : Fin k, ∑ b : Fin k,
            |Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
              FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)| +
            (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p))) =
          Cscale * (∑ a : Fin k, ∑ b : Fin k, f2 a b ω) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := by
        have hlin := av2_lin (G := G) (a := Cscale) (b := 1)
          (F' := fun _ _ => (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)))
          (A := k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1))
          (A' := (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p))) (by positivity) (by positivity)
          hbd_sum2 (fun _ _ => by rw [abs_of_nonneg (by positivity)])
        simp only [one_mul] at hlin
        rw [hlin, av2_const]; congr 1
        have hs1' := av2_sum (G := G) Finset.univ (a := 1) (A := k * ((ω.1.1 : ℝ) / (B.α * p) + 1)) (by positivity)
          (F := fun a c c' => ∑ b : Fin k, |Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)|) fun a c c' => by
          rw [abs_of_nonneg (Finset.sum_nonneg fun b _ => abs_nonneg _)]
          calc _ ≤ ∑ _b : Fin k, ((ω.1.1 : ℝ) / (B.α * p) + 1) := Finset.sum_le_sum fun b _ => by simpa [abs_abs] using hbd2 a b c c'
            _ = _ := by simp; ring
        simp only [one_mul] at hs1'
        rw [hs1']; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        have hs2' := av2_sum (G := G) Finset.univ (a := 1) (A := (ω.1.1 : ℝ) / (B.α * p) + 1) (by positivity)
          (F := fun b c c' => |Xr B s (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.G h a * B.G h b / B.L ^ 2) (fun _ => 1) (meet c.1 c'.1)|) (hbd2 a)
        simpa [one_mul, f2] using hs2'
      linarith
    -- Term 3: `RH` (`f3`)
    have h3_term : ∫ c, n1 (RH B s ω.1 c.2 - B.α • HbB B r ρ Qd) ∂G ≤
        Cscale * (∑ a : Fin k, ∑ b : Fin k, f3 a b ω) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := by
      have hc3 : ∀ a b, Continuous fun h => B.Hs h a b / B.L := fun a b =>
        ((continuous_apply_apply a b).comp hB.out.hu.cH).div_const _
      have hb3 : ∀ a b h, |B.Hs h a b / B.L| ≤ 1 := fun a b h => by
        rw [abs_div, abs_of_pos hLp, div_le_one hLp]; exact hB.out.hu.bH h a b
      have hav_eq : ∫ c, n1 (RH B s ω.1 c.2 - B.α • HbB B r ρ Qd) ∂G =
          av2 G fun c _ => n1 (RH B s ω.1 c.2 - B.α • HbB B r ρ Qd) := by
        unfold av2; simp [integral_const]
      rw [hav_eq]
      have hpt : ∀ c c' : Cf r p m, n1 (RH B s ω.1 c.2 - B.α • HbB B r ρ Qd) ≤
          Cscale * ∑ a : Fin k, ∑ b : Fin k, |Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)| +
          (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := fun c c' => by
        unfold n1; rw [Finset.mul_sum]
        have hk2 : (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) =
            ∑ _a : Fin k, ∑ _b : Fin k, Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := by simp; ring
        rw [hk2, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hRH_eq ω.1 c.2 c'.2 a b]
        simp only [HbB, if_neg hL0, Matrix.of_apply]
        rw [← hFL_indep (hc3 a b) (hb3 a b) (meet c.1 c'.1) (meet_le _ _)]
        have e : B.α * B.L * Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
            ((p : ℝ) + 1)⁻¹ * (B.α * B.L) * Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
            B.α * (B.L * FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)) =
            (B.α * B.L) * (Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
              FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)) -
            ((p : ℝ) + 1)⁻¹ * (B.α * B.L) * Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 := by ring
        rw [e]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_right hL1_le (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
          have hxr := Xr_abs (B := B) (s := s) (Ψ₁ := fun h => B.Hs h a b / B.L) (Ψ₂ := fun _ => 1)
            (hb3 a b) (fun _ => by simp) (by positivity) ω.1 c.2 c'.2
          have h1' : ((p : ℝ) + 1)⁻¹ * (B.α * B.L) ≤ Cscale * ((p : ℝ) + 1)⁻¹ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hL1_le (by positivity)
          exact mul_le_mul h1' hxr (abs_nonneg _) (by positivity)
      have hbd3 : ∀ (a b : Fin k) (c c' : Cf r p m),
          |(|Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)|)| ≤
          (ω.1.1 : ℝ) / (B.α * p) + 1 := fun a b c c' => by
        rw [abs_abs]
        exact (abs_sub _ _).trans (add_le_add (Xr_abs (hb3 a b) (fun _ => by simp) (by positivity) ω.1 c.2 c'.2)
          (FL_abs (rowVOK (B := B)) hr _ _ _ (fun _ => hc3 a b) (fun _ => continuous_const)
            (fun _ => hb3 a b) (fun _ _ => by simp) (meet_le _ _)))
      have hbd_sum3 : ∀ c c' : Cf r p m, |(∑ a : Fin k, ∑ b : Fin k,
          |Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)|)| ≤
          k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1) := fun c c' => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)]
        calc _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, ((ω.1.1 : ℝ) / (B.α * p) + 1) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by have := hbd3 a b c c'; rwa [abs_abs] at this
          _ = _ := by simp; ring
      have hb_rhs3 : ∀ c c' : Cf r p m, |Cscale * ∑ a : Fin k, ∑ b : Fin k,
          |Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)| +
          (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p))| ≤
          Cscale * (k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1)) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := fun c c' => by
        rw [abs_of_nonneg (by positivity)]
        have hsum_le3 : ∑ a : Fin k, ∑ b : Fin k,
            |Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
              FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)| ≤
            k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1) :=
          (le_abs_self _).trans (hbd_sum3 c c')
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_le3 (by positivity)) le_rfl
      set A3 : ℝ := max (k ^ 2 * (B.L * (s ^ 2 * ω.1.1) + B.α * B.L))
        (Cscale * (k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1)) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)))
      have hle3 := av2_le (G := G) (le_trans (by positivity) (le_max_left _ _))
        (fun c _ => (n1_RH hR ω.1 c.2).trans (le_max_left _ _))
        (fun c c' => (hb_rhs3 c c').trans (le_max_right _ _)) hpt
      have heval3 : av2 G (fun c c' => Cscale * ∑ a : Fin k, ∑ b : Fin k,
            |Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
              FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)| +
            (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p))) =
          Cscale * (∑ a : Fin k, ∑ b : Fin k, f3 a b ω) + (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)) := by
        have hlin := av2_lin (G := G) (a := Cscale) (b := 1)
          (F' := fun _ _ => (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p)))
          (A := k ^ 2 * ((ω.1.1 : ℝ) / (B.α * p) + 1))
          (A' := (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p))) (by positivity) (by positivity)
          hbd_sum3 (fun _ _ => by rw [abs_of_nonneg (by positivity)])
        simp only [one_mul] at hlin
        rw [hlin, av2_const]; congr 1
        have hs1' := av2_sum (G := G) Finset.univ (a := 1) (A := k * ((ω.1.1 : ℝ) / (B.α * p) + 1)) (by positivity)
          (F := fun a c c' => ∑ b : Fin k, |Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)|) fun a c c' => by
          rw [abs_of_nonneg (Finset.sum_nonneg fun b _ => abs_nonneg _)]
          calc _ ≤ ∑ _b : Fin k, ((ω.1.1 : ℝ) / (B.α * p) + 1) := Finset.sum_le_sum fun b _ => by simpa [abs_abs] using hbd3 a b c c'
            _ = _ := by simp; ring
        simp only [one_mul] at hs1'
        rw [hs1']; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        have hs2' := av2_sum (G := G) Finset.univ (a := 1) (A := (ω.1.1 : ℝ) / (B.α * p) + 1) (by positivity)
          (F := fun b c c' => |Xr B s (fun h => B.Hs h a b / B.L) (fun _ => 1) ω.1 c.2 c'.2 -
            FLr B r ρ Qd (fun h => B.Hs h a b / B.L) (fun _ => 1) (meet c.1 c'.1)|) (hbd3 a)
        simpa [one_mul, f3] using hs2'
      linarith
    unfold eCI
    have eadd : Cscale * (∑ a : Fin k, ∑ b : Fin k, (f1 a b ω + f2 a b ω + f3 a b ω)) =
        Cscale * (∑ a : Fin k, ∑ b : Fin k, f1 a b ω) +
        Cscale * (∑ a : Fin k, ∑ b : Fin k, f2 a b ω) +
        Cscale * (∑ a : Fin k, ∑ b : Fin k, f3 a b ω) := by
      simp only [Finset.sum_add_distrib]; ring
    linarith
  -- Integrate `hdom` over `PO B T p`
  have hi_sum : Integrable (fun ω => ∑ a : Fin k, ∑ b : Fin k, (f1 a b ω + f2 a b ω + f3 a b ω)) (PO B T p) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ((hi_f1 a b).add (hi_f2 a b)).add (hi_f3 a b)
  have hi_rhs : Integrable (fun ω => Cscale * (∑ a : Fin k, ∑ b : Fin k, (f1 a b ω + f2 a b ω + f3 a b ω)) +
      3 * (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ * ((ω.1.1 : ℝ) / (B.α * p))) (PO B T p) :=
    (hi_sum.const_mul _).add (hQ_n.1.const_mul _)
  have hint := integral_mono_ae (eCI_int (B := B) (T := T) (z := z) hR hs2 hs1) hi_rhs hdom
  rw [integral_add (hi_sum.const_mul _) (hQ_n.1.const_mul _), integral_const_mul, integral_const_mul, hQ_n.2, mul_one] at hint
  have hint_sum : ∫ ω, (∑ a : Fin k, ∑ b : Fin k, (f1 a b ω + f2 a b ω + f3 a b ω)) ∂PO B T p =
      ∑ a : Fin k, ∑ b : Fin k, ∫ ω, (f1 a b ω + f2 a b ω + f3 a b ω) ∂PO B T p := by
    rw [integral_finsetSum Finset.univ (f := fun a ω => ∑ b : Fin k, (f1 a b ω + f2 a b ω + f3 a b ω))
      fun a _ => integrable_finsetSum Finset.univ (f := fun b ω => f1 a b ω + f2 a b ω + f3 a b ω)
        fun b _ => ((hi_f1 a b).add (hi_f2 a b)).add (hi_f3 a b)]
    exact Finset.sum_congr rfl fun a _ =>
      integral_finsetSum Finset.univ (f := fun b ω => f1 a b ω + f2 a b ω + f3 a b ω)
        fun b _ => ((hi_f1 a b).add (hi_f2 a b)).add (hi_f3 a b)
  rw [hint_sum] at hint
  have hsum_le : ∑ a : Fin k, ∑ b : Fin k, ∫ ω, (f1 a b ω + f2 a b ω + f3 a b ω) ∂PO B T p ≤
      3 * (k : ℝ) ^ 2 * ε₁ + Kmax * (D + 2 * (k : ℝ) ^ 2 * ((p : ℝ) + 1)⁻¹) := by
    calc ∑ a : Fin k, ∑ b : Fin k, ∫ ω, (f1 a b ω + f2 a b ω + f3 a b ω) ∂PO B T p
        = ∑ a : Fin k, ∑ b : Fin k, ((∫ ω, f1 a b ω ∂PO B T p) + (∫ ω, f2 a b ω ∂PO B T p) + (∫ ω, f3 a b ω ∂PO B T p)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [integral_add (f := fun ω => f1 a b ω + f2 a b ω) (g := f3 a b) ((hi_f1 a b).add (hi_f2 a b)) (hi_f3 a b),
            integral_add (f := f1 a b) (g := f2 a b) (hi_f1 a b) (hi_f2 a b)]
      _ ≤ ∑ a : Fin k, ∑ b : Fin k, ((ε₁ + K1 a b * (D + 2 * (k : ℝ) ^ 2 * ((p : ℝ) + 1)⁻¹)) +
            (ε₁ + K2 a b * (D + 2 * (k : ℝ) ^ 2 * ((p : ℝ) + 1)⁻¹)) +
            (ε₁ + K3 a b * (D + 2 * (k : ℝ) ^ 2 * ((p : ℝ) + 1)⁻¹))) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            add_le_add (add_le_add (h1 a b hr T z hz hp (hP1 a b) hs2 hL hDt) (h2 a b hr T z hz hp (hP2 a b) hs2 hL hDt))
              (h3 a b hr T z hz hp (hP3 a b) hs2 hL hDt)
      _ = 3 * (k : ℝ) ^ 2 * ε₁ + Kmax * (D + 2 * (k : ℝ) ^ 2 * ((p : ℝ) + 1)⁻¹) := by
          simp only [Kmax, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.sum_mul]
          ring
  have h1' : Cscale * (3 * (k : ℝ) ^ 2 * ε₁) ≤ ε := by
    have : Cscale * (3 * (k : ℝ) ^ 2) ≤ N3 := by simp only [N3, Cscale]; linarith
    calc Cscale * (3 * (k : ℝ) ^ 2 * ε₁) = (Cscale * (3 * (k : ℝ) ^ 2)) * (ε / N3) := by ring
      _ ≤ N3 * (ε / N3) := mul_le_mul_of_nonneg_right this (div_nonneg hε.le hN3.le)
      _ = ε := mul_div_cancel₀ _ hN3.ne'
  have h2' : D + 2 * (k : ℝ) ^ 2 * ((p : ℝ) + 1)⁻¹ ≤ max 1 (2 * (k : ℝ) ^ 2) * (D + ((p : ℝ) + 1)⁻¹) := by
    have hD1 : D ≤ max 1 (2 * (k : ℝ) ^ 2) * D := le_mul_of_one_le_left hD0 (le_max_left _ _)
    have hD2 : 2 * (k : ℝ) ^ 2 * ((p : ℝ) + 1)⁻¹ ≤ max 1 (2 * (k : ℝ) ^ 2) * ((p : ℝ) + 1)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  have h3' : 3 * (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ ≤ 3 * (k : ℝ) ^ 2 * Cscale * (D + ((p : ℝ) + 1)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4' := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ Cscale by positivity)
  have h5' := mul_le_mul_of_nonneg_left h2' (show 0 ≤ Cscale * Kmax by positivity)
  calc ∫ ω, eCI B r T z s p (ℓB B r ρ Qd) (SbB B r ρ Qd) (HbB B r ρ Qd) ω ∂PO B T p
      ≤ Cscale * (∑ a : Fin k, ∑ b : Fin k, ∫ ω, (f1 a b ω + f2 a b ω + f3 a b ω) ∂PO B T p) +
          3 * (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ := hint
    _ ≤ Cscale * (3 * (k : ℝ) ^ 2 * ε₁ + Kmax * (D + 2 * (k : ℝ) ^ 2 * ((p : ℝ) + 1)⁻¹)) +
          3 * (k : ℝ) ^ 2 * Cscale * ((p : ℝ) + 1)⁻¹ := by linarith
    _ ≤ ε + Kfin * (D + ((p : ℝ) + 1)⁻¹) := by
          simp only [Kfin]; nlinarith

end ECI

end GaussianComparison.Cascade.Cav
