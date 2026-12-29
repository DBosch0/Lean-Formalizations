/-
Paper V, `app:cavity`: comparison between the cavity free energy `Fe` and the type-restricted free energy `Fnu`,
and the Jensen localisation bound on `Ups (nuB)` via half-potential `B_half`.
-/
import GaussianComparison.Cascade.CavF
import GaussianComparison.Cascade.CompactAB

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter Topology
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise NNReal ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-! ### Helper: `U3` implies Lipschitz, and `muP` integration -/

lemma U3.lipschitzWith {u : (Fin k → ℝ) → ℝ} {G : (Fin k → ℝ) → Fin k → ℝ} {Hs : (Fin k → ℝ) → KM k} {L : ℝ}
    (hu : U3 u G Hs L) : LipschitzWith L.toNNReal u := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hu.L0]
  have := hu.t1 y (x - y)
  rwa [add_sub_cancel] at this

lemma muM_real_singleton {μ : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (x : Fin m) :
    (muM μ).real {x} = μ x := by
  unfold muM
  rw [Measure.real, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_singleton,
    smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · simp [ENNReal.toReal_ofReal (hμ x)]
  · intro y _ hy; simp [hy.symm]
  · intro h; exact (h (Finset.mem_univ x)).elim

lemma integral_muP {μ : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : (Fin p → Fin m) → ℝ) :
    ∫ c, f c ∂muP p μ = ∑ c : Fin p → Fin m, (∏ i, μ (c i)) * f c := by
  have : IsFiniteMeasure (muM μ) := by
    refine ⟨?_⟩
    unfold muM; rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun x _ => by simp
  have : IsFiniteMeasure (muP p μ) := by unfold muP; infer_instance
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_eq_mul]
  congr 1
  unfold muP
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => muM_real_singleton hμ (c i)

/-! ### Comparison of `Fe` with the base system (`c = 0, z = 0`) and `FFG` -/

section BaseCompare

variable [hB : Fact B.OK]

/-- The base exponent `en - p * Ups (typ c)` (at `c = 0, z = 0`). -/
def hBase (B : CavB k m) (s : ℝ) {p : ℕ} (x : ℕ × (ℕ × ℕ → ℝ)) (c : Fin p → Fin m) : ℝ :=
  B.en s x c - p * B.Ups (typ c)

/-- The type potential `G(ν') = Ups(ν') / λ` matching `exp (-λ p G(ν')) = exp (-p Ups(ν'))`. -/
def GB (B : CavB k m) (ν' : Fin m → ℝ) : ℝ := B.Ups ν' / B.lam

lemma Fx_vs_base (hr : 1 ≤ r) (hz : Z3 z) (hp : 0 < p) (s : ℝ) (x : ℕ × (ℕ × ℕ → ℝ)) :
    |Fx B r T z s p x - log (∫ c, exp (hBase B s x c) ∂muP p B.μ)| ≤
      5 * B.lam ^ 2 * B.α * B.c * p + (3 + 18 * Fintype.card (Dir k × Fin t)) * (p : ℝ) ^ (3 / 4 : ℝ) := by
  have hα := hB.out.hα
  have hlam := hB.out.hlam
  have hc := hB.out.hc.1
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1r : 1 + (r : ℝ) * dl r ≤ 2 := by
    unfold dl
    have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have : (r : ℝ) * ((r : ℝ) + 1)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hpos]; linarith
    linarith
  have hδ : ∀ c : Fin p → Fin m, |hBase B s x c - hBx B r z s x c| ≤
      B.lam ^ 2 * B.α * B.c * p + 3 * (p : ℝ) ^ (3 / 4 : ℝ) := fun c => by
    unfold hBase hBx CavB.Dd
    have e : B.en s x c - ↑p * B.Ups (typ c) -
        (B.en s x c + (-(B.lam ^ 2 * B.α / 2 * (B.c * (1 + ↑r * dl r)) * ∑ j, B.V (c j) ⬝ᵥ B.V (c j)) -
          ↑p * B.Ups (typ c) + ↑p ^ (3 / 4 : ℝ) * ∑ a, z (.inl a) * typ c a)) =
        B.lam ^ 2 * B.α / 2 * (B.c * (1 + ↑r * dl r)) * ∑ j, B.V (c j) ⬝ᵥ B.V (c j) -
        (p : ℝ) ^ (3 / 4 : ℝ) * ∑ a, z (.inl a) * typ c a := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by have := dl_pos r; positivity)]
      have hvv := VV_abs (B := B) c c
      calc B.lam ^ 2 * B.α / 2 * (B.c * (1 + ↑r * dl r)) * |∑ j, B.V (c j) ⬝ᵥ B.V (c j)|
          ≤ B.lam ^ 2 * B.α / 2 * (B.c * 2) * p :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1r hc.le) (by positivity)) hvv (abs_nonneg _) (by positivity)
        _ = B.lam ^ 2 * B.α * B.c * p := by ring
    · rw [abs_mul, abs_of_nonneg (by positivity), mul_comm 3]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |∑ a : Fin m, z (.inl a) * typ c a|
          ≤ ∑ a : Fin m, |z (.inl a) * typ c a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin m, 3 * typ c a := Finset.sum_le_sum fun a _ => by
            rw [abs_mul, abs_of_nonneg (typ_mem c a).1]; exact mul_le_mul_of_nonneg_right (hz (.inl a)) (typ_mem c a).1
        _ = 3 * ∑ a : Fin m, typ c a := (Finset.mul_sum _ _ _).symm
        _ = 3 := by rw [(typ_simplex hp c).2, mul_one]
  have hcv : ∀ c c' : Cf r p m, |cvl r (B.wf r T z) (0 - B.wf r T z) c c'| ≤
      2 * B.lam ^ 2 * B.α * B.c * p + 9 * Fintype.card (Dir k × Fin t) * (p : ℝ) ^ (3 / 4 : ℝ) := fun c c' => by
    have e0 : cvl r (B.wf r T z) (0 - B.wf r T z) c c' = -cvl r (B.wf r T z) (B.wf r T z) c c' := by
      unfold cvl
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs
      · simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, mul_neg, Finset.sum_neg_distrib]
      · simp
    rw [e0, abs_neg]
    unfold cvl
    simp_rw [wf_dot hB.out r T z c.2 c'.2]
    have e1 : ∑ l ∈ range (r + 1), (if l ≤ meet c.1 c'.1 then
        B.lam ^ 2 * B.α * (B.c * inc r l) * ∑ j, B.V (c.2 j) ⬝ᵥ B.V (c'.2 j) +
        CavB.tp p ^ 2 * ∑ e : Dir k × Fin t, z (.inr e) ^ 2 * (Jinc r (T e.2).b0 l * B.Kr e.1 c.2 c'.2 ^ (T e.2).a0) else 0) =
        (B.lam ^ 2 * B.α * B.c * ∑ j, B.V (c.2 j) ⬝ᵥ B.V (c'.2 j)) * (∑ l ∈ range (r + 1), if l ≤ meet c.1 c'.1 then inc r l else 0) +
        CavB.tp p ^ 2 * ∑ e : Dir k × Fin t, (z (.inr e) ^ 2 * B.Kr e.1 c.2 c'.2 ^ (T e.2).a0) *
          (∑ l ∈ range (r + 1), if l ≤ meet c.1 c'.1 then Jinc r (T e.2).b0 l else 0) := by
      have hsp : ∀ l, (if l ≤ meet c.1 c'.1 then
          B.lam ^ 2 * B.α * (B.c * inc r l) * ∑ j, B.V (c.2 j) ⬝ᵥ B.V (c'.2 j) +
          CavB.tp p ^ 2 * ∑ e : Dir k × Fin t, z (.inr e) ^ 2 * (Jinc r (T e.2).b0 l * B.Kr e.1 c.2 c'.2 ^ (T e.2).a0) else 0) =
          (B.lam ^ 2 * B.α * B.c * ∑ j, B.V (c.2 j) ⬝ᵥ B.V (c'.2 j)) * (if l ≤ meet c.1 c'.1 then inc r l else 0) +
          CavB.tp p ^ 2 * ∑ e : Dir k × Fin t, (z (.inr e) ^ 2 * B.Kr e.1 c.2 c'.2 ^ (T e.2).a0) *
            (if l ≤ meet c.1 c'.1 then Jinc r (T e.2).b0 l else 0) := fun l => by
        split_ifs
        · congr 1
          · ring
          · congr 1; exact Finset.sum_congr rfl fun e _ => by ring
        · simp
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
    rw [e1, sum_inc r (meet_le c.1 c'.1), tp_sq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hc0 : 0 < B.c := hB.out.hc.1
      have hlam := hB.out.hlam
      have hα := hB.out.hα
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < B.lam ^ 2 * B.α * B.c by positivity),
        abs_of_nonneg (show 0 ≤ 1 + (meet c.1 c'.1 : ℝ) * dl r by have := dl_pos r; positivity)]
      have hm1 : 1 + (meet c.1 c'.1 : ℝ) * dl r ≤ 2 := by
        have hle : (meet c.1 c'.1 : ℝ) ≤ r := by exact_mod_cast meet_le c.1 c'.1
        linarith [mul_le_mul_of_nonneg_right hle (dl_pos r).le]
      calc B.lam ^ 2 * B.α * B.c * |∑ j, B.V (c.2 j) ⬝ᵥ B.V (c'.2 j)| * (1 + ↑(meet c.1 c'.1) * dl r)
          ≤ B.lam ^ 2 * B.α * B.c * p * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (VV_abs (B := B) c.2 c'.2) (by positivity)) hm1
              (by have := dl_pos r; positivity) (by positivity)
        _ = 2 * B.lam ^ 2 * B.α * B.c * p := by ring
    · rw [abs_mul, abs_of_nonneg (by positivity), mul_comm (9 * _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |∑ e : Dir k × Fin t, (z (.inr e) ^ 2 * B.Kr e.1 c.2 c'.2 ^ (T e.2).a0) *
              ∑ l ∈ range (r + 1), if l ≤ meet c.1 c'.1 then Jinc r (T e.2).b0 l else 0|
          ≤ ∑ e : Dir k × Fin t, |(z (.inr e) ^ 2 * B.Kr e.1 c.2 c'.2 ^ (T e.2).a0) *
              ∑ l ∈ range (r + 1), if l ≤ meet c.1 c'.1 then Jinc r (T e.2).b0 l else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Dir k × Fin t, (9 : ℝ) := Finset.sum_le_sum fun e _ => by
            rw [sum_Jinc r (T e.2).b0 (meet_le c.1 c'.1), abs_mul, abs_mul]
            have hz2 : |z (.inr e) ^ 2| ≤ 9 := by
              rw [abs_pow]; have := hz (.inr e); nlinarith [abs_nonneg (z (.inr e))]
            have hK1 : |B.Kr e.1 c.2 c'.2 ^ (T e.2).a0| ≤ 1 := by
              rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Kr_abs hB.out e.1 hp _ _)
            have hJ1 : |(((meet c.1 c'.1 : ℝ) + 1) * dl r) ^ (T e.2).b0| ≤ 1 := by
              have hle : (meet c.1 c'.1 : ℝ) + 1 ≤ (r : ℝ) + 1 := by
                have : (meet c.1 c'.1 : ℝ) ≤ r := by exact_mod_cast meet_le c.1 c'.1
                linarith
              have h0 : 0 ≤ ((meet c.1 c'.1 : ℝ) + 1) * dl r := mul_nonneg (by positivity) (dl_pos r).le
              have h1 : ((meet c.1 c'.1 : ℝ) + 1) * dl r ≤ 1 := by
                unfold dl; rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hle
              rw [abs_of_nonneg (pow_nonneg h0 _)]
              exact pow_le_one₀ h0 h1
            calc _ ≤ (9 * 1) * 1 := mul_le_mul (mul_le_mul hz2 hK1 (abs_nonneg _) (by norm_num)) hJ1 (abs_nonneg _) (by norm_num)
              _ = 9 := by ring
        _ = 9 * Fintype.card (Dir k × Fin t) := by simp [mul_comm]
  have hcm := casc_move (r := r) (π₀ := muP p B.μ) hr (hBx B r z s x) (hBase B s x) (B.wf r T z) 0
    (δ := B.lam ^ 2 * B.α * B.c * p + 3 * (p : ℝ) ^ (3 / 4 : ℝ)) (by positivity) hδ
    (v := 2 * B.lam ^ 2 * B.α * B.c * p + 9 * Fintype.card (Dir k × Fin t) * (p : ℝ) ^ (3 / 4 : ℝ)) (by positivity)
    hcv (fun c c' => by simp [cvl]; positivity)
  have hbase_casc : casc (r := r) (Pg (CI k p T)) (lfE (muP p B.μ) (Hl (r := r) (hBase B s x) (0 : (Fin p → Fin m) → ℕ → CI k p T → ℝ))) =
      log (∫ c, exp (hBase B s x c) ∂muP p B.μ) := by
    have e : lfE (muP p B.μ) (Hl (r := r) (hBase B s x) (0 : (Fin p → Fin m) → ℕ → CI k p T → ℝ)) =
        fun _ => log (∫ c, exp (hBase B s x c) ∂muP p B.μ) := by
      funext ω; unfold lfE Hl; simp [bEv_toF]
    rw [e, casc_const expMom_Pg]
  rw [hbase_casc, abs_sub_comm] at hcm
  exact hcm.trans (le_of_eq (by ring))

private noncomputable def basePhi (B : CavB k m) (n p : ℕ) (ζ : Fin n × Fin p → ℝ) : ℝ :=
  log (∑ c : Fin p → Fin m, (∏ i, B.μ (c i)) * exp (-B.lam * p * GB B (typ c)) *
    exp (-B.lam * ∑ i : Fin n, B.u (scP p • ∑ j : Fin p, ζ (i, j) • B.V (c j))))

private lemma continuous_basePhi (B : CavB k m) [hB : Fact B.OK] (n p : ℕ) :
    Continuous (basePhi B n p) := by
  have hpos := hB.out.hV.pos
  have hrow : ∀ (c : Fin p → Fin m) (i : Fin n),
      Continuous (fun ζ : Fin n × Fin p → ℝ => scP p • ∑ j : Fin p, ζ (i, j) • B.V (c j)) := fun c i => by
    refine continuous_pi fun a => ?_
    have e : (fun ζ : Fin n × Fin p → ℝ => (scP p • ∑ j : Fin p, ζ (i, j) • B.V (c j)) a) =
        fun ζ => scP p * ∑ j : Fin p, ζ (i, j) * B.V (c j) a := by
      funext ζ; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [e]
    exact continuous_const.mul (continuous_finsetSum (f := fun j (ζ : Fin n × Fin p → ℝ) => ζ (i, j) * B.V (c j) a)
      Finset.univ fun j _ => (continuous_apply (i, j)).mul continuous_const)
  have hterm : ∀ c : Fin p → Fin m, Continuous fun ζ : Fin n × Fin p → ℝ =>
      (∏ i, B.μ (c i)) * exp (-B.lam * p * GB B (typ c)) *
        exp (-B.lam * ∑ i : Fin n, B.u (scP p • ∑ j : Fin p, ζ (i, j) • B.V (c j))) := fun c =>
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum (f := fun i (ζ : Fin n × Fin p → ℝ) => B.u (scP p • ∑ j : Fin p, ζ (i, j) • B.V (c j)))
        Finset.univ fun i _ => hB.out.hu.cont.comp (hrow c i))))
  have hsum : Continuous fun ζ : Fin n × Fin p → ℝ =>
      ∑ c : Fin p → Fin m, (∏ i, B.μ (c i)) * exp (-B.lam * p * GB B (typ c)) *
        exp (-B.lam * ∑ i : Fin n, B.u (scP p • ∑ j : Fin p, ζ (i, j) • B.V (c j))) :=
    continuous_finsetSum (f := fun c (ζ : Fin n × Fin p → ℝ) =>
      (∏ i, B.μ (c i)) * exp (-B.lam * p * GB B (typ c)) *
        exp (-B.lam * ∑ i : Fin n, B.u (scP p • ∑ j : Fin p, ζ (i, j) • B.V (c j)))) Finset.univ fun c _ => hterm c
  exact hsum.log fun ζ => by
    have : Nonempty (Fin p → Fin m) := ⟨fun _ => ⟨0, hB.out.hV.ne⟩⟩
    exact (Finset.sum_pos (fun c _ => mul_pos (mul_pos (Finset.prod_pos fun i _ => hpos _) (exp_pos _)) (exp_pos _))
      Finset.univ_nonempty).ne'

/-- The base mean free energy at `n` rows equals `-(λ n) * F^G_n` with `G = Ups / λ`. -/
lemma base_int_eq_FFG (hn : 0 < n) (hp : 0 < p) :
    Integrable (fun g : ℕ × ℕ → ℝ => log (∫ c, exp (hBase B (scP p) (n, g) c) ∂muP p B.μ)) (gInf (ℕ × ℕ)) ∧
    ∫ g : ℕ × ℕ → ℝ, log (∫ c, exp (hBase B (scP p) (n, g) c) ∂muP p B.μ) ∂gInf (ℕ × ℕ) =
      -(B.lam * n) * (Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB B)) fun _ => sepPhi n B.u).FF := by
  have hpos := hB.out.hV.pos
  have hμ0 : ∀ x, 0 ≤ B.μ x := fun x => (hpos x).le
  have hlam := hB.out.hlam
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ_g : ∀ g : ℕ × ℕ → ℝ, log (∫ c, exp (hBase B (scP p) (n, g) c) ∂muP p B.μ) =
      basePhi B n p (fun q => g (q.1, q.2)) := fun g => by
    rw [integral_muP hμ0]; unfold basePhi; congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc, ← exp_add]; congr 2
    unfold hBase CavB.en GB
    have h1 : -B.lam * (p : ℝ) * (B.Ups (typ c) / B.lam) = -(p : ℝ) * B.Ups (typ c) := by field_simp [hlam.ne']
    have h2 : ∑ i ∈ range n, B.u (B.y (scP p) g c i) =
        ∑ i : Fin n, B.u (scP p • ∑ j : Fin p, g (i.1, j.1) • B.V (c j)) :=
      (Fin.sum_univ_eq_sum_range (fun i => B.u (B.y (scP p) g c i)) n).symm
    rw [h1, h2]; ring
  have hrow_ω : ∀ (ω : Noise n p k → ℝ) (c : Fin p → Fin m) (i : Fin n),
      (Xc ω * rowsV B.V c) i = scP p • ∑ j : Fin p, ω (.inl (i, j)) • B.V (c j) := fun ω c i => by
    funext a
    simp only [Matrix.mul_apply, Xc, Xof, rowsV, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Pi.smul_apply, Finset.sum_apply, scP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hφ_ω : ∀ ω : Noise n p k → ℝ, log (ZG B.μ B.lam (GB B) (Eng n B.lam B.u B.V ω)) =
      basePhi B n p (fun q => ω (.inl q)) := fun ω => by
    unfold ZG Eng sepPhi basePhi
    apply congrArg log
    refine Finset.sum_congr rfl fun c _ => ?_
    apply congrArg (fun t => (∏ i, B.μ (c i)) * exp (-B.lam * p * GB B (typ c)) * exp (-B.lam * t))
    exact Finset.sum_congr rfl fun i _ => congrArg B.u (hrow_ω ω c i)
  -- Measure-preserving projections to `gaussV (E := Fin n × Fin p) 1`
  let f1 : Fin n × Fin p → ℕ × ℕ := fun q => (q.1, q.2)
  have hf1 : Function.Injective f1 := fun q q' h => by
    simp only [f1, Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have mp1 : MeasurePreserving (fun (g : ℕ × ℕ → ℝ) (q : Fin n × Fin p) => g (f1 q))
      (gInf (ℕ × ℕ)) (gaussV (E := Fin n × Fin p) 1) := by
    have := gInf_inj hf1; rwa [gInf_fin (I := Fin n × Fin p)] at this
  have mp2 : MeasurePreserving (fun (ω : Noise n p k → ℝ) (q : Fin n × Fin p) => ω (.inl q))
      (gam n p k) (gaussV (E := Fin n × Fin p) 1) := mp_sel' Sum.inl_injective
  -- Continuity and integrability of `basePhi B n p` on `gaussV 1`
  have hφ_cont : Continuous (basePhi B n p) := continuous_basePhi B n p
  have hφ_int_ω : Integrable (fun ω => log (ZG B.μ B.lam (GB B) (Eng n B.lam B.u B.V ω))) (gam n p k) := by
    set L := B.lam * B.L.toNNReal * √(n : ℝ) * √(s2V B.V)
    have hL : 0 ≤ L := by positivity
    set N := TySet p m
    have hN : N.Nonempty := TySet_nonempty hB.out.hV.ne
    set Y : (Fin m → ℝ) → (Noise n p k → ℝ) → ℝ := fun ν ω => -B.lam * p * GB B ν + log (Zty B.μ (Eng n B.lam B.u B.V ω) ν)
    have hY : ∀ ν ∈ N, ∀ x y, |Y ν x - Y ν y| ≤ L * √(∑ e, (x e - y e) ^ 2) := fun ν hν x y => by
      have := logZty_lip hp hB.out.hu.lipschitzWith hlam (V := B.V) hpos (mem_TySet.1 hν) x y
      simp only [Y, add_sub_add_left_eq_sub]; exact this
    have hI := (integral_log_sum_exp_le N hN Y hL hY one_pos).1
    have hZ : ∀ ω, ∑ ν ∈ N, exp (Y ν ω) = ZG B.μ B.lam (GB B) (Eng n B.lam B.u B.V ω) := fun ω => by
      rw [ZG_eq_types]; refine Finset.sum_congr rfl fun ν hν => ?_
      simp only [Y]; rw [exp_add, Real.exp_log (Zty_pos hpos _ (mem_TySet.1 hν))]
    exact hI.congr (Eventually.of_forall fun ω => congrArg log (hZ ω))
  have hφ_int : Integrable (basePhi B n p) (gaussV (E := Fin n × Fin p) 1) := by
    have : Integrable (basePhi B n p ∘ fun (ω : Noise n p k → ℝ) (q : Fin n × Fin p) => ω (.inl q)) (gam n p k) :=
      hφ_int_ω.congr (Eventually.of_forall hφ_ω)
    exact (mp2.integrable_comp hφ_cont.aestronglyMeasurable).1 this
  refine ⟨?_, ?_⟩
  · have := (mp1.integrable_comp hφ_cont.aestronglyMeasurable).2 hφ_int
    exact this.congr (Eventually.of_forall fun g => (hφ_g g).symm)
  · rw [FFG_eq hμ0]
    have e1 : ∫ g, log (∫ c, exp (hBase B (scP p) (n, g) c) ∂muP p B.μ) ∂gInf (ℕ × ℕ) =
        ∫ ζ, basePhi B n p ζ ∂gaussV (E := Fin n × Fin p) 1 := by
      simp_rw [hφ_g]; exact mp_int mp1 hφ_cont.aestronglyMeasurable
    have e2 : ∫ ω, log (ZG B.μ B.lam (GB B) (Eng n B.lam B.u B.V ω)) ∂gam n p k =
        ∫ ζ, basePhi B n p ζ ∂gaussV (E := Fin n × Fin p) 1 := by
      simp_rw [hφ_ω]; exact mp_int mp2 hφ_cont.aestronglyMeasurable
    rw [e1, ← e2]
    have hln : B.lam * n ≠ 0 := by positivity
    field_simp [hln]

/-- Integrability of `Fx` under `B.Q p`, and `Fe = ∫ Mn ∂Poisson(αp)`. -/
lemma Fx_Q_int (hr : 1 ≤ r) (hs : SOK s p) :
    Integrable (Fx B r T z s p) (B.Q p) ∧
    Integrable (Mn B r T z s p) (poissonMeasure (B.α * p).toNNReal) ∧
    Fe B r T z s p = ∫ n', Mn B r T z s p n' ∂poissonMeasure (B.α * p).toNNReal := by
  set N := (B.α * p).toNNReal
  obtain ⟨i1, -⟩ := pois_mom (N := N)
  have hM : ∀ n', |Mn B r T z s p n'| ≤ |Mn B r T z s p 0| + Crow B * n' := fun n' => by
    have h1 := Mn_lip (B := B) (r := r) (T := T) (z := z) hr hs n' 0
    simp only [Nat.cast_zero, sub_zero, Nat.abs_cast] at h1
    have := abs_sub_abs_le_abs_sub (Mn B r T z s p n') (Mn B r T z s p 0); linarith
  have iM : Integrable (Mn B r T z s p) (poissonMeasure N) :=
    ((integrable_const _).add (i1.const_mul _)).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall hM)
  have h1 : ∀ n', Integrable (fun g => Fx B r T z s p (n', g)) (gInf (ℕ × ℕ)) := fun n' => Fx_int hr hs n'
  have i_sq : Integrable (fun n' : ℕ => √(n' : ℝ)) (poissonMeasure N) :=
    ((integrable_const (1 : ℝ)).add i1).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun n' => by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        simp only [Pi.add_apply]
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n'), Real.sqrt_nonneg (n' : ℝ)])
  have h2 : Integrable (fun n' => ∫ g, ‖Fx B r T z s p (n', g)‖ ∂gInf (ℕ × ℕ)) (poissonMeasure N) := by
    refine ((i_sq.const_mul (4 * (B.lam * B.L))).add iM.abs).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun n' => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hd := dev_g (B := B) (r := r) (T := T) (z := z) hr hs n'
    have hb : ∫ g, |Fx B r T z s p (n', g)| ∂gInf (ℕ × ℕ) ≤ 4 * (B.lam * B.L * √n') + |Mn B r T z s p n'| := by
      calc ∫ g, |Fx B r T z s p (n', g)| ∂gInf (ℕ × ℕ)
          ≤ ∫ g, (|Fx B r T z s p (n', g) - Mn B r T z s p n'| + |Mn B r T z s p n'|) ∂gInf (ℕ × ℕ) :=
            integral_mono (h1 n').abs (hd.1.add (integrable_const _)) fun g => by
              have := abs_sub_le (Fx B r T z s p (n', g)) (Mn B r T z s p n') 0; simp at this; exact this
        _ = (∫ g, |Fx B r T z s p (n', g) - Mn B r T z s p n'| ∂gInf (ℕ × ℕ)) + |Mn B r T z s p n'| := by
            rw [integral_add hd.1 (integrable_const _), integral_const]; simp
        _ ≤ _ := add_le_add hd.2 le_rfl
    simp only [Real.norm_eq_abs, Pi.add_apply]; linarith
  have iF : Integrable (Fx B r T z s p) (B.Q p) :=
    (integrable_prod_iff (meas_Fx hr).aestronglyMeasurable).2 ⟨Eventually.of_forall h1, h2⟩
  exact ⟨iF, iM, by unfold Fe CavB.Q; rw [integral_prod _ iF]; rfl⟩

lemma Fe_vs_Mn (hr : 1 ≤ r) (hs : SOK s p) (n : ℕ) :
    |Fe B r T z s p - Mn B r T z s p n| ≤ Crow B * (√(B.α * p) + |(n : ℝ) - B.α * p|) := by
  set N := (B.α * p).toNNReal
  have eN : (N : ℝ) = B.α * p := N_eq hB.out p
  have hC : 0 ≤ Crow B := by unfold Crow; positivity
  obtain ⟨i0, h0⟩ := pois_dev (N := N)
  obtain ⟨-, iM, hFe_eq⟩ := Fx_Q_int (B := B) (r := r) (T := T) (z := z) hr hs
  rw [hFe_eq]
  have e : (∫ n', Mn B r T z s p n' ∂poissonMeasure N) - Mn B r T z s p n =
      ∫ n', (Mn B r T z s p n' - Mn B r T z s p n) ∂poissonMeasure N := by
    rw [integral_sub iM (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e]
  have hi_rhs : Integrable (fun n' : ℕ => Crow B * (|(n' : ℝ) - N| + |(n : ℝ) - N|)) (poissonMeasure N) :=
    (i0.add (integrable_const _)).const_mul _
  refine abs_integral_le_integral_abs.trans ((integral_mono (iM.sub (integrable_const _)).abs hi_rhs fun n' => ?_).trans ?_)
  · refine (Mn_lip hr hs n' n).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := abs_sub_le (n' : ℝ) N n
    rwa [abs_sub_comm (N : ℝ) n] at this
  · rw [integral_const_mul, integral_add i0 (integrable_const _), integral_const, probReal_univ, one_smul, ← eN]
    exact mul_le_mul_of_nonneg_left (add_le_add h0 le_rfl) hC

/-- Full comparison between `Fe B r T z (scP p) p` and `-(B.lam * n) * F^G_n`. -/
theorem Fe_vs_FFG (hr : 1 ≤ r) (hz : Z3 z) (hn : 0 < n) (hp : 0 < p) :
    |Fe B r T z (scP p) p - (-(B.lam * n) * (Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB B)) fun _ => sepPhi n B.u).FF)| ≤
      5 * B.lam ^ 2 * B.α * B.c * p + (3 + 18 * Fintype.card (Dir k × Fin t)) * (p : ℝ) ^ (3 / 4 : ℝ) +
      Crow B * (√(B.α * p) + |(n : ℝ) - B.α * p|) := by
  have hs : SOK (scP p) p := by unfold SOK; rw [(scP_facts hp).2]
  have h1 := Fe_vs_Mn (B := B) (T := T) (z := z) hr hs n
  obtain ⟨hi_base, heq_base⟩ := base_int_eq_FFG (B := B) hn hp
  have h2 : |Mn B r T z (scP p) p n - (-(B.lam * n) * (Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB B)) fun _ => sepPhi n B.u).FF)| ≤
      5 * B.lam ^ 2 * B.α * B.c * p + (3 + 18 * Fintype.card (Dir k × Fin t)) * (p : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← heq_base]
    unfold Mn
    rw [← integral_sub (Fx_int hr hs n) hi_base]
    exact abs_int_le fun g => Fx_vs_base hr hz hp (scP p) (n, g)
  have htri := abs_sub_le (Fe B r T z (scP p) p) (Mn B r T z (scP p) p n)
    (-(B.lam * n) * (Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB B)) fun _ => sepPhi n B.u).FF)
  linarith

/-- Comparing `Fe` at scale `scP (p + 1)` vs `scP p`: difference is `O(√p)`. -/
theorem Fe_scP_succ_diff (hr : 1 ≤ r) (hp : 0 < p) :
    |Fe B r T z (scP (p + 1)) p - Fe B r T z (scP p) p| ≤ B.lam * B.L * B.α * √(p : ℝ) / 2 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlam := hB.out.hlam
  have hL := hB.out.hu.L0
  have hα := hB.out.hα
  have hds : |scP (p + 1) - scP p| ≤ (2 * (p : ℝ) * √(p : ℝ))⁻¹ := by
    unfold scP
    have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp'
    have hsp1 : 0 < √((p : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hle : √(p : ℝ) ≤ √((p : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hdiff : √((p : ℝ) + 1) - √(p : ℝ) = (√((p : ℝ) + 1) + √(p : ℝ))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      have : (√((p : ℝ) + 1) - √(p : ℝ)) * (√((p : ℝ) + 1) + √(p : ℝ)) = √((p : ℝ) + 1) ^ 2 - √(p : ℝ) ^ 2 := by ring
      rw [this, Real.sq_sqrt (by positivity), Real.sq_sqrt hp'.le]; ring
    have heq : (√((p + 1 : ℕ) : ℝ))⁻¹ - (√(p : ℝ))⁻¹ = -((√((p : ℝ) + 1) - √(p : ℝ)) / (√((p : ℝ) + 1) * √(p : ℝ))) := by
      push_cast; field_simp [hsp.ne', hsp1.ne']; ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.2 hle) (by positivity)), hdiff,
      div_eq_inv_mul, ← mul_inv, mul_comm (√((p : ℝ) + 1) * √(p : ℝ))]
    refine inv_anti₀ (by positivity) ?_
    have hsq : √(p : ℝ) * √(p : ℝ) = p := Real.mul_self_sqrt hp'.le
    calc 2 * (p : ℝ) * √(p : ℝ) = (√(p : ℝ) + √(p : ℝ)) * (√(p : ℝ) * √(p : ℝ)) := by rw [hsq]; ring
      _ ≤ (√((p : ℝ) + 1) + √(p : ℝ)) * (√((p : ℝ) + 1) * √(p : ℝ)) :=
          mul_le_mul (add_le_add hle le_rfl) (mul_le_mul_of_nonneg_right hle hsp.le) (by positivity) (by positivity)
  -- Bound `|Fx(scP(p+1)) - Fx(scP p)|` pointwise at `(n, g)` via `casc_move`
  have hpt : ∀ (n : ℕ) (g : ℕ × ℕ → ℝ), |Fx B r T z (scP (p + 1)) p (n, g) - Fx B r T z (scP p) p (n, g)| ≤
      B.lam * B.L * (2 * (p : ℝ))⁻¹ * √(n : ℝ) * √(∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2) := fun n g => by
    have hδ : ∀ c : Fin p → Fin m, |hBx B r z (scP (p + 1)) (n, g) c - hBx B r z (scP p) (n, g) c| ≤
        B.lam * B.L * (2 * (p : ℝ))⁻¹ * √(n : ℝ) * √(∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2) := fun c => by
      simp only [hBx, add_sub_add_right_eq_sub]
      have e : B.en (scP (p + 1)) (n, g) c - B.en (scP p) (n, g) c =
          -B.lam * ∑ i : Fin n, (B.u (B.y (scP (p + 1)) g c i) - B.u (B.y (scP p) g c i)) := by
        simp only [CavB.en, ← Fin.sum_univ_eq_sum_range (fun i => B.u (B.y _ g c i)) n, Finset.sum_sub_distrib]; ring
      have h1 : ∀ i : ℕ, ‖B.y (scP (p + 1)) g c i - B.y (scP p) g c i‖ ≤
          (2 * (p : ℝ))⁻¹ * √(∑ j : Fin p, g (i, j) ^ 2) := fun i => by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
        have e1 : (B.y (scP (p + 1)) g c i - B.y (scP p) g c i) a =
            (scP (p + 1) - scP p) * ∑ j : Fin p, g (i, j) * B.V (c j) a := by
          simp only [CavB.y, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [Real.norm_eq_abs, e1, abs_mul]
        have hcs : |∑ j : Fin p, g (i, j) * B.V (c j) a| ≤ √(p : ℝ) * √(∑ j : Fin p, g (i, j) ^ 2) := by
          rw [← Real.sqrt_mul hp'.le]
          refine Real.abs_le_sqrt ?_
          have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j : Fin p => g (i, j)) fun j => B.V (c j) a
          have h3 : ∑ j : Fin p, B.V (c j) a ^ 2 ≤ p := by
            refine (Finset.sum_le_sum fun j _ => ?_).trans (le_of_eq (by simp : ∑ _j : Fin p, (1 : ℝ) = p))
            have := abs_le.1 (V_abs hB.out (c j) a); nlinarith
          rw [mul_comm (p : ℝ)]
          exact h2.trans (mul_le_mul_of_nonneg_left h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        calc |scP (p + 1) - scP p| * |∑ j : Fin p, g (i, j) * B.V (c j) a|
            ≤ (2 * (p : ℝ) * √(p : ℝ))⁻¹ * (√(p : ℝ) * √(∑ j : Fin p, g (i, j) ^ 2)) :=
              mul_le_mul hds hcs (abs_nonneg _) (by positivity)
          _ = (2 * (p : ℝ))⁻¹ * √(∑ j : Fin p, g (i, j) ^ 2) := by
              have hsp : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp').ne'
              field_simp [hsp, hp'.ne']
      have h2 : |∑ i : Fin n, (B.u (B.y (scP (p + 1)) g c i) - B.u (B.y (scP p) g c i))| ≤
          B.L * (2 * (p : ℝ))⁻¹ * ∑ i : Fin n, √(∑ j : Fin p, g (i, j) ^ 2) := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        have := hB.out.hu.t1 (B.y (scP p) g c i) (B.y (scP (p + 1)) g c i - B.y (scP p) g c i)
        rw [add_sub_cancel] at this
        calc |B.u (B.y (scP (p + 1)) g c i) - B.u (B.y (scP p) g c i)|
            ≤ B.L * ((2 * (p : ℝ))⁻¹ * √(∑ j : Fin p, g (i, j) ^ 2)) := this.trans (mul_le_mul_of_nonneg_left (h1 i) hL)
          _ = _ := by ring
      have h3 : ∑ i : Fin n, √(∑ j : Fin p, g (i, j) ^ 2) ≤ √(n : ℝ) * √(∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
        refine Real.le_sqrt_of_sq_le ?_
        have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) fun i => √(∑ j : Fin p, g (i, j) ^ 2)
        simp only [one_mul, one_pow, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
        refine this.trans (le_of_eq ?_); congr 1
        exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [e, abs_mul, abs_neg, abs_of_pos hlam]
      calc B.lam * |∑ i : Fin n, (B.u (B.y (scP (p + 1)) g c i) - B.u (B.y (scP p) g c i))|
          ≤ B.lam * (B.L * (2 * (p : ℝ))⁻¹ * (√(n : ℝ) * √(∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2))) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hlam.le
        _ = _ := by ring
    have hcm := casc_move (r := r) (π₀ := muP p B.μ) hr (hBx B r z (scP p) (n, g)) (hBx B r z (scP (p + 1)) (n, g))
      (B.wf r T z) (B.wf r T z) (by positivity) hδ (v := 0) le_rfl (fun _ _ => by simp [cvl]) (fun _ _ => by simp [cvl])
    simpa [Fx, H_eq] using hcm
  -- Integrate `√(∑ i, ∑ j, g (i, j)^2)` over `gInf` via Cauchy–Schwarz (`≤ √(n * p)`)
  have hgn : ∀ n : ℕ, |Mn B r T z (scP (p + 1)) p n - Mn B r T z (scP p) p n| ≤ B.lam * B.L * n / (2 * √(p : ℝ)) := fun n => by
    have hs1 : SOK (scP (p + 1)) p := (scale_facts (scP_facts hp).1).1
    have hs0 : SOK (scP p) p := by unfold SOK; rw [(scP_facts hp).2]
    unfold Mn
    rw [← integral_sub (Fx_int hr hs1 n) (Fx_int hr hs0 n)]
    have hsq_int : ∀ (i : Fin n) (j : Fin p), Integrable (fun g : ℕ × ℕ → ℝ => g (i, j) ^ 2) (gInf (ℕ × ℕ)) ∧
        ∫ g : ℕ × ℕ → ℝ, g (i, j) ^ 2 ∂gInf (ℕ × ℕ) = 1 := fun i j => by
      have hmp1 : MeasurePreserving (fun (g : ℕ × ℕ → ℝ) (_ : Unit) => g (i.1, j.1)) (gInf (ℕ × ℕ)) (gaussV (E := Unit) 1) := by
        have := gInf_inj (f := fun _ : Unit => (i.1, j.1)) (fun _ _ _ => rfl)
        rwa [gInf_fin (I := Unit)] at this
      have hmp2 : MeasurePreserving (fun f : Unit → ℝ => f ()) (gaussV (E := Unit) 1) (gaussianReal 0 1) :=
        measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()
      have hmp : MeasurePreserving (fun g : ℕ × ℕ → ℝ => g (i.1, j.1)) (gInf (ℕ × ℕ)) (gaussianReal 0 1) :=
        hmp2.comp hmp1
      have hlp2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := ProbabilityTheory.memLp_id_gaussianReal 2
      have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := hlp2.integrable_sq
      refine ⟨(hmp.integrable_comp hsq.aestronglyMeasurable).2 hsq, ?_⟩
      have e : ∫ g : ℕ × ℕ → ℝ, g (i, j) ^ 2 ∂gInf (ℕ × ℕ) = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 :=
        mp_int hmp (g := fun x : ℝ => x ^ 2) hsq.aestronglyMeasurable
      rw [e]
      have h := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at h; simpa using h
    have hS_int : Integrable (fun g : ℕ × ℕ → ℝ => ∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2) (gInf (ℕ × ℕ)) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hsq_int i j).1
    have hS_val : ∫ g : ℕ × ℕ → ℝ, (∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2) ∂gInf (ℕ × ℕ) = n * p := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hsq_int i j).1]
      calc ∑ i : Fin n, ∫ g, ∑ j : Fin p, g (i, j) ^ 2 ∂gInf (ℕ × ℕ)
          = ∑ i : Fin n, ∑ j : Fin p, ∫ g, g (i, j) ^ 2 ∂gInf (ℕ × ℕ) :=
            Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => (hsq_int i j).1
        _ = ∑ _i : Fin n, ∑ _j : Fin p, (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hsq_int i j).2
        _ = n * p := by simp
    have hrt_int : Integrable (fun g : ℕ × ℕ → ℝ => √(∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2)) (gInf (ℕ × ℕ)) := by
      have hm : Measurable fun g : ℕ × ℕ → ℝ => √(∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2) :=
        (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
          (measurable_pi_apply (i.1, j.1)).pow_const 2).sqrt
      refine ((integrable_const (1 : ℝ)).add hS_int).mono' hm.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      simp only [Pi.add_apply]
      have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2)]
    have hrt_le : ∫ g : ℕ × ℕ → ℝ, √(∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2) ∂gInf (ℕ × ℕ) ≤ √((n : ℝ) * p) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hlp : MemLp (fun g : ℕ × ℕ → ℝ => √(∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2)) 2 (gInf (ℕ × ℕ)) := by
        rw [memLp_two_iff_integrable_sq hrt_int.aestronglyMeasurable]
        exact hS_int.congr (Eventually.of_forall fun g => (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm)
      have hsq' := _root_.GaussianComparison.Annealed.ES.sq_integral_le hlp
      refine hsq'.trans (le_of_eq ?_)
      rw [← hS_val]
      exact integral_congr_ae (Eventually.of_forall fun g => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine abs_integral_le_integral_abs.trans ((integral_mono ((Fx_int hr hs1 n).sub (Fx_int hr hs0 n)).abs
      (hrt_int.const_mul _) (hpt n)).trans ?_)
    rw [integral_const_mul]
    calc B.lam * B.L * (2 * (p : ℝ))⁻¹ * √(n : ℝ) * ∫ g, √(∑ i : Fin n, ∑ j : Fin p, g (i, j) ^ 2) ∂gInf (ℕ × ℕ)
        ≤ B.lam * B.L * (2 * (p : ℝ))⁻¹ * √(n : ℝ) * √((n : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hrt_le (by positivity)
      _ = B.lam * B.L * n / (2 * √(p : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), ← mul_assoc, mul_assoc (B.lam * B.L * (2 * (p : ℝ))⁻¹),
            Real.mul_self_sqrt (Nat.cast_nonneg n)]
          have hsp : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp').ne'
          have hsqp : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp'.le
          field_simp [hsp, hp'.ne']; rw [hsqp]; ring
  -- Integrate over `n ~ Poisson(B.α * p)`
  set N := (B.α * p).toNNReal
  have eN : (N : ℝ) = B.α * p := N_eq hB.out p
  obtain ⟨i1, e1, -⟩ := pois_mom (N := N)
  have hs1 : SOK (scP (p + 1)) p := (scale_facts (scP_facts hp).1).1
  have hs0 : SOK (scP p) p := by unfold SOK; rw [(scP_facts hp).2]
  obtain ⟨-, iM1, eFe1⟩ := Fx_Q_int (B := B) (r := r) (T := T) (z := z) hr hs1
  obtain ⟨-, iM0, eFe0⟩ := Fx_Q_int (B := B) (r := r) (T := T) (z := z) hr hs0
  rw [eFe1, eFe0, ← integral_sub iM1 iM0]
  have hi_n : Integrable (fun n' : ℕ => B.lam * B.L * (n' : ℝ) / (2 * √(p : ℝ))) (poissonMeasure N) :=
    (i1.const_mul (B.lam * B.L)).div_const _
  refine abs_integral_le_integral_abs.trans ((integral_mono (iM1.sub iM0).abs hi_n hgn).trans ?_)
  rw [integral_div, integral_const_mul, e1, eN]
  have hsp : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp').ne'
  have hsqp : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp'.le
  exact le_of_eq (by field_simp [hsp]; rw [hsqp])

end BaseCompare

/-! ### Type-modulus penalty lemma (`η`-split) -/

section Penalty

lemma xlogx_mod_tendsto :
    Tendsto (fun t : ℝ => √t + t * log (exp 1 / t)) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous fun t : ℝ => √t + t - t * log t :=
    (Real.continuous_sqrt.add continuous_id).sub Real.continuous_mul_log
  have h0 : Tendsto (fun t : ℝ => √t + t - t * log t) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
    simpa using this
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
  rcases eq_or_lt_of_le ht with rfl | htp
  · simp
  · rw [Real.log_div (exp_pos 1).ne' htp.ne', Real.log_exp]; ring

/- For any `G₀ ≥ 0`, `m ≥ 1`, `lam > 0`, `r_lo > 0`, `δ > 0`, there exist `η ∈ (0, 1]` and `VK₀ ≥ 0`
such that the type-modulus difference `G₀ (√θ + θ log(e/θ))` is dominated by `δ + (p/n)(vk/lam) |ν' - ν|²`
whenever `vk ≥ VK₀`, `r_lo ≤ p/n`, and `½ ∑ |νp - ν| ≤ η / 2`. -/
/-- Penalty condition from `typemod_penalty`: depends ONLY on `(m, G₀, lam, r_lo, δ)`, NOT on `B.vk` or `B.c`. -/
def PenCond (m : ℕ) (G₀ lam r_lo δ η VK₀ : ℝ) : Prop :=
  0 < η ∧ η ≤ 1 ∧ 0 ≤ VK₀ ∧
  ∀ {vk : ℝ} {n p : ℕ} {ν νp ν' : Fin m → ℝ}, VK₀ ≤ vk → 0 < n → 0 < p → r_lo ≤ (p : ℝ) / n →
    ν ∈ stdSimplex ℝ (Fin m) → IsType p νp → IsType p ν' →
    (1 / 2 * ∑ x, |νp x - ν x| ≤ η / 2) →
    ∀ {F1 F2 : ℝ},
      |F1 - F2| ≤ G₀ * (√(1 / 2 * ∑ x, |νp x - ν' x|) +
        (1 / 2 * ∑ x, |νp x - ν' x|) * log (exp 1 / (1 / 2 * ∑ x, |νp x - ν' x|))) →
    F1 - δ ≤ F2 + (p : ℝ) / n * ((vk * ∑ x, (ν' x - ν x) ^ 2) / lam)

lemma typemod_penalty {G₀ lam r_lo δ : ℝ} (hG₀ : 0 ≤ G₀) (hlam : 0 < lam) (hr : 0 < r_lo) (hδ : 0 < δ)
    (hm : 0 < m) :
    ∃ η VK₀ : ℝ, PenCond m G₀ lam r_lo δ η VK₀ := by
  have ht := (xlogx_mod_tendsto.const_mul G₀)
  rw [mul_zero] at ht
  have hev := Metric.tendsto_nhdsWithin_nhds.1 ht δ hδ
  obtain ⟨η₀, hη₀, hη_le⟩ := hev
  set η : ℝ := min 1 (η₀ / 2)
  have hη_pos : 0 < η := lt_min one_pos (half_pos hη₀)
  have hη_1 : η ≤ 1 := min_le_left _ _
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set VK₀ : ℝ := 2 * G₀ * m * lam / (r_lo * η ^ 2)
  refine ⟨η, VK₀, hη_pos, hη_1, by positivity, fun {vk n p ν νp ν'} hvk hn hp hr_le hν hνp hν' hdp {F1 F2} hF => ?_⟩
  set θ : ℝ := 1 / 2 * ∑ x, |νp x - ν' x|
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := theta_le_one hνp hν' hp
  have hvk0 : 0 ≤ vk := le_trans (by positivity) hvk
  by_cases hθ : θ ≤ η
  · have hlt : |θ - 0| < η₀ := by rw [sub_zero, abs_of_nonneg hθ0]; exact lt_of_le_of_lt hθ (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₀))
    have hsm := hη_le hθ0 (by simpa [Real.dist_eq] using hlt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hG₀ (add_nonneg (Real.sqrt_nonneg _) (xlogx_nonneg hθ0 hθ1)))] at hsm
    have hpen : 0 ≤ (p : ℝ) / n * ((vk * ∑ x, (ν' x - ν x) ^ 2) / lam) :=
      mul_nonneg (by positivity) (div_nonneg (mul_nonneg hvk0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hlam.le)
    have := (abs_le.1 hF).2
    linarith
  · push Not at hθ
    -- `θ > η`, so `1/2 ∑ |ν' - ν| ≥ η / 2`
    have hd : η / 2 ≤ 1 / 2 * ∑ x, |ν' x - ν x| := by
      have htri : ∑ x, |νp x - ν' x| ≤ (∑ x, |νp x - ν x|) + ∑ x, |ν' x - ν x| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun x _ => by
          have := abs_sub_le (νp x) (ν x) (ν' x)
          rwa [abs_sub_comm (ν x) (ν' x)] at this
      dsimp only [θ] at hθ; linarith
    have hsq : η ^ 2 / m ≤ ∑ x, (ν' x - ν x) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1 : ℝ)) fun x => |ν' x - ν x|
      simp only [one_mul, one_pow, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hsum : η ≤ ∑ x, |ν' x - ν x| := by linarith
      have : η ^ 2 ≤ (m : ℝ) * ∑ x, (ν' x - ν x) ^ 2 := (sq_le_sq' (by linarith) hsum).trans hcs
      rwa [div_le_iff₀' hmr]
    have hmod2 : G₀ * (√θ + θ * log (exp 1 / θ)) ≤ 2 * G₀ := by
      have h1 : √θ ≤ 1 := Real.sqrt_le_one.2 hθ1
      have h2 := xlogx_le_one hθ0 hθ1
      nlinarith
    have hpen : 2 * G₀ ≤ (p : ℝ) / n * ((vk * ∑ x, (ν' x - ν x) ^ 2) / lam) := by
      calc 2 * G₀ = r_lo * (VK₀ * (η ^ 2 / m) / lam) := by simp only [VK₀]; field_simp [hr.ne', hmr.ne', hlam.ne', hη_pos.ne']
        _ ≤ (p : ℝ) / n * ((vk * ∑ x, (ν' x - ν x) ^ 2) / lam) :=
            mul_le_mul hr_le (div_le_div_of_nonneg_right (mul_le_mul hvk hsq (by positivity) hvk0) hlam.le)
              (by positivity) (by positivity)
    have := (abs_le.1 hF).2
    linarith

end Penalty

/-! ### Half-potential Jensen bound on `Ups (nuB)` -/

section HalfJensen

/-- Cavity data with halved type-potential strength `ϰ / 2`. -/
def B_half (B : CavB k m) : CavB k m := { B with vk := B.vk / 2 }

lemma B_half_OK (hB : B.OK) : (B_half B).OK where
  hα := hB.hα
  hlam := hB.hlam
  hc := hB.hc
  hvk := div_nonneg hB.hvk (by norm_num)
  hV := hB.hV
  hU := hB.hU
  hν := hB.hν
  hu := hB.hu
  CK0 := hB.CK0
  CK2 := hB.CK2

private lemma Ups_typ_abs [hB : Fact B.OK] (c : Fin p → Fin m) : |B.Ups (typ c)| ≤ B.vk * m := by
  have hvk := hB.out.hvk
  unfold CavB.Ups
  rw [abs_of_nonneg (mul_nonneg hvk (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ hvk
  calc ∑ a : Fin m, (typ c a - B.ν a) ^ 2 ≤ ∑ _a : Fin m, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
        have h1 := typ_mem c a; have h2 := simplex_01 hB.out.hν a
        have : |typ c a - B.ν a| ≤ 1 := abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        nlinarith [sq_abs (typ c a - B.ν a)]
    _ = m := by simp

private lemma log_exp_jensen_bound {C : Type} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (G : Measure C) [IsProbabilityMeasure G] {f : C → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ c, |f c| ≤ M) :
    |log (∫ c, exp (f c) ∂G)| ≤ M ∧ ∫ c, f c ∂G ≤ log (∫ c, exp (f c) ∂G) := by
  have hi_f : Integrable f G := av1_int (A := M) hf
  have hi_e : Integrable (fun c => exp (f c)) G := av1_int (A := exp M) fun c => by
    rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.2 (abs_le.1 (hf c)).2
  have hpos : 0 < ∫ c, exp (f c) ∂G := integral_exp_pos hi_e
  have hhi : ∫ c, exp (f c) ∂G ≤ exp M :=
    (integral_mono hi_e (integrable_const _) fun c => exp_le_exp.2 (abs_le.1 (hf c)).2).trans (by simp)
  have hlo : exp (-M) ≤ ∫ c, exp (f c) ∂G :=
    (by simp : exp (-M) = ∫ _, exp (-M) ∂G).trans_le
      (integral_mono (integrable_const _) hi_e fun c => exp_le_exp.2 (abs_le.1 (hf c)).1)
  refine ⟨abs_le.2 ⟨by rw [← Real.log_exp (-M)]; exact Real.log_le_log (exp_pos _) hlo,
      by rw [← Real.log_exp M]; exact Real.log_le_log hpos hhi⟩, ?_⟩
  have hjen := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hi_f hi_e
  exact (Real.le_log_iff_exp_le hpos).2 hjen

/-- Pointwise quadratic lower bound for `Ups` under any probability measure `G` on `Cf r p m`. -/
private lemma Ups_avg_ge_lin [hB : Fact B.OK] (G : Measure (Cf r p m)) [IsProbabilityMeasure G] (νb : Fin m → ℝ) :
    B.Ups νb + ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) * ((∫ c, typ c.2 a ∂G) - νb a) ≤
      ∫ c, B.Ups (typ c.2) ∂G := by
  have hvk := hB.out.hvk
  have hpt : ∀ (c : Fin p → Fin m),
      B.Ups νb + ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) * (typ c a - νb a) ≤ B.Ups (typ c) := fun c => by
    unfold CavB.Ups
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have : 0 ≤ B.vk * (typ c a - νb a) ^ 2 := mul_nonneg hvk (sq_nonneg _)
    linarith
  have hi_typ : ∀ a : Fin m, Integrable (fun c : Cf r p m => typ c.2 a) G := fun a =>
    av1_int (A := 1) fun c => typ_abs c.2 a
  have hsub_c : ∀ a : Fin m, Integrable (fun c : Cf r p m => 2 * B.vk * (νb a - B.ν a) * (typ c.2 a - νb a)) G := fun a =>
    av1_int (A := |2 * B.vk * (νb a - B.ν a)| * (1 + |νb a|)) fun c => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (typ_abs c.2 a) le_rfl)) (abs_nonneg _)
  have hsum_c : Integrable (fun c : Cf r p m => ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) * (typ c.2 a - νb a)) G :=
    integrable_finsetSum Finset.univ fun a _ => hsub_c a
  have hi_lin : Integrable (fun c : Cf r p m => B.Ups νb + ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) * (typ c.2 a - νb a)) G :=
    (integrable_const _).add hsum_c
  have hi_Uω : Integrable (fun c : Cf r p m => B.Ups (typ c.2)) G :=
    av1_int (A := B.vk * m) fun c => Ups_typ_abs c.2
  have hle := integral_mono hi_lin hi_Uω (fun c => hpt c.2)
  have e_add : ∫ c : Cf r p m, (B.Ups νb + ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) * (typ c.2 a - νb a)) ∂G =
      B.Ups νb + ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) * ((∫ c, typ c.2 a ∂G) - νb a) := by
    rw [integral_add (f := fun _ => B.Ups νb)
          (g := fun c : Cf r p m => ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) * (typ c.2 a - νb a))
          (integrable_const _) hsum_c,
      integral_const, probReal_univ, one_smul,
      integral_finsetSum (f := fun a (c : Cf r p m) => 2 * B.vk * (νb a - B.ν a) * (typ c.2 a - νb a))
          Finset.univ fun a _ => hsub_c a]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_sub (f := fun c : Cf r p m => typ c.2 a) (g := fun _ => νb a) (hi_typ a) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  linarith

/-- Jensen for convex `Ups` under `PO ⊗ Gs`: `Ups (nuB) ≤ E⟨Ups (typ c)⟩`. -/
private lemma Ups_nuB_le_avg [hB : Fact B.OK] (hr : 1 ≤ r) :
    B.Ups (nuB B r T z s p) ≤ ∫ ω, ∫ c, B.Ups (typ c.2) ∂Gs B r T z s p ω ∂PO B T p := by
  have hvk := hB.out.hvk
  set νb := nuB B r T z s p
  have hi_U : Integrable (fun ω : OX k p T => ∫ c, B.Ups (typ c.2) ∂Gs B r T z s p ω) (PO B T p) :=
    (integrable_const (B.vk * m)).mono' (meas_avg (F := fun (_ : OX k p T) (c : Cf r p m) => B.Ups (typ c.2)) meas_Gs fun _ => measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact avg_le (by positivity) fun c => Ups_typ_abs c.2)
  have hterm_int : ∀ a : Fin m, Integrable (fun ω : OX k p T => ∫ c, typ c.2 a ∂Gs B r T z s p ω) (PO B T p) := fun a =>
    (integrable_const (1 : ℝ)).mono' (meas_avg (F := fun (_ : OX k p T) (c : Cf r p m) => typ c.2 a) meas_Gs fun _ => measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact avg_le zero_le_one fun c => typ_abs c.2 a)
  have hmean : ∀ a : Fin m, ∫ ω, ∫ c, typ c.2 a ∂Gs B r T z s p ω ∂PO B T p = νb a := fun a => by
    have h1 : νb a = ∫ q, typ q.1.2 a ∂P2 B r T z s p := nuB_P2 (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) hr a
    have h2 : ∫ q, typ q.1.2 a ∂P2 B r T z s p = ∫ ω, av2 (Gs B r T z s p ω) (fun c _ => typ c.2 a) ∂PO B T p :=
      PP_int (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) hr (F := fun c _ => typ c.2 a) (A := 1) fun c _ => typ_abs c.2 a
    rw [h1, h2]
    refine integral_congr_ae ?_
    filter_upwards [Gs_prob (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
    unfold av2; simp [integral_const]
  have hsub_i : ∀ a : Fin m, Integrable (fun ω : OX k p T => 2 * B.vk * (νb a - B.ν a) *
      ((∫ c, typ c.2 a ∂Gs B r T z s p ω) - νb a)) (PO B T p) := fun a =>
    ((hterm_int a).sub (integrable_const _)).const_mul _
  have hsum_i : Integrable (fun ω : OX k p T => ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) *
      ((∫ c, typ c.2 a ∂Gs B r T z s p ω) - νb a)) (PO B T p) :=
    integrable_finsetSum Finset.univ fun a _ => hsub_i a
  have hlin_int : Integrable (fun ω : OX k p T => B.Ups νb + ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) *
      ((∫ c, typ c.2 a ∂Gs B r T z s p ω) - νb a)) (PO B T p) :=
    (integrable_const _).add hsum_i
  have hlin_eq : ∫ ω, (B.Ups νb + ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) *
      ((∫ c, typ c.2 a ∂Gs B r T z s p ω) - νb a)) ∂PO B T p = B.Ups νb := by
    rw [integral_add (f := fun _ => B.Ups νb)
          (g := fun ω => ∑ a : Fin m, 2 * B.vk * (νb a - B.ν a) * ((∫ c, typ c.2 a ∂Gs B r T z s p ω) - νb a))
          (integrable_const _) hsum_i,
      integral_const, probReal_univ, one_smul,
      integral_finsetSum (f := fun a ω => 2 * B.vk * (νb a - B.ν a) * ((∫ c, typ c.2 a ∂Gs B r T z s p ω) - νb a))
          Finset.univ fun a _ => hsub_i a]
    have h0 : ∑ a : Fin m, ∫ ω, 2 * B.vk * (νb a - B.ν a) * ((∫ c, typ c.2 a ∂Gs B r T z s p ω) - νb a) ∂PO B T p = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [integral_const_mul, integral_sub (hterm_int a) (integrable_const _), integral_const, probReal_univ, one_smul, hmean a, sub_self, mul_zero]
    linarith
  rw [← hlin_eq]
  refine integral_mono_ae hlin_int hi_U ?_
  filter_upwards [Gs_prob (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
  exact Ups_avg_ge_lin (Gs B r T z s p ω) νb

private lemma integral_jensen_exp_le {Ω C : Type} [MeasurableSpace Ω] [Countable C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω → Measure C}
    [∀ ω, IsZeroOrProbabilityMeasure (G ω)] (hmG : Measurable G) (hGp : ∀ᵐ ω ∂μ, IsProbabilityMeasure (G ω))
    {f : C → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ c, |f c| ≤ M) :
    ∫ ω, ∫ c, f c ∂G ω ∂μ ≤ ∫ ω, log (∫ c, exp (f c) ∂G ω) ∂μ := by
  have hL : Integrable (fun ω => ∫ c, f c ∂G ω) μ :=
    (integrable_const M).mono' (meas_avg (F := fun (_ : Ω) (c : C) => f c) hmG fun _ => measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact avg_le hM hf)
  have hR : Integrable (fun ω => log (∫ c, exp (f c) ∂G ω)) μ := by
    have hm : Measurable fun ω => log (∫ c, exp (f c) ∂G ω) :=
      (meas_avg (F := fun (_ : Ω) (c : C) => exp (f c)) hmG fun _ => measurable_const).log
    refine (integrable_const M).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hGp] with ω hω
    rw [Real.norm_eq_abs]
    exact (log_exp_jensen_bound (G ω) hM hf).1
  refine integral_mono_ae hL hR ?_
  filter_upwards [hGp] with ω hω
  exact (log_exp_jensen_bound (G ω) hM hf).2

/-- Pointwise Jensen step over `x = (n, g)` for `half_vk_jensen`. -/
private lemma half_vk_Fx_ge [hB : Fact B.OK] (hr : 1 ≤ r) (x : ℕ × (ℕ × ℕ → ℝ)) :
    (p : ℝ) / 2 * ∫ tx, ∫ c, B.Ups (typ c.2) ∂Gs B r T z s p (x, tx) ∂treeLaw (Pg (CI k p T)) ≤
      Fx (B_half B) r T z s p x - Fx B r T z s p x := by
  have hvk := hB.out.hvk
  have hwf : (B_half B).wf r T z (p := p) = B.wf r T z (p := p) := by
    funext c l i; cases i <;> rfl
  have hh : ∀ c : Fin p → Fin m, hBx (B_half B) r z s x c = hBx B r z s x c + (p : ℝ) / 2 * B.Ups (typ c) := fun c => by
    have hen : (B_half B).en s x c = B.en s x c := rfl
    rw [hBx, hBx, hen]
    simp only [B_half, CavB.Dd, CavB.Ups]; ring
  have heq : Fx (B_half B) r T z s p x - Fx B r T z s p x =
      ∫ tx, log (∫ c, exp ((p : ℝ) / 2 * B.Ups (typ c.2)) ∂Gs B r T z s p (x, tx))
        ∂treeLaw (Pg (CI k p T)) := by
    unfold Fx; rw [H_eq, H_eq, hwf]
    have : hBx (B_half B) r z s x = fun c => hBx B r z s x c + (p : ℝ) / 2 * B.Ups (typ c) := funext hh
    rw [this]
    exact casc_add_fn (r := r) (π₀ := muP p B.μ) hr (hBx B r z s x) (fun c => (p : ℝ) / 2 * B.Ups (typ c)) (B.wf r T z)
  rw [heq, ← integral_const_mul]
  have e_in : ∀ tx, (p : ℝ) / 2 * ∫ c, B.Ups (typ c.2) ∂Gs B r T z s p (x, tx) =
      ∫ c, ((p : ℝ) / 2 * B.Ups (typ c.2)) ∂Gs B r T z s p (x, tx) := fun tx => (integral_const_mul _ _).symm
  simp_rw [e_in]
  have hmG : Measurable fun tx => Gs B r T z s p (x, tx) := meas_Gs.comp (measurable_const.prodMk measurable_id)
  have hGp : ∀ᵐ tx ∂treeLaw (Pg (CI k p T)), IsProbabilityMeasure (Gs B r T z s p (x, tx)) :=
    GS_prob (r := r) (π₀ := muP p B.μ) hr (hBx B r z s x) (B.wf r T z)
  exact integral_jensen_exp_le hmG hGp (by positivity : 0 ≤ (p : ℝ) / 2 * (B.vk * m)) fun c => by
    rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (Ups_typ_abs c.2) (by positivity)

/-- **One-line Jensen localisation**: `(p / 2) * Ups (nuB) ≤ Fe (B_half B) - Fe B`. -/
theorem half_vk_jensen [hB : Fact B.OK] (hr : 1 ≤ r) (hp : 0 < p) (hs : SOK s p) :
    (p : ℝ) / 2 * B.Ups (nuB B r T z s p) ≤ Fe (B_half B) r T z s p - Fe B r T z s p := by
  have : Fact (B_half B).OK := ⟨B_half_OK hB.out⟩
  have hvk := hB.out.hvk
  have hQeq : (B_half B).Q p = B.Q p := rfl
  have hFx_int1 : Integrable (Fx (B_half B) r T z s p) (B.Q p) := by
    rw [← hQeq]; exact (Fx_Q_int (B := B_half B) hr hs).1
  have hFx_int2 : Integrable (Fx B r T z s p) (B.Q p) := (Fx_Q_int (B := B) hr hs).1
  have hi_U : Integrable (fun ω : OX k p T => ∫ c, B.Ups (typ c.2) ∂Gs B r T z s p ω) (PO B T p) :=
    (integrable_const (B.vk * m)).mono' (meas_avg (F := fun (_ : OX k p T) (c : Cf r p m) => B.Ups (typ c.2)) meas_Gs fun _ => measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact avg_le (by positivity) fun c => Ups_typ_abs c.2)
  have hstep2 : (p : ℝ) / 2 * ∫ ω, ∫ c, B.Ups (typ c.2) ∂Gs B r T z s p ω ∂PO B T p ≤
      Fe (B_half B) r T z s p - Fe B r T z s p := by
    unfold Fe; rw [hQeq, ← integral_sub hFx_int1 hFx_int2, ← integral_const_mul,
      integral_prod _ (hi_U.const_mul _)]
    have e1 : ∀ x, ∫ tx, (p : ℝ) / 2 * ∫ c, B.Ups (typ c.2) ∂Gs B r T z s p (x, tx) ∂treeLaw (Pg (CI k p T)) =
        (p : ℝ) / 2 * ∫ tx, ∫ c, B.Ups (typ c.2) ∂Gs B r T z s p (x, tx) ∂treeLaw (Pg (CI k p T)) :=
      fun x => integral_const_mul _ _
    simp_rw [e1]
    exact integral_mono (hi_U.integral_prod_left.const_mul _) (hFx_int1.sub hFx_int2) (half_vk_Fx_ge hr)
  exact (mul_le_mul_of_nonneg_left (Ups_nuB_le_avg hr) (by positivity)).trans hstep2

end HalfJensen

/-! ### Main consequences: `Fnu_le_neg_Fe` and `Ups_nuB_le` -/

section MainLoc

variable [hB : Fact B.OK]

/-- Uniform bound on `|Fe / p|` independent of `r, T, z, p`. -/
lemma abs_Fe_div_p_le (hr : 1 ≤ r) (hz : Z3 z) (hp : 0 < p) :
    |Fe B r T z (scP p) p| ≤
      (Crow B * B.α + Crow B * √B.α + 5 * B.lam ^ 2 * B.α + 3 + B.vk * m + 18 * Fintype.card (Dir k × Fin t)) * p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : SOK (scP p) p := by unfold SOK; rw [(scP_facts hp).2]
  have h1 := Fe_vs_Mn (B := B) (T := T) (z := z) hr hs 0
  simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hB.out.hα.le hp'.le)] at h1
  -- Bound `|Mn 0|`: at `n = 0`, `B.en = 0`, so `|hBase 0| ≤ B.vk * m * p`
  have hM0 : |Mn B r T z (scP p) p 0| ≤
      (B.vk * m + 5 * B.lam ^ 2 * B.α * B.c) * p + (3 + 18 * Fintype.card (Dir k × Fin t)) * (p : ℝ) ^ (3 / 4 : ℝ) := by
    have hpt : ∀ g : ℕ × ℕ → ℝ, |Fx B r T z (scP p) p (0, g)| ≤
        (B.vk * m + 5 * B.lam ^ 2 * B.α * B.c) * p + (3 + 18 * Fintype.card (Dir k × Fin t)) * (p : ℝ) ^ (3 / 4 : ℝ) := fun g => by
      have hfb := Fx_vs_base (B := B) (r := r) (T := T) (z := z) hr hz hp (scP p) (0, g)
      have hlog0 : |log (∫ c, exp (hBase B (scP p) (0, g) c) ∂muP p B.μ)| ≤ B.vk * m * p := by
        have hUbd : ∀ c : Fin p → Fin m, |hBase B (scP p) (0, g) c| ≤ B.vk * m * p := fun c => by
          simp only [hBase, CavB.en, range_zero, sum_empty, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hp']
          rw [mul_comm (p : ℝ)]
          refine mul_le_mul_of_nonneg_right ?_ hp'.le
          unfold CavB.Ups
          rw [abs_of_nonneg (mul_nonneg hB.out.hvk (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
          refine mul_le_mul_of_nonneg_left ?_ hB.out.hvk
          calc ∑ a : Fin m, (typ c a - B.ν a) ^ 2 ≤ ∑ _a : Fin m, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
                have h1 := typ_mem c a; have h2 := simplex_01 hB.out.hν a
                have : |typ c a - B.ν a| ≤ 1 := abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
                nlinarith [sq_abs (typ c a - B.ν a)]
            _ = m := by simp
        have hhi : ∫ c, exp (hBase B (scP p) (0, g) c) ∂muP p B.μ ≤ exp (B.vk * m * p) := by
          refine (integral_mono (Integrable.of_finite) (integrable_const _) fun c =>
            exp_le_exp.2 (abs_le.1 (hUbd c)).2).trans ?_
          simp [probReal_univ]
        have hlo : exp (-(B.vk * m * p)) ≤ ∫ c, exp (hBase B (scP p) (0, g) c) ∂muP p B.μ := by
          refine (by simp [probReal_univ] : exp (-(B.vk * m * p)) = ∫ _, exp (-(B.vk * m * p)) ∂muP p B.μ).trans_le ?_
          exact integral_mono (integrable_const _) (Integrable.of_finite) fun c => exp_le_exp.2 (abs_le.1 (hUbd c)).1
        have hpos : 0 < ∫ c, exp (hBase B (scP p) (0, g) c) ∂muP p B.μ := lt_of_lt_of_le (exp_pos _) hlo
        exact abs_le.2 ⟨by rw [← Real.log_exp (-(B.vk * m * p))]; exact Real.log_le_log (exp_pos _) hlo,
          by rw [← Real.log_exp (B.vk * m * p)]; exact Real.log_le_log hpos hhi⟩
      have := abs_sub_le (Fx B r T z (scP p) p (0, g)) (log (∫ c, exp (hBase B (scP p) (0, g) c) ∂muP p B.μ)) 0
      simp only [sub_zero] at this
      linarith
    exact abs_int_le hpt
  have htri := abs_sub_le (Fe B r T z (scP p) p) (Mn B r T z (scP p) p 0) 0
  simp only [sub_zero] at htri
  have hC : 0 ≤ Crow B := by unfold Crow; positivity
  have hrt : √(B.α * p) ≤ √B.α * p := by
    rw [Real.sqrt_mul hB.out.hα.le]
    have hsp : √(p : ℝ) ≤ p := by nlinarith [Real.sq_sqrt hp'.le, Real.sqrt_nonneg (p : ℝ), show (1 : ℝ) ≤ p by exact_mod_cast hp]
    exact mul_le_mul_of_nonneg_left hsp (Real.sqrt_nonneg _)
  have hp34 : (p : ℝ) ^ (3 / 4 : ℝ) ≤ p := pow34_le hp
  have hc0 : 0 < B.c := hB.out.hc.1
  have hlam := hB.out.hlam
  have hα := hB.out.hα
  have hc1 : B.c ≤ 1 := hB.out.hc.2
  have h5 : 5 * B.lam ^ 2 * B.α * B.c * p ≤ 5 * B.lam ^ 2 * B.α * p := by
    have : 0 ≤ 5 * B.lam ^ 2 * B.α * p := by positivity
    nlinarith
  have h318 : (3 + 18 * Fintype.card (Dir k × Fin t)) * (p : ℝ) ^ (3 / 4 : ℝ) ≤
      (3 + 18 * Fintype.card (Dir k × Fin t)) * p :=
    mul_le_mul_of_nonneg_left hp34 (by positivity)
  have hcr : Crow B * (√(B.α * p) + B.α * p) ≤ Crow B * (√B.α * p + B.α * p) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  linarith

/-- **Lower bound on `-Fe / (λ α p)` along `(n, p, νp)`**: for `B.vk ≥ VK₀(δ)` and `νp` close to `B.ν`,
`Fnu(n, p, νp) ≤ -(B.lam * n)⁻¹ * Fe B r T z (scP p) p + 5 * B.lam * (B.α * p / n) * B.c + δ + err(n, p)`. -/
theorem Fnu_le_neg_Fe_div_n (hB_ok : B.OK) {G_mod : ℝ → ℝ}
    (hG_mod : ∀ n p : ℕ, 0 < n → 0 < p → ∀ ν ν' : Fin m → ℝ, IsType p ν → IsType p ν' →
      ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
        |Fnu n p B.lam B.V B.μ B.u ν - Fnu n p B.lam B.V B.μ B.u ν'| ≤ G_mod ((p : ℝ) / n) * (√θ + θ * log (exp 1 / θ)))
    {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (hG_bd : ∀ x ∈ Set.Icc ((2 * B.α)⁻¹) (2 * B.α⁻¹), G_mod x ≤ G₀)
    {δ η VK₀ : ℝ} (hδ : 0 < δ) (hPen : PenCond m G₀ B.lam ((2 * B.α)⁻¹) δ η VK₀)
    (hvk : VK₀ ≤ B.vk)
    {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (z : ZPar k m t) (hz : Z3 z)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hlo : B.α / 2 ≤ (n : ℝ) / p) (hhi : (n : ℝ) / p ≤ 2 * B.α)
    {νp : Fin m → ℝ} (hνp : IsType p νp) (hdp : 1 / 2 * ∑ x, |νp x - B.ν x| ≤ η / 2) :
    Fnu n p B.lam B.V B.μ B.u νp ≤
      -(B.lam * n)⁻¹ * Fe B r T z (scP p) p +
      (5 * B.lam ^ 2 * B.α * B.c * p + (3 + 18 * Fintype.card (Dir k × Fin t)) * (p : ℝ) ^ (3 / 4 : ℝ) +
        Crow B * (√(B.α * p) + |(n : ℝ) - B.α * p|)) / (B.lam * n) +
      ((1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * n) +
        (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) + δ := by
  have : Fact B.OK := ⟨hB_ok⟩
  have hα := hB_ok.hα
  have hlam := hB_ok.hlam
  obtain ⟨hη0, hη1, hVK₀, hpen⟩ := hPen
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpn_mem : (p : ℝ) / n ∈ Set.Icc ((2 * B.α)⁻¹) (2 * B.α⁻¹) := by
    constructor
    · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hn', one_mul, mul_comm]; exact (div_le_iff₀ hp').1 hhi
    · rw [div_le_iff₀ hn', show 2 * B.α⁻¹ * n = (n / (B.α / 2)) by field_simp [hα.ne']]
      rw [le_div_iff₀ (by positivity), mul_comm]; exact (le_div_iff₀ hp').1 hlo
  -- Apply `FFG_ge_lip` at `s_lse = p^(-1/4)`
  set sl : ℝ := (p : ℝ) ^ (-(1 / 4 : ℝ))
  have hsl : 0 < sl := Real.rpow_pos_of_pos hp' _
  obtain ⟨ν', hν', hffg⟩ := FFG_ge_lip hn hp hB_ok.hu.lipschitzWith hlam hB_ok.hV (GB B) hsl
  -- Apply `typemod_penalty` between `νp` and `ν'`
  have htm := hG_mod n p hn hp νp ν' hνp hν' _ rfl
  have hG_le : G_mod ((p : ℝ) / n) ≤ G₀ := hG_bd _ hpn_mem
  have hθ0 : 0 ≤ 1 / 2 * ∑ x, |νp x - ν' x| := by positivity
  have hθ1 : 1 / 2 * ∑ x, |νp x - ν' x| ≤ 1 := theta_le_one hνp hν' hp
  have htm0 := htm.trans (mul_le_mul_of_nonneg_right hG_le (add_nonneg (Real.sqrt_nonneg _) (xlogx_nonneg hθ0 hθ1)))
  have hp_ineq := hpen hvk hn hp hpn_mem.1 hB_ok.hν hνp hν' hdp htm0
  -- Compare `FFG` with `-(B.lam * n)⁻¹ * Fe` via `Fe_vs_FFG`
  have hfe := Fe_vs_FFG (B := B) (r := r) (T := T) (z := z) hr hz hn hp
  have hln : 0 < B.lam * n := by positivity
  have hFFG_le : (Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB B)) fun _ => sepPhi n B.u).FF ≤
      -(B.lam * n)⁻¹ * Fe B r T z (scP p) p +
      (5 * B.lam ^ 2 * B.α * B.c * p + (3 + 18 * Fintype.card (Dir k × Fin t)) * (p : ℝ) ^ (3 / 4 : ℝ) +
        Crow B * (√(B.α * p) + |(n : ℝ) - B.α * p|)) / (B.lam * n) := by
    have h1 := (abs_le.1 hfe).2
    rw [neg_mul] at h1
    have h2 : (B.lam * n) * (Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB B)) fun _ => sepPhi n B.u).FF ≤
        -Fe B r T z (scP p) p + (5 * B.lam ^ 2 * B.α * B.c * p + (3 + 18 * Fintype.card (Dir k × Fin t)) * (p : ℝ) ^ (3 / 4 : ℝ) +
          Crow B * (√(B.α * p) + |(n : ℝ) - B.α * p|)) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hln).le
    rw [← mul_assoc, inv_mul_cancel₀ hln.ne', one_mul] at h3
    exact h3.trans (le_of_eq (by ring))
  -- Simplify the `sl` error term in `hffg`
  have herr_eq : ((1 + 1 / sl) * (m * log ((p : ℝ) + 1)) +
      sl * (B.lam * (B.L.toNNReal : ℝ) * √(n : ℝ) * √(s2V B.V)) ^ 2 / 2) / (B.lam * n) =
      (1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * n) +
      (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2 := by
    rw [Real.coe_toNNReal _ hB_ok.hu.L0]
    have h1sl : 1 / sl = (p : ℝ) ^ (1 / 4 : ℝ) := by
      simp only [sl, one_div, ← Real.rpow_neg hp'.le, neg_neg]
    rw [h1sl, add_div]
    congr 1
    have hsqn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    have hsqs : √(s2V B.V) ^ 2 = s2V B.V := Real.sq_sqrt (s2V_nonneg B.V)
    have hsq : (B.lam * B.L * √(n : ℝ) * √(s2V B.V)) ^ 2 = B.lam ^ 2 * B.L ^ 2 * n * s2V B.V := by
      calc (B.lam * B.L * √(n : ℝ) * √(s2V B.V)) ^ 2
          = B.lam ^ 2 * B.L ^ 2 * √(n : ℝ) ^ 2 * √(s2V B.V) ^ 2 := by ring
        _ = B.lam ^ 2 * B.L ^ 2 * n * s2V B.V := by rw [hsqn, hsqs]
    rw [hsq]; field_simp [hlam.ne', hn'.ne']; ring
  have hGB_eq : GB B ν' = (B.vk * ∑ x, (ν' x - B.ν x) ^ 2) / B.lam := rfl
  rw [hGB_eq] at hffg
  rw [herr_eq] at hffg
  linarith

private lemma Ups_err_tendsto (hB_ok : B.OK) (CT δ : ℝ) :
    Tendsto (fun p : ℕ =>
      (2 : ℝ) / (p : ℝ) * (CT * (p : ℝ) ^ (3 / 4 : ℝ) + 2 * Crow B * (√(B.α * p) + 1) + B.lam * B.L * B.α * √(p : ℝ)) +
      2 * B.lam * (1 / (p : ℝ) * δ + (1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * (p : ℝ)) +
        (B.α + 1) * (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) +
      2 * B.vk * (m : ℝ) ^ 3 / (p : ℝ)) atTop (𝓝 0) := by
  have hα := hB_ok.hα
  have hlam := hB_ok.hlam
  have hp_top : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t_inv : Tendsto (fun p : ℕ => ((p : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hp_top
  have t_m14 : Tendsto (fun p : ℕ => (p : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hp_top
  have t_m12 : Tendsto (fun p : ℕ => (p : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hp_top
  have t_log : Tendsto (fun p : ℕ => (1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * (p : ℝ))) atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ => log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hlog' : Tendsto (fun p : ℕ => log ((p : ℝ) + 1) / ((p : ℝ) + 1) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      hlog.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) hp_top)
    have hlog_mul : Tendsto (fun p : ℕ => (4 * m / B.lam) * (log ((p : ℝ) + 1) / ((p : ℝ) + 1) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using hlog'.const_mul (4 * m / B.lam)
    refine squeeze_zero' (Eventually.of_forall fun p => ?_) ?_ hlog_mul
    · have hlog0 : 0 ≤ log ((p : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p])
      positivity
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp1
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have h1 : 1 + (p : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have a : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hp' (by norm_num)
      have b : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp' (by norm_num)
      linarith
    have h2 : ((p : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have h2p : (p : ℝ) + 1 ≤ 4 * p := by linarith
      calc ((p : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (4 * (p : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2p (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
        _ = 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by rw [show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by rw [← Real.sqrt_eq_rpow]; norm_num]
    have hsq : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = p := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have hlog0 : 0 ≤ log ((p : ℝ) + 1) := Real.log_nonneg (by linarith)
    calc (1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * p)
        ≤ (2 * (p : ℝ) ^ (1 / 2 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * p) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _ = 2 * m / B.lam * (log ((p : ℝ) + 1) / (p : ℝ) ^ (1 / 2 : ℝ)) := by
          have hp0 : (p : ℝ) ≠ 0 := by positivity
          have hrt0 : (p : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
          have hsq2 : ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = p := by rw [pow_two, hsq]
          field_simp [hlam.ne', hp0, hrt0]; rw [hsq2]; ring
      _ ≤ 2 * m / B.lam * (2 * (log ((p : ℝ) + 1) / ((p : ℝ) + 1) ^ (1 / 2 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)]
          nlinarith
      _ = 4 * m / B.lam * (log ((p : ℝ) + 1) / ((p : ℝ) + 1) ^ (1 / 2 : ℝ)) := by ring
  have t1 : Tendsto (fun p : ℕ => (2 : ℝ) / (p : ℝ) * (CT * (p : ℝ) ^ (3 / 4 : ℝ) + 2 * Crow B * (√(B.α * p) + 1) +
      B.lam * B.L * B.α * √(p : ℝ))) atTop (𝓝 0) := by
    have e : ∀ᶠ p : ℕ in atTop, (2 : ℝ) / (p : ℝ) * (CT * (p : ℝ) ^ (3 / 4 : ℝ) + 2 * Crow B * (√(B.α * p) + 1) +
        B.lam * B.L * B.α * √(p : ℝ)) =
        2 * CT * (p : ℝ) ^ (-(1 / 4 : ℝ)) + (4 * Crow B * √B.α + 2 * B.lam * B.L * B.α) * (p : ℝ) ^ (-(1 / 2 : ℝ)) +
        4 * Crow B * ((p : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp1
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp1
      have hr1 : (p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ) = (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp']; norm_num
      have hr2 : √(p : ℝ) / (p : ℝ) = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp']; norm_num
      rw [Real.sqrt_mul hα.le]
      calc (2 : ℝ) / (p : ℝ) * (CT * (p : ℝ) ^ (3 / 4 : ℝ) + 2 * Crow B * (√B.α * √(p : ℝ) + 1) + B.lam * B.L * B.α * √(p : ℝ))
          = 2 * CT * ((p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ)) + (4 * Crow B * √B.α + 2 * B.lam * B.L * B.α) * (√(p : ℝ) / (p : ℝ)) +
            4 * Crow B * ((p : ℝ))⁻¹ := by ring
        _ = _ := by rw [hr1, hr2]
    refine ((t_m14.const_mul (2 * CT)).add ((t_m12.const_mul (4 * Crow B * √B.α + 2 * B.lam * B.L * B.α))) |>.add
      (t_inv.const_mul (4 * Crow B))).congr' (by filter_upwards [e] with p hp; exact hp.symm) |>.trans (by simp)
  have t2 : Tendsto (fun p : ℕ => 2 * B.lam * (1 / (p : ℝ) * δ + (1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * (p : ℝ)) +
      (B.α + 1) * (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2)) atTop (𝓝 0) := by
    have a : Tendsto (fun p : ℕ => 1 / (p : ℝ) * δ) atTop (𝓝 0) := by
      simpa [one_div] using t_inv.mul_const δ
    have c : Tendsto (fun p : ℕ => (B.α + 1) * (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) atTop (𝓝 0) := by
      have := ((t_m14.const_mul (B.α + 1)).mul_const (B.lam * B.L ^ 2 * s2V B.V)).div_const 2
      simpa using this
    have := ((a.add t_log).add c).const_mul (2 * B.lam)
    simpa using this
  have t3 : Tendsto (fun p : ℕ => 2 * B.vk * (m : ℝ) ^ 3 / (p : ℝ)) atTop (𝓝 0) := by
    have := t_inv.const_mul (2 * B.vk * (m : ℝ) ^ 3)
    simpa [div_eq_mul_inv] using this
  have := (t1.add t2).add t3
  simpa using this

/-- **Uniform localisation bound on `Ups (nuB)`**: for `B.vk / 2 ≥ VK₀(δ)` and `p ≥ P_loc`,
`B.Ups (nuB B r T z (scP (p + 1)) p) ≤ 4 * B.lam * B.α * δ + 20 * B.lam ^ 2 * B.α * B.c`.
Note `VK₀` is independent of `r, T, z, c, p`, and `P_loc` is independent of `r, z`. -/
theorem Ups_nuB_le (hB_ok : B.OK) {G_mod : ℝ → ℝ}
    (hG_mod : ∀ n p : ℕ, 0 < n → 0 < p → ∀ ν ν' : Fin m → ℝ, IsType p ν → IsType p ν' →
      ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
        |Fnu n p B.lam B.V B.μ B.u ν - Fnu n p B.lam B.V B.μ B.u ν'| ≤ G_mod ((p : ℝ) / n) * (√θ + θ * log (exp 1 / θ)))
    {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (hG_bd : ∀ x ∈ Set.Icc ((2 * B.α)⁻¹) (2 * B.α⁻¹), G_mod x ≤ G₀)
    {δ η VK₀ : ℝ} (hδ : 0 < δ) (hPen : PenCond m G₀ B.lam ((2 * B.α)⁻¹) δ η VK₀)
    (hvk_half : VK₀ ≤ B.vk / 2) :
    ∀ {t : ℕ} (T : Fin t → DIdx), ∃ P_loc : ℕ,
      ∀ {r : ℕ} (hr : 1 ≤ r) (z : ZPar k m t) (hz : Z3 z) {p : ℕ} (hP : P_loc ≤ p),
        B.Ups (nuB B r T z (scP (p + 1)) p) ≤ 4 * B.lam * B.α * δ + 20 * B.lam ^ 2 * B.α * B.c := by
  have : Fact B.OK := ⟨hB_ok⟩
  have : Fact (B_half B).OK := ⟨B_half_OK hB_ok⟩
  have hα := hB_ok.hα
  have hlam := hB_ok.hlam
  have hL := hB_ok.hu.L0
  have hvk := hB_ok.hvk
  obtain ⟨hη0, hη1, hVK₀, hpen⟩ := hPen
  intro t T
  set CT : ℝ := 2 * (3 + 18 * Fintype.card (Dir k × Fin t))
  have h_err_0 := Ups_err_tendsto hB_ok CT δ
  have hev1 := (h_err_0.eventually_lt_const (show 0 < 2 * B.lam * B.α * δ by positivity))
  have hev2 : ∀ᶠ p : ℕ in atTop, 1 ≤ p ∧ (1 : ℝ) / p ≤ B.α ∧ (m : ℝ) ^ 2 / (2 * (p : ℝ)) ≤ η / 2 := by
    have t_inv : Tendsto (fun p : ℕ => ((p : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 := eventually_ge_atTop (1 : ℕ)
    have h2 : ∀ᶠ p : ℕ in atTop, (1 : ℝ) / p ≤ B.α := by
      filter_upwards [t_inv.eventually_lt_const hα] with p hp; simpa [one_div] using hp.le
    have h3 : ∀ᶠ p : ℕ in atTop, (m : ℝ) ^ 2 / (2 * (p : ℝ)) ≤ η / 2 := by
      have hm_t : Tendsto (fun p : ℕ => (m : ℝ) ^ 2 / 2 * ((p : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using t_inv.const_mul ((m : ℝ) ^ 2 / 2)
      filter_upwards [hm_t.eventually_lt_const (half_pos hη0)] with p hp
      have : (m : ℝ) ^ 2 / (2 * (p : ℝ)) = (m : ℝ) ^ 2 / 2 * ((p : ℝ))⁻¹ := by ring
      rw [this]; exact hp.le
    filter_upwards [h1, h2, h3] with p a b c using ⟨a, b, c⟩
  obtain ⟨P_loc, hP_loc⟩ := eventually_atTop.1 (hev1.and hev2)
  refine ⟨P_loc, fun {r} hr z hz {p} hP => ?_⟩
  obtain ⟨herr_lt, hp1, h1p_α, hm_η⟩ := hP_loc p hP
  have hp : 0 < p := hp1
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs1 : SOK (scP (p + 1)) p := (scale_facts (scP_facts hp).1).1
  -- Set `n₀ = ⌈B.α * p⌉₊`
  set n₀ : ℕ := ⌈B.α * p⌉₊
  have hn₀_ge : B.α * p ≤ (n₀ : ℝ) := Nat.le_ceil (B.α * p)
  have hn₀_lt : (n₀ : ℝ) < B.α * p + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn₀_pos : 0 < n₀ := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < B.α * p) hn₀_ge)
  have hn₀' : (0 : ℝ) < n₀ := by exact_mod_cast hn₀_pos
  have hn₀_diff : |(n₀ : ℝ) - B.α * p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hn₀_hi : (n₀ : ℝ) / p ≤ 2 * B.α := by
    rw [div_le_iff₀ hp']
    have : (1 : ℝ) ≤ B.α * p := by rwa [div_le_iff₀ hp'] at h1p_α
    linarith
  have hpn_mem : (p : ℝ) / n₀ ∈ Set.Icc ((2 * B.α)⁻¹) (2 * B.α⁻¹) := by
    constructor
    · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hn₀', one_mul, mul_comm]; exact (div_le_iff₀ hp').1 hn₀_hi
    · rw [div_le_iff₀ hn₀']
      calc (p : ℝ) = B.α⁻¹ * (B.α * p) := by field_simp [hα.ne']
        _ ≤ B.α⁻¹ * n₀ := mul_le_mul_of_nonneg_left hn₀_ge (inv_pos.2 hα).le
        _ ≤ 2 * B.α⁻¹ * n₀ := by nlinarith [inv_pos.2 hα]
  -- Step 1: Jensen bound at `scP (p + 1)` + shift to `scP p`
  have hjen := half_vk_jensen (B := B) (r := r) (T := T) (z := z) (s := scP (p + 1)) hr hp hs1
  have hsh1 := Fe_scP_succ_diff (B := B) (r := r) (T := T) (z := z) hr hp
  have hsh2 := Fe_scP_succ_diff (B := B_half B) (r := r) (T := T) (z := z) hr hp
  have hFe_half_minus : Fe (B_half B) r T z (scP (p + 1)) p - Fe B r T z (scP (p + 1)) p ≤
      Fe (B_half B) r T z (scP p) p - Fe B r T z (scP p) p + B.lam * B.L * B.α * √(p : ℝ) := by
    have a := (abs_le.1 hsh1).1
    have b := (abs_le.1 hsh2).2
    have eL : (B_half B).lam * (B_half B).L * (B_half B).α = B.lam * B.L * B.α := rfl
    rw [eL] at b; linarith
  -- Step 2: Compare `Fe(B_half)` and `Fe(B)` at `scP p` with `FFG` at `n₀`
  have hfb1 := Fe_vs_FFG (B := B_half B) (r := r) (T := T) (z := z) hr hz hn₀_pos hp
  have hfb2 := Fe_vs_FFG (B := B) (r := r) (T := T) (z := z) hr hz hn₀_pos hp
  have hCr_eq : Crow (B_half B) = Crow B := rfl
  -- Step 3: Lower bound `FFG(B_half)` via `FFG_ge_lip` at `sl = p^(-1/4)`
  set sl : ℝ := (p : ℝ) ^ (-(1 / 4 : ℝ))
  have hsl : 0 < sl := Real.rpow_pos_of_pos hp' _
  obtain ⟨ν', hν', hffg_half⟩ := FFG_ge_lip hn₀_pos hp hB_ok.hu.lipschitzWith hlam hB_ok.hV (GB (B_half B)) hsl
  -- Step 4: Upper bound `FFG(B)` via `FFG_le` at nearby type `νs` (`|νs - B.ν| ≤ m / p`)
  obtain ⟨νs, hνs, hνs_near⟩ := exists_type_near hB_ok.hV.ne hp hB_ok.hν
  have hIZ_B : Integrable (fun ω => log (ZG B.μ B.lam (GB B) (Eng n₀ B.lam B.u B.V ω))) (gam n₀ p k) := by
    set L := B.lam * B.L.toNNReal * √(n₀ : ℝ) * √(s2V B.V)
    have hL_nn : 0 ≤ L := by positivity
    set Y : (Fin m → ℝ) → (Noise n₀ p k → ℝ) → ℝ := fun ν ω => -B.lam * p * GB B ν + log (Zty B.μ (Eng n₀ B.lam B.u B.V ω) ν)
    have hI := (integral_log_sum_exp_le (TySet p m) (TySet_nonempty hB_ok.hV.ne) Y hL_nn (fun ν hν x y => by
      have := logZty_lip hp hB_ok.hu.lipschitzWith hlam (V := B.V) hB_ok.hV.pos (mem_TySet.1 hν) x y
      simp only [Y, add_sub_add_left_eq_sub]; exact this) one_pos).1
    exact hI.congr (Eventually.of_forall fun ω => by
      dsimp only; congr 1
      rw [ZG_eq_types]
      refine Finset.sum_congr rfl fun ν hν => ?_
      dsimp only [Y]; rw [exp_add, Real.exp_log (Zty_pos hB_ok.hV.pos _ (mem_TySet.1 hν))])
  have hIz_B : Integrable (fun ω => log (Zty B.μ (Eng n₀ B.lam B.u B.V ω) νs)) (gam n₀ p k) :=
    (GaussianComparison.Gauss.gaussian_conc_tail_gaussV (K := B.lam * B.L.toNNReal * √(n₀ : ℝ) * √(s2V B.V)) (by positivity)
      (logZty_lip hp hB_ok.hu.lipschitzWith hlam (V := B.V) hB_ok.hV.pos hνs)).2.1
  have hffg_B := FFG_le hn₀_pos hlam hB_ok.hV (GB B) hνs hIZ_B hIz_B
  -- Step 5: Apply `typemod_penalty` between `νs` and `ν'` with `vk = B.vk / 2`
  have hd_s : 1 / 2 * ∑ x, |νs x - B.ν x| ≤ η / 2 := by
    calc 1 / 2 * ∑ x : Fin m, |νs x - B.ν x|
        ≤ 1 / 2 * ∑ _x : Fin m, (m : ℝ) / p := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hνs_near x) (by norm_num)
      _ = (m : ℝ) ^ 2 / (2 * (p : ℝ)) := by simp; ring
      _ ≤ η / 2 := hm_η
  have htm := hG_mod n₀ p hn₀_pos hp νs ν' hνs hν' _ rfl
  have hθ0 : 0 ≤ 1 / 2 * ∑ x, |νs x - ν' x| := by positivity
  have hθ1 : 1 / 2 * ∑ x, |νs x - ν' x| ≤ 1 := theta_le_one hνs hν' hp
  have htm0 := htm.trans (mul_le_mul_of_nonneg_right (hG_bd _ hpn_mem) (add_nonneg (Real.sqrt_nonneg _) (xlogx_nonneg hθ0 hθ1)))
  have hpen_s := hpen hvk_half hn₀_pos hp hpn_mem.1 hB_ok.hν hνs hν' hd_s htm0
  -- Step 6: Combine `Fe(B_half) - Fe(B)`!
  have hGB_half : GB (B_half B) ν' = ((B.vk / 2) * ∑ x, (ν' x - B.ν x) ^ 2) / B.lam := rfl
  have hGB_s : (p : ℝ) / n₀ * GB B νs ≤ B.vk * (m : ℝ) ^ 3 / (B.lam * n₀ * p) := by
    have hsum : ∑ x : Fin m, (νs x - B.ν x) ^ 2 ≤ (m : ℝ) ^ 3 / (p : ℝ) ^ 2 := by
      calc ∑ x : Fin m, (νs x - B.ν x) ^ 2
          ≤ ∑ _x : Fin m, ((m : ℝ) / p) ^ 2 := Finset.sum_le_sum fun x _ => by
            rw [← sq_abs (νs x - B.ν x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hνs_near x) 2
        _ = (m : ℝ) ^ 3 / (p : ℝ) ^ 2 := by simp; ring
    have hGB_le : GB B νs ≤ (B.vk * ((m : ℝ) ^ 3 / (p : ℝ) ^ 2)) / B.lam :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hvk) hlam.le
    have h1 := mul_le_mul_of_nonneg_left hGB_le (div_nonneg hp'.le hn₀'.le)
    refine h1.trans (le_of_eq ?_)
    field_simp [hn₀'.ne', hlam.ne', hp'.ne']
  -- Simplify `FFG(B) - FFG(B_half)`
  have herr_lse : ((1 + 1 / sl) * (m * log ((p : ℝ) + 1)) +
      sl * (B.lam * (B.L.toNNReal : ℝ) * √(n₀ : ℝ) * √(s2V B.V)) ^ 2 / 2) / (B.lam * n₀) =
      (1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * n₀) +
      (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2 := by
    rw [Real.coe_toNNReal _ hL]
    have h1sl : 1 / sl = (p : ℝ) ^ (1 / 4 : ℝ) := by simp only [sl, one_div, ← Real.rpow_neg hp'.le, neg_neg]
    rw [h1sl, add_div]; congr 1
    have hsq : (B.lam * B.L * √(n₀ : ℝ) * √(s2V B.V)) ^ 2 = B.lam ^ 2 * B.L ^ 2 * n₀ * s2V B.V := by
      calc _ = B.lam ^ 2 * B.L ^ 2 * √(n₀ : ℝ) ^ 2 * √(s2V B.V) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hn₀'.le, Real.sq_sqrt (s2V_nonneg B.V)]
    rw [hsq]; field_simp [hlam.ne', hn₀'.ne']; ring
  rw [hGB_half, herr_lse] at hffg_half
  have hffg_diff : (Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB B)) fun _ => sepPhi n₀ B.u).FF -
      (Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB (B_half B))) fun _ => sepPhi n₀ B.u).FF ≤
      δ + B.vk * (m : ℝ) ^ 3 / (B.lam * n₀ * p) +
      ((1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * n₀) +
        (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) := by
    linarith [hffg_B, hffg_half, hpen_s, hGB_s]
  -- Multiply by `B.lam * n₀` and combine with `hfb1`, `hfb2`
  have hln₀ : 0 < B.lam * n₀ := by positivity
  have hmul_ffg : (B.lam * n₀) * ((Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB B)) fun _ => sepPhi n₀ B.u).FF -
      (Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB (B_half B))) fun _ => sepPhi n₀ B.u).FF) ≤
      B.lam * n₀ * δ + B.vk * (m : ℝ) ^ 3 / p +
      (1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) +
      B.lam * n₀ * (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hffg_diff hln₀.le
    refine h1.trans (le_of_eq ?_)
    field_simp [hlam.ne', hn₀'.ne', hp'.ne']; ring
  have hFe_diff_p : Fe (B_half B) r T z (scP p) p - Fe B r T z (scP p) p ≤
      (B.lam * n₀) * ((Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB B)) fun _ => sepPhi n₀ B.u).FF -
        (Sys.mk B.lam (prodMG p B.lam B.V B.μ (GB (B_half B))) fun _ => sepPhi n₀ B.u).FF) +
      10 * B.lam ^ 2 * B.α * B.c * p + CT * (p : ℝ) ^ (3 / 4 : ℝ) + 2 * Crow B * (√(B.α * p) + 1) := by
    have a := (abs_le.1 hfb1).2
    have b := (abs_le.1 hfb2).1
    have e1 : (B_half B).lam = B.lam ∧ (B_half B).α = B.α ∧ (B_half B).c = B.c ∧
        (B_half B).V = B.V ∧ (B_half B).μ = B.μ ∧ (B_half B).u = B.u := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [e1.1, e1.2.1, e1.2.2.1, e1.2.2.2.1, e1.2.2.2.2.1, e1.2.2.2.2.2, hCr_eq] at a
    have hCr0 : 0 ≤ Crow B := by unfold Crow; positivity
    have hnd := mul_le_mul_of_nonneg_left hn₀_diff hCr0
    have hCT_eq : CT = 2 * (3 + 18 * Fintype.card (Dir k × Fin t)) := rfl
    rw [hCT_eq]; linarith
  -- Now divide `(p / 2) * Ups (nuB) ≤ ...` by `p / 2`!
  have htot : (p : ℝ) / 2 * B.Ups (nuB B r T z (scP (p + 1)) p) ≤
      10 * B.lam ^ 2 * B.α * B.c * p + CT * (p : ℝ) ^ (3 / 4 : ℝ) + 2 * Crow B * (√(B.α * p) + 1) +
      B.lam * B.L * B.α * √(p : ℝ) +
      B.lam * n₀ * δ + B.vk * (m : ℝ) ^ 3 / p +
      (1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) +
      B.lam * n₀ * (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2 := by
    linarith [hjen, hFe_half_minus, hFe_diff_p, hmul_ffg]
  have hdiv := mul_le_mul_of_nonneg_left htot (show 0 ≤ (2 : ℝ) / p by positivity)
  have hlhs : (2 : ℝ) / p * ((p : ℝ) / 2 * B.Ups (nuB B r T z (scP (p + 1)) p)) =
      B.Ups (nuB B r T z (scP (p + 1)) p) := by field_simp [hp'.ne']
  rw [hlhs] at hdiv
  -- Compare each term on RHS with `20 * B.lam^2 * B.α * B.c + 2 * B.lam * B.α * δ + herr_lt`
  have hn₀_div_p : (n₀ : ℝ) / p ≤ B.α + 1 / p := by
    rw [div_le_iff₀ hp', add_mul, div_mul_cancel₀ _ hp'.ne']; linarith
  have hn₀_le_a1 : (n₀ : ℝ) / p ≤ B.α + 1 := by
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one hp']; exact_mod_cast hp1
    linarith
  have hrhs_le : (2 : ℝ) / p * (10 * B.lam ^ 2 * B.α * B.c * p + CT * (p : ℝ) ^ (3 / 4 : ℝ) +
      2 * Crow B * (√(B.α * p) + 1) + B.lam * B.L * B.α * √(p : ℝ) +
      B.lam * n₀ * δ + B.vk * (m : ℝ) ^ 3 / p +
      (1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) +
      B.lam * n₀ * (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) ≤
      20 * B.lam ^ 2 * B.α * B.c + 2 * B.lam * B.α * δ +
      ((2 : ℝ) / (p : ℝ) * (CT * (p : ℝ) ^ (3 / 4 : ℝ) + 2 * Crow B * (√(B.α * p) + 1) + B.lam * B.L * B.α * √(p : ℝ)) +
        2 * B.lam * (1 / (p : ℝ) * δ + (1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * (p : ℝ)) +
          (B.α + 1) * (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) +
        2 * B.vk * (m : ℝ) ^ 3 / (p : ℝ)) := by
    have hA : (2 : ℝ) / p * (10 * B.lam ^ 2 * B.α * B.c * p) = 20 * B.lam ^ 2 * B.α * B.c := by
      field_simp [hp'.ne']; ring
    have hB1 : (2 : ℝ) / p * (B.lam * n₀ * δ) ≤ 2 * B.lam * B.α * δ + 2 * B.lam * (1 / (p : ℝ) * δ) := by
      have e : (2 : ℝ) / p * (B.lam * n₀ * δ) = 2 * B.lam * δ * ((n₀ : ℝ) / p) := by field_simp [hp'.ne']
      rw [e]
      have h1 := mul_le_mul_of_nonneg_left hn₀_div_p (show 0 ≤ 2 * B.lam * δ by positivity)
      linarith only [h1]
    have hC1 : (2 : ℝ) / p * (B.vk * (m : ℝ) ^ 3 / p) ≤ 2 * B.vk * (m : ℝ) ^ 3 / p := by
      have h1p : (1 : ℝ) / p ≤ 1 := by rw [div_le_one hp']; exact_mod_cast hp1
      have : (2 : ℝ) / p * (B.vk * (m : ℝ) ^ 3 / p) = (2 * B.vk * (m : ℝ) ^ 3 / p) * (1 / p) := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) h1p
    have hD1 : (2 : ℝ) / p * ((1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1))) =
        2 * B.lam * ((1 + (p : ℝ) ^ (1 / 4 : ℝ)) * (m * log ((p : ℝ) + 1)) / (B.lam * p)) := by
      field_simp [hlam.ne', hp'.ne']
    have hE1 : (2 : ℝ) / p * (B.lam * n₀ * (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) ≤
        2 * B.lam * ((B.α + 1) * (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) := by
      have e : (2 : ℝ) / p * (B.lam * n₀ * (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2) =
          2 * B.lam * (((n₀ : ℝ) / p) * ((p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2)) := by
        field_simp [hp'.ne']
      rw [e]
      have hs2 := s2V_nonneg B.V
      have hpos : 0 ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) * (B.lam * B.L ^ 2 * s2V B.V) / 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right hn₀_le_a1 hpos
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * B.lam by positivity)
      linarith only [h2]
    linarith only [hA, hB1, hC1, hD1, hE1]
  linarith only [hdiv, hrhs_le, herr_lt]

end MainLoc

end GaussianComparison.Cascade.Cav
