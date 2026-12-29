/-
Paper III, `thm:edgeub` (upper bound by edge conditioning) and `prop:plantedub` (planted model, fixed codes).

**Status: proved, no sorry.**

`thm:edgeub`: the statement (`limsup E V₁/n ≤ √s_q` for the pure random code) is a consequence of the limit
`thm_hiersupinf_lim` (`Limit/HierLim.lean`, from `prop:allcodes`(b), whose quenched radial lemma covers the
condensed regime). The paper's second proof by edge conditioning (which avoids the condensed case of `lem:qradial`)
is not formalised.

Proof (as in the paper). For `i ∈ S` write `R_i = (R_i·e₀) e₀ + r_i`. The planted matrix splits as
`|X̂R_i|² = (w'₋n/p)(R_i·e₀)² + |P^⊥X'P^⊥R_i|²`, and `P^⊥X'P^⊥` restricted to the last `n − 1` rows and `p − 1`
columns is `√((p−1)/p)` times the matrix `Xc` of the residual problem (the noise restricted to those indices,
`resid`), whose law is again standard Gaussian (`pi_map_comp_injective`). With `û_i = √(p−1) r_i/|r_i|` this gives
`|X̂R_i|²/n ≤ w'₋(m+δ) + (1−m+δ) Y²`, `Y = V₁(residual)/(n−1)`, for the minimising residual codeword, so
`V₁(X̂)/n ≤ √(A + BY²)`. That function is `√B`-Lipschitz in `Y`, and `prop:fixedcode`(a) together with
`convL1_of_nonneg` gives `E|Y − √s_{γ'}| → 0`.
-/
import GaussianComparison.Limit.AllCodes
import GaussianComparison.Limit.PureCode
import GaussianComparison.Limit.HierLim

open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-! ### Restricting a product measure to a subset of the coordinates -/

lemma pi_map_comp_injective {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (e : ι' → ι) (he : Function.Injective e) :
    (Measure.pi fun _ : ι => ν).map (fun ω => ω ∘ e) = Measure.pi fun _ : ι' => ν := by
  classical
  have hm : Measurable fun ω : ι → ℝ => ω ∘ e := measurable_pi_iff.2 fun i => measurable_pi_apply _
  symm
  refine Measure.pi_eq fun s hs => ?_
  set t : ι → Set ℝ := Function.extend e s fun _ => Set.univ
  have hpre : (fun ω : ι → ℝ => ω ∘ e) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Function.comp_apply]
    constructor
    · intro h i
      by_cases hi : ∃ a, e a = i
      · obtain ⟨a, rfl⟩ := hi
        simp only [t, he.extend_apply]; exact h a
      · simp only [t, Function.extend_apply' _ _ _ hi, Set.mem_univ]
    · intro h a
      have := h (e a)
      simpa only [t, he.extend_apply] using this
  have ht : ∀ i, MeasurableSet (t i) := fun i => by
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      simp only [t, he.extend_apply]; exact hs a
    · simp only [t, Function.extend_apply' _ _ _ hi, MeasurableSet.univ]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective e he _ _ (fun i hi => ?_) (fun a => ?_)
  · have hi' : ¬ ∃ a, e a = i := fun ⟨a, ha⟩ => hi ⟨a, ha⟩
    simp only [t, Function.extend_apply' _ _ _ hi', measure_univ]
  · simp only [t, he.extend_apply]

/-! ### The residual indices -/

/-- `a ↦ a + 1`, from `Fin (n − 1)` to `Fin n`. -/
def sh {n : ℕ} (a : Fin (n - 1)) : Fin n := ⟨a.1 + 1, by omega⟩

lemma sh_injective {n : ℕ} : Function.Injective (sh (n := n)) := fun a b h => by
  simp only [sh, Fin.mk.injEq, add_left_inj] at h; exact Fin.ext h

lemma sh_ne_zero {n : ℕ} (a : Fin (n - 1)) : (sh a).1 ≠ 0 := by simp [sh]

lemma sum_fin_sh {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∑ a, f a = f ⟨0, hn⟩ + ∑ a' : Fin (n - 1), f (sh a') := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  rfl

/-- The embedding of the residual noise indices. -/
def emb (n p : ℕ) : Noise (n - 1) (p - 1) 1 → Noise n p 1
  | Sum.inl (a, b) => Sum.inl (sh a, sh b)
  | Sum.inr (Sum.inl (b, k)) => Sum.inr (Sum.inl (sh b, k))
  | Sum.inr (Sum.inr (a, k)) => Sum.inr (Sum.inr (sh a, k))

lemma emb_injective (n p : ℕ) : Function.Injective (emb n p) := by
  rintro ((⟨a, b⟩) | (⟨b, k⟩) | (⟨a, k⟩)) ((⟨a', b'⟩) | (⟨b', k'⟩) | (⟨a', k'⟩)) h <;>
    simp only [emb, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rw [sh_injective h.1, sh_injective h.2]
  · rw [sh_injective h.1, h.2]
  · rw [sh_injective h.1, h.2]

/-- The residual noise. -/
def resid {n p : ℕ} (ω : Noise n p 1 → ℝ) : Noise (n - 1) (p - 1) 1 → ℝ := ω ∘ emb n p

lemma measurable_resid {n p : ℕ} : Measurable (resid (n := n) (p := p)) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply _

lemma map_resid (n p : ℕ) : (gam n p 1).map resid = gam (n - 1) (p - 1) 1 := by
  classical
  show (Measure.pi fun _ : Noise n p 1 => gaussianReal 0 1).map (fun ω => ω ∘ emb n p) =
    Measure.pi fun _ : Noise (n - 1) (p - 1) 1 => gaussianReal 0 1
  exact pi_map_comp_injective (gaussianReal 0 1) (emb n p) (emb_injective n p)

/-! ### The planted matrix, entrywise -/

/-- The last `p − 1` coordinates of a column. -/
def rv {p : ℕ} (R : Mat p 1) : Mat (p - 1) 1 := Matrix.of fun b _ => R (sh b) 0

lemma e0_apply {m : ℕ} (a : Fin m) : e0 m a 0 = if a.1 = 0 then 1 else 0 := rfl

lemma fin_eq_zero {m : ℕ} (hm : 0 < m) {a : Fin m} (ha : a.1 = 0) : a = ⟨0, hm⟩ := Fin.ext ha

lemma e0T_mul_apply {m : ℕ} (hm : 0 < m) (Y : Mat m 1) : ((e0 m)ᵀ * Y) 0 0 = Y ⟨0, hm⟩ 0 := by
  rw [Matrix.mul_apply, sum_fin_sh hm]
  simp only [transpose_apply, e0_apply, sh_ne_zero, if_false, zero_mul, Finset.sum_const_zero, add_zero,
    if_true, one_mul]

lemma Pperp_mul_apply {m : ℕ} (hm : 0 < m) (Y : Mat m 1) (a : Fin m) :
    (Pperp m * Y) a 0 = if a.1 = 0 then 0 else Y a 0 := by
  have h1 : (e0 m * (e0 m)ᵀ * Y) a 0 = e0 m a 0 * Y ⟨0, hm⟩ 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_one, e0T_mul_apply hm]
  rw [Pperp, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, h1, e0_apply]
  split_ifs with ha
  · rw [fin_eq_zero hm ha]; ring
  · ring

lemma Xhat_mul_apply {α : ℝ} {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (ω : Noise n p 1 → ℝ) (R : Mat p 1) (a : Fin n) :
    (Xhat α ω * R) a 0 = if a.1 = 0 then √(wm α * n / p) * R ⟨0, hp⟩ 0
      else ∑ b' : Fin (p - 1), Xc ω a (sh b') * R (sh b') 0 := by
  have h1 : ((e0 n * (e0 p)ᵀ) * R) a 0 = e0 n a 0 * R ⟨0, hp⟩ 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_one, e0T_mul_apply hp]
  have h2 : (Pperp n * Xc ω * Pperp p * R) a 0 = if a.1 = 0 then 0 else
      ∑ b' : Fin (p - 1), Xc ω a (sh b') * R (sh b') 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Pperp_mul_apply hn]
    split_ifs with ha
    · rfl
    · rw [Matrix.mul_apply, sum_fin_sh hp]
      simp only [Pperp_mul_apply hp, sh_ne_zero, if_false, if_true, mul_zero, zero_add]
  rw [Xhat, Matrix.add_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply, h1, h2, e0_apply, smul_eq_mul]
  split_ifs <;> ring

lemma sqn_apply {m : ℕ} (y : Mat m 1) : sqn y = ∑ a, y a 0 ^ 2 := by
  simp only [sqn, frob, Fin.sum_univ_one, pow_two]

lemma Xc_resid_apply {n p : ℕ} (ω : Noise n p 1 → ℝ) (a : Fin (n - 1)) (b : Fin (p - 1)) :
    Xc (resid ω) a b = (√((p - 1 : ℕ) : ℝ))⁻¹ * ω (Sum.inl (sh a, sh b)) := by
  simp [Xc, Xof, resid, emb]

lemma Xc_apply {n p : ℕ} (ω : Noise n p 1 → ℝ) (a : Fin n) (b : Fin p) :
    Xc ω a b = (√(p : ℝ))⁻¹ * ω (Sum.inl (a, b)) := by
  simp [Xc, Xof]

lemma sqn_Xhat {α : ℝ} {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (ω : Noise n p 1 → ℝ) (R : Mat p 1) :
    sqn (Xhat α ω * R) = wm α * n / p * R ⟨0, hp⟩ 0 ^ 2 +
      ((p - 1 : ℕ) : ℝ) / p * sqn (Xc (resid ω) * rv R) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  rw [sqn_apply, sum_fin_sh hn, sqn_apply, Finset.mul_sum]
  simp only [Xhat_mul_apply hn hp, if_true, sh_ne_zero, if_false]
  congr 1
  · rw [mul_pow, Real.sq_sqrt (by unfold wm; positivity)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have e : ∑ b' : Fin (p - 1), Xc ω (sh a) (sh b') * R (sh b') 0 =
        √((p - 1 : ℕ) : ℝ) / √(p : ℝ) * (Xc (resid ω) * rv R) a 0 := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Xc_apply, Xc_resid_apply]
      have h : √((p - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < p - 1 := lt_of_le_of_lt (Nat.zero_le _) b.2
        positivity
      simp only [rv, Matrix.of_apply]; field_simp
    rw [e, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hp0.le]

/-! ### The deterministic bound -/

lemma sqn_split {p : ℕ} (hp : 0 < p) (R : Mat p 1) : sqn R = R ⟨0, hp⟩ 0 ^ 2 + sqn (rv R) := by
  rw [sqn_apply, sum_fin_sh hp, sqn_apply]; rfl

lemma frob_e0 {p : ℕ} (hp : 0 < p) (R : Mat p 1) : frob R (e0 p) = R ⟨0, hp⟩ 0 := by
  simp only [frob, Fin.sum_univ_one]
  rw [sum_fin_sh hp]
  simp only [e0_apply, sh_ne_zero, if_false, if_true, mul_zero, Finset.sum_const_zero, add_zero, mul_one]

lemma sqn_smul' {m : ℕ} (c : ℝ) (y : Mat m 1) : sqn (c • y) = c ^ 2 * sqn y := by
  simp only [sqn_apply, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma supSet_shell_eq {n p : ℕ} (hn : 0 < n) (R : Mat p 1) (y : Mat n 1) :
    supSet (shell n one1 (m := n)) (fun L (_ : Mat p 1) => frob L y) R = √((n : ℝ) * sqn y) := by
  rw [← PhiR_shell_one1 hn R y]
  simp only [supSet, PhiR, frob_eq_trace, add_zero]

lemma V1hat_le {α : ℝ} {n p M : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (code : Fin M → Mat p 1)
    (hcode : ∀ i, code i ∈ shell p one1) {m δ : ℝ} (hm1 : m ≤ 1) (hδ : 0 ≤ δ) (hres : ∀ i', residCode code m δ i' ∈ shell (p - 1) one1)
    (hS : 0 < (edgeShell code m δ).card) (ω : Noise n p 1 → ℝ) :
    V1hat α code ω / n ≤ √(wm α * (m + δ) + (1 - m + δ) *
      (V1 (shell (n - 1) one1) (Set.range (residCode code m δ)) 0 (resid ω) / ((n - 1 : ℕ) : ℝ)) ^ 2) := by
  have hn0 : 0 < n := by omega
  have hp0 : 0 < p := by omega
  have hn1 : 0 < n - 1 := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hpR : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hn1R : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 hn1
  have hn1e : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hp1e : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub (by omega)]; simp
  set S := edgeShell code m δ
  set û := residCode code m δ
  set Xr := Xc (resid ω)
  set f := fun i' : Fin S.card => PhiR (shell (n - 1) one1) (fun _ _ => 0) (û i') (Xr * û i')
  have hV : V1 (shell (n - 1) one1) (Set.range û) 0 (resid ω) = sInf (Set.range f) :=
    V1_eq_sInf_range _ _ _ _
  haveI : Nonempty (Fin S.card) := ⟨⟨0, hS⟩⟩
  obtain ⟨i', hi'⟩ := Set.Nonempty.csInf_mem (Set.range_nonempty f) (Set.finite_range f)
  have hfi : f i' = √(((n - 1 : ℕ) : ℝ) * sqn (Xr * û i')) := PhiR_shell_one1 hn1 _ _
  set i : Fin M := (S.equivFin.symm i' : Fin M)
  have hiS : i ∈ S := (S.equivFin.symm i').2
  set R := code i
  have hRsh : sqn R = p := (mem_shell_one1_iff R).1 (hcode _)
  have hûsh : sqn (û i') = ((p - 1 : ℕ) : ℝ) := (mem_shell_one1_iff _).1 (hres i')
  -- the window
  have hwin : frob R (e0 p) ^ 2 / p ∈ Set.Icc (m - δ) (m + δ) := (Finset.mem_filter.1 hiS).2
  rw [frob_e0 hp0] at hwin
  set ρ2 := R ⟨0, hp0⟩ 0 ^ 2
  have hρ1 : ρ2 ≤ (m + δ) * p := (div_le_iff₀ hpR).1 hwin.2
  have hρ0 : (m - δ) * p ≤ ρ2 := (le_div_iff₀ hpR).1 hwin.1
  -- the residual codeword
  have hû : û i' = (√((p : ℝ) - 1) / √(sqn (rv R))) • rv R := rfl
  have hr0 : 0 < sqn (rv R) := by
    rcases (sqn_nonneg' (rv R)).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [hû, sqn_smul', ← h, Real.sqrt_zero, div_zero] at hûsh
      have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      simp at hûsh; linarith
  have hXr : sqn (Xr * rv R) = sqn (rv R) / ((p : ℝ) - 1) * sqn (Xr * û i') := by
    rw [hû, Matrix.mul_smul, sqn_smul', div_pow, Real.sq_sqrt (by linarith [hp2R]),
      Real.sq_sqrt hr0.le]
    have : (p : ℝ) - 1 ≠ 0 := by linarith [hp2R]
    field_simp
  have hsplit := sqn_split hp0 R
  rw [hRsh] at hsplit
  -- the planted value
  have hQ := sqn_Xhat (α := α) hn0 hp0 ω R
  rw [hp1e, hXr] at hQ
  set Z := sqn (Xr * û i')
  have hZ : 0 ≤ Z := sqn_nonneg' _
  have hV1hat : V1hat α code ω ≤ √((n : ℝ) * sqn (Xhat α ω * R)) := by
    rw [← supSet_shell_eq hn0 R]
    refine csInf_le ((Set.finite_range code).image _).bddBelow ⟨R, ⟨i, rfl⟩, rfl⟩
  have hres_eq : V1 (shell (n - 1) one1) (Set.range û) 0 (resid ω) = √(((n - 1 : ℕ) : ℝ) * Z) := by
    rw [hV, ← hi', hfi]
  rw [hres_eq, Real.sqrt_mul hn1R.le]
  -- assemble
  have hwm : 0 ≤ wm α := by unfold wm; positivity
  have hY : Z / n ≤ (√(((n - 1 : ℕ) : ℝ)) * √Z / ((n - 1 : ℕ) : ℝ)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn1R.le, Real.sq_sqrt hZ, mul_div_assoc,
      show ((n - 1 : ℕ) : ℝ) * (Z / ((n - 1 : ℕ) : ℝ) ^ 2) = Z / ((n - 1 : ℕ) : ℝ) by field_simp]
    exact div_le_div_of_nonneg_left hZ hn1R (by rw [hn1e]; linarith)
  have hQn : sqn (Xhat α ω * R) / n ≤ wm α * (m + δ) + (1 - m + δ) * (Z / n) := by
    rw [hQ]
    have e1 : (wm α * n / p * ρ2 + (p - 1) / p * (sqn (rv R) / (p - 1) * Z)) / n =
        wm α * (ρ2 / p) + sqn (rv R) / p * (Z / n) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith [hp2R]
      field_simp
    rw [e1]
    have h1 : ρ2 / p ≤ m + δ := (div_le_iff₀ hpR).2 hρ1
    have h2 : sqn (rv R) / p ≤ 1 - m + δ := by
      rw [div_le_iff₀ hpR]; nlinarith
    have hZn : 0 ≤ Z / n := div_nonneg hZ hnR.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hwm, mul_le_mul_of_nonneg_right h2 hZn]
  calc V1hat α code ω / n ≤ √((n : ℝ) * sqn (Xhat α ω * R)) / n := div_le_div_of_nonneg_right hV1hat hnR.le
    _ = √(sqn (Xhat α ω * R) / n) := by
        rw [Real.sqrt_div' _ hnR.le, Real.sqrt_mul hnR.le]
        rw [show (n : ℝ) = √(n : ℝ) * √(n : ℝ) from (Real.mul_self_sqrt hnR.le).symm]
        have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
        rw [Real.mul_self_sqrt hnR.le]
        field_simp
        rw [Real.sq_sqrt hnR.le]; ring
    _ ≤ _ := by
        have hB : (0 : ℝ) ≤ 1 - m + δ := by linarith
        have := mul_le_mul_of_nonneg_left hY hB
        exact Real.sqrt_le_sqrt (le_trans hQn (by linarith))

lemma sqrt_quad_le {A B c y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    √(A + B * y ^ 2) ≤ √(A + B * c ^ 2) + √B * |y - c| := by
  set v := √(A + B * c ^ 2)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = A + B * c ^ 2 := Real.sq_sqrt (by positivity)
  have hvB : √B * c ≤ v := by
    rw [show √B * c = √(B * c ^ 2) by rw [Real.sqrt_mul hB, Real.sqrt_sq hc]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsB : √B ^ 2 = B := Real.sq_sqrt hB
  have hab : 0 ≤ |y - c| := abs_nonneg _
  rw [show √(A + B * y ^ 2) ≤ v + √B * |y - c| ↔ _ from Real.sqrt_le_left (by positivity)]
  have h1 : c * (y - c) ≤ c * |y - c| := mul_le_mul_of_nonneg_left (le_abs_self _) hc
  have h2 : √B * (√B * c) * |y - c| ≤ √B * v * |y - c| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvB (Real.sqrt_nonneg _)) hab
  have h3 : |y - c| ^ 2 = (y - c) ^ 2 := sq_abs _
  nlinarith [mul_le_mul_of_nonneg_left h1 hB]

lemma V1hat_nonneg {α : ℝ} {n p M : ℕ} (hn : 0 < n) (code : Fin M → Mat p 1) (ω : Noise n p 1 → ℝ) :
    0 ≤ V1hat α code ω := by
  refine Real.sInf_nonneg fun x ⟨R, _, hx⟩ => ?_
  rw [← hx]
  change 0 ≤ supSet (shell n one1 (m := n)) (fun L (_ : Mat p 1) => frob L (Xhat α ω * R)) R
  rw [supSet_shell_eq hn]; exact Real.sqrt_nonneg _

/-! ### `prop:plantedub` -/

/-- **`prop:plantedub`** (planted model, fixed codes). For deterministic codes on `𝕊_R`, `m ∈ (0,1)`, `δ > 0`: if
`(1/p) log |S| → γ' > 0` and the residual code satisfies the hypothesis of `prop:fixedcode`(a) in dimension `p − 1`
at rate `γ'`, then `limsup E V₁(X̂)/n ≤ √(w'₋(m + δ) + (1 − m + δ)s_{γ'})`. -/
theorem prop_plantedub {α γ' m δ : ℝ} {n p M : ℕ → ℕ} (code : ∀ j, Fin (M j) → Mat (p j) 1)
    (hs : Sizes α n p) (hα : 1 < α) (hcode : ∀ j i, code j i ∈ shell (p j) one1) (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hγ' : 0 < γ')
    (hres : FixedCodes α γ' (fun j => n j - 1) (fun j => p j - 1) (fun j => (edgeShell (code j) m δ).card)
      (fun j => residCode (code j) m δ))
    (hT : TpLimsupNonpos (n := fun j => n j - 1) (fun j => residCode (code j) m δ) ((1 - sgam α γ') ^ 2)) :
    LimsupLe (fun j => (∫ ω, V1hat α (code j) ω ∂gam (n j) (p j) 1) / n j)
      (√(wm α * (m + δ) + (1 - m + δ) * sgam α γ')) := by
  have hsz := hres.sizes
  have hn2 : ∀ j, 2 ≤ n j := fun j => by have := (hsz.pos j).1; omega
  have hp2 : ∀ j, 2 ≤ p j := fun j => by have := (hsz.pos j).2; omega
  set s := sgam α γ'
  set A := wm α * (m + δ)
  set B := 1 - m + δ
  have hA : 0 ≤ A := by have : 0 ≤ wm α := by unfold wm; positivity
                        exact mul_nonneg this (by linarith [hm.1])
  have hB : 0 ≤ B := by linarith [hm.2]
  have hs0 : 0 ≤ √s := Real.sqrt_nonneg _
  set Y : ∀ j, (Noise (n j - 1) (p j - 1) 1 → ℝ) → ℝ := fun j ω' =>
    V1 (shell (n j - 1) one1) (Set.range (residCode (code j) m δ)) 0 ω' / ((n j - 1 : ℕ) : ℝ)
  obtain ⟨hcp, hmean, -⟩ := prop_fixedcode_a hres hT
  -- regularity of the residual value
  have hreg : ∀ j, Continuous (Y j) ∧ Integrable (Y j) (gam (n j - 1) (p j - 1) 1) := fun j => by
    have hset := fixedCodes_setting hres j
    have hlip := V1_lipschitz (QL := one1) (QR := one1) (f := 0) hset.hn hset.hp hset.hM hset.ne hset.sub
      hset.hR ⟨0, fun _ _ _ => by simp⟩
    have hc := GaussianComparison.Gauss.gaussian_conc_tail_gaussV (sqrt_nonneg _) hlip.2
    exact ⟨hc.1.div_const _, hc.2.1.div_const _⟩
  have hYnn : ∀ j ω', 0 ≤ Y j ω' := fun j ω' => by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    rw [V1_eq_sInf_range]
    refine Real.sInf_nonneg fun x ⟨i, hx⟩ => ?_
    rw [← hx]
    have := PhiR_shell_one1 (n := n j - 1) (by have := (hsz.pos j).1; omega) (residCode (code j) m δ i)
      (Xc ω' * residCode (code j) m δ i)
    change 0 ≤ PhiR (shell (n j - 1) one1) (fun _ _ => 0) (residCode (code j) m δ i)
      (Xc ω' * residCode (code j) m δ i)
    rw [this]; exact Real.sqrt_nonneg _
  have hL1 : ConvL1 (fun j => gam (n j - 1) (p j - 1) 1) Y (√s) :=
    convL1_of_nonneg _ Y hs0 hYnn (fun j => (hreg j).1.measurable) (fun j => (hreg j).2) hcp
      (by simpa only [Y, integral_div] using hmean)
  -- the bound for each `j`
  have hbound : ∀ j, (∫ ω, V1hat α (code j) ω ∂gam (n j) (p j) 1) / n j ≤
      √(A + B * s) + √B * ∫ ω', |Y j ω' - √s| ∂gam (n j - 1) (p j - 1) 1 := fun j => by
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (by have := hn2 j; omega)
    set G : (Noise (n j - 1) (p j - 1) 1 → ℝ) → ℝ := fun ω' => √(A + B * Y j ω' ^ 2)
    have hGc : Continuous G := (continuous_const.add (continuous_const.mul ((hreg j).1.pow 2))).sqrt
    have hdom : ∀ ω', G ω' ≤ √(A + B * s) + √B * |Y j ω' - √s| := fun ω' => by
      have := sqrt_quad_le (y := Y j ω') hA hB hs0
      rwa [Real.sq_sqrt (sgam_props (by linarith) hγ').1.1.le] at this
    have hint_abs : Integrable (fun ω' => |Y j ω' - √s|) (gam (n j - 1) (p j - 1) 1) :=
      ((hreg j).2.sub (integrable_const _)).abs
    have hGi : Integrable G (gam (n j - 1) (p j - 1) 1) :=
      Integrable.mono' ((integrable_const _).add (hint_abs.const_mul _)) hGc.aestronglyMeasurable
        (ae_of_all _ fun ω' => by rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hdom ω')
    rw [← map_resid (n j) (p j)] at hGi
    have hGi' : Integrable (G ∘ resid) (gam (n j) (p j) 1) :=
      (integrable_map_measure hGc.aestronglyMeasurable measurable_resid.aemeasurable).1 hGi
    rw [← integral_div]
    calc ∫ ω, V1hat α (code j) ω / n j ∂gam (n j) (p j) 1 ≤ ∫ ω, G (resid ω) ∂gam (n j) (p j) 1 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => div_nonneg (V1hat_nonneg (by have := hn2 j; omega)
            _ _) hn0.le) hGi' (ae_of_all _ fun ω => ?_)
          exact V1hat_le (hn2 j) (hp2 j) (code j) (hcode j) hm.2.le hδ.le (fun i' => hres.shell j i')
            (hres.hM j) ω
      _ = ∫ ω', G ω' ∂gam (n j - 1) (p j - 1) 1 := by
          rw [← map_resid (n j) (p j), integral_map measurable_resid.aemeasurable hGc.aestronglyMeasurable]
      _ ≤ ∫ ω', (√(A + B * s) + √B * |Y j ω' - √s|) ∂gam (n j - 1) (p j - 1) 1 := by
          rw [map_resid (n j) (p j)] at hGi
          exact integral_mono hGi ((integrable_const _).add (hint_abs.const_mul _)) hdom
      _ = √(A + B * s) + √B * ∫ ω', |Y j ω' - √s| ∂gam (n j - 1) (p j - 1) 1 := by
          rw [integral_add (integrable_const _) (hint_abs.const_mul _), integral_const, probReal_univ, one_smul,
            integral_const_mul]
  intro ε hε
  have hlim : Tendsto (fun j => √B * ∫ ω', |Y j ω' - √s| ∂gam (n j - 1) (p j - 1) 1) atTop (𝓝 0) := by
    simpa using hL1.const_mul (√B)
  filter_upwards [hlim.eventually (ge_mem_nhds hε)] with j hj
  exact (hbound j).trans (by linarith)

/-! ### `thm:edgeub` -/

/-- **`thm:edgeub`** (upper bound by edge conditioning). For the pure random code and every `γ > 0`,
`limsup E V₁/n ≤ √s_q`. -/
theorem thm_edgeub {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) :
    LimsupLe (fun j => (∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j) / n j) (√(sq α γ)) := by
  intro ε hε
  exact ((tendsto_order.1 (thm_hiersupinf_lim hα hγ hs)).2 _ (lt_add_of_pos_right _ hε)).mono fun j hj => hj.le

end GaussianComparison.Limit
