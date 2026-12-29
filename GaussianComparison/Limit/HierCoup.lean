import GaussianComparison.Limit.HierCoupUp

/-!
# `prop:hiercoupled`: the shared-`X` functional of the coupled code

The leaf integral with general roots `(g⁽⁰⁾, h⁽⁰⁾)` is reduced to `ZC` by rotating the roots to the first axes
(`ZCG_rot`). Its logarithm is Lipschitz in the lengths of the roots (`logZC_lip`), so the average over roots and code
converges to `Fc` (`coup_mean`, `coup_avg`). Together with `PlimC_inf` this gives the proposition.

**Status**: proved, no `sorry`.
-/

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

variable {n p : ℕ}

/-! ### General roots -/

/-- The exponent with general roots. -/
def tG (k κ A0 τ2 B0 β : ℝ) (r x : (Fin p → ℝ) × (Fin n → ℝ)) (u : Mat p 1 × Mat n 1) : ℝ :=
  k * -ip (fun i => √A0 * r.1 i + √τ2 * x.1 i) u.1 -
    κ * (√n * √(∑ i, (√B0 * r.2 i + √(1 - B0) * x.2 i + β * u.2 i 0) ^ 2))

/-- The leaf integral with general roots. -/
def ZCG {M : ℕ} (k κ A0 τ2 B0 β : ℝ) (r : (Fin p → ℝ) × (Fin n → ℝ)) (c : Fin M → Mat p 1 × Mat n 1) : ℝ :=
  ∫ x, exp (⨆ i, tG k κ A0 τ2 B0 β r x (c i)) ∂(gaussPi p).prod (gaussPi n)

lemma measurable_tG (k κ A0 τ2 B0 β : ℝ) :
    Measurable fun q : (((Fin p → ℝ) × (Fin n → ℝ)) × ((Fin p → ℝ) × (Fin n → ℝ))) × (Mat p 1 × Mat n 1) =>
      tG k κ A0 τ2 B0 β q.1.1 q.1.2 q.2 := by
  have h1 : ∀ i, Measurable fun q : (((Fin p → ℝ) × (Fin n → ℝ)) × ((Fin p → ℝ) × (Fin n → ℝ))) × (Mat p 1 × Mat n 1) =>
      q.2.1 i 0 := fun i => (measurable_mat_entry i 0).comp (measurable_fst.comp measurable_snd)
  have h2 : ∀ i, Measurable fun q : (((Fin p → ℝ) × (Fin n → ℝ)) × ((Fin p → ℝ) × (Fin n → ℝ))) × (Mat p 1 × Mat n 1) =>
      q.2.2 i 0 := fun i => (measurable_mat_entry i 0).comp (measurable_snd.comp measurable_snd)
  unfold tG ip
  fun_prop

lemma measurable_supG {M : ℕ} (k κ A0 τ2 B0 β : ℝ) :
    Measurable fun q : (((Fin p → ℝ) × (Fin n → ℝ)) × (Fin M → Mat p 1 × Mat n 1)) × ((Fin p → ℝ) × (Fin n → ℝ)) =>
      exp (⨆ i, tG k κ A0 τ2 B0 β q.1.1 q.2 (q.1.2 i)) := by
  refine (Measurable.iSup fun i => ?_).exp
  have h : Measurable fun q : (((Fin p → ℝ) × (Fin n → ℝ)) × (Fin M → Mat p 1 × Mat n 1)) × ((Fin p → ℝ) × (Fin n → ℝ)) =>
      ((q.1.1, q.2), q.1.2 i) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  have h2 := (measurable_tG k κ A0 τ2 B0 β).comp h
  simp only [Function.comp_def] at h2
  exact h2

lemma measurable_ZCG {M : ℕ} (k κ A0 τ2 B0 β : ℝ) :
    Measurable fun q : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin M → Mat p 1 × Mat n 1) => ZCG k κ A0 τ2 B0 β q.1 q.2 :=
  ((measurable_supG k κ A0 τ2 B0 β).stronglyMeasurable.integral_prod_right'
    (ν := (gaussPi p).prod (gaussPi n))).measurable

lemma sum_orth_sq {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1) (f : Fin n → ℝ) :
    ∑ i, (∑ k, O i k * f k) ^ 2 = ∑ k, f k ^ 2 := by
  have h := sqn_orth hO (Matrix.of fun k _ => f k : Mat n 1)
  rw [sqn_eq, sqn_eq] at h
  simpa [Matrix.mul_apply] using h

/-- Rotation of both roots to the first axis. -/
lemma ZCG_rot {M : ℕ} (hn : 0 < n) (hp : 0 < p) (k κ A0 τ2 B0 β : ℝ) (r : (Fin p → ℝ) × (Fin n → ℝ)) :
    ∃ (O : Matrix (Fin p) (Fin p) ℝ) (O' : Matrix (Fin n) (Fin n) ℝ), Oᵀ * O = 1 ∧ O'ᵀ * O' = 1 ∧
      ∀ c : Fin M → Mat p 1 × Mat n 1, ZCG k κ A0 τ2 B0 β r (fun i => (O * (c i).1, O' * (c i).2)) =
        ZC hn hp k κ (√A0 * nrm r.1 / √p) √τ2 B0 β (nrm r.2 / √n) c := by
  obtain ⟨u, hu, hgu⟩ := exists_unit hp r.1
  obtain ⟨O, hO, hO0⟩ := exists_rot hp (u := fun r => -u r) (by simpa using hu)
  obtain ⟨w, hw, hgw⟩ := exists_unit hn r.2
  obtain ⟨Q, hQ, hQ0⟩ := exists_rot hn (u := w) hw
  have hsp : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hp)).ne'
  have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
  have hO' : (-O)ᵀ * (-O) = 1 := by simpa using hO
  have hQ' : (-Q)ᵀ * (-Q) = 1 := by simpa using hQ
  refine ⟨O, -Q, hO, hQ', fun c => ?_⟩
  have hmp := (mp_orth hO').prod (mp_orth hQ)
  have hm : Measurable fun x : (Fin p → ℝ) × (Fin n → ℝ) =>
      exp (⨆ i, tG k κ A0 τ2 B0 β r x (O * (c i).1, (-Q) * (c i).2)) := by
    have h := (measurable_supG (M := M) (n := n) (p := p) k κ A0 τ2 B0 β).comp
      (measurable_const.prodMk measurable_id : Measurable fun x : (Fin p → ℝ) × (Fin n → ℝ) =>
        ((r, fun i => (O * (c i).1, (-Q) * (c i).2)), x))
    simp only [Function.comp_def] at h
    exact h
  have hch := integral_map (μ := (gaussPi p).prod (gaussPi n)) hmp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hmp.map_eq] at hch
  rw [ZCG, ZC, hch]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  congr 1
  refine iSup_congr fun i => ?_
  have h1 : ip (fun r => ∑ k, O r k * e0 hp k) (O * (c i).1) = (c i).1 ⟨0, hp⟩ 0 := by rw [ip_orth hO, ip_e0]
  have h2 : (fun r => ∑ k, O r k * e0 hp k) = fun r => -u r := by
    funext r; rw [← hO0]; simp [e0, Pi.single_apply]
  rw [h2] at h1
  have h3 := ip_orth hO x.1 (c i).1
  have h4 : -ip (fun s => √A0 * r.1 s + √τ2 * ∑ k, (-O) s k * x.1 k) (O * (c i).1) =
      √A0 * nrm r.1 * ip (fun r => -u r) (O * (c i).1) + √τ2 * ip (fun r => ∑ k, O r k * x.1 k) (O * (c i).1) := by
    simp only [ip]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : ∑ k, (-O) s k * x.1 k = -∑ k, O s k * x.1 k := by simp
    rw [this, hgu s]; ring
  have h5 : ∑ s, (√B0 * r.2 s + √(1 - B0) * ∑ k, Q s k * x.2 k + β * ((-Q) * (c i).2) s 0) ^ 2 =
      ∑ k, (√B0 * (nrm r.2 / √n * √n * e0 hn k) + √(1 - B0) * x.2 k - β * (c i).2 k 0) ^ 2 := by
    rw [← sum_orth_sq hQ fun k => √B0 * (nrm r.2 / √n * √n * e0 hn k) + √(1 - B0) * x.2 k - β * (c i).2 k 0]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    have e1 : ((-Q) * (c i).2) s 0 = -∑ k, Q s k * (c i).2 k 0 := by simp [Matrix.mul_apply]
    have e2 : ∑ k, Q s k * e0 hn k = w s := by rw [← hQ0]; simp [e0, Pi.single_apply]
    rw [e1, hgw s, div_mul_cancel₀ _ hsn, ← e2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  show k * -ip (fun s => √A0 * r.1 s + √τ2 * ∑ k, (-O) s k * x.1 k) (O * (c i).1) - κ * (√n * √(∑ s, (√B0 * r.2 s +
    √(1 - B0) * ∑ k, Q s k * x.2 k + β * ((-Q) * (c i).2) s 0) ^ 2)) = _
  rw [h4, h1, h3, h5, tC, tX, tY]
  field_simp

/-- The law of the coupled code is invariant under rotations. -/
lemma pcode_map_orth {M : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} {O' : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1)
    (hO' : O'ᵀ * O' = 1) :
    MeasurePreserving (fun (c : Fin M → Mat p 1 × Mat n 1) i => (O * (c i).1, O' * (c i).2)) (pcode n p M) (pcode n p M) := by
  have := isProbabilityMeasure_shellUnif p
  have := isProbabilityMeasure_shellUnif n
  have hm : ∀ {K : ℕ} (O : Matrix (Fin K) (Fin K) ℝ), Measurable fun R : Mat K 1 => O * R := fun O => by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_mat_entry k b)
  have h1 : MeasurePreserving (fun R : Mat p 1 => O * R) (shellUnif p) (shellUnif p) := ⟨hm O, shellUnif_map_orth hO⟩
  have h2 : MeasurePreserving (fun R : Mat n 1 => O' * R) (shellUnif n) (shellUnif n) := ⟨hm O', shellUnif_map_orth hO'⟩
  exact measurePreserving_pi _ _ fun _ => h1.prod h2

/-! ### Bounds and Lipschitz dependence -/

lemma ZC_pos {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {k κ : ℝ} (a τ B0 β s : ℝ) (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (c : Fin M → Mat p 1 × Mat n 1) : 0 < ZC hn hp k κ a τ B0 β s c := integral_exp_pos (integrable_ZC hn hp hk hκ c)

/-- `tY` is Lipschitz in the length of the root. -/
lemma tY_lip (hn : 0 < n) {B0 : ℝ} (hB : B0 ≤ 1) (β s s' : ℝ) (y : Fin n → ℝ) (b : Mat n 1) :
    tY hn B0 β s y b ≤ tY hn B0 β s' y b + n * |s - s'| := by
  have hsn2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h1 : √(∑ k, (√B0 * (s * √n * e0 hn k) + √(1 - B0) * y k - β * b k 0) ^ 2) ≤
      √(∑ k, (√B0 * (s' * √n * e0 hn k) + √(1 - B0) * y k - β * b k 0) ^ 2) + √n * |s - s'| := by
    rw [sqrt_sum_eq, sqrt_sum_eq]
    have e : WithLp.toLp 2 (fun k => √B0 * (s * √n * e0 hn k) + √(1 - B0) * y k - β * b k 0) =
        WithLp.toLp 2 (fun k => √B0 * (s' * √n * e0 hn k) + √(1 - B0) * y k - β * b k 0) +
          (√B0 * √n * (s - s')) • WithLp.toLp 2 (e0 hn) := by ext k; simp; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, ← sqrt_sum_eq, sum_e0_sq, Real.sqrt_one, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.2 hB) (by positivity : 0 ≤ √(n : ℝ) * |s - s'|)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n : ℝ))
  unfold tY
  calc _ ≤ _ := h2
    _ = _ := by rw [mul_add, ← mul_assoc √(n : ℝ) √(n : ℝ), hsn2]

lemma logZC_lip {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {k κ τ B0 β a a' s s' : ℝ} (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (hB : B0 ≤ 1) {c : Fin M → Mat p 1 × Mat n 1} (hc : ∀ i, sqn (c i).1 = p) :
    |log (ZC hn hp k κ a τ B0 β s c) - log (ZC hn hp k κ a' τ B0 β s' c)| ≤ p * (k * |a - a'|) + n * (κ * |s - s'|) := by
  have key : ∀ a a' s s' : ℝ, log (ZC hn hp k κ a τ B0 β s c) - log (ZC hn hp k κ a' τ B0 β s' c) ≤
      p * (k * |a - a'|) + n * (κ * |s - s'|) := by
    intro a a' s s'
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
    set D := p * (k * |a - a'|) + n * (κ * |s - s'|) with hD
    have h1 : ZC hn hp k κ a τ B0 β s c ≤ exp D * ZC hn hp k κ a' τ B0 β s' c := by
      rw [ZC, ZC, ← integral_const_mul]
      refine integral_mono (integrable_ZC hn hp hk hκ c) ((integrable_ZC hn hp hk hκ c).const_mul _) fun x => ?_
      show exp _ ≤ exp _ * exp _
      rw [← exp_add]
      refine exp_le_exp.2 (ciSup_le fun i => ?_)
      have h3 := le_ciSup (Set.finite_range fun i => tC hn hp k κ a' τ B0 β s' x (c i)).bddAbove i
      have h4 : (a - a') * √p * (c i).1 ⟨0, hp⟩ 0 ≤ p * |a - a'| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc _ ≤ |a - a'| * √p * √p := mul_le_mul_of_nonneg_left (abs_R0_le hp (hc i)) (by positivity)
          _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hp0.le, mul_comm]
      have h5 : tX hp a τ x.1 (c i).1 = (a - a') * √p * (c i).1 ⟨0, hp⟩ 0 + tX hp a' τ x.1 (c i).1 := by simp only [tX]; ring
      have h6 := mul_le_mul_of_nonneg_left (tY_lip hn hB β s' s x.2 (c i).2) hκ
      rw [abs_sub_comm s' s] at h6
      have h7 := mul_le_mul_of_nonneg_left h4 hk
      refine le_trans ?_ (add_le_add (le_refl D) h3)
      simp only [tC]
      rw [h5, hD]; linarith
    have h2 := Real.log_le_log (ZC_pos hn hp a τ B0 β s hk hκ c) h1
    rw [Real.log_mul (exp_pos _).ne' (ZC_pos hn hp a' τ B0 β s' hk hκ c).ne', Real.log_exp] at h2
    linarith
  have h1 := key a a' s s'; have h2 := key a' a s' s
  rw [abs_sub_comm a' a, abs_sub_comm s' s] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- `log ZC` is of order `p` at unit roots. -/
lemma logZC_bdd {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {k k0 κ a τ B0 β J : ℝ} (hk : 0 ≤ k) (hk0 : k ≤ k0)
    (hκ : 0 < κ) (ha : 0 ≤ a) (hτ : 0 < τ) (hB : B0 ≤ 1) (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (hZ : ∀ h0 : Fin n → ℝ, |log (Zin κ B0 h0) / n + J| ≤ 1 + κ * |nrm h0 / √n - 1|)
    {c : Fin M → Mat p 1 × Mat n 1} (hc : ∀ i, sqn (c i).1 = p ∧ sqn (c i).2 = n) :
    |log (ZC hn hp k κ a τ B0 β 1 c)| ≤ p * Bd k0 a τ + n * (J + 1 + κ * β) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hsp2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have hZp := ZC_pos hn hp a τ B0 β 1 hk hκ.le c
  have hk00 : 0 ≤ k0 := hk.trans hk0
  have hBd : (p : ℝ) * (k0 * a) ≤ p * Bd k0 a τ := by
    refine mul_le_mul_of_nonneg_left ?_ hp0.le
    have := abs_nonneg (hK (k0 * τ)); have := sq_nonneg (k0 * τ); unfold Bd; linarith
  rw [abs_le]; constructor
  · obtain ⟨i⟩ : Nonempty (Fin M) := inferInstance
    set h0 : Fin n → ℝ := fun k => 1 * √n * e0 hn k with hh0
    have hnr : nrm h0 = √n := by
      rw [nrm, hh0]; simp only [mul_pow, one_mul]
      rw [← Finset.mul_sum, sum_e0_sq, mul_one, Real.sqrt_sq (Real.sqrt_nonneg _)]
    have hz := hZ h0
    rw [hnr, div_self (Real.sqrt_pos.2 hn0).ne', sub_self, abs_zero, mul_zero, add_zero] at hz
    have hlz : -(n * (J + 1)) ≤ log (Zin κ B0 h0) := by
      have h1 : -(J + 1) ≤ log (Zin κ B0 h0) / n := by linarith [(abs_le.1 hz).1]
      rw [le_div_iff₀ hn0] at h1; linarith
    have htY : ∀ y, tY hn B0 β 1 y (c i).2 ≤ √n * √(hsq B0 h0 y) + n * β := by
      intro y
      have h1 : √(∑ k, (√B0 * (1 * √n * e0 hn k) + √(1 - B0) * y k - β * (c i).2 k 0) ^ 2) ≤ √(hsq B0 h0 y) + √n * β := by
        rw [hsq, sqrt_sum_eq, sqrt_sum_eq]
        have e : WithLp.toLp 2 (fun k => √B0 * (1 * √n * e0 hn k) + √(1 - B0) * y k - β * (c i).2 k 0) =
            WithLp.toLp 2 (fun k => √B0 * h0 k + √(1 - B0) * y k) + (-β) • WithLp.toLp 2 (fun k => (c i).2 k 0) := by
          ext k; simp [hh0]; ring
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, ← sqrt_sum_eq, ← sqn_eq, (hc i).2, Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ, mul_comm]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n : ℝ))
      unfold tY
      refine h2.trans (le_of_eq ?_)
      rw [mul_add, ← mul_assoc √(n : ℝ) √(n : ℝ), hsn2]
    have hlow : ∀ x : (Fin p → ℝ) × (Fin n → ℝ), (exp (k * a * √p * (c i).1 ⟨0, hp⟩ 0) * exp (k * τ * ip x.1 (c i).1)) *
        (exp (-(κ * (n * β))) * exp (-κ * (√n * √(hsq B0 h0 x.2)))) ≤ exp (⨆ i, tC hn hp k κ a τ B0 β 1 x (c i)) := fun x => by
      rw [← exp_add, ← exp_add, ← exp_add]
      refine exp_le_exp.2 (le_trans ?_ (le_ciSup (Set.finite_range fun i => tC hn hp k κ a τ B0 β 1 x (c i)).bddAbove i))
      have := mul_le_mul_of_nonneg_left (htY x.2) hκ.le
      simp only [tC, tX]; linarith
    have i1 := (integrable_exp_ip (k * τ) (c i).1).const_mul (exp (k * a * √p * (c i).1 ⟨0, hp⟩ 0))
    have i2 := (Zin_integrable (B0 := B0) hκ h0).const_mul (exp (-(κ * (n * β))))
    have h2 := integral_mono (i1.mul_prod i2) (integrable_ZC hn hp hk hκ.le c) hlow
    rw [integral_prod_mul (fun z : Fin p → ℝ => exp (k * a * √p * (c i).1 ⟨0, hp⟩ 0) * exp (k * τ * ip z (c i).1))
      (fun y : Fin n → ℝ => exp (-(κ * (n * β))) * exp (-κ * (√n * √(hsq B0 h0 y)))), integral_const_mul, integral_const_mul] at h2
    have h3 : exp (-(p * (k0 * a))) ≤ exp (k * a * √p * (c i).1 ⟨0, hp⟩ 0) := by
      refine exp_le_exp.2 ?_
      have h4 := (abs_le.1 (abs_R0_le hp (hc i).1)).1
      have h5 : k * a * √p * (-√p) ≤ k * a * √p * (c i).1 ⟨0, hp⟩ 0 := mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : k * a * √p * (-√p) = -(p * (k * a)) := by linear_combination (-(k * a)) * hsp2
      have h7 : (p : ℝ) * (k * a) ≤ p * (k0 * a) := by gcongr
      linarith
    have h4 : exp (-(p * (k0 * a))) ≤ exp (k * a * √p * (c i).1 ⟨0, hp⟩ 0) * ∫ z, exp (k * τ * ip z (c i).1) ∂gaussPi p :=
      h3.trans (le_mul_of_one_le_right (exp_pos _).le (integral_exp_ip _ _))
    have hzp := Zin_pos B0 hκ h0
    have h5 : exp (-(n * (J + 1))) ≤ Zin κ B0 h0 := by rw [← Real.le_log_iff_exp_le hzp]; exact hlz
    have h6 : exp (-(p * (k0 * a))) * (exp (-(κ * (n * β))) * exp (-(n * (J + 1)))) ≤ ZC hn hp k κ a τ B0 β 1 c :=
      (mul_le_mul h4 (mul_le_mul_of_nonneg_left h5 (exp_pos _).le) (by positivity) ((exp_pos _).le.trans h4)).trans h2
    rw [← exp_add, ← exp_add, ← Real.le_log_iff_exp_le hZp] at h6
    linarith
  · have h1 : ZC hn hp k κ a τ B0 β 1 c ≤ Ztl hp k a τ fun i => (c i).1 := by
      have h2 := integral_mono (integrable_ZC (a := a) (τ := τ) (B0 := B0) (β := β) (s := 1) hn hp hk hκ.le c)
        ((integrable_Ztl hp k a τ fun i => (c i).1).comp_fst (gaussPi n)) fun x => exp_le_exp.2 (supC_le hn hp hk hκ.le c x)
      rw [integral_fun_fst (fun z => exp (k * ⨆ i, tX hp a τ z (c i).1))] at h2
      simpa [ZC, Ztl] using h2
    have h2 := Real.log_le_log hZp h1
    have h3 := (abs_le.1 (logZ_bdd hp hk hk0 ha hτ fun i => (hc i).1)).2
    have h4 : 0 ≤ n * (J + 1 + κ * β) := by positivity
    linarith

/-! ### The averages -/

lemma mean_of_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ψ : Ω → ℝ} (hΨ : Measurable Ψ)
    {B J e : ℝ} (hB : 0 ≤ B) (hΨb : ∀ᵐ c ∂P, |Ψ c| ≤ B) (h1 : P.real {c | Ψ c < J - e} ≤ e) (h2 : P.real {c | J + e < Ψ c} ≤ e) :
    |∫ c, Ψ c ∂P - J| ≤ e + (B + |J|) * (2 * e) := by
  have hΨi : Integrable Ψ P := Integrable.of_bound hΨ.aestronglyMeasurable B hΨb
  set S : Set Ω := {c | Ψ c < J - e} ∪ {c | J + e < Ψ c} with hS
  have hSm : MeasurableSet S := (measurableSet_lt hΨ measurable_const).union (measurableSet_lt measurable_const hΨ)
  have hSP : P.real S ≤ 2 * e := (measureReal_union_le _ _).trans (by linarith)
  have h3 : (∫ c, Ψ c ∂P) - J = ∫ c, (Ψ c - J) ∂P := by
    rw [integral_sub hΨi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [h3]
  have h4 : ∀ᵐ c ∂P, |Ψ c - J| ≤ e + S.indicator (fun _ => B + |J|) c := by
    filter_upwards [hΨb] with c hc
    by_cases hcS : c ∈ S
    · rw [Set.indicator_of_mem hcS]
      have he : 0 ≤ e := measureReal_nonneg.trans h1
      have := abs_sub (Ψ c) J; linarith
    · rw [Set.indicator_of_notMem hcS, add_zero]
      rw [hS, Set.mem_union, not_or] at hcS
      have a1 : J - e ≤ Ψ c := not_lt.1 hcS.1
      have a2 : Ψ c ≤ J + e := not_lt.1 hcS.2
      rw [abs_le]; constructor <;> linarith
  calc |∫ c, (Ψ c - J) ∂P| ≤ ∫ c, |Ψ c - J| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ c, (e + S.indicator (fun _ => B + |J|) c) ∂P :=
        integral_mono_ae (hΨi.sub (integrable_const _)).abs
          ((integrable_const _).add ((integrable_const _).indicator hSm)) h4
    _ = e + (B + |J|) * P.real S := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hSm), integral_const, probReal_univ,
          one_smul, integral_indicator_const _ hSm, smul_eq_mul, mul_comm]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hSP (by positivity))

lemma ae_pcode_shell {M : ℕ} (hn : 0 < n) (hp : 0 < p) : ∀ᵐ c ∂pcode n p M, ∀ i, sqn (c i).1 = p ∧ sqn (c i).2 = n := by
  have := isProbabilityMeasure_shellUnif p
  have := isProbabilityMeasure_shellUnif n
  rw [ae_all_iff]
  have hshell : ∀ᵐ u ∂(shellUnif p).prod (shellUnif n), sqn u.1 = p ∧ sqn u.2 = n := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sqn_shellUnif hp),
      Measure.quasiMeasurePreserving_snd.ae (ae_sqn_shellUnif hn)] with u h1 h2 using ⟨h1, h2⟩
  exact fun i => (measurePreserving_eval (fun _ : Fin M => (shellUnif p).prod (shellUnif n)) i).quasiMeasurePreserving.ae hshell

set_option maxHeartbeats 1600000 in
/-- The code average at unit roots, with a uniform bound. -/
lemma coup_mean {α γ κ a τ B0 β : ℝ} {n p : ℕ → ℕ} (hs : Sizes α n p) (hα : 0 < α) (hγ : 0 < γ)
    (hκ : 0 < κ) (ha : 0 ≤ a) (hτ : 0 < τ) (hB0 : 0 ≤ B0) (hB : B0 < 1) (hβ : 0 ≤ β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε > 0, ∀ᶠ j in atTop, ∀ (hn : 0 < n j) (hp : 0 < p j),
      (∀ c : Fin (Mcode γ (p j)) → Mat (p j) 1 × Mat (n j) 1, (∀ i, sqn (c i).1 = p j ∧ sqn (c i).2 = n j) →
        |log (ZC hn hp (κ * √((n j : ℝ) / p j)) κ a τ B0 β 1 c)| ≤ p j * K) ∧
      |(∫ c, log (ZC hn hp (κ * √((n j : ℝ) / p j)) κ a τ B0 β 1 c) ∂pcode (n j) (p j) (Mcode γ (p j))) / p j -
        Fc α γ a τ κ β B0| ≤ ε := by
  have hnt := sizes_n hα hs
  set k0 := κ * √(α + 1) with hk0
  have hk00 : 0 ≤ k0 := by positivity
  set J := κ * Jin B0 κ with hJ
  have hJ0 : 0 ≤ J := mul_nonneg hκ.le (Jin_nonneg hB hκ)
  set K := Bd k0 a τ + (α + 1) * (J + 1 + κ * β) with hKd
  have hBd : 0 ≤ Bd k0 a τ := by
    have := abs_nonneg (hK (k0 * τ)); unfold Bd; positivity
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun ε hε => ?_⟩
  set F := Fc α γ a τ κ β B0 with hF
  obtain ⟨e, he0, he⟩ : ∃ e > 0, e + (K + |F|) * (2 * e) ≤ ε := by
    refine ⟨ε / (1 + 2 * (K + |F|)), by positivity, le_of_eq ?_⟩
    have : 0 < 1 + 2 * (K + |F|) := by positivity
    field_simp
  filter_upwards [coup_lower (a := a) (τ := τ) (B0 := B0) (β := β) hs hα hγ hκ ha hτ hB0 hB hβ he0,
    coup_upper (a := a) (τ := τ) (B0 := B0) (β := β) hs hα hγ hκ ha hτ hB0 hB hβ he0,
    hnt.eventually (logZin_dev (κ := κ) (B0 := B0) ⟨hB0, hB.le⟩ hκ one_pos),
    hs.ratio.eventually_lt_const (show α < α + 1 by linarith)] with j h1 h2 h3 h4 hn hp
  have h1 := h1 hn hp
  have h2 := h2 hn hp
  have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp
  have := isProb_pcode (n j) (p j) (Mcode γ (p j))
  have : Nonempty (Fin (Mcode γ (p j))) := ⟨⟨0, Mcode_pos γ (p j)⟩⟩
  have hkk : κ * √((n j : ℝ) / p j) ≤ k0 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4.le) hκ.le
  have hbd : ∀ c : Fin (Mcode γ (p j)) → Mat (p j) 1 × Mat (n j) 1, (∀ i, sqn (c i).1 = p j ∧ sqn (c i).2 = n j) →
        |log (ZC hn hp (κ * √((n j : ℝ) / p j)) κ a τ B0 β 1 c)| ≤ p j * K := by
    intro c hc
    have h5 := logZC_bdd (J := J) hn hp (by positivity) hkk hκ ha hτ hB.le hβ hJ0 h3 hc
    refine h5.trans ?_
    have h6 : (n j : ℝ) ≤ p j * (α + 1) := by rw [div_lt_iff₀ hp0] at h4; linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ J + 1 + κ * β)
    rw [hKd]; linarith
  refine ⟨hbd, ?_⟩
  rw [← integral_div]
  have hZm := measurable_ZC (M := Mcode γ (p j)) hn hp (κ * √((n j : ℝ) / p j)) κ a τ B0 β 1
  refine (mean_of_tails (hZm.log.div_const _) hK0 ?_ ?_ ?_).trans he
  · filter_upwards [ae_pcode_shell hn hp] with c hc
    rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0, mul_comm K]
    exact hbd c hc
  · refine (measureReal_mono fun c hc => ?_).trans h1
    have hc' : log (ZC hn hp (κ * √((n j : ℝ) / p j)) κ a τ B0 β 1 c) / p j < F - e := hc
    rw [div_lt_iff₀ hp0, Real.log_lt_iff_lt_exp (ZC_pos hn hp a τ B0 β 1 (by positivity) hκ.le c), mul_comm (F - e)] at hc'
    exact hc'
  · refine (measureReal_mono fun c hc => ?_).trans h2
    have hc' : F + e < log (ZC hn hp (κ * √((n j : ℝ) / p j)) κ a τ B0 β 1 c) / p j := hc
    rw [lt_div_iff₀ hp0, Real.lt_log_iff_exp_lt (ZC_pos hn hp a τ B0 β 1 (by positivity) hκ.le c), mul_comm (F + e)] at hc'
    exact hc'

/-- The deviation of the lengths of the roots. -/
def rdev (r : (Fin p → ℝ) × (Fin n → ℝ)) (b1 b2 : ℝ) : ℝ := b1 * |nrm r.1 / √p - 1| + b2 * |nrm r.2 / √n - 1|

set_option maxHeartbeats 1600000 in
lemma logZCG_dev {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {k κ A0 τ2 B0 β K : ℝ} (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (hB : B0 ≤ 1)
    (hK : ∀ c : Fin M → Mat p 1 × Mat n 1, (∀ i, sqn (c i).1 = p ∧ sqn (c i).2 = n) →
      |log (ZC hn hp k κ √A0 √τ2 B0 β 1 c)| ≤ p * K) (r : (Fin p → ℝ) × (Fin n → ℝ)) :
    (∀ c : Fin M → Mat p 1 × Mat n 1, (∀ i, sqn (c i).1 = p ∧ sqn (c i).2 = n) →
      |log (ZCG k κ A0 τ2 B0 β r c)| ≤ p * K + rdev r (p * (k * √A0)) (n * κ)) ∧
    |∫ c, log (ZCG k κ A0 τ2 B0 β r c) ∂pcode n p M - ∫ c, log (ZC hn hp k κ √A0 √τ2 B0 β 1 c) ∂pcode n p M| ≤
      rdev r (p * (k * √A0)) (n * κ) := by
  have := isProb_pcode n p M
  obtain ⟨O, O', hO, hO', h⟩ := ZCG_rot (M := M) hn hp k κ A0 τ2 B0 β r
  have hO2 : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  have hO2' : O' * O'ᵀ = 1 := mul_eq_one_comm.1 hO'
  have hd : ∀ c : Fin M → Mat p 1 × Mat n 1, (∀ i, sqn (c i).1 = p ∧ sqn (c i).2 = n) →
      |log (ZC hn hp k κ (√A0 * nrm r.1 / √p) √τ2 B0 β (nrm r.2 / √n) c) - log (ZC hn hp k κ √A0 √τ2 B0 β 1 c)| ≤
        rdev r (p * (k * √A0)) (n * κ) := fun c hc => by
    refine (logZC_lip hn hp hk hκ hB fun i => (hc i).1).trans (le_of_eq ?_)
    rw [show √A0 * nrm r.1 / √p - √A0 = √A0 * (nrm r.1 / √p - 1) by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), rdev]
    ring
  constructor
  · intro c hc
    have h1 := h fun i => (Oᵀ * (c i).1, O'ᵀ * (c i).2)
    simp only [← Matrix.mul_assoc, hO2, hO2', Matrix.one_mul] at h1
    have hc' : ∀ i, sqn (Oᵀ * (c i).1) = p ∧ sqn (O'ᵀ * (c i).2) = n := fun i =>
      ⟨by rw [sqn_orth (by rw [transpose_transpose]; exact hO2), (hc i).1],
        by rw [sqn_orth (by rw [transpose_transpose]; exact hO2'), (hc i).2]⟩
    have h1' : ZCG k κ A0 τ2 B0 β r c = _ := h1
    rw [h1']
    have h2 := hd (fun i => (Oᵀ * (c i).1, O'ᵀ * (c i).2)) hc'
    have h3 := hK (fun i => (Oᵀ * (c i).1, O'ᵀ * (c i).2)) hc'
    have h4 := abs_sub_abs_le_abs_sub (log (ZC hn hp k κ (√A0 * nrm r.1 / √p) √τ2 B0 β (nrm r.2 / √n)
      fun i => (Oᵀ * (c i).1, O'ᵀ * (c i).2))) (log (ZC hn hp k κ √A0 √τ2 B0 β 1 fun i => (Oᵀ * (c i).1, O'ᵀ * (c i).2)))
    linarith
  · have hmp := pcode_map_orth (M := M) hO hO'
    have hm : Measurable fun c : Fin M → Mat p 1 × Mat n 1 => log (ZCG k κ A0 τ2 B0 β r c) :=
      ((measurable_ZCG k κ A0 τ2 B0 β).comp (measurable_const.prodMk measurable_id)).log
    have h1 : ∫ c, log (ZCG k κ A0 τ2 B0 β r c) ∂pcode n p M =
        ∫ c, log (ZC hn hp k κ (√A0 * nrm r.1 / √p) √τ2 B0 β (nrm r.2 / √n) c) ∂pcode n p M := by
      conv_lhs => rw [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
      simp_rw [h]
    have i1 : Integrable (fun c => log (ZC hn hp k κ √A0 √τ2 B0 β 1 c)) (pcode n p M) :=
      Integrable.of_bound (measurable_ZC hn hp k κ _ _ B0 β 1).log.aestronglyMeasurable (p * K)
        ((ae_pcode_shell hn hp).mono fun c hc => hK c hc)
    have i2 : Integrable (fun c => log (ZC hn hp k κ (√A0 * nrm r.1 / √p) √τ2 B0 β (nrm r.2 / √n) c)) (pcode n p M) :=
      Integrable.of_bound (measurable_ZC hn hp k κ _ _ B0 β _).log.aestronglyMeasurable (p * K + rdev r (p * (k * √A0)) (n * κ))
        ((ae_pcode_shell hn hp).mono fun c hc => by
          have h2 := hd c hc
          have h3 := hK c hc
          have h4 := abs_sub_abs_le_abs_sub (log (ZC hn hp k κ (√A0 * nrm r.1 / √p) √τ2 B0 β (nrm r.2 / √n) c))
            (log (ZC hn hp k κ √A0 √τ2 B0 β 1 c))
          rw [Real.norm_eq_abs]; linarith)
    rw [h1, ← integral_sub i2 i1]
    have h2 : ∀ᵐ c ∂pcode n p M, ‖log (ZC hn hp k κ (√A0 * nrm r.1 / √p) √τ2 B0 β (nrm r.2 / √n) c) -
        log (ZC hn hp k κ √A0 √τ2 B0 β 1 c)‖ ≤ rdev r (p * (k * √A0)) (n * κ) := by
      filter_upwards [ae_pcode_shell hn hp] with c hc
      exact hd c hc
    have h3 := norm_integral_le_of_norm_le_const h2
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h3

set_option maxHeartbeats 1600000 in
/-- The average over the roots and the code. -/
lemma coup_avg {α γ κ A0 τ2 B0 β : ℝ} {n p : ℕ → ℕ} (hs : Sizes α n p) (hα : 0 < α) (hγ : 0 < γ)
    (hκ : 0 < κ) (hτ : 0 < τ2) (hB0 : 0 ≤ B0) (hB : B0 < 1) (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, Integrable (fun q : ((Fin (p j) → ℝ) × (Fin (n j) → ℝ)) × (Fin (Mcode γ (p j)) → Mat (p j) 1 × Mat (n j) 1) =>
        log (ZCG (κ * √((n j : ℝ) / p j)) κ A0 τ2 B0 β q.1 q.2))
        (((gaussPi (p j)).prod (gaussPi (n j))).prod (pcode (n j) (p j) (Mcode γ (p j)))) ∧
      |(∫ r, (∫ c, log (ZCG (κ * √((n j : ℝ) / p j)) κ A0 τ2 B0 β r c) ∂pcode (n j) (p j) (Mcode γ (p j)))
        ∂(gaussPi (p j)).prod (gaussPi (n j))) / p j - Fc α γ √A0 √τ2 κ β B0| ≤ ε := by
  have hnt := sizes_n hα hs
  obtain ⟨K, hK0, hK⟩ := coup_mean (γ := γ) (a := √A0) (τ := √τ2) (B0 := B0) (β := β) hs hα hγ hκ (Real.sqrt_nonneg _)
    (Real.sqrt_pos.2 hτ) hB0 hB hβ
  set b1 := κ * √(α + 1) * √A0 with hb1
  set b2 := (α + 1) * κ with hb2
  have hb10 : 0 ≤ b1 := by positivity
  have hb20 : 0 ≤ b2 := by positivity
  filter_upwards [hK (ε / 3) (by positivity), hs.tend.eventually (nrm_dev (ε := ε / 3 / (b1 + 1)) (by positivity)),
    hnt.eventually (nrm_dev (ε := ε / 3 / (b2 + 1)) (by positivity)),
    hs.ratio.eventually_lt_const (show α < α + 1 by linarith)] with j h1 h2 h3 h4
  have hn := (hs.pos j).1
  have hp := (hs.pos j).2
  obtain ⟨h1, h1'⟩ := h1 hn hp
  generalize n j = m at *
  generalize p j = P at *
  have hP0 : (0 : ℝ) < P := Nat.cast_pos.2 hp
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hn
  have := isProb_pcode m P (Mcode γ P)
  have : Nonempty (Fin (Mcode γ P)) := ⟨⟨0, Mcode_pos γ P⟩⟩
  set k := κ * √((m : ℝ) / P) with hk
  have hk0 : 0 ≤ k := by positivity
  have hdev := logZCG_dev (M := Mcode γ P) (A0 := A0) (τ2 := τ2) (B0 := B0) (β := β) hn hp hk0 hκ.le hB.le h1
  set R := (gaussPi P).prod (gaussPi m) with hR
  have i1 : Integrable (fun r : (Fin P → ℝ) × (Fin m → ℝ) => |nrm r.1 / √P - 1|) R := h2.1.comp_fst (gaussPi m)
  have i2 : Integrable (fun r : (Fin P → ℝ) × (Fin m → ℝ) => |nrm r.2 / √m - 1|) R := h3.1.comp_snd (gaussPi P)
  have i3 : ∀ c1 c2 : ℝ, Integrable (fun r : (Fin P → ℝ) × (Fin m → ℝ) => rdev r c1 c2) R := fun c1 c2 =>
    (i1.const_mul c1).add (i2.const_mul c2)
  have hmeas := (measurable_ZCG (n := m) (p := P) (M := Mcode γ P) k κ A0 τ2 B0 β).log
  have hint : Integrable (fun q : ((Fin P → ℝ) × (Fin m → ℝ)) × (Fin (Mcode γ P) → Mat P 1 × Mat m 1) =>
      log (ZCG k κ A0 τ2 B0 β q.1 q.2)) (R.prod (pcode m P (Mcode γ P))) := by
    refine (((integrable_const (P * K)).add (i3 (P * (k * √A0)) (m * κ))).comp_fst (pcode m P (Mcode γ P))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_pcode_shell (M := Mcode γ P) hn hp)] with q hq
    exact (hdev q.1).1 q.2 hq
  refine ⟨hint, ?_⟩
  set I := ∫ c, log (ZC hn hp k κ √A0 √τ2 B0 β 1 c) ∂pcode m P (Mcode γ P) with hI
  have hint2 : Integrable (fun r => ∫ c, log (ZCG k κ A0 τ2 B0 β r c) ∂pcode m P (Mcode γ P)) R := hint.integral_prod_left
  have h5 : |∫ r, (∫ c, log (ZCG k κ A0 τ2 B0 β r c) ∂pcode m P (Mcode γ P)) ∂R - I| ≤
      P * (k * √A0) * (ε / 3 / (b1 + 1)) + m * κ * (ε / 3 / (b2 + 1)) := by
    have e : ∫ r, (∫ c, log (ZCG k κ A0 τ2 B0 β r c) ∂pcode m P (Mcode γ P)) ∂R - I =
        ∫ r, ((∫ c, log (ZCG k κ A0 τ2 B0 β r c) ∂pcode m P (Mcode γ P)) - I) ∂R := by
      rw [integral_sub hint2 (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e]
    refine (norm_integral_le_of_norm_le (i3 (P * (k * √A0)) (m * κ)) (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact (hdev r).2)).trans ?_
    have e2 : ∫ r, rdev r (P * (k * √A0)) (m * κ) ∂R = P * (k * √A0) * ∫ r, |nrm r / √P - 1| ∂gaussPi P +
        m * κ * ∫ r, |nrm r / √m - 1| ∂gaussPi m := by
      unfold rdev
      rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
        integral_fun_fst (fun r : Fin P → ℝ => |nrm r / √P - 1|), integral_fun_snd (fun r : Fin m → ℝ => |nrm r / √m - 1|)]
      simp
    rw [e2]
    exact add_le_add (mul_le_mul_of_nonneg_left h2.2 (by positivity)) (mul_le_mul_of_nonneg_left h3.2 (by positivity))
  have h6 : (m : ℝ) ≤ P * (α + 1) := by rw [div_lt_iff₀ hP0] at h4; linarith
  have hkk : k * √A0 ≤ b1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4.le) hκ.le) (Real.sqrt_nonneg _)
  have h7 : P * (k * √A0) * (ε / 3 / (b1 + 1)) ≤ P * (ε / 3) := by
    have : k * √A0 * (ε / 3 / (b1 + 1)) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    calc _ = P * (k * √A0 * (ε / 3 / (b1 + 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hP0.le
  have h8 : m * κ * (ε / 3 / (b2 + 1)) ≤ P * (ε / 3) := by
    have h9 : m * κ ≤ P * b2 := by rw [hb2]; have := mul_le_mul_of_nonneg_right h6 hκ.le; linarith
    have : b2 * (ε / 3 / (b2 + 1)) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    calc _ ≤ P * b2 * (ε / 3 / (b2 + 1)) := mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = P * (b2 * (ε / 3 / (b2 + 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hP0.le
  set A := ∫ r, (∫ c, log (ZCG k κ A0 τ2 B0 β r c) ∂pcode m P (Mcode γ P)) ∂R with hA
  have h10 : |A / P - I / P| ≤ 2 * (ε / 3) := by
    rw [← sub_div, abs_div, abs_of_pos hP0, div_le_iff₀ hP0]; linarith
  have := abs_sub_le (A / P) (I / P) (Fc α γ √A0 √τ2 κ β B0)
  linarith

/-! ### Assembly -/

set_option maxHeartbeats 1600000 in
lemma Trec_coup {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) {A0 τ2 B0 κ β : ℝ} (hκ : 0 < κ) (c : Fin M → Mat p 1 × Mat n 1) (ξ : HPath n p 1) :
    Trec (two 0 κ) (leafV0 (shell n one1) (fun i => (c i).1) (fun L i => frob L (β • (c i).2)) (two A0 (A0 + τ2)) (two B0 1)) 1 ξ =
      -κ⁻¹ * log (ZCG (κ * √((n : ℝ) / p)) κ A0 τ2 B0 β (ghOf (ξ 0)) c) := by
  set k := κ * √((n : ℝ) / p) with hk
  have hexp : ∀ ζ : DNoise n p → ℝ,
      exp (-κ * leafV0 (shell n one1) (fun i => (c i).1) (fun L i => frob L (β • (c i).2)) (two A0 (A0 + τ2)) (two B0 1)
        (Function.update ξ 1 ζ)) = exp (⨆ i, tG k κ A0 τ2 B0 β (ghOf (ξ 0)) (ghOf ζ) (c i)) := fun ζ => by
    have h1 : ∀ R : Mat p 1, frob (gPath (two A0 (A0 + τ2)) (Function.update ξ 1 ζ)) R =
        ip (fun r => √A0 * (ghOf (ξ 0)).1 r + √τ2 * (ghOf ζ).1 r) R := fun R => by
      simp only [frob, ip, Fin.sum_univ_one, gPath_two, Function.update_self, add_sub_cancel_left, ghOf,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have h2 : hPath (two B0 1) (Function.update ξ 1 ζ) =
        Matrix.of fun k _ => √B0 * (ghOf (ξ 0)).2 k + √(1 - B0) * (ghOf ζ).2 k := by
      ext i j; fin_cases j
      simp only [Fin.zero_eta, hPath_two, Function.update_self, ghOf, Matrix.of_apply,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    set H : Mat n 1 := Matrix.of fun k _ => √B0 * (ghOf (ξ 0)).2 k + √(1 - B0) * (ghOf ζ).2 k with hH
    set G := gPath (two A0 (A0 + τ2)) (Function.update ξ 1 ζ) with hG
    have hrange : (supSet (shell n one1) fun (L : Mat n 1) i => √((n : ℝ) / p) * frob G (c i).1 + frob H L + frob L (β • (c i).2)) ''
        Set.univ = Set.range fun i => √((n : ℝ) / p) * frob G (c i).1 + √(n * sqn (H + β • (c i).2)) := by
      rw [Set.image_univ]
      refine congrArg _ (funext fun i => ?_)
      have h3 := innerVal_shell hn (H + β • (c i).2) (√((n : ℝ) / p) * frob G (c i).1)
      rw [← h3, supSet]
      refine congrArg sSup (Set.image_congr fun L _ => ?_)
      rw [frob_comm L]
      simp only [frob, Matrix.add_apply, Matrix.smul_apply, add_mul, Finset.sum_add_distrib]
      ring
    rw [leafV0, h2, mmSet, hrange]
    congr 1
    have hterm : ∀ i, tG k κ A0 τ2 B0 β (ghOf (ξ 0)) (ghOf ζ) (c i) =
        -κ * (√((n : ℝ) / p) * frob G (c i).1 + √(n * sqn (H + β • (c i).2))) := fun i => by
      rw [tG, h1, sqn_eq, Real.sqrt_mul (Nat.cast_nonneg n)]
      simp only [hH, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hk]
      ring
    simp_rw [hterm]
    exact Real.mul_iInf_of_nonpos (by linarith) _
  have hT : Trec (two 0 κ) (leafV0 (shell n one1) (fun i => (c i).1) (fun L i => frob L (β • (c i).2)) (two A0 (A0 + τ2)) (two B0 1)) 1 ξ =
      -κ⁻¹ * log (∫ ζ, exp (-κ * leafV0 (shell n one1) (fun i => (c i).1) (fun L i => frob L (β • (c i).2)) (two A0 (A0 + τ2)) (two B0 1)
        (Function.update ξ 1 ζ)) ∂dGauss n p) := by
    simp only [Trec, Nat.sub_zero, two, one_ne_zero, ↓reduceIte]
    rfl
  rw [hT]
  simp_rw [hexp]
  rw [ZCG, ← (mp_ghOf n p).map_eq, integral_map (mp_ghOf n p).measurable.aemeasurable]
  refine Measurable.aestronglyMeasurable ?_
  have h := (measurable_supG (M := M) (n := n) (p := p) k κ A0 τ2 B0 β).comp
      (measurable_const.prodMk measurable_id : Measurable fun x : (Fin p → ℝ) × (Fin n → ℝ) => ((ghOf (ξ 0), c), x))
  simp only [Function.comp_def] at h
  exact h

lemma mp_split {M : ℕ} (β : ℝ) :
    MeasurePreserving (fun c : Fin M → Mat p 1 × Mat n 1 => ((fun i => (c i).1, fun i => β • (c i).2) :
      (Fin M → Mat p 1) × (Fin M → Mat n 1))) (pcode n p M)
      ((codeMeas p M).prod (Measure.pi fun _ : Fin M => (shellUnif n).map fun b => β • b)) := by
  have := isProbabilityMeasure_shellUnif p
  have := isProbabilityMeasure_shellUnif n
  have hsm : Measurable fun b : Mat n 1 => β • b := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Matrix.smul_apply]
    exact (measurable_mat_entry a b).const_smul β
  have h2 : MeasurePreserving (fun b : Mat n 1 => β • b) (shellUnif n) ((shellUnif n).map fun b => β • b) := ⟨hsm, rfl⟩
  have h3 := measurePreserving_arrowProdEquivProdArrow (Mat p 1) (Mat n 1) (Fin M) (fun _ => shellUnif p) (fun _ => shellUnif n)
  have h4 : MeasurePreserving (fun (b : Fin M → Mat n 1) i => β • b i) (Measure.pi fun _ : Fin M => shellUnif n)
      (Measure.pi fun _ : Fin M => (shellUnif n).map fun b => β • b) := measurePreserving_pi _ _ fun _ => h2
  exact ((MeasurePreserving.id (codeMeas p M)).prod h4).comp h3

/-- `𝒫^sh_1` of a fixed coupled code. -/
lemma Psh_coup {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {A0 τ2 B0 κ β : ℝ} (hκ : 0 < κ) (c : Fin M → Mat p 1 × Mat n 1) :
    Psh (n := n) (p := p) 1 (shell n one1) (fun i => (c i).1) (fun L i => frob L (β • (c i).2)) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ) =
      -κ⁻¹ * (∫ r, log (ZCG (κ * √((n : ℝ) / p)) κ A0 τ2 B0 β r c) ∂(gaussPi p).prod (gaussPi n)) + n / 2 * (κ * (A0 + τ2 - A0 * B0)) := by
  have hs : (∑ l ∈ Icc 1 1, two 0 κ l * (two A0 (A0 + τ2) l * two B0 1 l - two A0 (A0 + τ2) (l - 1) * two B0 1 (l - 1))) =
      κ * (A0 + τ2 - A0 * B0) := by simp [two]
  rw [Psh, hs, PshT0]
  congr 1
  simp_rw [Trec_coup hn hκ c]
  rw [integral_const_mul]
  congr 1
  have hm : Measurable fun r : (Fin p → ℝ) × (Fin n → ℝ) => log (ZCG (κ * √((n : ℝ) / p)) κ A0 τ2 B0 β r c) :=
    ((measurable_ZCG _ κ A0 τ2 B0 β).comp (measurable_id.prodMk measurable_const)).log
  have h1 := integral_map (μ := pathGauss n p 1) (mp_ghOf_root n p).measurable.aemeasurable hm.aestronglyMeasurable
  rw [(mp_ghOf_root n p).map_eq] at h1
  rw [← h1]

lemma measurable_Psh_coup {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {A0 τ2 B0 κ : ℝ} (hκ : 0 < κ) :
    Measurable fun cb : (Fin M → Mat p 1) × (Fin M → Mat n 1) =>
      Psh (n := n) (p := p) 1 (shell n one1) cb.1 (fun L i => frob L (cb.2 i)) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ) := by
  have h : (fun cb : (Fin M → Mat p 1) × (Fin M → Mat n 1) =>
      Psh (n := n) (p := p) 1 (shell n one1) cb.1 (fun L i => frob L (cb.2 i)) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ)) =
      fun cb => -κ⁻¹ * (∫ r, log (ZCG (κ * √((n : ℝ) / p)) κ A0 τ2 B0 1 r fun i => (cb.1 i, cb.2 i)) ∂(gaussPi p).prod (gaussPi n)) +
        n / 2 * (κ * (A0 + τ2 - A0 * B0)) := funext fun cb => by
    have h1 := Psh_coup (A0 := A0) (τ2 := τ2) (B0 := B0) (β := 1) hn hp hκ fun i => (cb.1 i, cb.2 i)
    simp only [one_smul] at h1
    exact h1
  rw [h]
  have h2 : Measurable fun q : ((Fin M → Mat p 1) × (Fin M → Mat n 1)) × ((Fin p → ℝ) × (Fin n → ℝ)) =>
      ((q.2, fun i => (q.1.1 i, q.1.2 i)) : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin M → Mat p 1 × Mat n 1)) :=
    measurable_snd.prodMk (measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
  have h3 := ((measurable_ZCG (M := M) (n := n) (p := p) (κ * √((n : ℝ) / p)) κ A0 τ2 B0 1).comp h2).log
  exact ((h3.stronglyMeasurable.integral_prod_right' (ν := (gaussPi p).prod (gaussPi n))).measurable.const_mul _).add_const _

lemma integral_split {M : ℕ} (β : ℝ) {G : (Fin M → Mat p 1) × (Fin M → Mat n 1) → ℝ} (hG : Measurable G) :
    ∫ cb, G cb ∂(codeMeas p M).prod (Measure.pi fun _ : Fin M => (shellUnif n).map fun b => β • b) =
      ∫ c, G (fun i => (c i).1, fun i => β • (c i).2) ∂pcode n p M := by
  have h := mp_split (n := n) (p := p) (M := M) β
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hG.aestronglyMeasurable]

lemma PshCoupled_zero (hn : 0 < n) (hp : 0 < p) {γ A0 τ2 B0 κ : ℝ} (hκ : 0 < κ) :
    PshCoupled γ 0 n p A0 τ2 B0 κ = PshPure γ n p A0 τ2 B0 κ := by
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0, Mcode_pos γ p⟩⟩
  have := isProbabilityMeasure_shellUnif n
  have := isProbabilityMeasure_shellUnif p
  have hsm : Measurable fun b : Mat n 1 => (0 : ℝ) • b := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Matrix.smul_apply]
    exact (measurable_mat_entry a b).const_smul (0 : ℝ)
  have hm := measurable_Psh_coup (n := n) (p := p) (M := Mcode γ p) hn hp hκ (A0 := A0) (τ2 := τ2) (B0 := B0)
  have h1 := integral_split (n := n) (p := p) (M := Mcode γ p) 0 hm
  have hm2 : Measurable fun c : Fin (Mcode γ p) → Mat p 1 =>
      Psh (n := n) (p := p) 1 (shell n one1) c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ) := by
    have h := hm.comp (measurable_id.prodMk measurable_const : Measurable fun c : Fin (Mcode γ p) → Mat p 1 =>
      (c, fun _ : Fin (Mcode γ p) => (0 : Mat n 1)))
    simpa [Function.comp_def, frob] using h
  have h2 := integral_split (n := n) (p := p) (M := Mcode γ p) 0 (hm2.comp measurable_fst)
  simp only [Function.comp_def] at h2
  rw [integral_fun_fst (fun c : Fin (Mcode γ p) → Mat p 1 =>
      Psh (n := n) (p := p) 1 (shell n one1) c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ))] at h2
  rw [PshCoupled, PshPure, h1]
  congr 1
  simp only [probReal_univ, one_smul] at h2
  rw [h2]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  simp [frob]

/-- `𝒫^sh_1/n` of the coupled code through the average of `log ZCG`. -/
lemma PshCoupled_eq (hn : 0 < n) (hp : 0 < p) {γ β A0 τ2 B0 κ : ℝ} (hκ : 0 < κ)
    (hint : Integrable (fun q : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin (Mcode γ p) → Mat p 1 × Mat n 1) =>
        log (ZCG (κ * √((n : ℝ) / p)) κ A0 τ2 B0 β q.1 q.2)) (((gaussPi p).prod (gaussPi n)).prod (pcode n p (Mcode γ p)))) :
    PshCoupled γ β n p A0 τ2 B0 κ = -κ⁻¹ * (((n : ℝ) / p)⁻¹ * ((∫ r, (∫ c, log (ZCG (κ * √((n : ℝ) / p)) κ A0 τ2 B0 β r c)
        ∂pcode n p (Mcode γ p)) ∂(gaussPi p).prod (gaussPi n)) / p)) + κ / 2 * (A0 + τ2 - A0 * B0) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have := isProb_pcode n p (Mcode γ p)
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0, Mcode_pos γ p⟩⟩
  set k := κ * √((n : ℝ) / p) with hk
  have hPsh := Psh_coup (A0 := A0) (τ2 := τ2) (B0 := B0) (β := β) hn hp hκ (M := Mcode γ p)
  have hswap := integral_integral_swap (f := fun r c => log (ZCG k κ A0 τ2 B0 β r c)) hint
  have hA := hint.integral_prod_right
  have hmap := integral_split (M := Mcode γ p) β (measurable_Psh_coup (n := n) (p := p) hn hp hκ (A0 := A0) (τ2 := τ2) (B0 := B0))
  rw [PshCoupled, hmap]
  simp only [hPsh]
  rw [integral_add (hA.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [← hswap]
  field_simp

end HierCode

open HierCode in
/-- **`prop:hiercoupled`** (the shared-`X` functional of the coupled code), `r = 1`: `lim_n 𝒫^sh_1/n` exists for all
parameters, and `inf_{A₀,τ²} lim_n 𝒫^sh_1/n` equals
`inf_{c, w>0, c₀, c₁} [√(c² + w + β₀² + 2β₀(c₀c + c₁√w)) + (R_in(c,w) + C₂(c₀,c₁))/κ − (γ + D'(B₀,c₀))/(ακ)]` over
`αC(c₀) ≤ γ`, `c₀² + c₁² < 1`. For `β₀ = 0` this is `inf_{A₀,τ²} 𝖯`. -/
theorem prop_hiercoupled {α γ β0 : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hβ0 : 0 ≤ β0)
    (hs : Sizes α n p) :
    ∃ Plim : ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ A0 τ2 B0 κ : ℝ, 0 ≤ A0 → 0 < τ2 → B0 ∈ Set.Ico (0 : ℝ) 1 → 0 < κ →
        Tendsto (fun j => PshCoupled γ β0 (n j) (p j) A0 τ2 B0 κ) atTop (𝓝 (Plim A0 τ2 B0 κ))) ∧
      ∀ B0 ∈ Set.Ico (0 : ℝ) 1, ∀ κ > 0,
        sInf {v | ∃ A0 τ2 : ℝ, 0 ≤ A0 ∧ 0 < τ2 ∧ v = Plim A0 τ2 B0 κ} =
          sInf {v | ∃ c w c0 c1 : ℝ, 0 < w ∧ α * Ccos c0 ≤ γ ∧ c0 ^ 2 + c1 ^ 2 < 1 ∧
            v = √(c ^ 2 + w + β0 ^ 2 + 2 * β0 * (c0 * c + c1 * √w)) + (Rin B0 c w + C2 c0 c1) / κ -
              (γ + Dprime α γ B0 c0) / (α * κ)} ∧
        (β0 = 0 → sInf {v | ∃ A0 τ2 : ℝ, 0 ≤ A0 ∧ 0 < τ2 ∧ v = Plim A0 τ2 B0 κ} = Pinf α γ B0 κ) := by
  have hα0 : 0 < α := by linarith
  have hlim : ∀ A0 τ2 B0 κ : ℝ, 0 ≤ A0 → 0 < τ2 → B0 ∈ Set.Ico (0 : ℝ) 1 → 0 < κ →
      Tendsto (fun j => PshCoupled γ β0 (n j) (p j) A0 τ2 B0 κ) atTop (𝓝 (PlimC α γ β0 A0 τ2 B0 κ)) := by
    intro A0 τ2 B0 κ hA0 hτ hB hκ
    have h1 : Tendsto (fun j => (∫ r, (∫ c, log (ZCG (κ * √((n j : ℝ) / p j)) κ A0 τ2 B0 β0 r c) ∂pcode (n j) (p j) (Mcode γ (p j)))
        ∂(gaussPi (p j)).prod (gaussPi (n j))) / p j) atTop (𝓝 (Fc α γ √A0 √τ2 κ β0 B0)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [coup_avg (γ := γ) (A0 := A0) hs hα0 hγ hκ hτ hB.1 hB.2 hβ0 (half_pos hε)] with j h
      rw [Real.dist_eq]; exact h.2.trans_lt (by linarith)
    have h2 := (((hs.ratio.inv₀ hα0.ne').mul h1).const_mul (-κ⁻¹)).add_const (κ / 2 * (A0 + τ2 - A0 * B0))
    have e : -κ⁻¹ * (α⁻¹ * Fc α γ √A0 √τ2 κ β0 B0) + κ / 2 * (A0 + τ2 - A0 * B0) = PlimC α γ β0 A0 τ2 B0 κ := by
      rw [PlimC]; field_simp
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [coup_avg (γ := γ) (A0 := A0) hs hα0 hγ hκ hτ hB.1 hB.2 hβ0 one_pos] with j h
    exact (PshCoupled_eq (hs.pos j).1 (hs.pos j).2 hκ h.1).symm
  refine ⟨PlimC α γ β0, hlim, fun B0 hB κ hκ => ⟨PlimC_inf hα0 hγ hβ0 hκ hB.1 hB.2, fun h0 => ?_⟩⟩
  subst h0
  rw [Pinf]
  congr 1
  ext v
  refine exists_congr fun A0 => exists_congr fun τ2 => and_congr_right fun hA0 => and_congr_right fun hτ => ?_
  have e : PlimC α γ 0 A0 τ2 B0 κ = Pform α γ A0 τ2 B0 κ := by
    refine tendsto_nhds_unique (hlim A0 τ2 B0 κ hA0 hτ hB hκ) ?_
    have h := lem_hiercode (α := α) hα hγ hs (A0 := A0) (τ2 := τ2) (B0 := B0) (κ := κ) hA0 hτ ⟨hB.1, hB.2.le⟩ hκ
    exact h.congr fun j => (PshCoupled_zero (hs.pos j).1 (hs.pos j).2 hκ).symm
  rw [e]

end GaussianComparison.Limit
