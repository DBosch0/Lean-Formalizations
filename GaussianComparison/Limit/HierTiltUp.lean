import GaussianComparison.Limit.HierTilt

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

section Radial

variable {p : ℕ}

/-- The optimal radius: the positive root of `x² − 1 = Kx`. -/
def xK (K : ℝ) : ℝ := (K + √(K ^ 2 + 4)) / 2

lemma xK_pos (K : ℝ) : 0 < xK K := by
  have h : |K| < √(K ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have := neg_abs_le K
  unfold xK; linarith

lemma xK_eq (K : ℝ) : xK K ^ 2 - 1 = K * xK K := by
  have h : √(K ^ 2 + 4) ^ 2 = K ^ 2 + 4 := Real.sq_sqrt (by positivity)
  unfold xK; linear_combination h / 4

lemma xK_one_le {K : ℝ} (hK : 0 ≤ K) : 1 ≤ xK K := by
  have := xK_eq K; have := xK_pos K; nlinarith [mul_nonneg hK (xK_pos K).le]

lemma xK_le {K : ℝ} (hK : 0 ≤ K) : xK K ≤ K + 1 := by
  have h1 := xK_eq K; have h2 := xK_one_le hK
  nlinarith

/-- `h(K) = sup_x [Kx − (x²−1)/2 + log x]`, at the optimal `x`. -/
def hK (K : ℝ) : ℝ := K * xK K - (xK K ^ 2 - 1) / 2 + log (xK K)

/-- `E exp(β|z₀| + K√p|z⊥|) ≤ 2 e^{β²/2 + p h(K)}`. -/
lemma radial_bound (hp : 0 < p) {β K : ℝ} (hβ : 0 ≤ β) (hK0 : 0 ≤ K) :
    Integrable (fun z : Fin p → ℝ => exp (β * |z ⟨0, hp⟩| + K * (√p * √(pn2 hp z)))) (gaussPi p) ∧
    ∫ z, exp (β * |z ⟨0, hp⟩| + K * (√p * √(pn2 hp z))) ∂gaussPi p ≤ 2 * exp (β ^ 2 / 2 + p * hK K) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set i0 : Fin p := ⟨0, hp⟩ with hi0
  set x := xK K with hx
  have hx1 : 1 ≤ x := xK_one_le hK0
  have hx0 : 0 < x := by linarith
  have hxe : x ^ 2 - 1 = K * x := xK_eq K
  -- `t = s/2`, `s = 1 − 1/x²`, `K = s x`
  set t := (1 - (x ^ 2)⁻¹) / 2 with ht
  have ht0 : 0 ≤ t := by
    have : (x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
    rw [ht]; linarith
  have hKt : K = 2 * t * x := by
    rw [ht]; field_simp; linarith
  have hexp1 : 0 < 1 + 2 * (-t) := by
    have : 0 < (x ^ 2)⁻¹ := by positivity
    rw [ht]; linarith
  have h1t : 1 + 2 * (-t) = (x ^ 2)⁻¹ := by rw [ht]; ring
  -- the product majorant
  set g : Fin p → ℝ → ℝ := fun k y => if k = i0 then exp (β * y) + exp (-β * y) else exp (-(-t) * y ^ 2 + 0 * y) with hg
  have hgi : ∀ k, Integrable (g k) (gaussianReal 0 1) := fun k => by
    simp only [hg]; split_ifs
    · exact (integrable_exp_mul_gaussianReal β).add (integrable_exp_mul_gaussianReal (-β))
    · exact (integral_exp_quad_lin hexp1).1
  have hprod : ∀ z : Fin p → ℝ, ∏ k, g k (z k) = (exp (β * z i0) + exp (-β * z i0)) * exp (t * pn2 hp z) := by
    intro z
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have e1 : g i0 (z i0) = exp (β * z i0) + exp (-β * z i0) := by simp [hg]
    have e2 : ∏ k ∈ Finset.univ.erase i0, g k (z k) = exp (t * pn2 hp z) := by
      rw [pn2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← hi0, add_sub_cancel_left, Finset.mul_sum,
        Real.exp_sum]
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [hg, if_neg (Finset.ne_of_mem_erase hk)]; congr 1; ring
    rw [e1, e2]
  have hmaj : ∀ z : Fin p → ℝ, exp (β * |z i0| + K * (√p * √(pn2 hp z))) ≤
      exp (p * (t * x ^ 2)) * ∏ k, g k (z k) := by
    intro z
    rw [hprod, exp_add]
    have h1 : exp (β * |z i0|) ≤ exp (β * z i0) + exp (-β * z i0) := by
      rcases le_total 0 (z i0) with h | h
      · rw [abs_of_nonneg h]; linarith [exp_pos (-β * z i0)]
      · rw [abs_of_nonpos h, show β * -z i0 = -β * z i0 by ring]; linarith [exp_pos (β * z i0)]
    have h2 : K * (√p * √(pn2 hp z)) ≤ p * (t * x ^ 2) + t * pn2 hp z := by
      have e1 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
      have e2 : √(pn2 hp z) ^ 2 = pn2 hp z := Real.sq_sqrt (pn2_nonneg hp z)
      have := mul_nonneg ht0 (sq_nonneg (√p * x - √(pn2 hp z)))
      have e3 : t * (√p * x - √(pn2 hp z)) ^ 2 = p * (t * x ^ 2) + t * pn2 hp z - 2 * t * x * (√p * √(pn2 hp z)) := by
        linear_combination (t * x ^ 2) * e1 + t * e2
      rw [hKt]; linarith
    calc _ ≤ (exp (β * z i0) + exp (-β * z i0)) * exp (p * (t * x ^ 2) + t * pn2 hp z) :=
          mul_le_mul h1 (exp_le_exp.2 h2) (exp_pos _).le (by positivity)
      _ = _ := by rw [exp_add]; ring
  have hprodint : Integrable (fun z : Fin p → ℝ => exp (p * (t * x ^ 2)) * ∏ k, g k (z k)) (gaussPi p) :=
    (Integrable.fintype_prod hgi).const_mul _
  have hm : Measurable fun z : Fin p → ℝ => exp (β * |z i0| + K * (√p * √(pn2 hp z))) := by
    unfold pn2; fun_prop
  have hint := hprodint.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hmaj z)
  refine ⟨hint, (integral_mono hint hprodint hmaj).trans ?_⟩
  rw [integral_const_mul, integral_fintype_prod_eq_prod (f := g), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have e1 : ∫ y, g i0 y ∂gaussianReal 0 1 = 2 * exp (β ^ 2 / 2) := by
    simp only [hg, if_true]
    rw [integral_add (integrable_exp_mul_gaussianReal β) (integrable_exp_mul_gaussianReal (-β)),
      integral_exp_gauss, integral_exp_gauss, neg_sq]; ring
  have e2 : ∀ k ∈ Finset.univ.erase i0, ∫ y, g k y ∂gaussianReal 0 1 = x := fun k hk => by
    simp only [hg, if_neg (Finset.ne_of_mem_erase hk)]
    rw [(integral_exp_quad_lin hexp1).2, h1t, Real.log_inv, Real.log_pow]
    rw [show (0 : ℝ) ^ 2 / (2 * (x ^ 2)⁻¹) - 1 / 2 * -(((2 : ℕ) : ℝ) * log x) = log x by push_cast; ring, exp_log hx0]
  rw [e1, Finset.prod_congr rfl e2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin]
  have h3 : x ^ (p - 1) ≤ exp (p * log x) := by
    rw [Real.exp_nat_mul, exp_log hx0]; exact pow_le_pow_right₀ hx1 (Nat.sub_le _ _)
  have h4 : hK K = t * x ^ 2 + log x := by
    rw [hK, ← hx, ← hxe]
    have : t * x ^ 2 = (x ^ 2 - 1) / 2 := by rw [ht]; field_simp
    rw [this]; ring
  calc exp (p * (t * x ^ 2)) * (2 * exp (β ^ 2 / 2) * x ^ (p - 1))
      ≤ exp (p * (t * x ^ 2)) * (2 * exp (β ^ 2 / 2) * exp (p * log x)) := by gcongr
    _ = 2 * exp (β ^ 2 / 2 + p * hK K) := by
        rw [h4, show β ^ 2 / 2 + p * (t * x ^ 2 + log x) = p * (t * x ^ 2) + β ^ 2 / 2 + p * log x by ring,
          exp_add, exp_add]; ring

/-- Four sign choices: `P(|R₀| ≥ √p v, |e·R| ≥ √p w) ≤ 4 e^{−p(C₂ − η)}`. -/
lemma cap4 {v w η : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hη : 0 < η) :
    ∀ᶠ p : ℕ in atTop, ∀ d e : Fin p → ℝ, ∑ k, d k ^ 2 = 1 → ∑ k, e k ^ 2 = 1 → ∑ k, d k * e k = 0 →
      (shellUnif p).real {R | √p * v ≤ |ip d R| ∧ √p * w ≤ |ip e R|} ≤
        if v ^ 2 + w ^ 2 < 1 then 4 * exp (-(p * (C2 v w - η))) else 0 := by
  have key : ∀ (b : ℝ) (p : ℕ), (∀ d e : Fin p → ℝ, ∑ k, d k ^ 2 = 1 → ∑ k, e k ^ 2 = 1 → ∑ k, d k * e k = 0 →
      (shellUnif p).real {R | √p * v ≤ ip d R ∧ √p * w ≤ ip e R} ≤ b) →
      ∀ d e : Fin p → ℝ, ∑ k, d k ^ 2 = 1 → ∑ k, e k ^ 2 = 1 → ∑ k, d k * e k = 0 →
      (shellUnif p).real {R | √p * v ≤ |ip d R| ∧ √p * w ≤ |ip e R|} ≤ 4 * b := by
    intro b p h d e hd he hde
    have := isProbabilityMeasure_shellUnif p
    have hn : ∀ (f : Fin p → ℝ) (R : Mat p 1), ip (fun k => -f k) R = -ip f R := fun f R => by
      simp [ip]
    have hd' : ∑ k, (-d k) ^ 2 = 1 := by simpa using hd
    have he' : ∑ k, (-e k) ^ 2 = 1 := by simpa using he
    have a1 := h d e hd he hde
    have a2 := h (fun k => -d k) e hd' he (by simpa using hde)
    have a3 := h d (fun k => -e k) hd he' (by simpa using hde)
    have a4 := h (fun k => -d k) (fun k => -e k) hd' he' (by simpa using hde)
    simp only [hn] at a2 a3 a4
    have hsub : {R : Mat p 1 | √p * v ≤ |ip d R| ∧ √p * w ≤ |ip e R|} ⊆
        ({R | √p * v ≤ ip d R ∧ √p * w ≤ ip e R} ∪ {R | √p * v ≤ -ip d R ∧ √p * w ≤ ip e R}) ∪
        ({R | √p * v ≤ ip d R ∧ √p * w ≤ -ip e R} ∪ {R | √p * v ≤ -ip d R ∧ √p * w ≤ -ip e R}) := by
      rintro R ⟨h1, h2⟩
      rcases abs_cases (ip d R) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (ip e R) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rw [e1] at h1 <;> rw [e2] at h2
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    have h5 := (measureReal_mono (μ := shellUnif p) hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
    linarith
  by_cases h : v ^ 2 + w ^ 2 < 1
  · simp only [if_pos h]
    filter_upwards [cap2_up hv hw h hη] with p hp
    exact key _ p hp
  · simp only [if_neg h]
    filter_upwards [eventually_ge_atTop 3] with p hp3 d e hd he hde
    have := key 0 p (fun d e hd he hde => (cap2_zero hp3 hv hw (not_lt.1 h) hd he hde).le) d e hd he hde
    simpa using this

/-- A union bound over the code, capped by one. -/
lemma code_union {γ : ℝ} (hγ : 0 < γ) (hp : 0 < p) {S : Set (Mat p 1)} (hS : MeasurableSet S) {c η : ℝ} (hη : 0 ≤ η)
    (h : (shellUnif p).real S ≤ 4 * exp (-(p * (c - η)))) :
    (codeMeas p (Mcode γ p)).real {x | ∃ i, x i ∈ S} ≤ 8 * exp (-(p * (max (c - γ) 0 - η))) := by
  have := isProbabilityMeasure_shellUnif p
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  rcases le_total (c - γ) 0 with h0 | h0
  · rw [max_eq_right h0]
    have : (1 : ℝ) ≤ exp (-(p * (0 - η))) := Real.one_le_exp (by nlinarith)
    exact measureReal_le_one.trans (by linarith)
  · rw [max_eq_left h0]
    have e : {x : Fin (Mcode γ p) → Mat p 1 | ∃ i, x i ∈ S} = ⋃ i ∈ (Finset.univ : Finset (Fin (Mcode γ p))),
        (fun x => x i) ⁻¹' S := by ext x; simp
    rw [e]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h1 : ∀ i : Fin (Mcode γ p), (codeMeas p (Mcode γ p)).real ((fun x => x i) ⁻¹' S) = (shellUnif p).real S :=
      fun i => by
        have := (measurePreserving_eval (fun _ : Fin (Mcode γ p) => shellUnif p) i).measure_preimage hS.nullMeasurableSet
        rw [measureReal_def, measureReal_def, codeMeas]; exact congrArg _ this
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM : (Mcode γ p : ℝ) ≤ 2 * exp (γ * p) := by
      have h2 := Nat.ceil_lt_add_one (exp_pos (γ * p)).le
      have h3 : 1 ≤ exp (γ * p) := Real.one_le_exp (by positivity)
      simp only [Mcode]; linarith
    calc (Mcode γ p : ℝ) * (shellUnif p).real S ≤ 2 * exp (γ * p) * (4 * exp (-(p * (c - η)))) :=
          mul_le_mul hM h measureReal_nonneg (by positivity)
      _ = 8 * (exp (γ * p) * exp (-(p * (c - η)))) := by ring
      _ = _ := by rw [← exp_add]; congr 2; ring

lemma pert_sq {κ h c1 u k τ y : ℝ} (hκ : 0 < κ) (hh0 : 0 < h) (hh1 : h ≤ 1) (hc : 0 < c1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h0 : 0 ≤ k * y) (h1 : k * y ≤ κ * u + h * c1) :
    (k * τ * y) ^ 2 / 2 ≤ (κ * τ * u) ^ 2 / 2 + h * (τ ^ 2 * (κ * c1 + c1 ^ 2 / 2)) := by
  have h2 := pow_le_pow_left₀ h0 h1 2
  have e1 : κ * u * c1 ≤ κ * c1 := by
    have := mul_le_mul_of_nonneg_left hu1 (mul_pos hκ hc).le; linarith
  have e2 := mul_le_mul_of_nonneg_left e1 hh0.le
  have e3 := mul_le_mul_of_nonneg_right hh1 (by positivity : 0 ≤ h * c1 ^ 2)
  have h3 : (k * y) ^ 2 ≤ (κ * u) ^ 2 + h * (2 * (κ * c1) + c1 ^ 2) := by
    refine h2.trans ?_
    have : (κ * u + h * c1) ^ 2 = (κ * u) ^ 2 + 2 * (h * (κ * u * c1)) + h * (h * c1 ^ 2) := by ring
    rw [this]; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ τ ^ 2 / 2)
  have l1 : (k * τ * y) ^ 2 / 2 = τ ^ 2 / 2 * (k * y) ^ 2 := by ring
  have l2 : (κ * τ * u) ^ 2 / 2 + h * (τ ^ 2 * (κ * c1 + c1 ^ 2 / 2)) =
      τ ^ 2 / 2 * ((κ * u) ^ 2 + h * (2 * (κ * c1) + c1 ^ 2)) := by ring
  rw [l1, l2]; exact h4

/-- The exponent bound of one cell. -/
lemma cell_exponent {γ a τ κ J h k v w : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) (hκ : 0 < κ) (hγ : 0 < γ)
    (hJ : ∀ v ζ b w : ℝ, 0 ≤ v → v < 1 → Cf v ≤ γ → 0 ≤ w → v ^ 2 + w ^ 2 < 1 → 0 ≤ ζ → 0 < b →
      tiltJ γ a τ κ v ζ b w ≤ J) (hh0 : 0 < h) (hh1 : h ≤ 1) (hk0 : 0 ≤ k) (hk : k ≤ κ + h)
    (hv0 : 0 ≤ v) (hv : v ≤ vgam γ + h) (hw0 : 0 ≤ w) (hvw : v ^ 2 + w ^ 2 < 1) :
    k * (a * (v + h)) + (k * τ * (v + h)) ^ 2 / 2 + hK (k * τ * (w + h)) - max (C2 v w - γ) 0 ≤
      J + h * (a * (2 * κ + 3) + τ ^ 2 * (κ * (2 * κ + 3) + (2 * κ + 3) ^ 2 / 2) +
        τ * (2 * κ + 3) * ((κ + 1) * τ * 2 + 1)) := by
  have hvγ0 : 0 ≤ vgam γ := Real.sqrt_nonneg _
  have hvγ2 : vgam γ ^ 2 = 1 - exp (-2 * γ) := Real.sq_sqrt (by
    have : exp (-2 * γ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith)
  have hCγ : Cf (vgam γ) = γ := by rw [Cf, hvγ2, sub_sub_cancel, Real.log_exp]; ring
  have hvγ1 : vgam γ < 1 := by nlinarith [exp_pos (-2 * γ)]
  have hv1 : v < 1 := by nlinarith [sq_nonneg w]
  have hw1 : w < 1 := by nlinarith [sq_nonneg v]
  set u := min v (vgam γ) with hu
  have hu0 : 0 ≤ u := le_min hv0 hvγ0
  have huv : u ≤ v := min_le_left _ _
  have huγ : u ≤ vgam γ := min_le_right _ _
  have hu1 : u < 1 := huv.trans_lt hv1
  have hvu : v ≤ u + h := by
    rcases min_choice v (vgam γ) with e | e
    · rw [hu, e]; linarith
    · rw [hu, e]; exact hv
  have hCu : Cf u ≤ γ := by
    rcases huγ.eq_or_lt with e | e
    · rw [e, hCγ]
    · rw [← hCγ]; exact (Cf_strict hu0 e hvγ1).le
  have huw : u ^ 2 + w ^ 2 < 1 := by nlinarith [pow_le_pow_left₀ hu0 huv 2]
  have hC2 : C2 u w ≤ C2 v w := by
    have := Real.log_le_log (by linarith : 0 < 1 - v ^ 2 - w ^ 2)
      (show 1 - v ^ 2 - w ^ 2 ≤ 1 - u ^ 2 - w ^ 2 by nlinarith [pow_le_pow_left₀ hu0 huv 2])
    simp only [C2]; linarith
  set c1 := 2 * κ + 3 with hc1
  set K := k * τ * (w + h) with hKdef
  have hK0 : 0 ≤ K := by positivity
  set x := xK K with hx
  have hx0 : 0 < x := xK_pos K
  have hxX : x ≤ (κ + 1) * τ * 2 + 1 := by
    refine (xK_le hK0).trans ?_
    have : K ≤ (κ + 1) * τ * 2 := by
      rw [hKdef]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hτ.le) (by linarith) (by linarith) (by positivity)
    linarith
  have hj := hJ u (κ * τ * u) (τ * x) w hu0 hu1 hCu hw0 huw (by positivity) (by positivity)
  have hb : (τ * x) ^ 2 / τ ^ 2 = x ^ 2 := by field_simp
  rw [tiltJ, hb, Real.log_pow] at hj
  push_cast at hj
  -- perturbation of `k v`
  have p1 : k * (v + h) ≤ κ * u + h * c1 := by
    have h1 : k * (v + h) ≤ (κ + h) * (u + 2 * h) := mul_le_mul hk (by linarith) (by linarith) (by linarith)
    have h2 : (κ + h) * (u + 2 * h) = κ * u + h * (u + 2 * κ + 2 * h) := by ring
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_left (show u + 2 * κ + 2 * h ≤ c1 by rw [hc1]; linarith) hh0.le
    linarith
  have p2 : k * (w + h) ≤ κ * w + h * c1 := by
    have h1 : k * (w + h) ≤ (κ + h) * (w + 2 * h) := mul_le_mul hk (by linarith) (by linarith) (by linarith)
    have h2 : (κ + h) * (w + 2 * h) = κ * w + h * (w + 2 * κ + 2 * h) := by ring
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_left (show w + 2 * κ + 2 * h ≤ c1 by rw [hc1]; linarith) hh0.le
    linarith
  have hc10 : 0 < c1 := by rw [hc1]; linarith
  have q1 : k * (a * (v + h)) ≤ κ * (a * u) + h * (a * c1) := by
    have := mul_le_mul_of_nonneg_left p1 ha
    calc k * (a * (v + h)) = a * (k * (v + h)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have q2 : (k * τ * (v + h)) ^ 2 / 2 ≤ (κ * τ * u) ^ 2 / 2 + h * (τ ^ 2 * (κ * c1 + c1 ^ 2 / 2)) := by
    exact pert_sq hκ hh0 hh1 hc10 hu0 hu1.le (by positivity) p1
  have q3 : K * x ≤ κ * (τ * x * w) + h * (τ * c1 * ((κ + 1) * τ * 2 + 1)) := by
    have h1 := mul_le_mul_of_nonneg_right p2 (by positivity : 0 ≤ τ * x)
    have h2 := mul_le_mul_of_nonneg_left hxX (by positivity : 0 ≤ h * (τ * c1))
    calc K * x = k * (w + h) * (τ * x) := by rw [hKdef]; ring
      _ ≤ (κ * w + h * c1) * (τ * x) := h1
      _ = κ * (τ * x * w) + h * (τ * c1) * x := by ring
      _ ≤ κ * (τ * x * w) + h * (τ * c1) * ((κ + 1) * τ * 2 + 1) := by linarith
      _ = _ := by ring
  have q4 : max (C2 u w - γ) 0 ≤ max (C2 v w - γ) 0 := max_le_max (by linarith) le_rfl
  have q5 : hK K = K * x - (x ^ 2 - 1) / 2 + log x := rfl
  have q6 : κ * (τ * (κ * τ * u * u)) - (κ * τ * u) ^ 2 / 2 = (κ * τ * u) ^ 2 / 2 := by ring
  rw [q5]
  linarith

/-- The cell of a codeword. -/
lemma cell_pt (hp : 0 < p) {N : ℕ} (hN : 0 < N) {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) {z : Fin p → ℝ} (hz : 0 < pn2 hp z)
    {R : Mat p 1} (hR : sqn R = p) :
    ∃ j l : Fin (N + 1), √p * ((j : ℝ) / N) ≤ |R ⟨0, hp⟩ 0| ∧
      √p * ((l : ℝ) / N) ≤ |ip (fun k => (if k = ⟨0, hp⟩ then 0 else z k) / √(pn2 hp z)) R| ∧
      tX hp a τ z R ≤ p * (a * ((j : ℝ) / N + 1 / N)) + τ * √p * ((j : ℝ) / N + 1 / N) * |z ⟨0, hp⟩| +
        τ * ((l : ℝ) / N + 1 / N) * (√p * √(pn2 hp z)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hsp2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set q := √(pn2 hp z) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hz
  have hq2 : q ^ 2 = pn2 hp z := Real.sq_sqrt hz.le
  set e : Fin p → ℝ := fun k => (if k = ⟨0, hp⟩ then 0 else z k) / q with he
  have he1 : ∑ k, e k ^ 2 = 1 := by
    simp only [he, div_pow]; rw [← Finset.sum_div, ← pn2_eq, hq2, div_self hz.ne']
  have hcs : ∀ d : Fin p → ℝ, ∑ k, d k ^ 2 = 1 → |ip d R| ≤ √p := fun d hd => by
    refine Real.abs_le_sqrt ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d fun k => R k 0
    rw [hd, ← sqn_eq, hR, one_mul] at this; exact this
  have grid : ∀ y : ℝ, |y| ≤ √p → ∃ j : Fin (N + 1), √p * ((j : ℝ) / N) ≤ |y| ∧ |y| ≤ √p * ((j : ℝ) / N + 1 / N) := by
    intro y hy
    have h1 : |y| / √p * N ≤ N := by
      have : |y| / √p ≤ 1 := (div_le_one hsp).2 hy
      nlinarith
    refine ⟨⟨⌊|y| / √p * N⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le h1)⟩, ?_, ?_⟩
    · have h2 := Nat.floor_le (by positivity : 0 ≤ |y| / √p * N)
      simp only
      calc √p * ((⌊|y| / √p * N⌋₊ : ℝ) / N) ≤ √p * (|y| / √p) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hNr).2 h2) hsp.le
        _ = |y| := by field_simp
    · have h2 := (Nat.lt_floor_add_one (|y| / √p * N)).le
      simp only
      rw [← add_div]
      calc |y| = √p * (|y| / √p) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hNr).2 h2) hsp.le
  obtain ⟨j, hj1, hj2⟩ := grid (R ⟨0, hp⟩ 0) (by rw [← ip_e0 hp R]; exact hcs _ (sum_e0_sq hp))
  obtain ⟨l, hl1, hl2⟩ := grid (ip e R) (hcs e he1)
  refine ⟨j, l, hj1, hl1, ?_⟩
  have h2 : pz hp z R = q * ip e R := by
    rw [pz_eq]; simp only [ip, he]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  have h6 : ip z R = q * ip e R + z ⟨0, hp⟩ * R ⟨0, hp⟩ 0 := by rw [← h2, pz]; ring
  rw [tX, h6]
  have b1 : a * √p * R ⟨0, hp⟩ 0 ≤ p * (a * ((j : ℝ) / N + 1 / N)) := by
    calc a * √p * R ⟨0, hp⟩ 0 ≤ a * √p * (√p * ((j : ℝ) / N + 1 / N)) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hj2) (by positivity)
      _ = _ := by linear_combination (a * ((j : ℝ) / N + 1 / N)) * hsp2
  have b2 : z ⟨0, hp⟩ * R ⟨0, hp⟩ 0 ≤ √p * ((j : ℝ) / N + 1 / N) * |z ⟨0, hp⟩| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hj2 (abs_nonneg _)
  have b3 : q * ip e R ≤ q * (√p * ((l : ℝ) / N + 1 / N)) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl2) hq0.le
  have b4 := mul_le_mul_of_nonneg_left (add_le_add b3 b2) hτ.le
  nlinarith

lemma measurable_Ztl {M : ℕ} (hp : 0 < p) (k a τ : ℝ) : Measurable fun c : Fin M → Mat p 1 => Ztl hp k a τ c := by
  have hsup : Measurable fun x : (Fin M → Mat p 1) × (Fin p → ℝ) => exp (k * ⨆ i, tX hp a τ x.2 (x.1 i)) :=
    ((Measurable.iSup fun i => (measurable_tX2 hp a τ).comp
      (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).const_mul k).exp
  exact (hsup.stronglyMeasurable.integral_prod_right' (ν := gaussPi p)).measurable

lemma ae_pn2_pos (hp : 2 ≤ p) : ∀ᵐ z ∂gaussPi p, 0 < pn2 (by omega : 0 < p) z := by
  set i1 : Fin p := ⟨1, by omega⟩ with hi1
  have h1 : ∀ᵐ x ∂gaussianReal 0 1, x ≠ (0 : ℝ) := by
    have := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact Measure.ae_ne _ 0
  have h2 := (measurePreserving_eval (fun _ : Fin p => gaussianReal (0 : ℝ) 1) i1).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with z hz
  rw [pn2_eq]
  have hne : i1 ≠ (⟨0, by omega⟩ : Fin p) := by simp [hi1, Fin.ext_iff]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k => (if k = (⟨0, by omega⟩ : Fin p) then 0 else z k) ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i1))
  simp only [if_neg hne]
  have : z i1 ≠ 0 := hz
  positivity

/-- The event that some codeword lies in the cell `(v, w)`. -/
def Acell (hp : 0 < p) (v w : ℝ) (z : Fin p → ℝ) : Set (Mat p 1) :=
  {R | √p * v ≤ |ip (e0 hp) R| ∧ √p * w ≤ |ip (fun k => (if k = ⟨0, hp⟩ then 0 else z k) / √(pn2 hp z)) R|}

lemma measurableSet_Acell (hp : 0 < p) (v w : ℝ) (z : Fin p → ℝ) : MeasurableSet (Acell hp v w z) :=
  (measurableSet_le measurable_const (measurable_ip _).abs).inter
    (measurableSet_le measurable_const (measurable_ip _).abs)

/-- The integrated upper bound on good codes, in abstract form. `T` bounds every cell. -/
lemma tilt_first_moment (hp2 : 2 ≤ p) {γ k a τ η T vb : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hτ : 0 < τ) (hk : 0 ≤ k) (hη : 0 ≤ η)
    {N : ℕ} (hN : 0 < N)
    (hcap : ∀ j l : Fin (N + 1), ∀ d e : Fin p → ℝ, ∑ k, d k ^ 2 = 1 → ∑ k, e k ^ 2 = 1 → ∑ k, d k * e k = 0 →
      (shellUnif p).real {R | √p * ((j : ℝ) / N) ≤ |ip d R| ∧ √p * ((l : ℝ) / N) ≤ |ip e R|} ≤
        if ((j : ℝ) / N) ^ 2 + ((l : ℝ) / N) ^ 2 < 1 then 4 * exp (-(p * (C2 ((j : ℝ) / N) ((l : ℝ) / N) - η))) else 0)
    (hT : ∀ j l : Fin (N + 1), (j : ℝ) / N < vb → ((j : ℝ) / N) ^ 2 + ((l : ℝ) / N) ^ 2 < 1 →
      k * (a * ((j : ℝ) / N + 1 / N)) + (k * τ * ((j : ℝ) / N + 1 / N)) ^ 2 / 2 + hK (k * τ * ((l : ℝ) / N + 1 / N)) -
        max (C2 ((j : ℝ) / N) ((l : ℝ) / N) - γ) 0 ≤ T) :
    ∫⁻ c, {c : Fin (Mcode γ p) → Mat p 1 | ∀ i, |c i ⟨0, by omega⟩ 0| < √p * vb}.indicator
      (fun c => ENNReal.ofReal (Ztl (by omega) k a τ c)) c ∂codeMeas p (Mcode γ p) ≤
      ENNReal.ofReal ((N + 1) ^ 2 * (16 * exp (p * (T + η)))) := by
  have hp : 0 < p := by omega
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hsp2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have := isProbabilityMeasure_shellUnif p
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0, Mcode_pos γ p⟩⟩
  set G : Set (Fin (Mcode γ p) → Mat p 1) := {c | ∀ i, |c i ⟨0, hp⟩ 0| < √p * vb} with hG
  have hent : ∀ i : Fin (Mcode γ p), Measurable fun c : Fin (Mcode γ p) → Mat p 1 => c i ⟨0, hp⟩ 0 := fun i =>
    (measurable_mat_entry _ 0).comp (measurable_pi_apply i)
  have hGm : MeasurableSet G := by
    rw [hG, Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (hent i).abs measurable_const
  set F : (Fin (Mcode γ p) → Mat p 1) → (Fin p → ℝ) → ENNReal := fun c z =>
    G.indicator (fun c => ENNReal.ofReal (exp (k * ⨆ i, tX hp a τ z (c i)))) c with hF
  have hsup : Measurable fun x : (Fin (Mcode γ p) → Mat p 1) × (Fin p → ℝ) => ⨆ i, tX hp a τ x.2 (x.1 i) :=
    Measurable.iSup fun i => (measurable_tX2 hp a τ).comp
      (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Function.uncurry F = (Prod.fst ⁻¹' G).indicator
        (fun x => ENNReal.ofReal (exp (k * ⨆ i, tX hp a τ x.2 (x.1 i)))) := by
      funext x; obtain ⟨c, z⟩ := x
      simp only [Function.uncurry, hF, Set.indicator, Set.mem_preimage]
    rw [h1]
    exact ((hsup.const_mul k).exp.ennreal_ofReal).indicator (measurable_fst hGm)
  have e1 : ∀ c, G.indicator (fun c => ENNReal.ofReal (Ztl hp k a τ c)) c = ∫⁻ z, F c z ∂gaussPi p := by
    intro c
    by_cases hc : c ∈ G
    · simp only [hF, Set.indicator_of_mem hc, Ztl]
      exact ofReal_integral_eq_lintegral_ofReal (integrable_Ztl hp k a τ c) (ae_of_all _ fun z => (exp_pos _).le)
    · simp only [hF, Set.indicator_of_notMem hc, lintegral_zero]
  simp_rw [e1]
  rw [lintegral_lintegral_swap hFm.aemeasurable]
  -- the cells
  set v : Fin (N + 1) → ℝ := fun j => (j : ℝ) / N with hv
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hv0 : ∀ j, 0 ≤ v j := fun j => by simp only [hv]; positivity
  set Φ : Fin (N + 1) × Fin (N + 1) → (Fin p → ℝ) → ℝ := fun x z => exp (p * (k * (a * (v x.1 + 1 / N)))) *
    exp (k * τ * √p * (v x.1 + 1 / N) * |z ⟨0, hp⟩| + k * τ * (v x.2 + 1 / N) * (√p * √(pn2 hp z))) with hΦ
  set S : Finset (Fin (N + 1) × Fin (N + 1)) := Finset.univ.filter fun x => v x.1 < vb with hS
  set b : Fin (N + 1) × Fin (N + 1) → ℝ := fun x =>
    if v x.1 ^ 2 + v x.2 ^ 2 < 1 then 8 * exp (-(p * (max (C2 (v x.1) (v x.2) - γ) 0 - η))) else 0 with hb
  have hb0 : ∀ x, 0 ≤ b x := fun x => by simp only [hb]; split_ifs <;> positivity
  have hstep1 : ∀ᵐ z ∂gaussPi p, ∫⁻ c, F c z ∂codeMeas p (Mcode γ p) ≤
      ∑ x ∈ S, ENNReal.ofReal (b x) * ENNReal.ofReal (Φ x z) := by
    filter_upwards [ae_pn2_pos hp2] with z hz
    set e : Fin p → ℝ := fun k => (if k = ⟨0, hp⟩ then 0 else z k) / √(pn2 hp z) with he
    have he1 : ∑ k, e k ^ 2 = 1 := by
      simp only [he, div_pow]; rw [← Finset.sum_div, ← pn2_eq, Real.sq_sqrt hz.le, div_self hz.ne']
    have he2 : ∑ k, e0 hp k * e k = 0 := by simp [e0, Pi.single_apply, he]
    have hAm : ∀ x : Fin (N + 1) × Fin (N + 1), MeasurableSet {c : Fin (Mcode γ p) → Mat p 1 |
        ∃ i, c i ∈ Acell hp (v x.1) (v x.2) z} := fun x => by
      rw [Set.setOf_exists]
      exact MeasurableSet.iUnion fun i => measurable_pi_apply i (measurableSet_Acell hp _ _ z)
    have hpt : ∀ᵐ c ∂codeMeas p (Mcode γ p), F c z ≤ ∑ x ∈ S, {c : Fin (Mcode γ p) → Mat p 1 |
        ∃ i, c i ∈ Acell hp (v x.1) (v x.2) z}.indicator (fun _ => ENNReal.ofReal (Φ x z)) c := by
      filter_upwards [ae_code_shell hp] with c hc
      by_cases hcG : c ∈ G
      · simp only [hF, Set.indicator_of_mem hcG]
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => tX hp a τ z (c i))
        obtain ⟨j, l, h1, h2, h3⟩ := cell_pt hp hN ha hτ hz (hc i)
        have hjS : (j, l) ∈ S := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          exact lt_of_mul_lt_mul_left (h1.trans_lt (hcG i)) hsp.le
        refine le_trans ?_ (Finset.single_le_sum (fun x _ => bot_le) hjS)
        rw [Set.indicator_of_mem (by exact ⟨i, by rw [ip_e0]; exact h1, h2⟩)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hi]
        simp only [hΦ]
        rw [← exp_add]
        refine exp_le_exp.2 ((mul_le_mul_of_nonneg_left h3 hk).trans (le_of_eq ?_))
        simp only [hv]; ring
      · simp only [hF, Set.indicator_of_notMem hcG]; exact bot_le
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_finsetSum _ fun x _ => measurable_const.indicator (hAm x)]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [lintegral_indicator_const (hAm x), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top (codeMeas p (Mcode γ p)) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc1 := hcap x.1 x.2 (e0 hp) e (sum_e0_sq hp) he1 he2
    simp only [hb]
    split_ifs with hlt
    · rw [if_pos hlt] at hc1
      exact code_union hγ hp (measurableSet_Acell hp _ _ z) hη hc1
    · rw [if_neg hlt] at hc1
      have h0 : (shellUnif p).real (Acell hp (v x.1) (v x.2) z) = 0 := le_antisymm hc1 measureReal_nonneg
      have h1 : ∀ i : Fin (Mcode γ p), ∀ᵐ c ∂codeMeas p (Mcode γ p), c i ∉ Acell hp (v x.1) (v x.2) z := fun i => by
        have h2 : ∀ᵐ R ∂shellUnif p, R ∉ Acell hp (v x.1) (v x.2) z := by
          rw [ae_iff]; simp only [not_not]
          exact (measureReal_eq_zero_iff).1 h0
        exact (measurePreserving_eval (fun _ : Fin (Mcode γ p) => shellUnif p) i).quasiMeasurePreserving.ae h2
      have h3 : ∀ᵐ c ∂codeMeas p (Mcode γ p), ¬ ∃ i, c i ∈ Acell hp (v x.1) (v x.2) z := by
        filter_upwards [ae_all_iff.2 h1] with c hc h; obtain ⟨i, hi⟩ := h; exact hc i hi
      rw [ae_iff] at h3; simp only [not_not] at h3
      exact le_of_eq (by simp only [h3, ENNReal.toReal_zero])
  refine (lintegral_mono_ae hstep1).trans ?_
  have hΦm : ∀ x, Measurable (Φ x) := fun x => by simp only [hΦ]; unfold pn2; fun_prop
  rw [lintegral_finsetSum _ fun x _ => (hΦm x).ennreal_ofReal.const_mul _]
  have hstep2 : ∀ x ∈ S, ∫⁻ z, ENNReal.ofReal (b x) * ENNReal.ofReal (Φ x z) ∂gaussPi p ≤
      ENNReal.ofReal (16 * exp (p * (T + η))) := by
    intro x hx
    rw [lintegral_const_mul _ (hΦm x).ennreal_ofReal]
    have hr := radial_bound hp (β := k * τ * √p * (v x.1 + 1 / N)) (K := k * τ * (v x.2 + 1 / N))
      (by have := hv0 x.1; positivity) (by have := hv0 x.2; positivity)
    have hΦi : Integrable (Φ x) (gaussPi p) := hr.1.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hΦi (ae_of_all _ fun z => by simp only [hΦ]; positivity),
      ← ENNReal.ofReal_mul (hb0 x)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ z, Φ x z ∂gaussPi p ≤ exp (p * (k * (a * (v x.1 + 1 / N)))) *
        (2 * exp ((k * τ * √p * (v x.1 + 1 / N)) ^ 2 / 2 + p * hK (k * τ * (v x.2 + 1 / N)))) := by
      simp only [hΦ]; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hr.2 (exp_pos _).le
    refine (mul_le_mul_of_nonneg_left h1 (hb0 x)).trans ?_
    simp only [hb]
    split_ifs with hlt
    · have h2 := hT x.1 x.2 (Finset.mem_filter.1 hx).2 hlt
      have h3 := mul_le_mul_of_nonneg_left h2 hp0.le
      rw [show 8 * exp (-(p * (max (C2 (v x.1) (v x.2) - γ) 0 - η))) * (exp (p * (k * (a * (v x.1 + 1 / N)))) *
          (2 * exp ((k * τ * √p * (v x.1 + 1 / N)) ^ 2 / 2 + p * hK (k * τ * (v x.2 + 1 / N))))) =
          16 * (exp (-(p * (max (C2 (v x.1) (v x.2) - γ) 0 - η))) * (exp (p * (k * (a * (v x.1 + 1 / N)))) *
          exp ((k * τ * √p * (v x.1 + 1 / N)) ^ 2 / 2 + p * hK (k * τ * (v x.2 + 1 / N))))) by ring,
        ← exp_add, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)
      have h4 : (k * τ * √p * (v x.1 + 1 / N)) ^ 2 = p * (k * τ * (v x.1 + 1 / N)) ^ 2 := by
        linear_combination (k * τ * (v x.1 + 1 / N)) ^ 2 * hsp2
      rw [h4]
      simp only [hv] at h3 ⊢
      linarith
    · rw [zero_mul]; positivity
  refine (Finset.sum_le_sum hstep2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (p := ((N : ℝ) + 1) ^ 2) (by positivity)]
  refine mul_le_mul' ?_ (le_refl (ENNReal.ofReal (16 * exp (p * (T + η)))))
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have : S.card ≤ (N + 1) ^ 2 := by
    refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  exact_mod_cast this

/-- **Upper bound for the tilt term.** -/
lemma tilt_upper {γ a τ κ J : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hτ : 0 < τ) (hκ : 0 < κ)
    (hJ : ∀ v ζ b w : ℝ, 0 ≤ v → v < 1 → Cf v ≤ γ → 0 ≤ w → v ^ 2 + w ^ 2 < 1 → 0 ≤ ζ → 0 < b →
      tiltJ γ a τ κ v ζ b w ≤ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, ∀ k, 0 ≤ k → k ≤ κ + δ →
      (codeMeas p (Mcode γ p)).real {c | exp (p * (J + ε)) < Ztl hp k a τ c} ≤ ε := by
  have hvγ0 : 0 ≤ vgam γ := Real.sqrt_nonneg _
  have hvγ2 : vgam γ ^ 2 = 1 - exp (-2 * γ) := Real.sq_sqrt (by
    have : exp (-2 * γ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith)
  have hCγ : Cf (vgam γ) = γ := by rw [Cf, hvγ2, sub_sub_cancel, Real.log_exp]; ring
  have hvγ1 : vgam γ < 1 := by nlinarith [exp_pos (-2 * γ)]
  set C := a * (2 * κ + 3) + τ ^ 2 * (κ * (2 * κ + 3) + (2 * κ + 3) ^ 2 / 2) +
        τ * (2 * κ + 3) * ((κ + 1) * τ * 2 + 1) with hC
  have hC0 : 0 ≤ C := by positivity
  -- the mesh
  obtain ⟨N, hN0, hN1, hN2⟩ : ∃ N : ℕ, 0 < N ∧ 1 / (N : ℝ) < 1 - vgam γ ∧ 1 / (N : ℝ) * C ≤ ε / 4 := by
    have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun N : ℕ => 1 / (N : ℝ) * C) atTop (𝓝 0) := by simpa using h1.mul_const C
    obtain ⟨N, h3, h4, h5⟩ := ((eventually_gt_atTop 0).and ((h1.eventually_lt_const (sub_pos.2 hvγ1)).and
      (h2.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 4))))).exists
    exact ⟨N, h3, h4, h5⟩
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set h := 1 / (N : ℝ) with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by linarith
  set vb := vgam γ + h with hvb
  have hvb1 : vb < 1 := by linarith
  have hvb0 : 0 ≤ vb := by linarith
  have hgap : 0 < Cf vb - γ := by
    have := Cf_strict hvγ0 (show vgam γ < vb by linarith) hvb1; linarith
  have hcap : ∀ᶠ p : ℕ in atTop, ∀ j l : Fin (N + 1), ∀ d e : Fin p → ℝ, ∑ k, d k ^ 2 = 1 → ∑ k, e k ^ 2 = 1 →
      ∑ k, d k * e k = 0 →
      (shellUnif p).real {R | √p * ((j : ℝ) / N) ≤ |ip d R| ∧ √p * ((l : ℝ) / N) ≤ |ip e R|} ≤
        if ((j : ℝ) / N) ^ 2 + ((l : ℝ) / N) ^ 2 < 1 then
          4 * exp (-(p * (C2 ((j : ℝ) / N) ((l : ℝ) / N) - ε / 4))) else 0 := by
    rw [eventually_all]; intro j; rw [eventually_all]; intro l
    exact cap4 (by positivity) (by positivity) (by positivity)
  have hlim : ∀ {x : ℝ} (A : ℝ), 0 < x → Tendsto (fun p : ℕ => A * exp (-(p * x))) atTop (𝓝 0) := fun {x} A hx => by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hx))).const_mul A
  refine ⟨h, hh0, ?_⟩
  filter_upwards [hcap, cap_up hvb0 hvb1 (half_pos hgap), eventually_ge_atTop 2,
    (hlim 8 (half_pos hgap)).eventually (ge_mem_nhds (half_pos hε)),
    (hlim ((N + 1) ^ 2 * 16) (half_pos hε)).eventually (ge_mem_nhds (half_pos hε))] with p hc4 hcu hp2 hb1 hb2 hp k hk0 hk
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have := isProbabilityMeasure_shellUnif p
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0, Mcode_pos γ p⟩⟩
  have hmain := tilt_first_moment hp2 (γ := γ) (k := k) (a := a) (τ := τ) (η := ε / 4) (T := J + ε / 4) (vb := vb)
    hγ ha hτ hk0 (by positivity) hN0 hc4 (fun j l hj hjl => by
      have h1 := cell_exponent (γ := γ) (a := a) (τ := τ) (κ := κ) (J := J) (h := h) (k := k) ha hτ hκ hγ hJ hh0 hh1
        hk0 hk (v := (j : ℝ) / N) (w := (l : ℝ) / N) (by positivity) hj.le (by positivity) hjl
      simp only [← hh]
      rw [← hC] at h1
      linarith)
  set P := codeMeas p (Mcode γ p) with hP
  set G : Set (Fin (Mcode γ p) → Mat p 1) := {c | ∀ i, |c i ⟨0, hp⟩ 0| < √p * vb} with hG
  -- bad codes
  have hGbad : P.real Gᶜ ≤ ε / 2 := by
    set S : Set (Mat p 1) := {R | √p * vb ≤ |ip (e0 hp) R|} with hS
    have hSm : MeasurableSet S := measurableSet_le measurable_const (measurable_ip _).abs
    have h1 : (shellUnif p).real S ≤ 4 * exp (-(p * (Cf vb - (Cf vb - γ) / 2))) := by
      have a1 := hcu (e0 hp) (sum_e0_sq hp)
      have a2 := hcu (fun k => -e0 hp k) (by simpa using sum_e0_sq hp)
      have hsub : S ⊆ {R | √p * vb ≤ ip (e0 hp) R} ∪ {R | √p * vb ≤ ip (fun k => -e0 hp k) R} := by
        intro R hR
        have hn : ip (fun k => -e0 hp k) R = -ip (e0 hp) R := by simp [ip]
        rcases le_abs.1 (show √p * vb ≤ |ip (e0 hp) R| from hR) with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [Set.mem_ofPred_eq, hn]; exact h)
      have a3 := (measureReal_mono (μ := shellUnif p) hsub).trans (measureReal_union_le _ _)
      have := exp_pos (-(p * (Cf vb - (Cf vb - γ) / 2)))
      linarith
    have h2 := code_union hγ hp hSm (half_pos hgap).le h1
    have h3 : Gᶜ = {x : Fin (Mcode γ p) → Mat p 1 | ∃ i, x i ∈ S} := by
      ext c; simp [hG, hS, ip_e0]
    rw [h3]
    refine h2.trans (le_trans (le_of_eq ?_) hb1)
    rw [max_eq_left hgap.le]; congr 3; ring
  -- Markov on the good codes
  have hM : P.real (G ∩ {c | exp (p * (J + ε)) < Ztl hp k a τ c}) ≤ ε / 2 := by
    have hsub : G ∩ {c | exp (p * (J + ε)) < Ztl hp k a τ c} ⊆ {c | ENNReal.ofReal (exp (p * (J + ε))) ≤
        G.indicator (fun c => ENNReal.ofReal (Ztl hp k a τ c)) c} := by
      rintro c ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem h1]
      exact ENNReal.ofReal_le_ofReal h2.le
    have hGm : MeasurableSet G := by
      have : G = ⋂ i, {c | |c i ⟨0, hp⟩ 0| < √p * vb} := by ext c; simp [hG]
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_lt
        ((measurable_mat_entry _ 0).comp (measurable_pi_apply i)).abs measurable_const
    have h1 := mul_meas_ge_le_lintegral (μ := P)
      (f := G.indicator (fun c => ENNReal.ofReal (Ztl hp k a τ c)))
      ((measurable_Ztl hp k a τ).ennreal_ofReal.indicator hGm) (ENNReal.ofReal (exp (p * (J + ε))))
    have h2 := (mul_le_mul' (le_refl (ENNReal.ofReal (exp (p * (J + ε))))) (measure_mono (μ := P) hsub)).trans (h1.trans hmain)
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, ENNReal.toReal_ofReal (by positivity)] at h3
    change _ * P.real _ ≤ _ at h3
    rw [mul_comm, ← le_div_iff₀ (exp_pos _)] at h3
    refine h3.trans (le_trans (le_of_eq ?_) hb2)
    rw [mul_div_assoc, mul_div_assoc, ← exp_sub, ← mul_assoc]; congr 2; ring
  have hcov : {c | exp (p * (J + ε)) < Ztl hp k a τ c} ⊆ Gᶜ ∪ (G ∩ {c | exp (p * (J + ε)) < Ztl hp k a τ c}) := by
    intro c hc
    by_cases h : c ∈ G
    · exact Or.inr ⟨h, hc⟩
    · exact Or.inl h
  refine (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans ?_)
  linarith

end Radial

end HierCode

end GaussianComparison.Limit
