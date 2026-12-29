import GaussianComparison.Limit.HierTiltUp

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

/-! ### The supremum of `tiltJ` is `ακ 𝖩_t` -/

lemma tiltJ_eq {α γ A0 τ2 κ v ζ b w : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ2) :
    tiltJ γ √A0 √τ2 (κ * √α) v ζ b w = α * κ * (√A0 * v / √α + τ2 * κ * v ^ 2 / 2 +
      (b * w / √α - (b ^ 2 / τ2 - 1 - log (b ^ 2 / τ2)) / (2 * α * κ)) - max (C2 v w - γ) 0 / (α * κ)) -
      (ζ - κ * √α * √τ2 * v) ^ 2 / 2 := by
  have hs : 0 < √α := Real.sqrt_pos.2 hα
  have h2 : √α ^ 2 = α := Real.sq_sqrt hα.le
  have h3 : √τ2 ^ 2 = τ2 := Real.sq_sqrt hτ.le
  have e1 : ∀ x : ℝ, α * κ * (x / √α) = κ * √α * x := fun x => by
    rw [mul_div_assoc', div_eq_iff hs.ne']; linear_combination (-(κ * x)) * h2
  have e2 : ∀ x : ℝ, α * κ * (x / (2 * α * κ)) = x / 2 := fun x => by field_simp
  have e3 : ∀ x : ℝ, α * κ * (x / (α * κ)) = x := fun x => by field_simp
  rw [tiltJ, h3]
  linear_combination -e1 (√A0 * v) - e1 (b * w) + e2 (b ^ 2 / τ2 - 1 - log (b ^ 2 / τ2)) + e3 (max (C2 v w - γ) 0) +
    (κ ^ 2 * v ^ 2 / 2 * √α ^ 2) * h3 + (κ ^ 2 * τ2 * v ^ 2 / 2) * h2

lemma Cf_vgam {γ : ℝ} (hγ : 0 < γ) : 0 ≤ vgam γ ∧ vgam γ < 1 ∧ Cf (vgam γ) = γ := by
  have hvγ0 : 0 ≤ vgam γ := Real.sqrt_nonneg _
  have hvγ2 : vgam γ ^ 2 = 1 - exp (-2 * γ) := Real.sq_sqrt (by
    have : exp (-2 * γ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith)
  exact ⟨hvγ0, by nlinarith [exp_pos (-2 * γ)], by rw [Cf, hvγ2, sub_sub_cancel, Real.log_exp]; ring⟩

lemma tiltJ_le_Jt {α γ A0 τ2 κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ2) (hγ : 0 < γ) (hA0 : 0 ≤ A0)
    (v ζ b w : ℝ) (hv0 : 0 ≤ v) (hv1 : v < 1) (hC : Cf v ≤ γ) (hw : 0 ≤ w) (hvw : v ^ 2 + w ^ 2 < 1) (hb : 0 < b) :
    tiltJ γ √A0 √τ2 (κ * √α) v ζ b w ≤ α * κ * Jt α γ A0 τ2 κ := by
  obtain ⟨g0, g1, g2⟩ := Cf_vgam hγ
  have hvγ : v ≤ vgam γ := by
    by_contra h; have := Cf_strict g0 (not_le.1 h) hv1; linarith
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [sq_nonneg w]
  have h2 := le_csSup (bset_bdd (α := α) hα hκ hτ h1 hw (by linarith)).1 ⟨b, hb, rfl⟩
  have h3 := le_csSup (Jt_le (B := 0) (γ := γ) hα hκ hτ hA0 one_pos).1 ⟨v, w, hv0, hvγ, hw, hvw, rfl⟩
  rw [← Jt_eq] at h3
  rw [tiltJ_eq hα hκ hτ]
  have h4 := mul_le_mul_of_nonneg_left (show √A0 * v / √α + τ2 * κ * v ^ 2 / 2 +
      (b * w / √α - (b ^ 2 / τ2 - 1 - log (b ^ 2 / τ2)) / (2 * α * κ)) - max (C2 v w - γ) 0 / (α * κ) ≤
      Jt α γ A0 τ2 κ by linarith) (mul_pos hα hκ).le
  linarith [sq_nonneg (ζ - κ * √α * √τ2 * v)]

lemma exists_tiltJ_gt {α γ A0 τ2 κ ε : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ2) (hγ : 0 < γ) (hA0 : 0 ≤ A0)
    (hε : 0 < ε) : ∃ v ζ b w : ℝ, 0 ≤ v ∧ 0 ≤ ζ ∧ 0 < b ∧ 0 < w ∧ v ^ 2 + w ^ 2 < 1 ∧ Cf v < γ ∧
      α * κ * Jt α γ A0 τ2 κ - ε < tiltJ γ √A0 √τ2 (κ * √α) v ζ b w := by
  obtain ⟨g0, g1, g2⟩ := Cf_vgam hγ
  have hακ := mul_pos hα hκ
  have hne : (jtset α γ A0 τ2 κ).Nonempty := ⟨_, 0, 0, le_rfl, g0, le_rfl, by norm_num, rfl⟩
  obtain ⟨u, ⟨v, w, hv0, hvγ, hw0, hvw, rfl⟩, hu⟩ := exists_lt_of_lt_csSup hne
    (show Jt α γ A0 τ2 κ - ε / (2 * (α * κ)) < sSup (jtset α γ A0 τ2 κ) by
      rw [← Jt_eq]; have : 0 < ε / (2 * (α * κ)) := by positivity
      linarith)
  obtain ⟨y, ⟨b, hb, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (s := bset α κ τ2 w) ⟨_, 1, one_pos, rfl⟩
    (show sSup (bset α κ τ2 w) - ε / (2 * (α * κ)) < sSup (bset α κ τ2 w) by
      have : 0 < ε / (2 * (α * κ)) := by positivity
      linarith)
  have hval : α * κ * Jt α γ A0 τ2 κ - ε < tiltJ γ √A0 √τ2 (κ * √α) v (κ * √α * √τ2 * v) b w := by
    rw [tiltJ_eq hα hκ hτ, sub_self]
    have h := mul_lt_mul_of_pos_left (show Jt α γ A0 τ2 κ - ε / (2 * (α * κ)) - ε / (2 * (α * κ)) <
      √A0 * v / √α + τ2 * κ * v ^ 2 / 2 + (b * w / √α - (b ^ 2 / τ2 - 1 - log (b ^ 2 / τ2)) / (2 * α * κ)) -
        max (C2 v w - γ) 0 / (α * κ) by linarith) hακ
    have e : α * κ * (Jt α γ A0 τ2 κ - ε / (2 * (α * κ)) - ε / (2 * (α * κ))) = α * κ * Jt α γ A0 τ2 κ - ε := by
      field_simp; ring
    rw [e] at h
    linarith
  -- perturb into the interior
  have hpos : 0 < 1 - v ^ 2 - w ^ 2 := by linarith
  set φ : ℝ → ℝ := fun t => tiltJ γ √A0 √τ2 (κ * √α) ((1 - t) * v) (κ * √α * √τ2 * ((1 - t) * v)) b (w + t) with hφ
  have hφc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun t : ℝ => C2 ((1 - t) * v) (w + t)) 0 := by
      unfold C2
      refine continuousAt_const.mul (ContinuousAt.log (by fun_prop) ?_)
      simp only [sub_zero, one_mul, add_zero]; exact hpos.ne'
    simp only [hφ, tiltJ]
    exact ((by fun_prop : ContinuousAt (fun t : ℝ => κ * √α * (√A0 * ((1 - t) * v) + √τ2 * (κ * √α * √τ2 * ((1 - t) * v) *
      ((1 - t) * v)) + b * (w + t)) - (κ * √α * √τ2 * ((1 - t) * v)) ^ 2 / 2 -
      (b ^ 2 / √τ2 ^ 2 - 1 - log (b ^ 2 / √τ2 ^ 2)) / 2) 0)).sub ((h1.sub continuousAt_const).sup continuousAt_const)
  have hφ0 : φ 0 = tiltJ γ √A0 √τ2 (κ * √α) v (κ * √α * √τ2 * v) b w := by simp [hφ]
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), α * κ * Jt α γ A0 τ2 κ - ε < φ t :=
    hφc.eventually_const_lt (by rw [hφ0]; exact hval)
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), ((1 - t) * v) ^ 2 + (w + t) ^ 2 < 1 := by
    have : ContinuousAt (fun t : ℝ => ((1 - t) * v) ^ 2 + (w + t) ^ 2) 0 := by fun_prop
    exact this.eventually_lt_const (by simpa using hvw)
  have e3 : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := eventually_lt_nhds one_pos
  obtain ⟨t, ⟨h1, h2, h3⟩, h4⟩ := (((e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  have h4' : 0 < t := h4
  have hv' : 0 ≤ (1 - t) * v := mul_nonneg (by linarith) hv0
  refine ⟨(1 - t) * v, κ * √α * √τ2 * ((1 - t) * v), b, w + t, hv', by positivity, hb, by linarith, h2, ?_, h1⟩
  rcases hv0.eq_or_lt with e | e
  · rw [← e, mul_zero, Cf]; simpa using hγ
  · rw [← g2]; exact Cf_strict hv' (by nlinarith) g1

/-! ### Bounds for `log Ztl` -/

variable {p : ℕ}

lemma integral_exp_ip (b : ℝ) (R : Mat p 1) : 1 ≤ ∫ z, exp (b * ip z R) ∂gaussPi p := by
  have e : ∀ z : Fin p → ℝ, exp (b * ip z R) = ∏ k, exp ((b * R k 0) * z k) := fun z => by
    rw [← Real.exp_sum, ip, Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (f := fun k y => exp ((b * R k 0) * y))]
  have h : ∀ k ∈ (Finset.univ : Finset (Fin p)), (1 : ℝ) ≤ ∫ y, exp ((b * R k 0) * y) ∂gaussianReal 0 1 := fun k _ => by
    rw [integral_exp_gauss]; exact Real.one_le_exp (by positivity)
  calc (1 : ℝ) = ∏ k : Fin p, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h

lemma abs_R0_le (hp : 0 < p) {R : Mat p 1} (hR : sqn R = p) : |R ⟨0, hp⟩ 0| ≤ √p := by
  refine Real.abs_le_sqrt ?_
  rw [← hR, sqn_eq]
  exact Finset.single_le_sum (f := fun k => R k 0 ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ _)

lemma tX_le (hp : 0 < p) {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) (z : Fin p → ℝ) {R : Mat p 1} (hR : sqn R = p) :
    tX hp a τ z R ≤ p * a + τ * √p * |z ⟨0, hp⟩| + τ * (√p * √(pn2 hp z)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have h0 := abs_R0_le hp hR
  have h1 : pz hp z R ≤ √p * √(pn2 hp z) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.sqrt_mul hp0.le]
    refine Real.abs_le_sqrt ?_
    rw [pz_eq, pn2_eq, mul_comm, ← hR, sqn_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ip z R = pz hp z R + z ⟨0, hp⟩ * R ⟨0, hp⟩ 0 := by rw [pz]; ring
  have h3 : z ⟨0, hp⟩ * R ⟨0, hp⟩ 0 ≤ √p * |z ⟨0, hp⟩| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
  have h4 : a * √p * R ⟨0, hp⟩ 0 ≤ p * a := by
    calc _ ≤ a * √p * √p := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h0) (by positivity)
      _ = _ := by linear_combination a * hsp2
  rw [tX, h2]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h3) hτ.le]

/-- The constant bounding `|log Ztl|/p`. -/
def Bd (k0 a τ : ℝ) : ℝ := k0 * a + (k0 * τ) ^ 2 / 2 + |hK (k0 * τ)| + 1

lemma Ztl_pos {M : ℕ} [Nonempty (Fin M)] (hp : 0 < p) (k a τ : ℝ) (c : Fin M → Mat p 1) : 0 < Ztl hp k a τ c :=
  integral_exp_pos (integrable_Ztl hp k a τ c)

lemma logZ_bdd {M : ℕ} [Nonempty (Fin M)] (hp : 0 < p) {k k0 a τ : ℝ} (hk : 0 ≤ k) (hk0 : k ≤ k0) (ha : 0 ≤ a) (hτ : 0 < τ)
    {c : Fin M → Mat p 1} (hc : ∀ i, sqn (c i) = p) : |log (Ztl hp k a τ c)| ≤ p * Bd k0 a τ := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have hk00 : 0 ≤ k0 := hk.trans hk0
  have hZ := Ztl_pos hp k a τ c
  have hr := radial_bound hp (β := k0 * τ * √p) (K := k0 * τ) (by positivity) (by positivity)
  rw [abs_le]; constructor
  · obtain ⟨i⟩ : Nonempty (Fin M) := inferInstance
    have h1 : exp (-(p * (k0 * a))) ≤ Ztl hp k a τ c := by
      have hlow : ∀ z, exp (k * a * √p * c i ⟨0, hp⟩ 0) * exp (k * τ * ip z (c i)) ≤
          exp (k * ⨆ i, tX hp a τ z (c i)) := fun z => by
        rw [← exp_add]
        refine exp_le_exp.2 (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
          (le_ciSup (Set.finite_range fun i => tX hp a τ z (c i)).bddAbove i) hk))
        simp only [tX]; ring
      have h2 := integral_mono ((integrable_exp_ip (k * τ) (c i)).const_mul _) (integrable_Ztl hp k a τ c) hlow
      rw [integral_const_mul] at h2
      have h3 : exp (-(p * (k0 * a))) ≤ exp (k * a * √p * c i ⟨0, hp⟩ 0) := by
        refine exp_le_exp.2 ?_
        have h4 := (abs_le.1 (abs_R0_le hp (hc i))).1
        have h5 : k * a * √p * (-√p) ≤ k * a * √p * c i ⟨0, hp⟩ 0 := mul_le_mul_of_nonneg_left h4 (by positivity)
        have h6 : k * a * √p * (-√p) = -(p * (k * a)) := by linear_combination (-(k * a)) * hsp2
        have h7 : (p : ℝ) * (k * a) ≤ p * (k0 * a) := by gcongr
        linarith
      calc _ ≤ exp (k * a * √p * c i ⟨0, hp⟩ 0) := h3
        _ ≤ exp (k * a * √p * c i ⟨0, hp⟩ 0) * ∫ z, exp (k * τ * ip z (c i)) ∂gaussPi p :=
            le_mul_of_one_le_right (exp_pos _).le (integral_exp_ip _ _)
        _ ≤ _ := h2
    have h2 := Real.log_le_log (exp_pos _) h1
    rw [Real.log_exp] at h2
    have h3 : (p : ℝ) * (k0 * a) ≤ p * Bd k0 a τ := by
      refine mul_le_mul_of_nonneg_left ?_ hp0.le
      have := abs_nonneg (hK (k0 * τ)); have := sq_nonneg (k0 * τ); unfold Bd; linarith
    linarith
  · have h1 : Ztl hp k a τ c ≤ exp (p * (k0 * a)) * (2 * exp ((k0 * τ * √p) ^ 2 / 2 + p * hK (k0 * τ))) := by
      refine le_trans (integral_mono (integrable_Ztl hp k a τ c) (hr.1.const_mul (exp (p * (k0 * a)))) fun z => ?_) ?_
      · show exp _ ≤ exp _ * exp _
        rw [← exp_add]
        refine exp_le_exp.2 ?_
        have h2 : ⨆ i, tX hp a τ z (c i) ≤ p * a + τ * √p * |z ⟨0, hp⟩| + τ * (√p * √(pn2 hp z)) :=
          ciSup_le fun i => tX_le hp ha hτ z (hc i)
        calc _ ≤ k * (p * a + τ * √p * |z ⟨0, hp⟩| + τ * (√p * √(pn2 hp z))) := mul_le_mul_of_nonneg_left h2 hk
          _ ≤ k0 * (p * a + τ * √p * |z ⟨0, hp⟩| + τ * (√p * √(pn2 hp z))) :=
              mul_le_mul_of_nonneg_right hk0 (by positivity)
          _ = _ := by ring
      · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hr.2 (exp_pos _).le
    have h2 := Real.log_le_log hZ h1
    rw [Real.log_mul (exp_pos _).ne' (by positivity), Real.log_mul two_ne_zero (exp_pos _).ne', Real.log_exp,
      Real.log_exp, mul_pow, hsp2] at h2
    have h3 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h4 : (p : ℝ) * hK (k0 * τ) ≤ p * |hK (k0 * τ)| := mul_le_mul_of_nonneg_left (le_abs_self _) hp0.le
    unfold Bd; nlinarith

/-- **The code average of the tilt term.** -/
lemma tilt_mean {α γ A0 τ2 κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hτ : 0 < τ2) (hγ : 0 < γ) (hA0 : 0 ≤ A0) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, ∀ k, 0 ≤ k → |k - κ * √α| ≤ δ →
      |(∫ c, log (Ztl hp k √A0 √τ2 c) ∂codeMeas p (Mcode γ p)) / p - α * κ * Jt α γ A0 τ2 κ| ≤ ε := by
  have hκ' : 0 < κ * √α := mul_pos hκ (Real.sqrt_pos.2 hα)
  have hτ' : 0 < √τ2 := Real.sqrt_pos.2 hτ
  set J := α * κ * Jt α γ A0 τ2 κ with hJ
  set B := Bd (κ * √α + 1) √A0 √τ2 with hB
  have hB0 : 0 ≤ B := by
    have := abs_nonneg (hK ((κ * √α + 1) * √τ2)); rw [hB, Bd]; positivity
  obtain ⟨e, he0, he⟩ : ∃ e > 0, e + (B + |J|) * (2 * e) ≤ ε := by
    refine ⟨ε / (1 + 2 * (B + |J|)), by positivity, le_of_eq ?_⟩
    have : 0 < 1 + 2 * (B + |J|) := by positivity
    field_simp
  obtain ⟨v, ζ, b, w, hv0, hζ, hb, hw, hvw, hC, hgt⟩ := exists_tiltJ_gt (γ := γ) hα hκ hτ hγ hA0 (half_pos he0)
  obtain ⟨δ1, hδ1, h1⟩ := tilt_lower_pt (γ := γ) (a := √A0) (Real.sqrt_nonneg _) hτ' hκ' hv0 hζ hb hw hvw hC (half_pos he0)
  obtain ⟨δ2, hδ2, h2⟩ := tilt_upper (γ := γ) (a := √A0) (J := J) hγ (Real.sqrt_nonneg _) hτ' hκ'
    (fun v ζ b w a1 a2 a3 a4 a5 _ a7 => tiltJ_le_Jt hα hκ hτ hγ hA0 v ζ b w a1 a2 a3 a4 a5 a7) he0
  refine ⟨min (min δ1 δ2) 1, by positivity, ?_⟩
  filter_upwards [h1, h2] with p h1 h2 hp k hk0 hk
  have hk' := abs_le.1 hk
  have m1 : min (min δ1 δ2) 1 ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min δ1 δ2) 1 ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min δ1 δ2) 1 ≤ 1 := min_le_right _ _
  have h1 := h1 hp k (by linarith)
  have h2 := h2 hp k hk0 (by linarith)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have := isProbabilityMeasure_shellUnif p
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0, Mcode_pos γ p⟩⟩
  set P := codeMeas p (Mcode γ p) with hP
  set Ψ : (Fin (Mcode γ p) → Mat p 1) → ℝ := fun c => log (Ztl hp k √A0 √τ2 c) / p with hΨ
  have hΨm : Measurable Ψ := (measurable_Ztl hp k _ _).log.div_const _
  have hΨb : ∀ᵐ c ∂P, |Ψ c| ≤ B := by
    filter_upwards [ae_code_shell hp] with c hc
    simp only [hΨ]
    rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0, mul_comm]
    exact logZ_bdd hp hk0 (by linarith) (Real.sqrt_nonneg _) hτ' hc
  have hΨi : Integrable Ψ P := Integrable.of_bound hΨm.aestronglyMeasurable B hΨb
  set S : Set (Fin (Mcode γ p) → Mat p 1) := {c | Ztl hp k √A0 √τ2 c < exp (p * (J - e))} ∪
    {c | exp (p * (J + e)) < Ztl hp k √A0 √τ2 c} with hS
  have hSm : MeasurableSet S := (measurableSet_lt (measurable_Ztl hp k _ _) measurable_const).union
    (measurableSet_lt measurable_const (measurable_Ztl hp k _ _))
  have hSP : P.real S ≤ 2 * e := by
    refine (measureReal_union_le _ _).trans ?_
    have h3 : P.real {c | Ztl hp k √A0 √τ2 c < exp (p * (J - e))} ≤ e / 2 := by
      refine (measureReal_mono fun c hc => ?_).trans h1
      refine lt_of_lt_of_le (show _ < _ from hc) (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hp0.le))
      linarith
    linarith
  rw [← integral_div]
  have h3 : (∫ c, Ψ c ∂P) - J = ∫ c, (Ψ c - J) ∂P := by
    rw [integral_sub hΨi (integrable_const _), integral_const, probReal_univ, one_smul]
  change |(∫ c, Ψ c ∂P) - J| ≤ ε
  rw [h3]
  have h4 : ∀ᵐ c ∂P, |Ψ c - J| ≤ e + S.indicator (fun _ => B + |J|) c := by
    filter_upwards [hΨb] with c hc
    by_cases hcS : c ∈ S
    · rw [Set.indicator_of_mem hcS]
      have := abs_sub (Ψ c) J; linarith
    · rw [Set.indicator_of_notMem hcS, add_zero]
      rw [hS, Set.mem_union, not_or] at hcS
      have a1 : exp (p * (J - e)) ≤ Ztl hp k √A0 √τ2 c := not_lt.1 hcS.1
      have a2 : Ztl hp k √A0 √τ2 c ≤ exp (p * (J + e)) := not_lt.1 hcS.2
      have b1 := Real.log_le_log (exp_pos _) a1
      have b2 := Real.log_le_log (Ztl_pos hp k _ _ c) a2
      rw [Real.log_exp] at b1 b2
      rw [abs_le]; constructor
      · have : J - e ≤ Ψ c := by simp only [hΨ]; rw [le_div_iff₀ hp0]; linarith
        linarith
      · have : Ψ c ≤ J + e := by simp only [hΨ]; rw [div_le_iff₀ hp0]; linarith
        linarith
  calc |∫ c, (Ψ c - J) ∂P| ≤ ∫ c, |Ψ c - J| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ c, (e + S.indicator (fun _ => B + |J|) c) ∂P :=
        integral_mono_ae (hΨi.sub (integrable_const _)).abs
          ((integrable_const _).add ((integrable_const _).indicator hSm)) h4
    _ = e + (B + |J|) * P.real S := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hSm), integral_const, probReal_univ,
          one_smul, integral_indicator_const _ hSm, smul_eq_mul, mul_comm]
    _ ≤ _ := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSP (by positivity))).trans he

end HierCode

end GaussianComparison.Limit
