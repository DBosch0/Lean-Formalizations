/-
Paper V: the derivative of the cascade recursion in a parameter (tools for `lem:sumrule`; no claim of the paper).

* `dcond_sub_le`, `tlt_sub_le`: the tangent-line inequality `Ẽ_L[L' − L | 𝒢_l] ≤ X_l(L') − X_l(L)`, by Jensen's inequality at
  every level. Used with `L`, `L'` exchanged it also bounds the difference from above.
* `hasDerivAt_xrec`, `hasDerivAt_casc`: along a family of exponents `H s` that is differentiable at `s₀`, the recursion
  has derivative `Ẽ[⟨∂_sH⟩ | 𝒢_l]`, and `E log Σ_γ v_γ ∫ e^{H_γ}` has derivative `Ẽ⟨∂_sH⟩`. The difference quotient is squeezed
  between two tilted averages that have the same limit, so no derivative is taken under an integral sign.

Everything here is proved.
-/
import GaussianComparison.Cascade.RecPair

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {M S : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace S] {r : ℕ} {P : ℕ → Measure M}

/-! ### Lipschitz functions -/

lemma LipB.add {K K' : ℝ} {X Y : Branch M r → ℝ} (hX : LipB K X) (hY : LipB K' Y) : LipB (K + K') fun ω => X ω + Y ω :=
  fun ω ω' => by have := hX ω ω'; have := hY ω ω'; linarith

lemma LipB.sub {K K' : ℝ} {X Y : Branch M r → ℝ} (hX : LipB K X) (hY : LipB K' Y) : LipB (K + K') fun ω => X ω - Y ω := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

lemma LipB.const_mul {K c : ℝ} (hc : 0 ≤ c) {X : Branch M r → ℝ} (hX : LipB K X) : LipB (c * K) fun ω => c * X ω :=
  fun ω ω' => by have := mul_le_mul_of_nonneg_left (hX ω ω') hc; linarith

lemma abs_le_exp_add_exp (x : ℝ) : |x| ≤ exp x + exp (-x) := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [add_one_le_exp x, exp_pos (-x)]
  · linarith [add_one_le_exp (-x), exp_pos x]

/-- `e^G D` is integrable for `G`, `D` Lipschitz. -/
lemma integrable_exp_mul_lip {K K' : ℝ} (hP : ExpMom P) {G D : Branch M r → ℝ} (hG : LipB K G) (hD : LipB K' D) :
    Integrable (fun ω => exp (G ω) * D ω) (brLaw P r) := by
  have h1 : ∀ {Y : Branch M r → ℝ} {K : ℝ}, LipB K Y → Integrable (fun ω => exp (Y ω)) (brLaw P r) := fun {Y K} hY => by
    refine (hY.integrable_exp hP 1).mono' (Real.continuous_exp.comp hY.continuous).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), one_mul]; exact exp_le_exp.2 (le_abs_self _)
  refine ((h1 (hG.add hD)).add (h1 (hG.sub hD))).mono'
    ((Real.continuous_exp.comp hG.continuous).mul hD.continuous).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), Pi.add_apply, exp_add, exp_sub, div_eq_mul_inv, ← exp_neg,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_le_exp_add_exp _) (exp_pos _).le

lemma integrable_exp_mul_lip_update {K K' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') (hP : ExpMom P) {G D : Branch M r → ℝ}
    (hG : LipB K G) (hD : LipB K' D) (ω : Branch M r) (i : Fin (r + 1)) (l : ℕ) :
    Integrable (fun z => exp (G (Function.update ω i z)) * D (Function.update ω i z)) (P l) := by
  have hc : Continuous fun z => Function.update ω i z := continuous_const.update i continuous_id
  have a := (hG.add hD).integrable_exp_update (by positivity) hP 1 ω i l
  have b := (hG.sub hD).integrable_exp_update (by positivity) hP 1 ω i l
  refine (a.add b).mono'
    (((Real.continuous_exp.comp hG.continuous).mul hD.continuous).comp hc).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), Pi.add_apply, one_mul, one_mul, exp_add, exp_sub,
    div_eq_mul_inv, ← exp_neg, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_le_exp_add_exp _) (exp_pos _).le

lemma integrable_coord_integral (hP : ExpMom P) (j : Fin (r + 1)) {f : Branch M r → ℝ} (hfm : Measurable f)
    (hf : Integrable f (brLaw P r)) : Integrable (fun ω => ∫ z, f (Function.update ω j z) ∂P j) (brLaw P r) := by
  have := brLaw_prob (r := r) hP
  have := hP.prob
  have hmp := glue_mp (r := r) hP fun i => i = j
  have hg : ∀ x : Branch M r × Branch M r, glue (fun i => i = j) x = Function.update x.2 j (x.1 j) := by
    intro x; funext i
    by_cases h : i = j
    · subst h; simp [glue]
    · simp [glue, h]
  have hi : Integrable (fun x : Branch M r × Branch M r => f (glue (fun i => i = j) x))
      ((brLaw P r).prod (brLaw P r)) := hmp.integrable_comp_of_integrable hf
  have hev : MeasurePreserving (Function.eval j) (brLaw P r) (P j) :=
    measurePreserving_eval (fun l : Fin (r + 1) => P l) j
  refine hi.integral_prod_right.congr (Eventually.of_forall fun ω' => ?_)
  simp only [hg]
  rw [← hev.map_eq]
  exact (integral_map hev.measurable.aemeasurable
    (hfm.comp (measurable_update ω')).aestronglyMeasurable).symm

/-! ### The tangent-line inequality -/

section Tangent

variable {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L L' : Branch M r → ℝ} (hL : LipB K L) (hL' : LipB K L')
include hK hP hL hL'

/-- One level: `E_i[W_i (X'_i − X_i)] ≤ X'_{i−1} − X_{i−1}`. -/
lemma step_sub_le {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r) (ω : Branch M r) :
    ∫ z, Wt P L i (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z) *
      (Xrec P L' (r - i) (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z) -
        Xrec P L (r - i) (Function.update ω ⟨i, Nat.lt_succ_of_le hi⟩ z)) ∂P i ≤
      Xrec P L' (r - i + 1) ω - Xrec P L (r - i + 1) ω := by
  have := hP.prob i
  set j : Fin (r + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  set ζ := zt r i
  have hζ : 0 < ζ := zt_pos (by omega)
  have hX := hL.xrec hK hP (r - i) (by omega)
  have hX' := hL'.xrec hK hP (r - i) (by omega)
  have i1 := hX.integrable_exp_update hK hP ζ ω j i
  have i2 := hX'.integrable_exp_update hK hP ζ ω j i
  have p1 := integral_exp_pos i1
  have p2 := integral_exp_pos i2
  rw [xrec_depth L h1 hi, xrec_depth L' h1 hi]
  set Z := ∫ z, exp (ζ * Xrec P L (r - i) (Function.update ω j z)) ∂P i
  set Z' := ∫ z, exp (ζ * Xrec P L' (r - i) (Function.update ω j z)) ∂P i
  have hW : ∀ z, Wt P L i (Function.update ω j z) = Z⁻¹ * exp (ζ * Xrec P L (r - i) (Function.update ω j z)) := fun z => by
    have hx : Xrec P L (r - i + 1) (Function.update ω j z) = Xrec P L (r - i + 1) ω := by
      refine xrec_congr _ (by omega) fun j' hj => Function.update_of_ne ?_ _ _
      intro hji; rw [hji] at hj; simp only [j] at hj; omega
    rw [Wt, show gridZ r = zt r from rfl, hx, xrec_depth L h1 hi, mul_sub, ← mul_assoc, mul_inv_cancel₀ hζ.ne', one_mul, exp_sub, exp_log p1,
      div_eq_mul_inv, mul_comm]
  -- the tangent line of `exp` at `c = log (Z'/Z)`
  set c := log (Z' / Z)
  have hc : exp c = Z' / Z := exp_log (div_pos p2 p1)
  have hD := hX'.sub hX
  have i3 : Integrable (fun z => exp (ζ * Xrec P L (r - i) (Function.update ω j z)) *
      (Xrec P L' (r - i) (Function.update ω j z) - Xrec P L (r - i) (Function.update ω j z))) (P i) :=
    integrable_exp_mul_lip_update (mul_nonneg hζ.le hK) (add_nonneg hK hK) hP (hX.const_mul hζ.le) hD ω j i
  set I := ∫ z, exp (ζ * Xrec P L (r - i) (Function.update ω j z)) *
      (Xrec P L' (r - i) (Function.update ω j z) - Xrec P L (r - i) (Function.update ω j z)) ∂P i
  have key : exp c * ((1 - c) * Z + ζ * I) ≤ Z' := by
    have e : exp c * ((1 - c) * Z + ζ * I) = ∫ z, exp c * ((1 - c) * exp (ζ * Xrec P L (r - i) (Function.update ω j z)) +
        ζ * (exp (ζ * Xrec P L (r - i) (Function.update ω j z)) *
          (Xrec P L' (r - i) (Function.update ω j z) - Xrec P L (r - i) (Function.update ω j z)))) ∂P i := by
      rw [integral_const_mul, integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
    rw [e]
    refine integral_mono (((i1.const_mul _).add (i3.const_mul _)).const_mul _) i2 fun z => ?_
    dsimp only
    set x := Xrec P L (r - i) (Function.update ω j z)
    set x' := Xrec P L' (r - i) (Function.update ω j z)
    have h2 := add_one_le_exp (ζ * (x' - x) - c)
    have h3 : exp (ζ * x') = exp c * exp (ζ * x) * exp (ζ * (x' - x) - c) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [h3]
    have := mul_le_mul_of_nonneg_left h2 (mul_pos (exp_pos c) (exp_pos (ζ * x))).le
    linarith
  have h4 : ζ * (Z⁻¹ * I) ≤ c := by
    rw [hc] at key
    have h5 : (1 - c) * Z + ζ * I ≤ Z := by
      have h6 : Z' / Z * ((1 - c) * Z + ζ * I) ≤ Z' / Z * Z := by rwa [div_mul_cancel₀ _ p1.ne']
      exact le_of_mul_le_mul_left h6 (div_pos p2 p1)
    have h7 : ζ * I ≤ c * Z := by linarith
    calc ζ * (Z⁻¹ * I) = Z⁻¹ * (ζ * I) := by ring
      _ ≤ Z⁻¹ * (c * Z) := mul_le_mul_of_nonneg_left h7 (inv_pos.2 p1).le
      _ = c := by field_simp
  have h8 : c = log Z' - log Z := log_div p2.ne' p1.ne'
  simp only [hW, mul_assoc]
  rw [integral_const_mul, ← mul_sub, ← h8]
  exact (le_inv_mul_iff₀ hζ).2 h4

/-- One step of the chain of averages in `dcond_sub_le`. -/
lemma chain_step (ω : Branch M r) {l m : ℕ} (hlm : l ≤ m) (hm : m < r) :
    ∫ ω', exp (lgW P L (Ioc l (m + 1)) (spl ω ω' l)) *
        (Xrec P L' (r - (m + 1)) (spl ω ω' l) - Xrec P L (r - (m + 1)) (spl ω ω' l)) ∂brLaw P r ≤
      ∫ ω', exp (lgW P L (Ioc l m) (spl ω ω' l)) *
        (Xrec P L' (r - m) (spl ω ω' l) - Xrec P L (r - m) (spl ω ω' l)) ∂brLaw P r := by
  have hlipD : ∀ m, LipB (K + K) fun η : Branch M r => Xrec P L' (r - m) η - Xrec P L (r - m) η := fun m =>
    (hL'.xrec hK hP (r - m) (by omega)).sub (hL.xrec hK hP (r - m) (by omega))
  have hsub : ∀ m ≤ r, Ioc l m ⊆ Icc 1 r := fun m hm i hi => by
    have := Finset.mem_Ioc.1 hi; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have a1 := (lgW_lip hK hP hL (hsub (m + 1) hm)).spl (KW_nonneg hK) ω l
  have a2 := (hlipD (m + 1)).spl (by positivity) ω l
  have b1 := (lgW_lip hK hP hL (hsub m hm.le)).spl (KW_nonneg hK) ω l
  have b2 := (hlipD m).spl (by positivity) ω l
  have i1 := integrable_exp_mul_lip hP a1 a2
  have i2 := integrable_exp_mul_lip hP b1 b2
  have hcont : Measurable fun ω' => exp (lgW P L (Ioc l (m + 1)) (spl ω ω' l)) *
      (Xrec P L' (r - (m + 1)) (spl ω ω' l) - Xrec P L (r - (m + 1)) (spl ω ω' l)) := ((Real.continuous_exp.comp a1.continuous).mul a2.continuous).measurable
  rw [integral_coord hP ⟨m + 1, by omega⟩ hcont i1]
  have e : ∀ ω' z, exp (lgW P L (Ioc l (m + 1)) (spl ω (Function.update ω' ⟨m + 1, by omega⟩ z) l)) *
      (Xrec P L' (r - (m + 1)) (spl ω (Function.update ω' ⟨m + 1, by omega⟩ z) l) -
        Xrec P L (r - (m + 1)) (spl ω (Function.update ω' ⟨m + 1, by omega⟩ z) l)) =
      exp (lgW P L (Ioc l m) (spl ω ω' l)) * (Wt P L (m + 1) (Function.update (spl ω ω' l) ⟨m + 1, by omega⟩ z) *
        (Xrec P L' (r - (m + 1)) (Function.update (spl ω ω' l) ⟨m + 1, by omega⟩ z) -
          Xrec P L (r - (m + 1)) (Function.update (spl ω ω' l) ⟨m + 1, by omega⟩ z))) := fun ω' z => by
    rw [spl_update ω ω' hlm (by omega), exp_lgW_succ L hlm, lgW_update L (by omega)]; ring
  have i3 := integrable_coord_integral hP ⟨m + 1, by omega⟩ hcont i1
  simp only [e, integral_const_mul] at i3 ⊢
  refine integral_mono i3 i2 fun ω' => mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have := step_sub_le hK hP hL hL' (i := m + 1) (by omega) hm (spl ω ω' l)
  have hr : r - (m + 1) + 1 = r - m := by omega
  rwa [hr] at this

/-- `Ẽ_L[L' − L | 𝒢_l] ≤ X_l(L') − X_l(L)`. -/
lemma dcond_sub_le {l : ℕ} (hl : l ≤ r) (ω : Branch M r) :
    dcond P L l (fun ω => L' ω - L ω) ω ≤ Xrec P L' (r - l) ω - Xrec P L (r - l) ω := by
  have hbr := brLaw_prob (r := r) hP
  have chain : ∀ m, l ≤ m → m ≤ r →
      ∫ ω', exp (lgW P L (Ioc l m) (spl ω ω' l)) *
        (Xrec P L' (r - m) (spl ω ω' l) - Xrec P L (r - m) (spl ω ω' l)) ∂brLaw P r ≤
      Xrec P L' (r - l) ω - Xrec P L (r - l) ω := fun m hlm => by
    induction m, hlm using Nat.le_induction with
    | base =>
      intro _
      have e : ∀ ω', exp (lgW P L (Ioc l l) (spl ω ω' l)) *
          (Xrec P L' (r - l) (spl ω ω' l) - Xrec P L (r - l) (spl ω ω' l)) =
          Xrec P L' (r - l) ω - Xrec P L (r - l) ω := fun ω' => by
        rw [(xrec_upTo L' (i := l) (m := r - l) (by omega) (by omega)).spl,
          (xrec_upTo L (i := l) (m := r - l) (by omega) (by omega)).spl]
        simp [lgW]
      simp only [e]
      simp
    | succ m hlm ih => exact fun hm => (chain_step hK hP hL hL' ω hlm (by omega)).trans (ih (by omega))
  have h1 := chain r hl le_rfl
  simp only [Nat.sub_self, Xrec] at h1
  simpa only [dcond, prod_Wt] using h1

/-- `Ẽ_L(L' − L) ≤ E X_0(L') − E X_0(L)`. -/
lemma tlt_sub_le : tlt P L (fun ω => L' ω - L ω) ≤ casc P L' - casc P L := by
  have hbr := brLaw_prob (r := r) hP
  have hI : Ioc 0 r = Icc 1 r := by ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have i0 := integrable_exp_mul_lip hP (lgW_lip hK hP hL (I := Icc 1 r) subset_rfl) (hL'.sub hL)
  have e : tlt P L (fun ω => L' ω - L ω) = ∫ ω, dcond P L 0 (fun ω => L' ω - L ω) ω ∂brLaw P r := by
    rw [tlt_exp, integral_spl hP 0 i0]
    simp only [dcond, prod_Wt, hI]
  have i1 : Integrable (dcond P L 0 fun ω => L' ω - L ω) (brLaw P r) := by
    have h1 : Integrable (fun x : Branch M r × Branch M r => exp (lgW P L (Icc 1 r) (spl x.1 x.2 0)) *
        (L' (spl x.1 x.2 0) - L (spl x.1 x.2 0))) ((brLaw P r).prod (brLaw P r)) :=
      (spl_mp hP 0).integrable_comp_of_integrable i0
    refine h1.integral_prod_left.congr (Eventually.of_forall fun ω => ?_)
    simp only [dcond, prod_Wt, hI]
  have i2 := (hL'.xrec hK hP r le_rfl).integrable hP
  have i3 := (hL.xrec hK hP r le_rfl).integrable hP
  rw [e, casc, casc, ← integral_sub i2 i3]
  exact integral_mono i1 (i2.sub i3) fun ω => by
    simpa only [Nat.sub_zero] using dcond_sub_le hK hP hL hL' (Nat.zero_le r) ω

end Tangent

/-! ### Convergence of tilted averages of functions of exponential growth -/

section Growth

variable {A : Type*} {F : Filter A} [F.IsCountablyGenerated]
  {K : ℝ} {L : A → Branch M r → ℝ} {L₀ : Branch M r → ℝ}

lemma integral_exp_tendsto_growth (hP : ExpMom P) {G : A → Branch M r → ℝ} {G₀ : Branch M r → ℝ}
    (hG : ∀ᶠ a in F, LipB K (G a)) (hlim : ∀ ω, Tendsto (fun a => G a ω) F (𝓝 (G₀ ω)))
    {φ : A → Branch M r → ℝ} {φ₀ : Branch M r → ℝ} {C c : ℝ}
    (hφ : ∀ᶠ a in F, Measurable (φ a) ∧ ∀ ω, |φ a ω| ≤ C * exp (c * ∑ i, ‖ω i‖))
    (hφl : ∀ ω, Tendsto (fun a => φ a ω) F (𝓝 (φ₀ ω))) :
    Tendsto (fun a => ∫ ω, exp (G a ω) * φ a ω ∂brLaw P r) F (𝓝 (∫ ω, exp (G₀ ω) * φ₀ ω ∂brLaw P r)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => exp (|G₀ 0| + 1) * C * exp ((K + c) * ∑ i, ‖ω i‖)) ?_ ?_
    ((integrable_exp_sum hP (K + c)).const_mul _) (Eventually.of_forall fun ω => ?_)
  · filter_upwards [hG, hφ] with a h1 h2
    exact ((Real.continuous_exp.comp h1.continuous).measurable.mul h2.1).aestronglyMeasurable
  · filter_upwards [hG, hφ, eventually_abs_le (hlim 0)] with a h1 h2 h3
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have h4 : exp (G a ω) ≤ exp (|G₀ 0| + 1) * exp (K * ∑ i, ‖ω i‖) := by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      linarith [h1.abs_le ω, le_abs_self (G a ω)]
    refine (mul_le_mul h4 (h2.2 ω) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [add_mul K c, exp_add (K * _)]; ring
  · exact ((Real.continuous_exp.tendsto _).comp (hlim ω)).mul (hφl ω)

variable (hK : 0 ≤ K) (hP : ExpMom P) (hL : ∀ᶠ a in F, LipB K (L a)) (hL₀ : LipB K L₀)
  (hlim : ∀ ω, Tendsto (fun a => L a ω) F (𝓝 (L₀ ω))) {φ : A → Branch M r → ℝ} {φ₀ : Branch M r → ℝ} {C c : ℝ}
  (hC : 0 ≤ C) (hc : 0 ≤ c) (hφ : ∀ᶠ a in F, Measurable (φ a) ∧ ∀ ω, |φ a ω| ≤ C * exp (c * ∑ i, ‖ω i‖))
  (hφl : ∀ ω, Tendsto (fun a => φ a ω) F (𝓝 (φ₀ ω)))
include hK hP hL hL₀ hlim hφ hφl

include hC hc in
lemma dcond_tendsto_growth (l : ℕ) (ω : Branch M r) :
    Tendsto (fun a => dcond P (L a) l (φ a) ω) F (𝓝 (dcond P L₀ l φ₀ ω)) := by
  have hm : Measurable fun ω' : Branch M r => spl ω ω' l := (measurable_glue _).comp measurable_prodMk_left
  simp only [dcond, prod_Wt]
  refine integral_exp_tendsto_growth (K := KW r K) hP ?_
    (fun ω' => lgW_tendsto hK hP hL hL₀ hlim (Ioc_sub l r) (spl ω ω' l)) (C := C * exp (c * ∑ i, ‖ω i‖)) (c := c) ?_
    fun ω' => hφl (spl ω ω' l)
  · filter_upwards [hL] with a h
    exact (lgW_lip hK hP h (Ioc_sub l r)).spl (KW_nonneg hK) ω l
  · filter_upwards [hφ] with a h
    refine ⟨h.1.comp hm, fun ω' => (h.2 _).trans ?_⟩
    rw [mul_assoc, ← exp_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)) hC
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i : ℕ) ≤ l <;> simp [spl, hi]

lemma tlt_tendsto_growth : Tendsto (fun a => tlt P (L a) (φ a)) F (𝓝 (tlt P L₀ φ₀)) := by
  simp only [tlt, prod_Wt]
  exact integral_exp_tendsto_growth (K := KW r K) hP (hL.mono fun a h => lgW_lip hK hP h subset_rfl)
    (lgW_tendsto hK hP hL hL₀ hlim subset_rfl) hφ hφl

end Growth

/-! ### Derivatives in a parameter -/

/-- A squeeze for derivatives: if `f s − f s₀` lies between `(s − s₀)a(s)` and `(s − s₀)b(s)` (in the order given by the
sign of `s − s₀`) and `a, b → d`, then `f'(s₀) = d`. -/
lemma hasDerivAt_of_squeeze {f a b : ℝ → ℝ} {s₀ d : ℝ} (h1 : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) * a s ≤ f s - f s₀)
    (h2 : ∀ᶠ s in 𝓝[≠] s₀, f s - f s₀ ≤ (s - s₀) * b s) (ha : Tendsto a (𝓝[≠] s₀) (𝓝 d))
    (hb : Tendsto b (𝓝[≠] s₀) (𝓝 d)) : HasDerivAt f d s₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmin : Tendsto (fun s => min (a s) (b s)) (𝓝[≠] s₀) (𝓝 d) := by simpa using ha.min hb
  have hmax : Tendsto (fun s => max (a s) (b s)) (𝓝[≠] s₀) (𝓝 d) := by simpa using ha.max hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
  · filter_upwards [h1, h2, self_mem_nhdsWithin] with s h1 h2 hs
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hs : s - s₀ ≠ 0) with hs' | hs'
    · refine (min_le_right _ _).trans ?_
      rw [le_div_iff_of_neg hs']; linarith
    · refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ hs']; linarith
  · filter_upwards [h1, h2, self_mem_nhdsWithin] with s h1 h2 hs
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hs : s - s₀ ≠ 0) with hs' | hs'
    · refine le_trans ?_ (le_max_left _ _)
      rw [div_le_iff_of_neg hs']; linarith
    · refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ hs']; linarith

lemma dcond_smul_fun (L φ : Branch M r → ℝ) (c : ℝ) (l : ℕ) (ω : Branch M r) :
    dcond P L l (fun ω => c * φ ω) ω = c * dcond P L l φ ω := by
  simp only [dcond, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; ring)

section Deriv

variable {K : ℝ} (hK : 0 ≤ K) (hP : ExpMom P) {L : ℝ → Branch M r → ℝ} {D : Branch M r → ℝ} {s₀ C c : ℝ}
  (hL : ∀ᶠ s in 𝓝 s₀, LipB K (L s)) (hC : 0 ≤ C) (hc : 0 ≤ c)
  (hq : ∀ᶠ s in 𝓝 s₀, ∀ ω, |L s ω - L s₀ ω| ≤ |s - s₀| * (C * exp (c * ∑ i, ‖ω i‖)))
  (hD : ∀ ω, HasDerivAt (fun s => L s ω) (D ω) s₀)
include hK hP hL hC hc hq hD

/-- Every level of the recursion is differentiable, with derivative the conditional tilted average. -/
theorem hasDerivAt_xrec_leaf {l : ℕ} (hl : l ≤ r) (ω : Branch M r) :
    HasDerivAt (fun s => Xrec P (L s) (r - l) ω) (dcond P (L s₀) l D ω) s₀ := by
  have hL₀ : LipB K (L s₀) := hL.self_of_nhds
  have hL' : ∀ᶠ s in 𝓝[≠] s₀, LipB K (L s) := hL.filter_mono nhdsWithin_le_nhds
  have hq' := hq.filter_mono (nhdsWithin_le_nhds (s := {s₀}ᶜ))
  let q : ℝ → Branch M r → ℝ := fun s ω => (s - s₀)⁻¹ * (L s ω - L s₀ ω)
  have hql : ∀ ω, Tendsto (fun s => q s ω) (𝓝[≠] s₀) (𝓝 (D ω)) := fun ω => by
    refine ((hasDerivAt_iff_tendsto_slope.1 (hD ω))).congr fun s => ?_
    simp only [q, slope_def_field, div_eq_inv_mul]
  have hqb : ∀ᶠ s in 𝓝[≠] s₀, Measurable (q s) ∧ ∀ ω, |q s ω| ≤ C * exp (c * ∑ i, ‖ω i‖) := by
    filter_upwards [hL', hq', self_mem_nhdsWithin] with s h1 h2 hs
    have hs0 : 0 < |s - s₀| := abs_pos.2 (sub_ne_zero.2 hs)
    refine ⟨((h1.continuous.sub hL₀.continuous).measurable).const_mul _, fun ω => ?_⟩
    simp only [q]
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ hs0]; exact h2 ω
  have hlim : ∀ ω, Tendsto (fun s => L s ω) (𝓝[≠] s₀) (𝓝 (L s₀ ω)) := fun ω =>
    (hD ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have e : ∀ {s}, s ≠ s₀ → ∀ L', dcond P L' l (fun ω => L s ω - L s₀ ω) ω = (s - s₀) * dcond P L' l (q s) ω :=
    fun {s} hs L' => by
      rw [← dcond_smul_fun]
      congr 1; funext ω
      simp only [q]; rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hs), one_mul]
  refine hasDerivAt_of_squeeze (a := fun s => dcond P (L s₀) l (q s) ω) (b := fun s => dcond P (L s) l (q s) ω) ?_ ?_
    (dcond_tendsto_growth hK hP (Eventually.of_forall fun _ => hL₀) hL₀ (fun ω => tendsto_const_nhds) hC hc hqb hql l ω)
    (dcond_tendsto_growth hK hP hL' hL₀ hlim hC hc hqb hql l ω)
  · filter_upwards [hL', self_mem_nhdsWithin] with s h1 hs
    rw [← e hs]
    exact dcond_sub_le hK hP hL₀ h1 hl ω
  · filter_upwards [hL', self_mem_nhdsWithin] with s h1 hs
    rw [← e hs]
    have h2 := dcond_sub_le hK hP h1 hL₀ hl ω
    have h3 : dcond P (L s) l (fun ω => L s₀ ω - L s ω) ω = -dcond P (L s) l (fun ω => L s ω - L s₀ ω) ω := by
      have := dcond_smul_fun (P := P) (L s) (fun ω => L s ω - L s₀ ω) (-1) l ω
      simp only [neg_mul, one_mul, neg_sub] at this; exact this
    rw [h3] at h2; linarith

theorem hasDerivAt_casc_leaf : HasDerivAt (fun s => casc P (L s)) (tlt P (L s₀) D) s₀ := by
  have hL₀ : LipB K (L s₀) := hL.self_of_nhds
  have hL' : ∀ᶠ s in 𝓝[≠] s₀, LipB K (L s) := hL.filter_mono nhdsWithin_le_nhds
  have hq' := hq.filter_mono (nhdsWithin_le_nhds (s := {s₀}ᶜ))
  let q : ℝ → Branch M r → ℝ := fun s ω => (s - s₀)⁻¹ * (L s ω - L s₀ ω)
  have hql : ∀ ω, Tendsto (fun s => q s ω) (𝓝[≠] s₀) (𝓝 (D ω)) := fun ω => by
    refine ((hasDerivAt_iff_tendsto_slope.1 (hD ω))).congr fun s => ?_
    simp only [q, slope_def_field, div_eq_inv_mul]
  have hqb : ∀ᶠ s in 𝓝[≠] s₀, Measurable (q s) ∧ ∀ ω, |q s ω| ≤ C * exp (c * ∑ i, ‖ω i‖) := by
    filter_upwards [hL', hq', self_mem_nhdsWithin] with s h1 h2 hs
    have hs0 : 0 < |s - s₀| := abs_pos.2 (sub_ne_zero.2 hs)
    refine ⟨((h1.continuous.sub hL₀.continuous).measurable).const_mul _, fun ω => ?_⟩
    simp only [q]
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ hs0]; exact h2 ω
  have hlim : ∀ ω, Tendsto (fun s => L s ω) (𝓝[≠] s₀) (𝓝 (L s₀ ω)) := fun ω =>
    (hD ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have e : ∀ {s}, s ≠ s₀ → ∀ L', tlt P L' (fun ω => L s ω - L s₀ ω) = (s - s₀) * tlt P L' (q s) :=
    fun {s} hs L' => by
      rw [← tlt_const_mul]
      congr 1; funext ω
      simp only [q]; rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hs), one_mul]
  refine hasDerivAt_of_squeeze (a := fun s => tlt P (L s₀) (q s)) (b := fun s => tlt P (L s) (q s)) ?_ ?_
    (tlt_tendsto_growth hK hP (Eventually.of_forall fun _ => hL₀) hL₀ (fun ω => tendsto_const_nhds) hqb hql)
    (tlt_tendsto_growth hK hP hL' hL₀ hlim hqb hql)
  · filter_upwards [hL', self_mem_nhdsWithin] with s h1 hs
    rw [← e hs]
    exact tlt_sub_le hK hP hL₀ h1
  · filter_upwards [hL', self_mem_nhdsWithin] with s h1 hs
    rw [← e hs]
    have h2 := tlt_sub_le hK hP h1 hL₀
    have h3 : tlt P (L s) (fun ω => L s₀ ω - L s ω) = -tlt P (L s) (fun ω => L s ω - L s₀ ω) := by
      have := tlt_const_mul (P := P) (L s) (fun ω => L s ω - L s₀ ω) (-1)
      simp only [neg_mul, one_mul, neg_sub] at this; exact this
    rw [h3] at h2; linarith

end Deriv

/-! ### The leaf -/

section LeafDeriv

variable {π₀ : Measure S} [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0)
include hπ₀

/-- Jensen's inequality at a leaf, for two bounded exponents. -/
lemma leaf_sub_le {h h' : S → ℝ} {B : ℝ} (hm : Measurable h) (hm' : Measurable h') (hb : ∀ s, |h s| ≤ B)
    (hb' : ∀ s, |h' s| ≤ B) : ∫ s, (h' s - h s) ∂π₀.tilted h ≤
      log (∫ s, exp (h' s) ∂π₀) - log (∫ s, exp (h s) ∂π₀) := by
  have : NeZero π₀ := ⟨hπ₀⟩
  have hi : ∀ {h : S → ℝ}, Measurable h → (∀ s, |h s| ≤ B) → Integrable (fun s => exp (h s)) π₀ := fun {h} hm hb =>
    (integrable_const (exp B)).mono' hm.exp.aestronglyMeasurable (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_exp.2 ((le_abs_self _).trans (hb s)))
  have i1 := hi hm hb
  have i2 := hi hm' hb'
  have p1 := integral_exp_pos i1
  have p2 := integral_exp_pos i2
  set Z := ∫ s, exp (h s) ∂π₀
  set Z' := ∫ s, exp (h' s) ∂π₀
  set c := log (Z' / Z)
  have hc : exp c = Z' / Z := exp_log (div_pos p2 p1)
  have i3 : Integrable (fun s => exp (h s) * (h' s - h s)) π₀ :=
    (integrable_const (exp B * (B + B))).mono' (hm.exp.mul (hm'.sub hm)).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul (exp_le_exp.2 ((le_abs_self _).trans (hb s)))
          ((abs_sub _ _).trans (add_le_add (hb' s) (hb s))) (abs_nonneg _) (exp_pos _).le)
  set I := ∫ s, exp (h s) * (h' s - h s) ∂π₀
  have key : exp c * ((1 - c) * Z + I) ≤ Z' := by
    have e : exp c * ((1 - c) * Z + I) = ∫ s, exp c * ((1 - c) * exp (h s) + exp (h s) * (h' s - h s)) ∂π₀ := by
      rw [integral_const_mul, integral_add (i1.const_mul _) i3, integral_const_mul]
    rw [e]
    refine integral_mono (((i1.const_mul _).add i3).const_mul _) i2 fun s => ?_
    dsimp only
    have h2 := add_one_le_exp ((h' s - h s) - c)
    have h3 : exp (h' s) = exp c * exp (h s) * exp ((h' s - h s) - c) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [h3]
    have := mul_le_mul_of_nonneg_left h2 (mul_pos (exp_pos c) (exp_pos (h s))).le
    linarith
  have h5 : (1 - c) * Z + I ≤ Z := by
    rw [hc] at key
    have h6 : Z' / Z * ((1 - c) * Z + I) ≤ Z' / Z * Z := by rwa [div_mul_cancel₀ _ p1.ne']
    exact le_of_mul_le_mul_left h6 (div_pos p2 p1)
  have e2 : ∫ s, (h' s - h s) ∂π₀.tilted h = Z⁻¹ * I := by
    rw [integral_tilted, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only [smul_eq_mul]; ring)
  rw [e2, ← log_div p2.ne' p1.ne']
  have h7 : I ≤ c * Z := by linarith
  calc Z⁻¹ * I ≤ Z⁻¹ * (c * Z) := mul_le_mul_of_nonneg_left h7 (inv_pos.2 p1).le
    _ = c := by field_simp

/-- `|log ∫ e^{h'} − log ∫ e^h| ≤ sup |h' − h|`. -/
lemma leaf_abs_sub_le {h h' : S → ℝ} {B D : ℝ} (hm : Measurable h) (hm' : Measurable h') (hb : ∀ s, |h s| ≤ B)
    (hb' : ∀ s, |h' s| ≤ B) (hD : ∀ s, |h' s - h s| ≤ D) :
    |log (∫ s, exp (h' s) ∂π₀) - log (∫ s, exp (h s) ∂π₀)| ≤ D := by
  have : NeZero π₀ := ⟨hπ₀⟩
  have hi : ∀ {h : S → ℝ}, Measurable h → (∀ s, |h s| ≤ B) → Integrable (fun s => exp (h s)) π₀ := fun {h} hm hb =>
    (integrable_const (exp B)).mono' hm.exp.aestronglyMeasurable (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_le_exp.2 ((le_abs_self _).trans (hb s)))
  have low : ∀ {h h' : S → ℝ}, Measurable h → Measurable h' → (∀ s, |h s| ≤ B) → (∀ s, |h' s| ≤ B) →
      (∀ s, |h' s - h s| ≤ D) → -D ≤ log (∫ s, exp (h' s) ∂π₀) - log (∫ s, exp (h s) ∂π₀) :=
    fun {h h'} hm hm' hb hb' hD => by
      refine le_trans ?_ (leaf_sub_le hπ₀ hm hm' hb hb')
      have := isProbabilityMeasure_tilted (hi hm hb)
      have := norm_integral_le_of_norm_le_const (μ := π₀.tilted h) (f := fun s => h' s - h s) (C := D)
        (Eventually.of_forall hD)
      simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact neg_le_of_abs_le this
  have a := low hm hm' hb hb' hD
  have b := low hm' hm hb' hb fun s => by rw [abs_sub_comm]; exact hD s
  exact _root_.abs_le.2 ⟨a, by linarith⟩

variable {H : ℝ → Branch M r → S → ℝ} {H' : Branch M r × S → ℝ} {K C₀ s₀ C c : ℝ}
  (hP : ExpMom P) (hH : ∀ᶠ s in 𝓝 s₀, HOK (H s) K C₀) (hC : 0 ≤ C) (hc : 0 ≤ c)
  (hq : ∀ᶠ s in 𝓝 s₀, ∀ ω x, |H s ω x - H s₀ ω x| ≤ |s - s₀| * (C * exp (c * ∑ i, ‖ω i‖)))
  (hD : ∀ ω x, HasDerivAt (fun s => H s ω x) (H' (ω, x)) s₀)
include hH hq hD

lemma hasDerivAt_leaf (ω : Branch M r) :
    HasDerivAt (fun s => lfE π₀ (H s) ω) (av π₀ (H s₀) H' ω) s₀ := by
  have h₀ := hH.self_of_nhds
  set B := C₀ + K * ∑ i, ‖ω i‖
  have hH' := hH.filter_mono (nhdsWithin_le_nhds (s := {s₀}ᶜ))
  have hq' := hq.filter_mono (nhdsWithin_le_nhds (s := {s₀}ᶜ))
  have hm : ∀ {s}, HOK (H s) K C₀ → Measurable (H s ω) := fun h => h.meas.comp measurable_prodMk_left
  let q : ℝ → S → ℝ := fun s x => (s - s₀)⁻¹ * (H s ω x - H s₀ ω x)
  have hql : ∀ x, Tendsto (fun s => q s x) (𝓝[≠] s₀) (𝓝 (H' (ω, x))) := fun x => by
    refine ((hasDerivAt_iff_tendsto_slope.1 (hD ω x))).congr fun s => ?_
    simp only [q, slope_def_field, div_eq_inv_mul]
  have hqm : ∀ᶠ s in 𝓝[≠] s₀, AEStronglyMeasurable (q s) π₀ := hH'.mono fun s h =>
    (((hm h).sub (hm h₀)).const_mul _).aestronglyMeasurable
  have hqb : ∀ᶠ s in 𝓝[≠] s₀, ∀ᵐ x ∂π₀, |q s x| ≤ C * exp (c * ∑ i, ‖ω i‖) := by
    filter_upwards [hq', self_mem_nhdsWithin] with s h2 hs
    have hs0 : 0 < |s - s₀| := abs_pos.2 (sub_ne_zero.2 hs)
    refine Eventually.of_forall fun x => ?_
    simp only [q]
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ hs0]; exact h2 ω x
  have hlim : ∀ x, Tendsto (fun s => H s ω x) (𝓝[≠] s₀) (𝓝 (H s₀ ω x)) := fun x =>
    (hD ω x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have e : ∀ {s}, s ≠ s₀ → ∀ h, ∫ x, (H s ω x - H s₀ ω x) ∂π₀.tilted h = (s - s₀) * ∫ x, q s x ∂π₀.tilted h :=
    fun {s} hs h => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [q]; rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hs), one_mul]
  refine hasDerivAt_of_squeeze (a := fun s => ∫ x, q s x ∂π₀.tilted (H s₀ ω)) (b := fun s => ∫ x, q s x ∂π₀.tilted (H s ω))
    ?_ ?_ ?_ ?_
  · filter_upwards [hH', self_mem_nhdsWithin] with s h1 hs
    rw [← e hs]
    exact leaf_sub_le hπ₀ (hm h₀) (hm h1) (h₀.abs_le ω) (h1.abs_le ω)
  · filter_upwards [hH', self_mem_nhdsWithin] with s h1 hs
    rw [← e hs]
    have h2 := leaf_sub_le hπ₀ (hm h1) (hm h₀) (h1.abs_le ω) (h₀.abs_le ω)
    have h3 : ∫ x, (H s₀ ω x - H s ω x) ∂π₀.tilted (H s ω) = -∫ x, (H s ω x - H s₀ ω x) ∂π₀.tilted (H s ω) := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
    rw [h3] at h2
    simp only [lfE]; linarith
  · exact (av_tendsto hπ₀ (h := fun _ => H s₀ ω) (B := B) (Eventually.of_forall fun _ => (hm h₀).aestronglyMeasurable)
      (hm h₀).aestronglyMeasurable (Eventually.of_forall fun _ => Eventually.of_forall (h₀.abs_le ω))
      (Eventually.of_forall (h₀.abs_le ω)) (Eventually.of_forall fun _ => tendsto_const_nhds) hqm hqb
      (Eventually.of_forall hql)).2
  · exact (av_tendsto hπ₀ (h := fun s => H s ω) (B := B) (hH'.mono fun s h => (hm h).aestronglyMeasurable)
      (hm h₀).aestronglyMeasurable (hH'.mono fun s h => Eventually.of_forall (h.abs_le ω))
      (Eventually.of_forall (h₀.abs_le ω)) (Eventually.of_forall hlim) hqm hqb (Eventually.of_forall hql)).2

include hP hC hc

/-- **Derivative of the recursion** along a family of exponents: `∂_s X_l = Ẽ[⟨∂_sH⟩ | 𝒢_l]`. -/
theorem hasDerivAt_xrec {l : ℕ} (hl : l ≤ r) (ω : Branch M r) :
    HasDerivAt (fun s => Xrec P (lfE π₀ (H s)) (r - l) ω) (dcond P (lfE π₀ (H s₀)) l (av π₀ (H s₀) H') ω) s₀ := by
  have h₀ := hH.self_of_nhds
  refine hasDerivAt_xrec_leaf h₀.hK hP (hH.mono fun s h => h.lfE_lip hπ₀) hC hc ?_ (hasDerivAt_leaf hπ₀ hH hq hD) hl ω
  filter_upwards [hH, hq] with s h1 h2 ω
  exact leaf_abs_sub_le hπ₀ (h₀.meas.comp measurable_prodMk_left) (h1.meas.comp measurable_prodMk_left)
    (h₀.abs_le ω) (h1.abs_le ω) (h2 ω)

/-- **Derivative of the free energy** along a family of exponents: `∂_s E X_0 = Ẽ⟨∂_sH⟩`. -/
theorem hasDerivAt_casc :
    HasDerivAt (fun s => casc P (lfE π₀ (H s))) (tlt P (lfE π₀ (H s₀)) (av π₀ (H s₀) H')) s₀ := by
  have h₀ := hH.self_of_nhds
  refine hasDerivAt_casc_leaf h₀.hK hP (hH.mono fun s h => h.lfE_lip hπ₀) hC hc ?_ (hasDerivAt_leaf hπ₀ hH hq hD)
  filter_upwards [hH, hq] with s h1 h2 ω
  exact leaf_abs_sub_le hπ₀ (h₀.meas.comp measurable_prodMk_left) (h1.meas.comp measurable_prodMk_left)
    (h₀.abs_le ω) (h1.abs_le ω) (h2 ω)

end LeafDeriv

end GaussianComparison.Cascade
