import GaussianComparison.Limit.HierCoupDet

/-!
# The coupled code: lower bound for the leaf integral

`ZC` is the leaf integral of the coupled code after rotating the root directions to the first basis vectors. The main
result `coup_lower_pt` bounds it from below with probability tending to one, by the second moment lemma `count_lower`
applied to pairs `(R_i, b_i)`.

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

/-! ### Definitions -/

variable {n p : ℕ}

/-- `√n |√B₀ s√n e₀ + √(1−B₀) y − β b|`. -/
def tY (hn : 0 < n) (B0 β s : ℝ) (y : Fin n → ℝ) (b : Mat n 1) : ℝ :=
  √n * √(∑ k, (√B0 * (s * √n * e0 hn k) + √(1 - B0) * y k - β * b k 0) ^ 2)

/-- The exponent of the leaf integral at a codeword `(R, b)`. -/
def tC (hn : 0 < n) (hp : 0 < p) (k κ a τ B0 β s : ℝ) (x : (Fin p → ℝ) × (Fin n → ℝ)) (u : Mat p 1 × Mat n 1) : ℝ :=
  k * tX hp a τ x.1 u.1 - κ * tY hn B0 β s x.2 u.2

/-- The leaf integral. -/
def ZC {M : ℕ} (hn : 0 < n) (hp : 0 < p) (k κ a τ B0 β s : ℝ) (c : Fin M → Mat p 1 × Mat n 1) : ℝ :=
  ∫ x, exp (⨆ i, tC hn hp k κ a τ B0 β s x (c i)) ∂(gaussPi p).prod (gaussPi n)

/-- The law of the coupled code. -/
def pcode (n p M : ℕ) : Measure (Fin M → Mat p 1 × Mat n 1) := Measure.pi fun _ => (shellUnif p).prod (shellUnif n)

lemma isProb_pcode (n p M : ℕ) : IsProbabilityMeasure (pcode n p M) := by
  have := isProbabilityMeasure_shellUnif p
  have := isProbabilityMeasure_shellUnif n
  unfold pcode; infer_instance

lemma tY_nonneg (hn : 0 < n) (B0 β s : ℝ) (y : Fin n → ℝ) (b : Mat n 1) : 0 ≤ tY hn B0 β s y b :=
  mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

lemma measurable_tY2 (hn : 0 < n) (B0 β s : ℝ) : Measurable fun x : (Fin n → ℝ) × Mat n 1 => tY hn B0 β s x.1 x.2 := by
  have h : ∀ k, Measurable fun x : (Fin n → ℝ) × Mat n 1 => x.2 k 0 := fun k => (measurable_mat_entry k 0).comp measurable_snd
  have h2 : ∀ k, Measurable fun x : (Fin n → ℝ) × Mat n 1 => x.1 k := fun k => (measurable_pi_apply k).comp measurable_fst
  unfold tY
  exact ((Finset.measurable_sum _ fun k _ =>
    (((((h2 k).const_mul _).const_add _).sub ((h k).const_mul β))).pow_const 2).sqrt).const_mul _

lemma measurable_tC2 (hn : 0 < n) (hp : 0 < p) (k κ a τ B0 β s : ℝ) :
    Measurable fun x : ((Fin p → ℝ) × (Fin n → ℝ)) × (Mat p 1 × Mat n 1) => tC hn hp k κ a τ B0 β s x.1 x.2 := by
  have h1 := (measurable_tX2 hp a τ).comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd) :
    Measurable fun x : ((Fin p → ℝ) × (Fin n → ℝ)) × (Mat p 1 × Mat n 1) => (x.1.1, x.2.1))
  have h2 := (measurable_tY2 hn B0 β s).comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd) :
    Measurable fun x : ((Fin p → ℝ) × (Fin n → ℝ)) × (Mat p 1 × Mat n 1) => (x.1.2, x.2.2))
  simp only [Function.comp_def] at h1 h2
  unfold tC
  exact (h1.const_mul k).sub (h2.const_mul κ)

lemma measurable_supC {M : ℕ} (hn : 0 < n) (hp : 0 < p) (k κ a τ B0 β s : ℝ) :
    Measurable fun x : (Fin M → Mat p 1 × Mat n 1) × ((Fin p → ℝ) × (Fin n → ℝ)) =>
      ⨆ i, tC hn hp k κ a τ B0 β s x.2 (x.1 i) := by
  refine Measurable.iSup fun i => ?_
  have h := (measurable_tC2 hn hp k κ a τ B0 β s).comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst) :
    Measurable fun x : (Fin M → Mat p 1 × Mat n 1) × ((Fin p → ℝ) × (Fin n → ℝ)) => (x.2, x.1 i))
  simp only [Function.comp_def] at h
  exact h

lemma measurable_supC_left {M : ℕ} (hn : 0 < n) (hp : 0 < p) (k κ a τ B0 β s : ℝ) (c : Fin M → Mat p 1 × Mat n 1) :
    Measurable fun x : (Fin p → ℝ) × (Fin n → ℝ) => ⨆ i, tC hn hp k κ a τ B0 β s x (c i) := by
  have h := (measurable_supC (M := M) hn hp k κ a τ B0 β s).comp (measurable_const.prodMk measurable_id :
    Measurable fun x : (Fin p → ℝ) × (Fin n → ℝ) => (c, x))
  simp only [Function.comp_def] at h
  exact h

lemma measurable_ZC {M : ℕ} (hn : 0 < n) (hp : 0 < p) (k κ a τ B0 β s : ℝ) :
    Measurable fun c : Fin M → Mat p 1 × Mat n 1 => ZC hn hp k κ a τ B0 β s c :=
  ((measurable_supC hn hp k κ a τ B0 β s).exp.stronglyMeasurable.integral_prod_right'
    (ν := (gaussPi p).prod (gaussPi n))).measurable

lemma supC_le {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {k κ a τ B0 β s : ℝ} (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (c : Fin M → Mat p 1 × Mat n 1) (x : (Fin p → ℝ) × (Fin n → ℝ)) :
    ⨆ i, tC hn hp k κ a τ B0 β s x (c i) ≤ k * ⨆ i, tX hp a τ x.1 (c i).1 := by
  refine ciSup_le fun i => ?_
  have h1 := mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range fun i => tX hp a τ x.1 (c i).1).bddAbove i) hk
  have h2 := mul_nonneg hκ (tY_nonneg hn B0 β s x.2 (c i).2)
  unfold tC; linarith

lemma integrable_ZC {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {k κ a τ B0 β s : ℝ} (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (c : Fin M → Mat p 1 × Mat n 1) :
    Integrable (fun x => exp (⨆ i, tC hn hp k κ a τ B0 β s x (c i))) ((gaussPi p).prod (gaussPi n)) := by
  have h := (integrable_Ztl hp k a τ (fun i => (c i).1)).comp_fst (gaussPi n)
  refine h.mono' (measurable_supC_left hn hp k κ a τ B0 β s c).exp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.2 (supC_le hn hp hk hκ c x)

/-! ### The value of the `h` part -/

/-- `|√B₀ s√n e₀ + √(1−B₀) y − β b|²` in the coordinates of the first axis. -/
lemma tY_sq (hn : 0 < n) {B0 β s : ℝ} (hB : B0 ≤ 1) (y : Fin n → ℝ) {b : Mat n 1} (hb : sqn b = n) :
    ∑ k, (√B0 * (s * √n * e0 hn k) + √(1 - B0) * y k - β * b k 0) ^ 2 =
      (√B0 * s * √n + √(1 - B0) * y ⟨0, hn⟩) ^ 2 + (1 - B0) * pn2 hn y + β ^ 2 * n -
        2 * β * ((√B0 * s * √n + √(1 - B0) * y ⟨0, hn⟩) * b ⟨0, hn⟩ 0 + √(1 - B0) * pz hn y b) := by
  have hσ : √(1 - B0) ^ 2 = 1 - B0 := sq_sqrt (by linarith)
  set A := √B0 * s * √n
  set σ := √(1 - B0)
  have he : ∀ f : Fin n → ℝ, ∑ k, e0 hn k * f k = f ⟨0, hn⟩ := fun f => by simp [e0, Pi.single_apply]
  have h1 : ∀ k, (√B0 * (s * √n * e0 hn k) + σ * y k - β * b k 0) ^ 2 =
      A ^ 2 * e0 hn k ^ 2 + σ ^ 2 * y k ^ 2 + β ^ 2 * b k 0 ^ 2 + 2 * A * σ * (e0 hn k * y k) -
        2 * A * β * (e0 hn k * b k 0) - 2 * σ * β * (y k * b k 0) := fun k => by simp only [A]; ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_e0_sq, he, he fun k => b k 0, ← sqn_eq, hb, pz, pn2, ip, ← hσ]
  ring

/-- The value of the `h` part on the leaf event. -/
lemma leafY_value (hn : 0 < n) {B0 β d d' ζ ζ' μ B : ℝ} (hB : B0 ≤ 1) (hβ : 0 ≤ β) (hd0 : 0 ≤ d)
    (hc : 0 ≤ √B0 + √(1 - B0) * ζ) (hμ : 0 < μ) {y : Fin n → ℝ} {b : Mat n 1} (hy : y ∈ Gz hn ζ B)
    (hy' : y ⟨0, hn⟩ ≤ √n * ζ') (hb : b ∈ Iv hn d d') (hE : (y, b) ∈ Ez hn μ) (hbn : sqn b = n) :
    tY hn B0 β 1 y b ≤ n * √((√B0 + √(1 - B0) * ζ') ^ 2 + (1 - B0) * B + β ^ 2 -
      2 * β * ((√B0 + √(1 - B0) * ζ) * d + √(1 - B0) * (μ * √(1 - d' ^ 2)))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hσ0 : 0 ≤ √(1 - B0) := sqrt_nonneg _
  have hσ : √(1 - B0) ^ 2 = 1 - B0 := sq_sqrt (by linarith)
  have h1B : 0 ≤ 1 - B0 := by linarith
  have hb0 : 0 ≤ √n * d := by positivity
  have hD1 : √n * √(1 - d' ^ 2) ≤ √((n : ℝ) - b ⟨0, hn⟩ 0 ^ 2) := by
    rw [← Real.sqrt_mul hn0.le]
    refine Real.sqrt_le_sqrt ?_
    have h2 := pow_le_pow_left₀ (hb0.trans hb.1) hb.2 2
    rw [mul_pow, hsn2] at h2; linarith
  have h3 : n * (μ * √(1 - d' ^ 2)) ≤ pz hn y b := by
    refine le_trans ?_ (show √n * μ * √(n - b ⟨0, hn⟩ 0 ^ 2) ≤ pz hn y b from hE)
    calc n * (μ * √(1 - d' ^ 2)) = √n * μ * (√n * √(1 - d' ^ 2)) := by
          linear_combination (-(μ * √(1 - d' ^ 2))) * hsn2
      _ ≤ _ := mul_le_mul_of_nonneg_left hD1 (by positivity)
  set h0 := √B0 * 1 * √n + √(1 - B0) * y ⟨0, hn⟩ with hh0
  have h4 : √n * (√B0 + √(1 - B0) * ζ) ≤ h0 := by
    have := mul_le_mul_of_nonneg_left hy.1 hσ0
    rw [hh0]; linarith
  have h5 : h0 ≤ √n * (√B0 + √(1 - B0) * ζ') := by
    have := mul_le_mul_of_nonneg_left hy' hσ0
    rw [hh0]; linarith
  have h00 : 0 ≤ h0 := (mul_nonneg hsn.le hc).trans h4
  have h6 : h0 ^ 2 ≤ n * (√B0 + √(1 - B0) * ζ') ^ 2 := by
    have := pow_le_pow_left₀ h00 h5 2
    rwa [mul_pow, hsn2] at this
  have h7 : n * ((√B0 + √(1 - B0) * ζ) * d) ≤ h0 * b ⟨0, hn⟩ 0 := by
    calc n * ((√B0 + √(1 - B0) * ζ) * d) = (√n * (√B0 + √(1 - B0) * ζ)) * (√n * d) := by
          linear_combination (-((√B0 + √(1 - B0) * ζ) * d)) * hsn2
      _ ≤ _ := mul_le_mul h4 hb.1 hb0 h00
  have h8 := mul_le_mul_of_nonneg_left hy.2 h1B
  have h9 := mul_le_mul_of_nonneg_left (add_le_add h7 (mul_le_mul_of_nonneg_left h3 hσ0)) hβ
  rw [tY, tY_sq hn hB y hbn, ← hh0]
  have h10 : ∀ Q : ℝ, (n : ℝ) * √Q = √n * √(n * Q) := fun Q => by
    rw [Real.sqrt_mul hn0.le, ← mul_assoc, ← pow_two, hsn2]
  rw [h10]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hsn.le
  linarith

/-! ### The second moment -/

/-- The limiting exponent of the lower bound, before subtracting the slack. -/
def rY (B0 β d ζ m s η : ℝ) : ℝ :=
  √((√B0 + √(1 - B0) * (ζ + 2 * s * η)) ^ 2 + (1 - B0) * (m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2)) + β ^ 2 -
    2 * β * ((√B0 + √(1 - B0) * ζ) * d + √(1 - B0) * ((m - s * η) * √(1 - (d + η) ^ 2))))

def rV (a τ v ζ m s η : ℝ) : ℝ := a * v + τ * (ζ * v + (m - s * η) * √(1 - (v + η) ^ 2))

/-- Deterministic size/probability bookkeeping: the event of a good leaf gives a lower bound for `ZC`. -/
lemma ZC_ge {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {k κ a τ B0 β s T : ℝ} (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    {c : Fin M → Mat p 1 × Mat n 1} {D : Set ((Fin p → ℝ) × (Fin n → ℝ))} (hD : MeasurableSet D)
    (h : ∀ x ∈ D, ∃ i, T ≤ tC hn hp k κ a τ B0 β s x (c i)) :
    exp T * ((gaussPi p).prod (gaussPi n)).real D ≤ ZC hn hp k κ a τ B0 β s c := by
  have h1 : ∫ x, D.indicator (fun _ => exp T) x ∂(gaussPi p).prod (gaussPi n) ≤ ZC hn hp k κ a τ B0 β s c := by
    refine integral_mono ((integrable_const _).indicator hD) (integrable_ZC hn hp hk hκ c) fun x => ?_
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      obtain ⟨i, hi⟩ := h x hx
      exact exp_le_exp.2 (hi.trans (le_ciSup (Set.finite_range fun i => tC hn hp k κ a τ B0 β s x (c i)).bddAbove i))
    · rw [Set.indicator_of_notMem hx]; exact (exp_pos _).le
  rwa [integral_indicator_const _ hD, smul_eq_mul, mul_comm] at h1

lemma sizes_n {α : ℝ} {n p : ℕ → ℕ} (hα : 0 < α) (hs : Sizes α n p) : Tendsto n atTop atTop := by
  have h1 : Tendsto (fun j => (n j : ℝ) / p j * p j) atTop atTop :=
    hs.ratio.pos_mul_atTop hα (tendsto_natCast_atTop_atTop.comp hs.tend)
  refine tendsto_natCast_atTop_iff.1 (h1.congr fun j => ?_)
  have : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hs.pos j).2.ne'
  field_simp

lemma exp_neg_lim {x : ℝ} (A : ℝ) (hx : 0 < x) : Tendsto (fun p : ℕ => A * exp (-(p * x))) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hx))).const_mul A

set_option maxHeartbeats 1600000 in
/-- **Lower bound for the leaf integral**, at a fixed perturbation `η`. -/
lemma coup_lower_eta {α γ κ a τ B0 β v ζ m s d ζ' m' s' η J : ℝ} {n p : ℕ → ℕ} (hs : Sizes α n p) (hα : 0 < α)
    (hκ : 0 < κ) (ha : 0 ≤ a) (hτ : 0 < τ) (hB : B0 ≤ 1) (hβ : 0 ≤ β) (hη : 0 < η)
    (hv0 : 0 ≤ v) (hζ : 0 ≤ ζ) (hm : 0 < m) (hs0 : 0 < s) (hv1 : v + η < 1) (hμ : 0 < m - s * η)
    (hw : v ^ 2 + Wη v m s η ^ 2 < 1)
    (hd0 : 0 ≤ d) (hc : 0 ≤ √B0 + √(1 - B0) * ζ') (hm' : 0 < m') (hs0' : 0 < s') (hd1 : d + η < 1) (hμ' : 0 < m' - s' * η)
    (hw' : d ^ 2 + Wη d m' s' η ^ 2 < 1)
    {θ : ℝ} (hθγ : θ ≤ γ) (hθ0 : 0 < θ) (hθ1 : θ + 3 * ((1 + α) * η) ≤ C2 v (Wη v m s η) + α * C2 d (Wη d m' s' η))
    (hθ2 : Cf v + α * Cf d + 3 * ((1 + α) * η) ≤ θ)
    (hJ : J < κ * √α * rV a τ v ζ m s η - α * (κ * rY B0 β d ζ' m' s' η) + rateL ζ m s η + α * rateL ζ' m' s' η +
      θ - (Cf v + α * Cf d + (1 + α) * η)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hn : 0 < n j) (hp : 0 < p j),
      (pcode (n j) (p j) (Mcode γ (p j))).real
        {c | ZC hn hp (κ * √((n j : ℝ) / p j)) κ a τ B0 β 1 c < exp (p j * J)} ≤ ε := by
  set Δ := (1 + α) * η with hΔ
  have hΔ0 : 0 < Δ := by positivity
  have hnt := sizes_n hα hs
  set Bz := m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2) with hBz
  have hBz0 : 0 < Bz := by positivity
  set By := m' ^ 2 + s' ^ 2 + η * (2 * m' * s' + s' ^ 2) with hBy
  have hBy0 : 0 < By := by positivity
  have hη2 : Tendsto (fun p : ℕ => (2 + V4) / (η ^ 2 * p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  set t : ℕ → ℝ := fun j => (n j : ℝ) / p j with ht
  have htl : Tendsto t atTop (𝓝 α) := hs.ratio
  set C2z := C2 v (Wη v m s η) with hC2z
  set C2y := C2 d (Wη d m' s' η) with hC2y
  -- the ratio-dependent inequalities
  have r1 : ∀ᶠ j in atTop, Cf v + η + t j * (Cf d + η) < θ - Δ := by
    have h : Tendsto (fun j => Cf v + η + t j * (Cf d + η)) atTop (𝓝 (Cf v + η + α * (Cf d + η))) :=
      (htl.mul_const _).const_add _
    exact h.eventually_lt_const (by rw [hΔ] at *; linarith)
  have r2 : ∀ᶠ j in atTop, θ + Δ < C2z - η + t j * (C2y - η) := by
    have h : Tendsto (fun j => C2z - η + t j * (C2y - η)) atTop (𝓝 (C2z - η + α * (C2y - η))) :=
      (htl.mul_const _).const_add _
    exact h.eventually_const_lt (by rw [hΔ] at *; linarith)
  set X : ℕ → ℝ := fun j => κ * √(t j) * rV a τ v ζ m s η - t j * (κ * rY B0 β d ζ' m' s' η) + rateL ζ m s η +
      t j * rateL ζ' m' s' η + θ - (Cf v + η + t j * (Cf d + η)) with hX
  obtain ⟨g, hg0, r3⟩ : ∃ g > 0, ∀ᶠ j in atTop, J + g < X j := by
    have h : Tendsto X atTop (𝓝 (κ * √α * rV a τ v ζ m s η - α * (κ * rY B0 β d ζ' m' s' η) + rateL ζ m s η +
        α * rateL ζ' m' s' η + θ - (Cf v + η + α * (Cf d + η)))) := by
      have h1 : Tendsto (fun j => √(t j)) atTop (𝓝 √α) := (Real.continuous_sqrt.tendsto α).comp htl
      exact ((((((h1.const_mul κ).mul_const _).sub (htl.mul_const _)).add_const _).add (htl.mul_const _)).add_const _).sub
        ((htl.mul_const _).const_add _)
    obtain ⟨g, h1, h2⟩ := exists_between (sub_pos.2 hJ)
    refine ⟨g, h1, h.eventually_const_lt ?_⟩
    rw [hΔ] at h2; linarith
  filter_upwards [hs.tend.eventually (leaf_up (v' := v + η) hv0 (by linarith) hv1 hμ hBz0 hη hw),
    hnt.eventually (leaf_up (v' := d + η) hd0 (by linarith) hd1 hμ' hBy0 hη hw'),
    hs.tend.eventually (cap_window hv0 (show v < v + η by linarith) hv1 hη),
    hnt.eventually (cap_window hd0 (show d < d + η by linarith) hd1 hη),
    hs.tend.eventually (hη2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))),
    hnt.eventually (hη2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))), r1, r2, r3,
    hs.tend.eventually ((exp_neg_lim 4 hΔ0).eventually (ge_mem_nhds (half_pos hε))),
    hs.tend.eventually ((exp_neg_lim 8 hΔ0).eventually (ge_mem_nhds (half_pos hε))),
    hs.tend.eventually ((exp_neg_lim 16 hg0).eventually (ge_mem_nhds one_pos))]
    with j hup hup' hwin hwin' hV hV' q1 q2 q3 b1 b2 b3 hn hp
  generalize hNj : n j = N at *
  generalize hPj : p j = P at *
  have htj : t j = (N : ℝ) / P := by simp only [ht, hNj, hPj]
  rw [htj] at q1 q2
  simp only [hX, htj] at q3
  have hP0 : (0 : ℝ) < P := Nat.cast_pos.2 hp
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hn
  have hsP : √(P : ℝ) ^ 2 = P := Real.sq_sqrt hP0.le
  have hsN : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
  have hNP : (P : ℝ) * ((N : ℝ) / P) = N := by field_simp
  have := isProbabilityMeasure_shellUnif P
  have := isProbabilityMeasure_shellUnif N
  have : Nonempty (Fin (Mcode γ P)) := ⟨⟨0, Mcode_pos γ P⟩⟩
  -- the subset of codewords
  set M' : ℕ := ⌈exp (P * θ)⌉₊ with hM'
  have hMM : M' ≤ Mcode γ P := Nat.ceil_mono (exp_le_exp.2 (by
    rw [mul_comm γ]; exact mul_le_mul_of_nonneg_left hθγ hP0.le))
  have hM1 : exp (P * θ) ≤ M' := Nat.le_ceil _
  have hM2 : (M' : ℝ) ≤ 2 * exp (P * θ) := by
    have h1 := Nat.ceil_lt_add_one (exp_pos (P * θ)).le
    have h2 : 1 ≤ exp (P * θ) := Real.one_le_exp (by positivity)
    linarith
  set μ := (shellUnif P).prod (shellUnif N) with hμdef
  set ν := (gaussPi P).prod (gaussPi N) with hνdef
  set I : Set (Mat P 1 × Mat N 1) := Iv hp v (v + η) ×ˢ Iv hn d (d + η) with hI
  have hIm : MeasurableSet I := (measurableSet_Iv hp _ _).prod (measurableSet_Iv hn _ _)
  set q := μ.real I with hq
  have hqlow : exp (-(P * (Cf v + η + (N : ℝ) / P * (Cf d + η)))) ≤ q := by
    have h := hwin (e0 hp) (sum_e0_sq hp)
    have h' := hwin' (e0 hn) (sum_e0_sq hn)
    simp only [ip_e0] at h h'
    have e : q = (shellUnif P).real (Iv hp v (v + η)) * (shellUnif N).real (Iv hn d (d + η)) := measureReal_prod_prod _ _
    rw [e]
    refine le_trans (le_of_eq ?_) (mul_le_mul h h' (exp_pos _).le measureReal_nonneg)
    rw [← exp_add]; congr 1
    linear_combination (-(Cf d + η)) * hNP
  set E1 := Cf v + η + (N : ℝ) / P * (Cf d + η) with hE1
  have hMq : exp (P * (θ - E1)) ≤ M' * q := by
    calc exp (P * (θ - E1)) = exp (P * θ) * exp (-(P * E1)) := by rw [← exp_add]; congr 1; ring
      _ ≤ M' * q := mul_le_mul hM1 hqlow (exp_pos _).le (Nat.cast_nonneg _)
  have hMq0 : 0 < M' * q := (exp_pos _).trans_le hMq
  set y := (exp (P * rateL ζ m s η) / 2) * (exp (N * rateL ζ' m' s' η) / 2) with hy
  set pp := exp (-(P * (C2z - η))) * exp (-(N * (C2y - η))) with hpp
  set Gy : Set (Fin N → ℝ) := {y | y ∈ Gz hn ζ' By ∧ y ⟨0, hn⟩ ≤ √N * (ζ' + 2 * s' * η)} with hGy
  have hGym : MeasurableSet Gy := (measurableSet_Gz hn ζ' By).inter
    (measurableSet_le (measurable_pi_apply _) measurable_const)
  set G : Set ((Fin P → ℝ) × (Fin N → ℝ)) := Gz hp ζ Bz ×ˢ Gy with hG
  have hGm : MeasurableSet G := (measurableSet_Gz hp ζ Bz).prod hGym
  set E : Set (((Fin P → ℝ) × (Fin N → ℝ)) × (Mat P 1 × Mat N 1)) :=
    {x | (x.1.1, x.2.1) ∈ Ez hp (m - s * η) ∧ (x.1.2, x.2.2) ∈ Ez hn (m' - s' * η)} with hE
  have hEm : MeasurableSet E := by
    have h1 : Measurable fun x : ((Fin P → ℝ) × (Fin N → ℝ)) × (Mat P 1 × Mat N 1) => (x.1.1, x.2.1) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun x : ((Fin P → ℝ) × (Fin N → ℝ)) × (Mat P 1 × Mat N 1) => (x.1.2, x.2.2) :=
      (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
    exact (h1 (measurableSet_Ez hp _)).inter (h2 (measurableSet_Ez hn _))
  have hsqlt : ∀ {K : ℕ} (hK : 0 < K) {x : ℝ}, 0 ≤ x → x + η < 1 → ∀ {R : Mat K 1}, R ∈ Iv hK x (x + η) →
      R ⟨0, hK⟩ 0 ^ 2 < K := by
    intro K hK x hx hx1 R hR
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have h1 : 0 ≤ R ⟨0, hK⟩ 0 := (by positivity : 0 ≤ √K * x).trans hR.1
    have h2 := pow_le_pow_left₀ h1 hR.2 2
    rw [mul_pow, Real.sq_sqrt hK0.le] at h2
    have : (x + η) ^ 2 < 1 := by nlinarith
    nlinarith
  have hshell : ∀ᵐ u ∂μ, sqn u.1 = P ∧ sqn u.2 = N := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sqn_shellUnif hp),
      Measure.quasiMeasurePreserving_snd.ae (ae_sqn_shellUnif hn)] with u h1 h2 using ⟨h1, h2⟩
  have hae : ∀ᵐ u ∂μ, u ∈ I → y ≤ ν.real {z | z ∈ G ∧ (z, u) ∈ E} := by
    filter_upwards [hshell] with u hu huI
    have h1 := leaf_low2 (ζ := ζ) hp hs0 hm.le hη hV hu.1 (hsqlt hp hv0 hv1 huI.1)
    have h2 := leaf_low2 (ζ := ζ') hn hs0' hm'.le hη hV' hu.2 (hsqlt hn hd0 hd1 huI.2)
    have h3 : (gaussPi P).real {z | (z ∈ Gz hp ζ Bz ∧ z ⟨0, hp⟩ ≤ √P * (ζ + 2 * s * η)) ∧ (z, u.1) ∈ Ez hp (m - s * η)} ≤
        (gaussPi P).real {z | z ∈ Gz hp ζ Bz ∧ (z, u.1) ∈ Ez hp (m - s * η)} :=
      measureReal_mono fun _ h => ⟨h.1.1, h.2⟩
    have e : {z : (Fin P → ℝ) × (Fin N → ℝ) | z ∈ G ∧ (z, u) ∈ E} =
        {z | z ∈ Gz hp ζ Bz ∧ (z, u.1) ∈ Ez hp (m - s * η)} ×ˢ {z | z ∈ Gy ∧ (z, u.2) ∈ Ez hn (m' - s' * η)} := by
      ext z; simp only [hG, hE, Set.mem_ofPred_eq, Set.mem_prod]; tauto
    rw [e, hνdef, measureReal_prod_prod]
    exact mul_le_mul (h1.trans h3) h2 (by positivity) measureReal_nonneg
  have hupp : ∀ z ∈ G, μ.real {u | u ∈ I ∧ (z, u) ∈ E} ≤ pp := by
    intro z hz
    have e : {u : Mat P 1 × Mat N 1 | u ∈ I ∧ (z, u) ∈ E} =
        {R | R ∈ Iv hp v (v + η) ∧ (z.1, R) ∈ Ez hp (m - s * η)} ×ˢ
        {R | R ∈ Iv hn d (d + η) ∧ (z.2, R) ∈ Ez hn (m' - s' * η)} := by
      ext u; simp only [hI, hE, Set.mem_ofPred_eq, Set.mem_prod]; tauto
    rw [e, hμdef, measureReal_prod_prod]
    exact mul_le_mul (hup hp ζ z.1 hz.1) (hup' hn ζ' z.2 hz.2.1) measureReal_nonneg (exp_pos _).le
  have hcount := count_lower ν μ hMM hGm hIm hEm (y := y) (pp := pp) (by positivity) (by positivity) hae hupp hMq0
  have hbound : 4 / (M' * q) + 4 * (M' * pp) ≤ ε := by
    have h1 : 4 / (M' * q) ≤ 4 * exp (-(P * Δ)) := by
      rw [exp_neg, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (by norm_num) (exp_pos _) (le_trans (exp_le_exp.2 ?_) hMq)
      exact mul_le_mul_of_nonneg_left (by linarith) hP0.le
    have h2 : M' * pp ≤ 2 * exp (-(P * Δ)) := by
      calc M' * pp ≤ 2 * exp (P * θ) * pp := mul_le_mul_of_nonneg_right hM2 (by positivity)
        _ = 2 * exp (P * θ - P * (C2z - η + (N : ℝ) / P * (C2y - η))) := by
            rw [hpp, ← exp_add, mul_assoc, ← exp_add]; congr 2
            linear_combination (C2y - η) * hNP
        _ ≤ 2 * exp (-(P * Δ)) := by
            refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) zero_le_two
            have := mul_le_mul_of_nonneg_left q2.le hP0.le
            linarith
    linarith
  have := isProb_pcode N P (Mcode γ P)
  have hcs : ∀ᵐ c ∂pcode N P (Mcode γ P), ∀ i, sqn (c i).1 = P ∧ sqn (c i).2 = N := by
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval (fun _ : Fin (Mcode γ P) => μ) i).quasiMeasurePreserving.ae hshell
  have hfin : ∀ᵐ c ∂pcode N P (Mcode γ P),
      c ∈ {c : Fin (Mcode γ P) → Mat P 1 × Mat N 1 | ZC hn hp (κ * √((N : ℝ) / P)) κ a τ B0 β 1 c < exp (P * J)} →
      c ∈ {c : Fin (Mcode γ P) → Mat P 1 × Mat N 1 | ν.real {z | z ∈ G ∧ ∃ i, c i ∈ I ∧ (z, c i) ∈ E} < y * (M' * q) / 4} := by
    filter_upwards [hcs] with c hcs hc'
    by_contra hcon
    have hcon := not_lt.1 hcon
    refine absurd hc' (not_lt.2 ?_)
    set D := {z | z ∈ G ∧ ∃ i, c i ∈ I ∧ (z, c i) ∈ E} with hD
    have hDm : MeasurableSet D := by
      have : D = G ∩ ⋃ i, {z | c i ∈ I ∧ (z, c i) ∈ E} := by ext z; simp [hD]
      rw [this]
      exact hGm.inter (MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter (measurable_prodMk_right hEm))
    set V := rV a τ v ζ m s η with hV'
    set φ := rY B0 β d ζ' m' s' η with hφ'
    have hge := ZC_ge (B0 := B0) (β := β) (a := a) (τ := τ) (s := 1) (T := κ * √((N : ℝ) / P) * (P * V) - κ * (N * φ))
      hn hp (by positivity : 0 ≤ κ * √((N : ℝ) / P)) hκ.le hDm (fun x hx => by
        obtain ⟨hxG, i, hiI, hiE⟩ := hx
        refine ⟨i, sub_le_sub (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left ?_ hκ.le)⟩
        · exact leaf_value hp ha hτ hv0 hζ hμ hxG.1 hiI.1 hiE.1
        · exact leafY_value hn hB hβ hd0 hc hμ' hxG.2.1 hxG.2.2 hiI.2 hiE.2 (hcs i).2)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hcon (exp_pos _).le).trans hge)
    have h1 : y * exp (P * (θ - E1)) / 4 ≤ y * (M' * q) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMq (by positivity)) (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (exp_pos _).le)
    have e1 : exp (κ * √((N : ℝ) / P) * (P * V) - κ * (N * φ)) * (y * exp (P * (θ - E1)) / 4) =
        exp (P * (κ * √((N : ℝ) / P) * V - (N : ℝ) / P * (κ * φ) + rateL ζ m s η + (N : ℝ) / P * rateL ζ' m' s' η +
          θ - E1)) / 16 := by
      rw [hy, show ∀ A B C D : ℝ, A * (B / 2 * (C / 2) * D / 4) = A * B * C * D / 16 from fun _ _ _ _ => by ring,
        ← exp_add, ← exp_add, ← exp_add]
      congr 2
      linear_combination (κ * φ - rateL ζ' m' s' η) * hNP
    rw [e1, le_div_iff₀ (by norm_num)]
    have h2 : exp (P * J) * exp (P * g) ≤ exp (P * (κ * √((N : ℝ) / P) * V - (N : ℝ) / P * (κ * φ) + rateL ζ m s η +
        (N : ℝ) / P * rateL ζ' m' s' η + θ - E1)) := by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left q3.le hP0.le
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) h2
    rwa [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at b3
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hfin)).trans (hcount.trans hbound)

/-- Parameters of the leaf event with prescribed length `x` and leaf cosine `w`. -/
lemma ms_exist {v w x : ℝ} (hw : 0 < w) (hvw : v ^ 2 + w ^ 2 < 1) (hx : 0 < x) :
    ∃ m s : ℝ, 0 < m ∧ 0 < s ∧ m ^ 2 + s ^ 2 = x ^ 2 ∧ m * √(1 - v ^ 2) = x * w ∧ log s = log x + Cf v - C2 v w := by
  have hw2 : 0 < w ^ 2 := pow_pos hw 2
  have hv1 : 0 < 1 - v ^ 2 := by linarith
  have hD0 : 0 < √(1 - v ^ 2) := Real.sqrt_pos.2 hv1
  have hD2 : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hv1.le
  have hq : 0 < (1 - v ^ 2 - w ^ 2) / (1 - v ^ 2) := div_pos (by linarith) hv1
  refine ⟨x * w / √(1 - v ^ 2), x * √((1 - v ^ 2 - w ^ 2) / (1 - v ^ 2)), by positivity, by positivity, ?_, by field_simp, ?_⟩
  · rw [div_pow, hD2, mul_pow, mul_pow, sq_sqrt hq.le]; field_simp; ring
  · rw [Real.log_mul hx.ne' (Real.sqrt_pos.2 hq).ne', Real.log_sqrt hq.le, Real.log_div (by linarith) hv1.ne', Cf, C2]; ring

set_option maxHeartbeats 1600000 in
/-- **Lower bound for the leaf integral.** -/
lemma coup_lower {α γ κ a τ B0 β : ℝ} {n p : ℕ → ℕ} (hs : Sizes α n p) (hα : 0 < α) (hγ : 0 < γ)
    (hκ : 0 < κ) (ha : 0 ≤ a) (hτ : 0 < τ) (hB0 : 0 ≤ B0) (hB : B0 < 1) (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hn : 0 < n j) (hp : 0 < p j),
      (pcode (n j) (p j) (Mcode γ (p j))).real
        {c | ZC hn hp (κ * √((n j : ℝ) / p j)) κ a τ B0 β 1 c < exp (p j * (Fc α γ a τ κ β B0 - ε))} ≤ ε := by
  obtain ⟨v, w, d, e, c, r, hv0, hw0, hvw, hd0, he0, hde, hC, hc0, hr0, hF⟩ :=
    cset_interior (a := a) (τ := τ) (β := β) (B0 := B0) hα hγ hκ hB hε
  have hsα : 0 < √α := sqrt_pos.2 hα
  set k := κ * √α with hk
  have hk0 : 0 < k := by positivity
  set σ := √(1 - B0) with hσ
  have hσ0 : 0 < σ := sqrt_pos.2 (by linarith)
  have hσ2 : σ ^ 2 = 1 - B0 := sq_sqrt (by linarith)
  set x := xK (k * τ * w) with hx
  have hx0 : 0 < x := xK_pos _
  obtain ⟨m, s, hm, hs0, hms, hmw, hls⟩ := ms_exist hw0 hvw hx0
  obtain ⟨m', s', hm', hs0', hms', hmw', hls'⟩ := ms_exist he0 hde (div_pos hr0 hσ0)
  set ζ := k * τ * v with hζ
  set ζ' := (c - √B0) / σ with hζ'
  have hcσ : √B0 + σ * ζ' = c := by rw [hζ']; field_simp; ring
  have hv1 : 0 < 1 - v ^ 2 := by nlinarith [pow_pos hw0 2]
  have hd1 : 0 < 1 - d ^ 2 := by nlinarith [pow_pos he0 2]
  have hWz : Wη v m s 0 = w := by
    simp only [Wη, mul_zero, sub_zero, add_zero, zero_mul, hms, sqrt_sq hx0.le]
    rw [hmw]; field_simp
  have hWy : Wη d m' s' 0 = e := by
    have : 0 < r / σ := by positivity
    simp only [Wη, mul_zero, sub_zero, add_zero, zero_mul, hms', sqrt_sq this.le]
    rw [hmw']; field_simp
  have hBz : 0 < m ^ 2 + s ^ 2 := by positivity
  have hBy : 0 < m' ^ 2 + s' ^ 2 := by positivity
  have cz := C2_cont (Wη_cont (v := v) hBz) (by rw [hWz]; exact hvw)
  have cy := C2_cont (Wη_cont (v := d) hBy) (by rw [hWy]; exact hde)
  set θ : ℝ → ℝ := fun η => min γ (C2 v (Wη v m s η) + α * C2 d (Wη d m' s' η) - 3 * ((1 + α) * η)) with hθ
  have cθ : ContinuousAt θ 0 := by
    have h1 : ContinuousAt (fun η => C2 v (Wη v m s η) + α * C2 d (Wη d m' s' η)) 0 := cz.add (cy.const_mul α)
    have h2 : ContinuousAt (fun η : ℝ => 3 * ((1 + α) * η)) 0 := by fun_prop
    exact ContinuousAt.inf continuousAt_const (h1.sub h2)
  have hθ0 : θ 0 = min γ (C2 v w + α * C2 d e) := by simp [hθ, hWz, hWy]
  have hC2z : Cf v < C2 v w := by
    have := Real.log_lt_log (show 0 < 1 - v ^ 2 - w ^ 2 by linarith) (show 1 - v ^ 2 - w ^ 2 < 1 - v ^ 2 by
      linarith [pow_pos hw0 2])
    simp only [Cf, C2]; linarith
  have hC2y : Cf d ≤ C2 d e := by
    have := Real.log_le_log (show 0 < 1 - d ^ 2 - e ^ 2 by linarith) (show 1 - d ^ 2 - e ^ 2 ≤ 1 - d ^ 2 by
      linarith [pow_pos he0 2])
    simp only [Cf, C2]; linarith
  have hCv : 0 ≤ Cf v := Cf_nonneg (by linarith)
  have hCd : 0 ≤ Cf d := Cf_nonneg (by linarith)
  have hθC : Cf v + α * Cf d < θ 0 := by
    rw [hθ0]; exact lt_min hC (by nlinarith [mul_le_mul_of_nonneg_left hC2y hα.le])
  set LF : ℝ → ℝ := fun η => κ * √α * rV a τ v ζ m s η - α * (κ * rY B0 β d ζ' m' s' η) + rateL ζ m s η +
    α * rateL ζ' m' s' η + θ η - (Cf v + α * Cf d + (1 + α) * η) with hLF
  have cLF : ContinuousAt LF 0 := by
    have c1 : Continuous (rV a τ v ζ m s) := by unfold rV; fun_prop
    have c2 : Continuous (rY B0 β d ζ' m' s') := by unfold rY; fun_prop
    have c3 := rateL_cont ζ m s
    have c4 := rateL_cont ζ' m' s'
    have c5 : Continuous fun η => κ * √α * rV a τ v ζ m s η - α * (κ * rY B0 β d ζ' m' s' η) + rateL ζ m s η +
      α * rateL ζ' m' s' η := by fun_prop
    have c6 : Continuous fun η : ℝ => Cf v + α * Cf d + (1 + α) * η := by fun_prop
    exact (c5.continuousAt.add cθ).sub c6.continuousAt
  have hLF0 : LF 0 = Gv a τ k v w - α * (κ * phB β d e c r + Rin B0 c (r ^ 2)) - max (C2 v w + α * C2 d e - γ) 0 := by
    have h1 : rV a τ v ζ m s 0 = a * v + τ * (ζ * v + x * w) := by
      simp only [rV, mul_zero, sub_zero, add_zero]; rw [hmw]
    have h2 : rY B0 β d ζ' m' s' 0 = phB β d e c r := by
      simp only [rY, phB, mul_zero, sub_zero, add_zero, zero_mul]
      rw [← hσ, hcσ, hmw', hms', ← hσ2]
      congr 1; field_simp
    have h3 : rateL ζ m s 0 = -(ζ ^ 2 / 2) - (x ^ 2 - 1) / 2 + log x + Cf v - C2 v w := by
      simp only [rateL, mul_zero, sub_zero, add_zero, zero_mul]
      rw [hls]; linear_combination -hms / 2
    have h4 : rateL ζ' m' s' 0 = -Rin B0 c (r ^ 2) + Cf d - C2 d e := by
      have h5 : Rin B0 c (r ^ 2) = ζ' ^ 2 / 2 + (1 / 2) * ((r / σ) ^ 2 - 1 - 2 * log (r / σ)) := by
        have h6 : 2 * log (r / σ) = log ((r / σ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
        rw [h6, Rin, hζ', div_pow, div_pow, hσ2]; field_simp
      simp only [rateL, mul_zero, sub_zero, add_zero, zero_mul]
      rw [hls', h5]; linear_combination -hms' / 2
    have h5 : min γ (C2 v w + α * C2 d e) = C2 v w + α * C2 d e - max (C2 v w + α * C2 d e - γ) 0 := by
      rcases le_total γ (C2 v w + α * C2 d e) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    simp only [hLF]
    rw [h1, h2, h3, h4, hθ0, h5, Gv, hK, ← hx, hζ, ← hk]
    ring
  have e1 : ∀ᶠ η in 𝓝 (0 : ℝ), Fc α γ a τ κ β B0 - ε < LF η := cLF.eventually_const_lt (by rw [hLF0]; exact hF)
  have small : ∀ {f : ℝ → ℝ}, Continuous f → ∀ {b : ℝ}, f 0 < b → ∀ᶠ η in 𝓝 (0 : ℝ), f η < b := fun hf _ h =>
    (hf.tendsto 0).eventually_lt_const h
  have e2 : ∀ᶠ η in 𝓝 (0 : ℝ), v + η < 1 := small (by fun_prop) (by simp only [add_zero]; nlinarith)
  have e3 : ∀ᶠ η in 𝓝 (0 : ℝ), d + η < 1 := small (by fun_prop) (by simp only [add_zero]; nlinarith)
  have e4 : ∀ᶠ η in 𝓝 (0 : ℝ), s * η < m := small (by fun_prop) (by simpa using hm)
  have e5 : ∀ᶠ η in 𝓝 (0 : ℝ), s' * η < m' := small (by fun_prop) (by simpa using hm')
  have e6 : ∀ᶠ η in 𝓝 (0 : ℝ), v ^ 2 + Wη v m s η ^ 2 < 1 :=
    (continuousAt_const.add ((Wη_cont (v := v) hBz).pow 2)).eventually_lt_const
      (by show v ^ 2 + Wη v m s 0 ^ 2 < 1; rw [hWz]; exact hvw)
  have e7 : ∀ᶠ η in 𝓝 (0 : ℝ), d ^ 2 + Wη d m' s' η ^ 2 < 1 :=
    (continuousAt_const.add ((Wη_cont (v := d) hBy).pow 2)).eventually_lt_const
      (by show d ^ 2 + Wη d m' s' 0 ^ 2 < 1; rw [hWy]; exact hde)
  have e8 : ∀ᶠ η in 𝓝 (0 : ℝ), Cf v + α * Cf d < θ η - 3 * ((1 + α) * η) := by
    have h2 : ContinuousAt (fun η : ℝ => 3 * ((1 + α) * η)) 0 := by fun_prop
    exact (cθ.sub h2).eventually_const_lt (by simpa using hθC)
  obtain ⟨η, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hη⟩ :=
    (((e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and e8))))))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hη' : 0 < η := hη
  have hΔ : 0 < (1 + α) * η := by positivity
  refine coup_lower_eta (θ := θ η) hs hα hκ ha hτ hB.le hβ hη' hv0 (by positivity) hm hs0 h2 (by linarith) h6 hd0
    (by rw [← hσ, hcσ]; exact hc0) hm' hs0' h3 (by linarith) h7 (min_le_left _ _) ?_ ?_ ?_ h1 hε
  · nlinarith
  · have := min_le_right γ (C2 v (Wη v m s η) + α * C2 d (Wη d m' s' η) - 3 * ((1 + α) * η))
    simp only [hθ]; linarith
  · linarith

end HierCode

end GaussianComparison.Limit
