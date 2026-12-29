/-
Paper V, `lem:typemod` (continuity in the type). The statement was in `HighT.lean`; it is here because the proof uses
`Wop` and `continuous_Xc` (via `Shells.lean`).

Route (the paper's).
* *Moving rows* (`exists_close`, `exists_close_type`): a point of the type class `T_{p,ν}` can be changed in at most
  `⌊θp⌋` rows into a point of `T_{p,ν'}`, one row at a time from a label in excess to a label in deficit.
* *Counting* (`ball_card`): at most `C(p,J) m^J` assignments lie within `J` rows of a given one, and
  `log C(p,J) ≤ J(1 + log(p/J))` (`log_choose_le`; `x(1 − log x)` is increasing on `[0,1]`, `xlog_mono`).
  The weights change by at most `ρ^J`, `ρ = (∏_x μ_x)⁻¹` (`weight_le`). So `Z_ν ≤ C(p,J) m^J ρ^J e^{λD} Z_{ν'}`
  (`Zty_le`) when the energy changes by at most `D` over `J` rows.
* *The landscape* (`loss_bound`): `|Φ(Y) − Φ(Y')| ≤ a√n‖Y − Y'‖_F + b‖Y − Y'‖_F‖Y + Y'‖_F`, with `a` the Lipschitz
  constant (and `b = 0`), or `a = 0`, `b = ½Σ|H_ab|` for `u = ½yᵀHy` (`H` symmetric, not necessarily positive).
  With `‖XM‖_F ≤ ‖W‖_op‖M‖_F/√p` (`sqrt_frob_Xc_mul`) and `‖R − R'‖_F² ≤ 4s₂J`, `s₂ = Σ_x|x|²`, the change of the
  energy is `D = O(√θ(√n‖W‖ + ‖W‖²))`, with `E‖W‖ ≤ √(c₀(n+p))` and `E‖W‖² ≤ 32 g(n+p)` (Paper II).
* At one size (`typemod_one`) the bound is `G(p/n)(√θ + θ log(e/θ))` with an explicit continuous `G` (`Grate`), not
  depending on `n`; the `o(1)` is `2|G(p/n) − G(α⁻¹)|`.

Everything here is proved.
-/
import GaussianComparison.Cascade.Shells

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k m : ℕ}


/-- Number of rows with label `x`. -/
def cnt (c : Fin p → Fin m) (x : Fin m) : ℕ := (univ.filter fun i => c i = x).card

/-- Hamming distance. -/
def hd (c c' : Fin p → Fin m) : ℕ := (univ.filter fun i => c i ≠ c' i).card

lemma sum_cnt (c : Fin p → Fin m) : ∑ x, cnt c x = p := by
  unfold cnt
  rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (c i))]; simp

lemma cnt_eq_sum (c : Fin p → Fin m) (x : Fin m) : (cnt c x : ℤ) = ∑ i, if c i = x then 1 else 0 := by
  unfold cnt; rw [Finset.card_filter]; push_cast; rfl

lemma cnt_update (c : Fin p → Fin m) (i : Fin p) (y z : Fin m) :
    (cnt (Function.update c i y) z : ℤ) = cnt c z - (if c i = z then 1 else 0) + (if y = z then 1 else 0) := by
  rw [cnt_eq_sum, cnt_eq_sum]
  have h1 := Finset.add_sum_erase univ (fun j => if Function.update c i y j = z then (1 : ℤ) else 0) (mem_univ i)
  have h2 := Finset.add_sum_erase univ (fun j => if c j = z then (1 : ℤ) else 0) (mem_univ i)
  have h3 : ∑ j ∈ univ.erase i, (if Function.update c i y j = z then (1 : ℤ) else 0) =
      ∑ j ∈ univ.erase i, (if c j = z then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h1
  linarith

lemma hd_update_le (c c' : Fin p → Fin m) (i : Fin p) (y : Fin m) :
    hd c c' ≤ hd (Function.update c i y) c' + 1 := by
  unfold hd
  calc (univ.filter fun j => c j ≠ c' j).card ≤ ((univ.filter fun j => Function.update c i y j ≠ c' j) ∪ {i}).card := by
        refine Finset.card_le_card fun j hj => ?_
        by_cases hji : j = i
        · simp [hji]
        · simp only [mem_filter, mem_univ, true_and] at hj
          simp [Function.update_of_ne hji, hj]
    _ ≤ _ := Finset.card_union_le _ _ |>.trans (by simp)

/-- Moving rows one at a time: a point of a type class is within `½ Σ|N − N'|` rows of the type class `N'`. -/
lemma exists_close (N : Fin m → ℕ) (hN : ∑ x, N x = p) : ∀ (s : ℕ) (c : Fin p → Fin m),
    (∑ x, |(cnt c x : ℤ) - N x|).toNat = s → ∃ c', cnt c' = N ∧ (2 * hd c c' : ℤ) ≤ ∑ x, |(cnt c x : ℤ) - N x| := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro c hs
  by_cases h0 : ∀ x, cnt c x = N x
  · refine ⟨c, funext h0, ?_⟩
    have : hd c c = 0 := by simp [hd]
    rw [this]; simp only [CharP.cast_eq_zero, mul_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  push_neg at h0
  have hsum : ∑ x, (cnt c x : ℤ) = ∑ x, (N x : ℤ) := by exact_mod_cast (sum_cnt c).trans hN.symm
  obtain ⟨x, hx⟩ : ∃ x, N x < cnt c x := by
    by_contra hc; push_neg at hc
    obtain ⟨z, hz⟩ := h0
    have := (Finset.sum_eq_sum_iff_of_le (s := univ) (f := fun x => (cnt c x : ℤ)) (g := fun x => (N x : ℤ))
      (fun x _ => by exact_mod_cast hc x)).1 hsum z (mem_univ z)
    exact hz (by exact_mod_cast this)
  obtain ⟨y, hy⟩ : ∃ y, cnt c y < N y := by
    by_contra hc; push_neg at hc
    have := (Finset.sum_eq_sum_iff_of_le (s := univ) (f := fun x => (N x : ℤ)) (g := fun x => (cnt c x : ℤ))
      (fun x _ => by exact_mod_cast hc x)).1 hsum.symm x (mem_univ x)
    have : N x = cnt c x := by exact_mod_cast this
    omega
  have hxy : x ≠ y := by rintro rfl; omega
  obtain ⟨i, hi⟩ : ∃ i, c i = x := by
    have : 0 < cnt c x := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.1 this
    exact ⟨i, by simpa using hi⟩
  set c₁ := Function.update c i y
  have hpt : ∀ z, |(cnt c₁ z : ℤ) - N z| = |(cnt c z : ℤ) - N z| - (if x = z then 1 else 0) -
      (if y = z then 1 else 0) := fun z => by
    rw [cnt_update, hi]
    by_cases hzx : x = z
    · subst hzx
      simp only [if_true, if_neg hxy, if_neg (Ne.symm hxy)]
      have : (N x : ℤ) < cnt c x := by exact_mod_cast hx
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · by_cases hzy : y = z
      · subst hzy
        simp only [if_neg hxy, if_true, if_neg (Ne.symm hxy)]
        have : (cnt c y : ℤ) < N y := by exact_mod_cast hy
        rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; ring
      · simp [hzx, hzy]
  have hS : ∑ z, |(cnt c₁ z : ℤ) - N z| = ∑ z, |(cnt c z : ℤ) - N z| - 2 := by
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, if_true]; ring
  have hpos : 2 ≤ ∑ z, |(cnt c z : ℤ) - N z| := by
    have h1 := Finset.single_le_sum (f := fun z => |(cnt c z : ℤ) - N z|) (fun _ _ => abs_nonneg _) (mem_univ x)
    have h2 := Finset.single_le_sum (f := fun z => |(cnt c z : ℤ) - N z|) (fun _ _ => abs_nonneg _) (mem_univ y)
    have h3 := Finset.add_le_sum (f := fun z => |(cnt c z : ℤ) - N z|) (fun _ _ => abs_nonneg _) (mem_univ x)
      (mem_univ y) hxy
    have : (1 : ℤ) ≤ |(cnt c x : ℤ) - N x| := by
      have : (N x : ℤ) < cnt c x := by exact_mod_cast hx
      rw [abs_of_nonneg (by linarith)]
      linarith
    have : (1 : ℤ) ≤ |(cnt c y : ℤ) - N y| := by
      have : (cnt c y : ℤ) < N y := by exact_mod_cast hy
      rw [abs_of_neg (by linarith)]; linarith
    linarith
  obtain ⟨c', hc', hd'⟩ := ih (∑ z, |(cnt c₁ z : ℤ) - N z|).toNat (by omega) c₁ rfl
  refine ⟨c', hc', ?_⟩
  have := hd_update_le c c' i y
  have : (hd c c' : ℤ) ≤ hd c₁ c' + 1 := by exact_mod_cast this
  linarith


lemma ball_card (c' : Fin p → Fin m) {J : ℕ} (hJ : J ≤ p) :
    (univ.filter fun c : Fin p → Fin m => hd c c' ≤ J).card ≤ p.choose J * m ^ J := by
  classical
  have hsub : (univ.filter fun c : Fin p → Fin m => hd c c' ≤ J) ⊆
      (powersetCard J (univ : Finset (Fin p))).biUnion
        (fun S => Fintype.piFinset fun i => if i ∈ S then (univ : Finset (Fin m)) else {c' i}) := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    obtain ⟨S, hDS, -, hS⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ
      (univ.filter fun i => c i ≠ c' i)) hc (by simpa using hJ)
    refine Finset.mem_biUnion.2 ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩, ?_⟩
    refine Fintype.mem_piFinset.2 fun i => ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · have : c i = c' i := by
        by_contra h
        exact hi (hDS (by simp [h]))
      simp [hi, this]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ S ∈ powersetCard J (univ : Finset (Fin p)),
        (Fintype.piFinset fun i => if i ∈ S then (univ : Finset (Fin m)) else {c' i}).card
      = ∑ S ∈ powersetCard J (univ : Finset (Fin p)), m ^ J := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Fintype.card_piFinset]
        have : ∀ i, (if i ∈ S then (univ : Finset (Fin m)) else {c' i}).card = if i ∈ S then m else 1 := fun i => by
          split_ifs <;> simp
        simp only [this]
        rw [Finset.prod_ite_mem, Finset.prod_const, Finset.univ_inter, (Finset.mem_powersetCard.1 hS).2]
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := le_rfl

/-- `μ_x ≥ ∏_y μ_y` when `0 < μ ≤ 1`. -/
lemma prod_le_self {μ : Fin m → ℝ} (hpos : ∀ x, 0 < μ x) (hle : ∀ x, μ x ≤ 1) (x : Fin m) : ∏ y, μ y ≤ μ x := by
  rw [← Finset.mul_prod_erase univ μ (mem_univ x)]
  exact mul_le_of_le_one_right (hpos x).le (Finset.prod_le_one₀ (fun y _ => (hpos y).le) fun y _ => hle y)

/-- The weights of two assignments differ by at most `ρ^{hd}`, `ρ = (∏μ)⁻¹`. -/
lemma weight_le {μ : Fin m → ℝ} (hpos : ∀ x, 0 < μ x) (hle : ∀ x, μ x ≤ 1) (c c' : Fin p → Fin m) :
    ∏ i, μ (c i) ≤ (∏ y, μ y)⁻¹ ^ hd c c' * ∏ i, μ (c' i) := by
  classical
  have hP : 0 < ∏ y, μ y := Finset.prod_pos fun y _ => hpos y
  set D := univ.filter fun i => c i ≠ c' i
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => c i ≠ c' i) (f := fun i => μ (c i)),
    ← Finset.prod_filter_mul_prod_filter_not univ (fun i => c i ≠ c' i) (f := fun i => μ (c' i))]
  have hoff : ∏ i ∈ univ.filter (fun i => ¬ c i ≠ c' i), μ (c i) = ∏ i ∈ univ.filter (fun i => ¬ c i ≠ c' i), μ (c' i) :=
    Finset.prod_congr rfl fun i hi => by
      simp only [mem_filter, mem_univ, true_and, not_not] at hi; rw [hi]
  rw [hoff]
  have hon : ∏ i ∈ D, μ (c i) ≤ ∏ i ∈ D, ((∏ y, μ y)⁻¹ * μ (c' i)) := by
    refine Finset.prod_le_prod₀ (fun i _ => (hpos _).le) fun i _ => ?_
    rw [inv_mul_eq_div, le_div_iff₀ hP]
    calc μ (c i) * ∏ y, μ y ≤ 1 * μ (c' i) :=
          mul_le_mul (hle _) (prod_le_self hpos hle _) hP.le zero_le_one
      _ = μ (c' i) := one_mul _
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hon
  have hQ : 0 ≤ ∏ i ∈ univ.filter (fun i => ¬ c i ≠ c' i), μ (c' i) := Finset.prod_nonneg fun i _ => (hpos _).le
  calc (∏ i ∈ D, μ (c i)) * ∏ i ∈ univ.filter (fun i => ¬ c i ≠ c' i), μ (c' i) ≤
      ((∏ y, μ y)⁻¹ ^ D.card * ∏ i ∈ D, μ (c' i)) * ∏ i ∈ univ.filter (fun i => ¬ c i ≠ c' i), μ (c' i) :=
        mul_le_mul_of_nonneg_right hon hQ
    _ = _ := by unfold hd; ring

/-- `a(1 − log a) ≤ b(1 − log b)` for `0 ≤ a ≤ b ≤ 1`. -/
lemma xlog_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : a * (1 - log a) ≤ b * (1 - log b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [log_zero, sub_zero, mul_one, zero_mul]
    have : log b ≤ 0 := Real.log_nonpos (ha.trans hab) hb
    nlinarith
  have hb' : 0 < b := ha'.trans_le hab
  have h1 : a * log (a / b) ≥ a - b := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos ha' hb')
    rw [inv_div] at this
    have e : a * (1 - b / a) = a - b := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left this ha'.le]
  rw [Real.log_div ha'.ne' hb'.ne'] at h1
  have hlb : log b ≤ 0 := Real.log_nonpos hb'.le hb
  nlinarith

/-- `log C(p,J) ≤ J(1 + log(p/J))`. -/
lemma log_choose_le {p J : ℕ} (hJ : 0 < J) (hJp : J ≤ p) : log (p.choose J) ≤ J * (1 + log (p / J)) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hpr : (0 : ℝ) < p := by exact_mod_cast hJ.trans_le hJp
  have hc : (0 : ℝ) < p.choose J := by exact_mod_cast Nat.choose_pos hJp
  have h1 : (p.choose J : ℝ) ≤ (p : ℝ) ^ J / J.factorial := Nat.choose_le_pow_div J p
  have h2 : (J : ℝ) ^ J / J.factorial ≤ exp J := Real.pow_div_factorial_le_exp _ hJr.le J
  have hf : (0 : ℝ) < J.factorial := by exact_mod_cast Nat.factorial_pos J
  have h3 : (p.choose J : ℝ) ≤ ((p : ℝ) / J) ^ J * exp J := by
    refine h1.trans ?_
    rw [div_pow, div_le_iff₀ hf]
    have : (J : ℝ) ^ J ≤ exp J * J.factorial := by rwa [div_le_iff₀ hf] at h2
    calc (p : ℝ) ^ J = (p : ℝ) ^ J / (J : ℝ) ^ J * (J : ℝ) ^ J := by field_simp
      _ ≤ (p : ℝ) ^ J / (J : ℝ) ^ J * (exp J * J.factorial) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  calc log (p.choose J) ≤ log (((p : ℝ) / J) ^ J * exp J) := Real.log_le_log hc h3
    _ = J * (1 + log (p / J)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]; ring


lemma typ_eq_cnt (c : Fin p → Fin m) (x : Fin m) : typ c x = (cnt c x : ℝ) / p := rfl

lemma sum_abs_cnt (hp : 0 < p) {c c'' : Fin p → Fin m} :
    ((∑ x, |(cnt c x : ℤ) - cnt c'' x| : ℤ) : ℝ) = p * ∑ x, |typ c x - typ c'' x| := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [typ_eq_cnt, typ_eq_cnt, ← sub_div, abs_div, abs_of_pos hpr]; field_simp

/-- A point of the type class `ν` is within `⌊θp⌋` rows of the type class `ν'`. -/
lemma exists_close_type (hp : 0 < p) {ν ν' : Fin m → ℝ} (hν' : IsType p ν') {c : Fin p → Fin m} (hc : typ c = ν) :
    ∃ c', typ c' = ν' ∧ hd c c' ≤ ⌊1 / 2 * (∑ x, |ν x - ν' x|) * p⌋₊ := by
  obtain ⟨c'', rfl⟩ := hν'
  obtain ⟨c', hc', hd'⟩ := exists_close (cnt c'') (sum_cnt c'') _ c rfl
  refine ⟨c', funext fun x => by rw [typ_eq_cnt, typ_eq_cnt, hc'], Nat.le_floor ?_⟩
  have := sum_abs_cnt hp (c := c) (c'' := c'')
  have h2 : (2 * hd c c' : ℝ) ≤ p * ∑ x, |typ c x - typ c'' x| := by
    rw [← this]; exact_mod_cast hd'
  subst hc; linarith

open Classical in
/-- The partition function of a type class, for an energy `E` of the labels. -/
def Zty (μ : Fin m → ℝ) (E : (Fin p → Fin m) → ℝ) (ν : Fin m → ℝ) : ℝ :=
  ∑ c ∈ univ.filter (fun c : Fin p → Fin m => typ c = ν), (∏ i, μ (c i)) * exp (E c)

lemma Zty_pos {μ : Fin m → ℝ} (hpos : ∀ x, 0 < μ x) (E : (Fin p → Fin m) → ℝ) {ν : Fin m → ℝ} (hν : IsType p ν) :
    0 < Zty μ E ν := by
  classical
  obtain ⟨c, hc⟩ := hν
  refine Finset.sum_pos (fun c _ => mul_pos (Finset.prod_pos fun i _ => hpos _) (exp_pos _)) ⟨c, by simp [hc]⟩

/-- `Z_ν ≤ C(p,J) m^J ρ^J e^D Z_{ν'}` when the energy changes by at most `D` over `J` rows. -/
lemma Zty_le (hp : 0 < p) {μ : Fin m → ℝ} (hpos : ∀ x, 0 < μ x) (hle : ∀ x, μ x ≤ 1)
    (E : (Fin p → Fin m) → ℝ) {ν ν' : Fin m → ℝ} (hν' : IsType p ν') {J : ℕ}
    (hJ : J = ⌊1 / 2 * (∑ x, |ν x - ν' x|) * p⌋₊) (hJp : J ≤ p) {D : ℝ}
    (hD : ∀ c c', hd c c' ≤ J → E c ≤ E c' + D) :
    Zty μ E ν ≤ (p.choose J * m ^ J : ℕ) * ((∏ y, μ y)⁻¹ ^ J * exp D) * Zty μ E ν' := by
  classical
  have hP : 0 < ∏ y, μ y := Finset.prod_pos fun y _ => hpos y
  have hρ : 1 ≤ (∏ y, μ y)⁻¹ := one_le_inv_iff₀.2 ⟨hP, Finset.prod_le_one₀ (fun y _ => (hpos y).le) fun y _ => hle y⟩
  set T := univ.filter (fun c : Fin p → Fin m => typ c = ν)
  set T' := univ.filter (fun c : Fin p → Fin m => typ c = ν')
  have hφ : ∀ c ∈ T, ∃ c', typ c' = ν' ∧ hd c c' ≤ J := fun c hc => by
    rw [hJ]; exact exists_close_type hp hν' (by simpa [T] using hc)
  choose! φ hφ1 hφ2 using hφ
  set K := (∏ y, μ y)⁻¹ ^ J * exp D
  set G : (Fin p → Fin m) → ℝ := fun c => (∏ i, μ (c i)) * exp (E c)
  have hG : ∀ c, 0 ≤ G c := fun c => mul_nonneg (Finset.prod_nonneg fun i _ => (hpos _).le) (exp_pos _).le
  have step1 : ∀ c ∈ T, G c ≤ K * G (φ c) := fun c hc => by
    have hw := weight_le hpos hle c (φ c)
    have hw' : ∏ i, μ (c i) ≤ (∏ y, μ y)⁻¹ ^ J * ∏ i, μ (φ c i) :=
      hw.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ (hφ2 c hc))
        (Finset.prod_nonneg fun i _ => (hpos _).le))
    have he : exp (E c) ≤ exp D * exp (E (φ c)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hD c (φ c) (hφ2 c hc)])
    calc G c ≤ ((∏ y, μ y)⁻¹ ^ J * ∏ i, μ (φ c i)) * (exp D * exp (E (φ c))) :=
          mul_le_mul hw' he (exp_pos _).le (mul_nonneg (pow_nonneg (by positivity) _)
            (Finset.prod_nonneg fun i _ => (hpos _).le))
      _ = K * G (φ c) := by simp only [K, G]; ring
  have hmaps : ∀ c ∈ T, φ c ∈ T' := fun c hc => by simp [T', hφ1 c hc]
  have step2 : ∑ c ∈ T, G (φ c) = ∑ c' ∈ T', ((T.filter fun c => φ c = c').card : ℝ) * G c' := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.1 hc).2]), Finset.sum_const, nsmul_eq_mul]
  have hfib : ∀ c', ((T.filter fun c => φ c = c').card : ℝ) ≤ (p.choose J * m ^ J : ℕ) := fun c' => by
    refine Nat.cast_le.2 (le_trans ?_ (ball_card c' hJp))
    refine Finset.card_le_card fun c hc => ?_
    obtain ⟨hcT, rfl⟩ := Finset.mem_filter.1 hc
    simpa using hφ2 c hcT
  have hK : 0 ≤ K := by positivity
  calc Zty μ E ν = ∑ c ∈ T, G c := rfl
    _ ≤ ∑ c ∈ T, K * G (φ c) := Finset.sum_le_sum step1
    _ = K * ∑ c' ∈ T', ((T.filter fun c => φ c = c').card : ℝ) * G c' := by rw [← Finset.mul_sum, step2]
    _ ≤ K * ∑ c' ∈ T', ((p.choose J * m ^ J : ℕ) : ℝ) * G c' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_right (hfib c') (hG c')) hK
    _ = _ := by rw [← Finset.mul_sum]; simp only [Zty, K, G, T']; ring


/-! ### The landscape -/

lemma frob_sub_rows (Y Y' : Mat n k) : frob (Y - Y') (Y - Y') = ∑ i, ∑ a, (Y i a - Y' i a) ^ 2 := by
  simp [frob, pow_two]

lemma sum_sqrt_le (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) : ∑ i, √(s i) ≤ √(n : ℝ) * √(∑ i, s i) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => √(s i))
  simp only [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (hs _)] at this
  exact this

lemma abs_le_sqrt_sum (v : Fin k → ℝ) (a : Fin k) : |v a| ≤ √(∑ b, v b ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun b => v b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a))

/-- `|Σ_i Σ_{a,b} A_ia H_ab B_ib| ≤ (Σ|H_ab|) ‖A‖_F ‖B‖_F`. -/
lemma abs_bilin_le (A B : Mat n k) (H : KM k) :
    |∑ i, A i ⬝ᵥ (H *ᵥ B i)| ≤ (∑ a, ∑ b, |H a b|) * √(frob A A) * √(frob B B) := by
  have e : ∑ i, A i ⬝ᵥ (H *ᵥ B i) = ∑ a, ∑ b, H a b * ∑ i, A i a * B i b := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  have hcol : ∀ a b, |∑ i, A i a * B i b| ≤ √(frob A A) * √(frob B B) := fun a b => by
    have h1 : |∑ i, A i a * B i b| ≤ √(∑ i, A i a ^ 2) * √(∑ i, B i b ^ 2) := by
      rw [abs_le]; constructor
      · have := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => -A i a) (fun i => B i b)
        simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at this; linarith
      · exact Real.sum_mul_le_sqrt_mul_sqrt univ _ _
    have hA : ∑ i, A i a ^ 2 ≤ frob A A := by
      rw [frob, Finset.sum_comm]
      exact Finset.single_le_sum (f := fun a => ∑ i, A i a * A i a) (fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_self_nonneg _) (mem_univ a) |>.trans_eq' (by simp [pow_two])
    have hB : ∑ i, B i b ^ 2 ≤ frob B B := by
      rw [frob, Finset.sum_comm]
      exact Finset.single_le_sum (f := fun a => ∑ i, B i a * B i a) (fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_self_nonneg _) (mem_univ b) |>.trans_eq' (by simp [pow_two])
    exact h1.trans (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcol a b) (abs_nonneg _)

/-- The two row losses of `lem:typemod` change by `a√n‖Y − Y'‖_F + b‖Y − Y'‖_F‖Y + Y'‖_F`. -/
lemma loss_bound {u : (Fin k → ℝ) → ℝ} (hu : (∃ c, LipschitzWith c u) ∨ ∃ H : KM k, H.IsSymm ∧ u = quadU H) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ Continuous u ∧ ∀ (n : ℕ) (Y Y' : Mat n k),
      |sepPhi n u Y - sepPhi n u Y'| ≤
        a * √(n : ℝ) * √(frob (Y - Y') (Y - Y')) + b * √(frob (Y - Y') (Y - Y')) * √(frob (Y + Y') (Y + Y')) := by
  rcases hu with ⟨c, hc⟩ | ⟨H, hH, rfl⟩
  · refine ⟨c, 0, c.2, le_rfl, hc.continuous, fun n Y Y' => ?_⟩
    simp only [zero_mul, add_zero]
    have hrow : ∀ i, |u (Y i) - u (Y' i)| ≤ c * √(∑ a, (Y i a - Y' i a) ^ 2) := fun i => by
      have := hc.dist_le_mul (Y i) (Y' i)
      rw [Real.dist_eq] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ c.2)
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
      rw [Real.norm_eq_abs]
      exact abs_le_sqrt_sum (Y i - Y' i) a
    calc |sepPhi n u Y - sepPhi n u Y'| = |∑ i, (u (Y i) - u (Y' i))| := by
          simp only [sepPhi, Finset.sum_sub_distrib]
      _ ≤ ∑ i, c * √(∑ a, (Y i a - Y' i a) ^ 2) := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hrow i)
      _ = c * ∑ i, √(∑ a, (Y i a - Y' i a) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ c * (√(n : ℝ) * √(∑ i, ∑ a, (Y i a - Y' i a) ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_le _ fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _) c.2
      _ = _ := by rw [frob_sub_rows]; ring
  · refine ⟨0, 1 / 2 * ∑ a, ∑ b, |H a b|, le_rfl, by positivity, ?_, fun n Y Y' => ?_⟩
    · unfold quadU; fun_prop
    simp only [zero_mul, zero_add]
    have hT : Hᵀ = H := hH
    have e : sepPhi n (quadU H) Y - sepPhi n (quadU H) Y' = 1 / 2 * ∑ i, (Y - Y') i ⬝ᵥ (H *ᵥ (Y + Y') i) := by
      simp only [sepPhi, quadU, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : Y' i ⬝ᵥ (H *ᵥ Y i) = Y i ⬝ᵥ (H *ᵥ Y' i) := by
        have hv : Y' i ᵥ* H = H *ᵥ Y' i := by
          conv_lhs => rw [← hT]
          exact Matrix.vecMul_transpose _ _
        rw [Matrix.dotProduct_mulVec, hv, dotProduct_comm]
      rw [show (Y - Y') i = Y i - Y' i from rfl, show (Y + Y') i = Y i + Y' i from rfl, Matrix.mulVec_add,
        sub_dotProduct, dotProduct_add, dotProduct_add, hs]; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_bilin_le (Y - Y') (Y + Y') H
    calc 1 / 2 * |∑ i, (Y - Y') i ⬝ᵥ (H *ᵥ (Y + Y') i)| ≤
        1 / 2 * ((∑ a, ∑ b, |H a b|) * √(frob (Y - Y') (Y - Y')) * √(frob (Y + Y') (Y + Y'))) :=
          mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by ring


/-! ### The Gaussian matrix and the rows -/

lemma frob_mul_opn {l q : ℕ} (W : Matrix (Fin l) (Fin p) ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    frob (W * M) (W * M) ≤ GaussianComparison.Static.opn W ^ 2 * frob M M := by
  have hcol : ∀ j : Fin q, ∑ i, (W * M) i j ^ 2 ≤ GaussianComparison.Static.opn W ^ 2 * ∑ i, M i j ^ 2 := fun j => by
    have h := GaussianComparison.Static.norm_mulVec_le_opn W (fun i => M i j)
    have h0 : 0 ≤ GaussianComparison.Static.opn W := norm_nonneg _
    have h2 : √(∑ i, (W *ᵥ fun i => M i j) i ^ 2) ^ 2 ≤ (GaussianComparison.Static.opn W * √(∑ i, M i j ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    simpa [mulVec, dotProduct, Matrix.mul_apply] using h2
  have e : ∀ A : Matrix (Fin l) (Fin q) ℝ, frob A A = ∑ j, ∑ i, A i j ^ 2 := fun A => by
    simp only [frob, pow_two]; exact Finset.sum_comm
  have e' : frob M M = ∑ j, ∑ i, M i j ^ 2 := by simp only [frob, pow_two]; exact Finset.sum_comm
  rw [e, e', Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hcol j

lemma sqrt_frob_Xc_mul (hp : 0 < p) (ω : Noise n p k → ℝ) (M : Mat p k) :
    √(frob (Xc ω * M) (Xc ω * M)) ≤ Wop ω / √(p : ℝ) * √(frob M M) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hs := Real.sqrt_pos.2 hpr
  have e : Xc ω * M = (√(p : ℝ))⁻¹ • ((Xof fun e => ω (Sum.inl e)) * M) := by
    simp [Xc, Matrix.smul_mul]
  have hW : 0 ≤ Wop ω := norm_nonneg _
  have h1 : frob (Xc ω * M) (Xc ω * M) ≤ (Wop ω / √(p : ℝ) * √(frob M M)) ^ 2 := by
    rw [e]
    have : frob ((√(p : ℝ))⁻¹ • ((Xof fun e => ω (Sum.inl e)) * M)) ((√(p : ℝ))⁻¹ • ((Xof fun e => ω (Sum.inl e)) * M))
        = ((√(p : ℝ))⁻¹) ^ 2 * frob ((Xof fun e => ω (Sum.inl e)) * M) ((Xof fun e => ω (Sum.inl e)) * M) := by
      simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this, mul_pow, div_pow, Real.sq_sqrt (frob_nonneg' M)]
    have := frob_mul_opn (Xof fun e => ω (Sum.inl e)) M
    rw [inv_pow]
    calc ((√(p : ℝ)) ^ 2)⁻¹ * frob ((Xof fun e => ω (Sum.inl e)) * M) ((Xof fun e => ω (Sum.inl e)) * M) ≤
        ((√(p : ℝ)) ^ 2)⁻¹ * (Wop ω ^ 2 * frob M M) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
  calc √(frob (Xc ω * M) (Xc ω * M)) ≤ √((Wop ω / √(p : ℝ) * √(frob M M)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_sq (by positivity)

/-- `s₂ = Σ_x |x|²`. -/
def s2V (V : Fin m → Fin k → ℝ) : ℝ := ∑ x, V x ⬝ᵥ V x

lemma s2V_nonneg (V : Fin m → Fin k → ℝ) : 0 ≤ s2V V := Finset.sum_nonneg fun x _ => by
  simpa [dotProduct, ← pow_two] using Finset.sum_nonneg fun a _ => sq_nonneg (V x a)

lemma norm_le_s2V (V : Fin m → Fin k → ℝ) (x : Fin m) : ∑ a, V x a ^ 2 ≤ s2V V := by
  have := Finset.single_le_sum (f := fun x => V x ⬝ᵥ V x) (fun x _ => by
    simpa [dotProduct, ← pow_two] using Finset.sum_nonneg fun a _ => sq_nonneg (V x a)) (mem_univ x)
  simpa [dotProduct, ← pow_two, s2V] using this

lemma row_pm_le (V : Fin m → Fin k → ℝ) (x y : Fin m) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∑ a, (V x a + s * V y a) ^ 2 ≤ 4 * s2V V := by
  have h1 := norm_le_s2V V x
  have h2 := norm_le_s2V V y
  have : ∀ a, (V x a + s * V y a) ^ 2 ≤ 2 * V x a ^ 2 + 2 * V y a ^ 2 := fun a => by
    rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (V x a - V y a), sq_nonneg (V x a + V y a)]
  calc ∑ a, (V x a + s * V y a) ^ 2 ≤ ∑ a, (2 * V x a ^ 2 + 2 * V y a ^ 2) := Finset.sum_le_sum fun a _ => this a
    _ = 2 * ∑ a, V x a ^ 2 + 2 * ∑ a, V y a ^ 2 := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * s2V V := by linarith

lemma frob_rows_sub (V : Fin m → Fin k → ℝ) (c c' : Fin p → Fin m) :
    frob (rowsV V c - rowsV V c') (rowsV V c - rowsV V c') ≤ 4 * s2V V * hd c c' := by
  classical
  have e : frob (rowsV V c - rowsV V c') (rowsV V c - rowsV V c') = ∑ i, ∑ a, (V (c i) a + (-1) * V (c' i) a) ^ 2 := by
    simp only [frob, rowsV, Matrix.sub_apply, Matrix.of_apply, pow_two]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, ← Finset.sum_filter_add_sum_filter_not univ (fun i => c i ≠ c' i)]
  have h0 : ∑ i ∈ univ.filter (fun i => ¬ c i ≠ c' i), ∑ a, (V (c i) a + (-1) * V (c' i) a) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [mem_filter, mem_univ, true_and, not_not] at hi; simp [hi]
  rw [h0, add_zero]
  calc ∑ i ∈ univ.filter (fun i => c i ≠ c' i), ∑ a, (V (c i) a + (-1) * V (c' i) a) ^ 2 ≤
      ∑ i ∈ univ.filter (fun i => c i ≠ c' i), 4 * s2V V :=
        Finset.sum_le_sum fun i _ => row_pm_le V _ _ _ (Or.inr rfl)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; unfold hd; ring

lemma frob_rows_add (V : Fin m → Fin k → ℝ) (c c' : Fin p → Fin m) :
    frob (rowsV V c + rowsV V c') (rowsV V c + rowsV V c') ≤ 4 * s2V V * p := by
  have e : frob (rowsV V c + rowsV V c') (rowsV V c + rowsV V c') = ∑ i, ∑ a, (V (c i) a + 1 * V (c' i) a) ^ 2 := by
    simp only [frob, rowsV, Matrix.add_apply, Matrix.of_apply, pow_two]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  calc ∑ i, ∑ a, (V (c i) a + 1 * V (c' i) a) ^ 2 ≤ ∑ _i : Fin p, 4 * s2V V :=
        Finset.sum_le_sum fun i _ => row_pm_le V _ _ _ (Or.inl rfl)
    _ = _ := by simp; ring

lemma frob_rows (V : Fin m → Fin k → ℝ) (c : Fin p → Fin m) : frob (rowsV V c) (rowsV V c) ≤ s2V V * p := by
  calc frob (rowsV V c) (rowsV V c) = ∑ i, ∑ a, V (c i) a ^ 2 := by simp [frob, rowsV, pow_two]
    _ ≤ ∑ _i : Fin p, s2V V := Finset.sum_le_sum fun i _ => norm_le_s2V V _
    _ = _ := by simp; ring


/-! ### The free energy of a type class -/

lemma integral_sum_smul_dirac {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → X) (f : X → ℝ) :
    ∫ y, f y ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) = ∑ i ∈ s, w i * f (x i) := by
  classical
  have hint : ∀ t : Finset ι, Integrable f (∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (x i)) := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha iht =>
      rw [sum_insert ha]
      exact ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure iht
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, integral_add_measure ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      (hint s), integral_smul_measure, integral_dirac, ih, sum_insert hj, ENNReal.toReal_ofReal (hw j), smul_eq_mul]

open Classical in
lemma integral_typeM {V : Fin m → Fin k → ℝ} {μ ν : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (g : Mat p k → ℝ) :
    ∫ R, g R ∂typeM p V μ ν = ∑ c ∈ univ.filter (fun c : Fin p → Fin m => typ c = ν), (∏ i, μ (c i)) * g (rowsV V c) := by
  have e : typeM p V μ ν = ∑ c ∈ univ.filter (fun c : Fin p → Fin m => typ c = ν),
      ENNReal.ofReal (∏ i, μ (c i)) • Measure.dirac (rowsV V c) := by
    rw [typeM, Finset.sum_filter]
  rw [e]
  have := integral_sum_smul_dirac (X := Mat p k) (univ.filter fun c : Fin p → Fin m => typ c = ν)
    (fun c => ∏ i, μ (c i)) (fun c => Finset.prod_nonneg fun i _ => hμ _) (rowsV V) g
  exact this

/-- The energy `−λΦ(XR)` of an assignment. -/
def Eng (n : ℕ) (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (V : Fin m → Fin k → ℝ) (ω : Noise n p k → ℝ) (c : Fin p → Fin m) : ℝ :=
  -lam * sepPhi n u (Xc ω * rowsV V c)

lemma Fnu_eq {V : Fin m → Fin k → ℝ} {μ ν : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (lam : ℝ) (u : (Fin k → ℝ) → ℝ) :
    Fnu n p lam V μ u ν = -(lam * n)⁻¹ * ∫ ω, log (Zty μ (Eng n lam u V ω) ν) ∂gam n p k := by
  simp only [Fnu, Sys.FF]
  congr 2; funext ω
  rw [integral_typeM hμ]; rfl

/-- The pointwise bound on the energies. -/
def Bnd (n : ℕ) (u : (Fin k → ℝ) → ℝ) (V : Fin m → Fin k → ℝ) (a b : ℝ) (ω : Noise n p k → ℝ) : ℝ :=
  |sepPhi n u 0| + a * √(n : ℝ) * (Wop ω / √(p : ℝ)) * √(s2V V * p) + b * (Wop ω / √(p : ℝ)) ^ 2 * (s2V V * p)

lemma Eng_abs_le (hp : 0 < p) {u : (Fin k → ℝ) → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : ∀ (Y Y' : Mat n k), |sepPhi n u Y - sepPhi n u Y'| ≤
        a * √(n : ℝ) * √(frob (Y - Y') (Y - Y')) + b * √(frob (Y - Y') (Y - Y')) * √(frob (Y + Y') (Y + Y')))
    {lam : ℝ} (hlam : 0 < lam) (V : Fin m → Fin k → ℝ) (ω : Noise n p k → ℝ) (c : Fin p → Fin m) :
    |Eng n lam u V ω c| ≤ lam * Bnd n u V a b ω := by
  have h := hab (Xc ω * rowsV V c) 0
  simp only [sub_zero, add_zero] at h
  have hx := sqrt_frob_Xc_mul hp ω (rowsV V c)
  have hr : √(frob (rowsV V c) (rowsV V c)) ≤ √(s2V V * p) := Real.sqrt_le_sqrt (frob_rows V c)
  have hW : 0 ≤ Wop ω / √(p : ℝ) := by have : 0 ≤ Wop ω := norm_nonneg _; positivity
  have hy : √(frob (Xc ω * rowsV V c) (Xc ω * rowsV V c)) ≤ Wop ω / √(p : ℝ) * √(s2V V * p) :=
    hx.trans (mul_le_mul_of_nonneg_left hr hW)
  have hy0 := Real.sqrt_nonneg (frob (Xc ω * rowsV V c) (Xc ω * rowsV V c))
  have h2 : |sepPhi n u (Xc ω * rowsV V c)| ≤ Bnd n u V a b ω := by
    have := abs_sub_abs_le_abs_sub (sepPhi n u (Xc ω * rowsV V c)) (sepPhi n u 0)
    have t1 : a * √(n : ℝ) * √(frob (Xc ω * rowsV V c) (Xc ω * rowsV V c)) ≤
        a * √(n : ℝ) * (Wop ω / √(p : ℝ)) * √(s2V V * p) := by
      rw [mul_assoc (a * √(n : ℝ))]; exact mul_le_mul_of_nonneg_left hy (by positivity)
    have t2 : b * √(frob (Xc ω * rowsV V c) (Xc ω * rowsV V c)) * √(frob (Xc ω * rowsV V c) (Xc ω * rowsV V c)) ≤
        b * (Wop ω / √(p : ℝ)) ^ 2 * (s2V V * p) := by
      have := mul_le_mul hy hy hy0 (by positivity)
      have e : Wop ω / √(p : ℝ) * √(s2V V * p) * (Wop ω / √(p : ℝ) * √(s2V V * p)) =
          (Wop ω / √(p : ℝ)) ^ 2 * (s2V V * p) := by
        rw [show Wop ω / √(p : ℝ) * √(s2V V * p) * (Wop ω / √(p : ℝ) * √(s2V V * p)) =
          (Wop ω / √(p : ℝ)) ^ 2 * (√(s2V V * p) * √(s2V V * p)) by ring,
          Real.mul_self_sqrt (mul_nonneg (s2V_nonneg V) (Nat.cast_nonneg _))]
      rw [mul_assoc b, mul_assoc b]; exact mul_le_mul_of_nonneg_left (this.trans_eq e) hb
    unfold Bnd; linarith
  rw [Eng, abs_mul, abs_neg, abs_of_pos hlam]
  exact mul_le_mul_of_nonneg_left h2 hlam.le

lemma Bnd_integrable (hn : 0 < n) (hp : 0 < p) (u : (Fin k → ℝ) → ℝ) (V : Fin m → Fin k → ℝ) (a b : ℝ) :
    Integrable (Bnd n u V a b) (gam n p k) := by
  obtain ⟨⟨h1, -⟩, -, -⟩ := noise_expect (k := k) hn hp
  have h2 := (opn_sq_integral_le (k := k) hn hp).1
  have e : Bnd (p := p) n u V a b = fun ω : Noise n p k → ℝ => |sepPhi n u 0| + (a * √(n : ℝ) / √(p : ℝ) * √(s2V V * p)) * Wop ω +
      (b / p * (s2V V * p)) * Wop (p := p) ω ^ 2 := by
    funext ω; simp only [Bnd]
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp
    rw [div_pow, Real.sq_sqrt hpr.le]; ring
  rw [e]
  exact ((integrable_const _).add (h1.const_mul _)).add (h2.const_mul _)

lemma Eng_cont (hu : Continuous u) (n : ℕ) (lam : ℝ) (V : Fin m → Fin k → ℝ) (c : Fin p → Fin m) :
    Continuous fun ω : Noise n p k → ℝ => Eng n lam u V ω c := by
  have hs : Continuous (sepPhi n u) := by
    unfold sepPhi
    exact continuous_finsetSum _ fun i _ => hu.comp (continuous_apply i)
  exact continuous_const.mul (hs.comp ((continuous_Xc (n := n) (p := p) (k := k)).matrix_mul continuous_const))

lemma logZ_integrable (hn : 0 < n) (hp : 0 < p) {u : (Fin k → ℝ) → ℝ} (hu : Continuous u) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hab : ∀ (Y Y' : Mat n k), |sepPhi n u Y - sepPhi n u Y'| ≤
        a * √(n : ℝ) * √(frob (Y - Y') (Y - Y')) + b * √(frob (Y - Y') (Y - Y')) * √(frob (Y + Y') (Y + Y')))
    {lam : ℝ} (hlam : 0 < lam) (V : Fin m → Fin k → ℝ) {μ ν : Fin m → ℝ} (hpos : ∀ x, 0 < μ x) (hν : IsType p ν) :
    Integrable (fun ω => log (Zty μ (Eng n lam u V ω) ν)) (gam n p k) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hν
  set T := univ.filter (fun c : Fin p → Fin m => typ c = ν)
  set w₀ := ∏ i, μ (c₀ i)
  set Wt := ∑ c ∈ T, ∏ i, μ (c i)
  have hw₀ : 0 < w₀ := Finset.prod_pos fun i _ => hpos _
  have hc₀T : c₀ ∈ T := by simp [T, hc₀]
  have hWt : w₀ ≤ Wt := Finset.single_le_sum (f := fun c => ∏ i, μ (c i))
    (fun c _ => Finset.prod_nonneg fun i _ => (hpos _).le) hc₀T
  have hcont : Continuous fun ω : Noise n p k → ℝ => Zty μ (Eng n lam u V ω) ν := by
    unfold Zty
    exact continuous_finsetSum _ fun c _ => continuous_const.mul ((Eng_cont hu n lam V c).rexp)
  have hZpos : ∀ ω : Noise n p k → ℝ, 0 < Zty μ (Eng n lam u V ω) ν := fun ω => Zty_pos hpos _ ⟨c₀, hc₀⟩
  refine ((integrable_const (|log w₀| + |log Wt|)).add ((Bnd_integrable hn hp u V a b).const_mul lam)).mono'
    (hcont.log fun ω => (hZpos ω).ne').aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have hE := fun c => Eng_abs_le hp ha hb hab hlam V ω c
  set B := Bnd n u V a b ω
  have lo : w₀ * exp (-(lam * B)) ≤ Zty μ (Eng n lam u V ω) ν := by
    have : w₀ * exp (Eng n lam u V ω c₀) ≤ Zty μ (Eng n lam u V ω) ν :=
      Finset.single_le_sum (f := fun c => (∏ i, μ (c i)) * exp (Eng n lam u V ω c))
        (fun c _ => mul_nonneg (Finset.prod_nonneg fun i _ => (hpos _).le) (exp_pos _).le) hc₀T
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hw₀.le) this
    have := hE c₀; rw [abs_le] at this; linarith
  have hi : Zty μ (Eng n lam u V ω) ν ≤ Wt * exp (lam * B) := by
    unfold Zty; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (Finset.prod_nonneg fun i _ => (hpos _).le)
    have := hE c; rw [abs_le] at this; linarith
  have l1 := Real.log_le_log (by positivity) lo
  have l2 := Real.log_le_log (hZpos ω) hi
  rw [Real.log_mul hw₀.ne' (exp_pos _).ne', Real.log_exp] at l1
  rw [Real.log_mul (hw₀.trans_le hWt).ne' (exp_pos _).ne', Real.log_exp] at l2
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply]
  constructor <;> linarith [le_abs_self (log w₀), neg_abs_le (log w₀), le_abs_self (log Wt), neg_abs_le (log Wt)]


/-! ### The estimate at one size -/

lemma theta_le_one {ν ν' : Fin m → ℝ} (hν : IsType p ν) (hν' : IsType p ν') (hp : 0 < p) :
    1 / 2 * ∑ x, |ν x - ν' x| ≤ 1 := by
  have hs : ∀ {ν : Fin m → ℝ}, IsType p ν → (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 := fun {ν} ⟨c, hc⟩ => by
    subst hc
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp
    refine ⟨fun x => by rw [typ_eq_cnt]; positivity, ?_⟩
    simp only [typ_eq_cnt, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hpr.ne']; exact_mod_cast sum_cnt c
  obtain ⟨h1, h2⟩ := hs hν
  obtain ⟨h1', h2'⟩ := hs hν'
  have : ∑ x, |ν x - ν' x| ≤ ∑ x, (ν x + ν' x) := Finset.sum_le_sum fun x _ => by
    rw [abs_le]; constructor <;> linarith [h1 x, h1' x]
  rw [Finset.sum_add_distrib, h2, h2'] at this
  linarith

lemma xlogx_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : 0 ≤ θ * log (exp 1 / θ) := by
  rcases h0.eq_or_lt with rfl | h
  · simp
  refine mul_nonneg h0 (Real.log_nonneg ?_)
  rw [le_div_iff₀ h, one_mul]
  exact h1.trans (by have := Real.add_one_le_exp (1 : ℝ); linarith)

lemma xlogx_le_one {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : θ * log (exp 1 / θ) ≤ 1 := by
  rcases h0.eq_or_lt with rfl | h
  · simp
  rw [Real.log_div (exp_pos 1).ne' h.ne', Real.log_exp]
  have := xlog_mono h0 h1 le_rfl
  simpa using this

/-- The combinatorial part: `log(C(p,J) m^J) + J log ρ ≤ p(θ log(e/θ) + √θ (log m + log ρ))`. -/
lemma comb_bound (hp : 0 < p) (hm : 0 < m) {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    log ((p.choose ⌊θ * p⌋₊ * m ^ ⌊θ * p⌋₊ : ℕ) : ℝ) + ⌊θ * p⌋₊ * log ρ ≤
      p * (θ * log (exp 1 / θ) + √θ * (log m + log ρ)) := by
  set J := ⌊θ * p⌋₊
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm := Real.log_nonneg hmr
  have hlr := Real.log_nonneg hρ
  have hJθ : (J : ℝ) ≤ θ * p := Nat.floor_le (by positivity)
  have hJp : J ≤ p := by
    have : (J : ℝ) ≤ p := hJθ.trans (by nlinarith)
    exact_mod_cast this
  have hθs : θ ≤ √θ := by
    have := Real.sqrt_le_sqrt (show θ * θ ≤ θ by nlinarith)
    rwa [Real.sqrt_mul_self hθ0] at this
  have hxl := xlogx_nonneg hθ0 hθ1
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
  · rw [hJ0]; simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one, Real.log_one, CharP.cast_eq_zero,
      zero_mul, add_zero]
    positivity
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hθpos : 0 < θ := by
    by_contra h; push_neg at h
    have : θ * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hpr.le
    linarith
  have e1 : log ((p.choose J * m ^ J : ℕ) : ℝ) = log (p.choose J) + J * log m := by
    push_cast
    rw [Real.log_mul (by exact_mod_cast (Nat.choose_pos hJp).ne') (by positivity), Real.log_pow]
  have h1 := log_choose_le hJ0 hJp
  have h2 : (J : ℝ) * (1 + log (p / J)) ≤ p * (θ * log (exp 1 / θ)) := by
    have hm := xlog_mono (a := (J : ℝ) / p) (by positivity) ((div_le_iff₀ hpr).2 hJθ) hθ1
    have e2 : (J : ℝ) * (1 + log ((p : ℝ) / J)) = p * ((J : ℝ) / p * (1 - log ((J : ℝ) / p))) := by
      rw [show (p : ℝ) / J = ((J : ℝ) / p)⁻¹ by rw [inv_div], Real.log_inv]; field_simp; ring
    have e3 : θ * log (exp 1 / θ) = θ * (1 - log θ) := by
      rw [Real.log_div (exp_pos 1).ne' hθpos.ne', Real.log_exp]
    rw [e2, e3]; exact mul_le_mul_of_nonneg_left hm hpr.le
  have h3 : (J : ℝ) * (log m + log ρ) ≤ p * (√θ * (log m + log ρ)) := by
    calc (J : ℝ) * (log m + log ρ) ≤ θ * p * (log m + log ρ) := mul_le_mul_of_nonneg_right hJθ (by positivity)
      _ ≤ √θ * p * (log m + log ρ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθs hpr.le) (by positivity)
      _ = _ := by ring
  rw [e1]; nlinarith


/-- The rate `G(x)` of `lem:typemod` at the ratio `x = p/n`. -/
def Grate (lam a b s2 L : ℝ) (x : ℝ) : ℝ :=
  x / lam * (1 + L) + 2 * a * √s2 * √((32 * GaussianComparison.Gauss.gm 1 + 1) * (1 + x)) +
    128 * b * s2 * GaussianComparison.Gauss.gm 1 * (1 + x)

/-- One direction of `lem:typemod` at a fixed size. -/
lemma typemod_one (hn : 0 < n) (hp : 0 < p) {lam : ℝ} (hlam : 0 < lam) {u : (Fin k → ℝ) → ℝ} (hu : Continuous u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : ∀ (Y Y' : Mat n k), |sepPhi n u Y - sepPhi n u Y'| ≤
        a * √(n : ℝ) * √(frob (Y - Y') (Y - Y')) + b * √(frob (Y - Y') (Y - Y')) * √(frob (Y + Y') (Y + Y')))
    {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) {ν ν' : Fin m → ℝ} (hν : IsType p ν)
    (hν' : IsType p ν') {θ : ℝ} (hθ : θ = 1 / 2 * ∑ x, |ν x - ν' x|) :
    Fnu n p lam V μ u ν' - Fnu n p lam V μ u ν ≤
      Grate lam a b (s2V V) (log m + log (∏ y, μ y)⁻¹) ((p : ℝ) / n) * (√θ + θ * log (exp 1 / θ)) := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos := hV.pos
  have hle : ∀ x, μ x ≤ 1 := fun x => by
    rw [← hV.sum]
    exact Finset.single_le_sum (f := μ) (fun y _ => (hpos y).le) (mem_univ x)
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => (hpos x).le
  have hP : 0 < ∏ y, μ y := Finset.prod_pos fun y _ => hpos y
  have hρ : 1 ≤ (∏ y, μ y)⁻¹ := one_le_inv_iff₀.2 ⟨hP, Finset.prod_le_one₀ (fun y _ => (hpos y).le) fun y _ => hle y⟩
  set ρ := (∏ y, μ y)⁻¹
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := hθ ▸ theta_le_one hν hν' hp
  set J := ⌊θ * p⌋₊ with hJdef
  have hJθ : (J : ℝ) ≤ θ * p := Nat.floor_le (by positivity)
  have hJp : J ≤ p := by
    have : (J : ℝ) ≤ p := hJθ.trans (by nlinarith)
    exact_mod_cast this
  have hJ' : J = ⌊1 / 2 * (∑ x, |ν x - ν' x|) * p⌋₊ := by rw [hJdef, hθ]
  set s2 := s2V V
  have hs2 := s2V_nonneg V
  set D : (Noise n p k → ℝ) → ℝ := fun ω => a * √(n : ℝ) * (Wop ω / √(p : ℝ)) * √(4 * s2 * J) +
    b * (Wop ω / √(p : ℝ)) ^ 2 * √(4 * s2 * J) * √(4 * s2 * p)
  -- energies
  have hD : ∀ ω, ∀ c c', hd c c' ≤ J → Eng n lam u V ω c ≤ Eng n lam u V ω c' + lam * D ω := fun ω c c' hcc => by
    have h := hab (Xc ω * rowsV V c) (Xc ω * rowsV V c')
    rw [← Matrix.mul_sub, ← Matrix.mul_add] at h
    have hW : 0 ≤ Wop ω / √(p : ℝ) := by have : 0 ≤ Wop ω := norm_nonneg _; positivity
    have h1 := sqrt_frob_Xc_mul hp ω (rowsV V c - rowsV V c')
    have h2 := sqrt_frob_Xc_mul hp ω (rowsV V c + rowsV V c')
    have r1 : √(frob (rowsV V c - rowsV V c') (rowsV V c - rowsV V c')) ≤ √(4 * s2 * J) :=
      Real.sqrt_le_sqrt ((frob_rows_sub V c c').trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcc)
        (by positivity)))
    have r2 : √(frob (rowsV V c + rowsV V c') (rowsV V c + rowsV V c')) ≤ √(4 * s2 * p) :=
      Real.sqrt_le_sqrt (frob_rows_add V c c')
    have y1 := h1.trans (mul_le_mul_of_nonneg_left r1 hW)
    have y2 := h2.trans (mul_le_mul_of_nonneg_left r2 hW)
    have y0 := Real.sqrt_nonneg (frob (Xc ω * (rowsV V c - rowsV V c')) (Xc ω * (rowsV V c - rowsV V c')))
    have y0' := Real.sqrt_nonneg (frob (Xc ω * (rowsV V c + rowsV V c')) (Xc ω * (rowsV V c + rowsV V c')))
    have hb' : |sepPhi n u (Xc ω * rowsV V c) - sepPhi n u (Xc ω * rowsV V c')| ≤ D ω := by
      refine h.trans (add_le_add ?_ ?_)
      · rw [mul_assoc (a * √(n : ℝ)) (Wop ω / √(p : ℝ))]
        exact mul_le_mul_of_nonneg_left y1 (by positivity)
      · rw [mul_assoc b, mul_assoc b, mul_assoc b]
        refine mul_le_mul_of_nonneg_left ?_ hb
        calc √(frob (Xc ω * (rowsV V c - rowsV V c')) (Xc ω * (rowsV V c - rowsV V c'))) *
              √(frob (Xc ω * (rowsV V c + rowsV V c')) (Xc ω * (rowsV V c + rowsV V c'))) ≤
            (Wop ω / √(p : ℝ) * √(4 * s2 * J)) * (Wop ω / √(p : ℝ) * √(4 * s2 * p)) :=
              mul_le_mul y1 y2 y0' (by positivity)
          _ = _ := by ring
    simp only [Eng]
    have := (abs_le.1 hb').1
    nlinarith
  -- the partition functions
  set N : ℕ := p.choose J * m ^ J
  have hN : (0 : ℝ) < N := by
    have : 0 < N := Nat.mul_pos (Nat.choose_pos hJp) (pow_pos hV.ne _)
    exact_mod_cast this
  have hpt : ∀ ω, log (Zty μ (Eng n lam u V ω) ν) ≤
      log N + J * log ρ + lam * D ω + log (Zty μ (Eng n lam u V ω) ν') := fun ω => by
    have h := Zty_le hp hpos hle (Eng n lam u V ω) hν' hJ' hJp (hD ω)
    have hZ := Zty_pos hpos (Eng n lam u V ω) hν'
    have hZ0 := Zty_pos hpos (Eng n lam u V ω) hν
    have := Real.log_le_log hZ0 h
    rw [Real.log_mul (by positivity) hZ.ne', Real.log_mul hN.ne' (by positivity), Real.log_mul (by positivity)
      (exp_pos _).ne', Real.log_pow, Real.log_exp] at this
    linarith
  -- integrate
  have hI := logZ_integrable hn hp hu ha hb hab hlam V hpos hν
  have hI' := logZ_integrable hn hp hu ha hb hab hlam V hpos hν'
  obtain ⟨⟨hW1, hWe⟩, -, -⟩ := noise_expect (k := k) hn hp
  obtain ⟨hW2, hW2e⟩ := opn_sq_integral_le (k := k) hn hp
  have hDe : D = fun ω => (a * √(n : ℝ) / √(p : ℝ) * √(4 * s2 * J)) * Wop ω +
      (b / p * √(4 * s2 * J) * √(4 * s2 * p)) * Wop ω ^ 2 := by
    funext ω; simp only [D]; rw [div_pow, Real.sq_sqrt hpr.le]; ring
  have hDi : Integrable D (gam n p k) := by
    rw [hDe]; exact (hW1.const_mul _).add (hW2.const_mul _)
  have hint : ∫ ω, log (Zty μ (Eng n lam u V ω) ν) ∂gam n p k ≤
      log N + J * log ρ + lam * ∫ ω, D ω ∂gam n p k + ∫ ω, log (Zty μ (Eng n lam u V ω) ν') ∂gam n p k := by
    have := integral_mono hI (((integrable_const (log N + J * log ρ)).add (hDi.const_mul lam)).add hI') hpt
    refine this.trans (le_of_eq ?_)
    show ∫ ω, (log N + J * log ρ + lam * D ω + log (Zty μ (Eng n lam u V ω) ν')) ∂gam n p k = _
    rw [integral_add (f := fun ω => log N + J * log ρ + lam * D ω) (g := fun ω => log (Zty μ (Eng n lam u V ω) ν'))
      ((integrable_const _).add (hDi.const_mul lam)) hI', integral_add (f := fun _ => log N + J * log ρ)
      (g := fun ω => lam * D ω) (integrable_const _) (hDi.const_mul lam), integral_const, integral_const_mul]
    simp
  have hDint : ∫ ω, D ω ∂gam n p k ≤ (a * √(n : ℝ) / √(p : ℝ) * √(4 * s2 * J)) * √((32 * GaussianComparison.Gauss.gm 1 + 1) * (n + p)) +
      (b / p * √(4 * s2 * J) * √(4 * s2 * p)) * (2 * 16 * GaussianComparison.Gauss.gm 1 * (n + p)) := by
    rw [hDe, integral_add (hW1.const_mul _) (hW2.const_mul _), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hWe (by positivity)) (mul_le_mul_of_nonneg_left hW2e (by positivity))
  -- the free energies
  have hF : Fnu n p lam V μ u ν' - Fnu n p lam V μ u ν ≤
      (lam * n)⁻¹ * (log N + J * log ρ) + (n : ℝ)⁻¹ * ∫ ω, D ω ∂gam n p k := by
    rw [Fnu_eq hμ0, Fnu_eq hμ0]
    have hl : (0 : ℝ) < (lam * n)⁻¹ := by positivity
    have e : (n : ℝ)⁻¹ = (lam * n)⁻¹ * lam := by field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hint hl.le]
  refine hF.trans ?_
  -- arithmetic
  have hc := comb_bound hp hV.ne hρ hθ0 hθ1
  set L := log m + log ρ
  set g := GaussianComparison.Gauss.gm 1
  have hg := GaussianComparison.Gauss.gm_nonneg 1
  have hL : 0 ≤ L := add_nonneg (Real.log_nonneg (by exact_mod_cast hV.ne)) (Real.log_nonneg hρ)
  have hxl := xlogx_nonneg hθ0 hθ1
  have hsθ := Real.sqrt_nonneg θ
  set T := √θ + θ * log (exp 1 / θ)
  have t1 : (lam * n)⁻¹ * (log N + J * log ρ) ≤ (p / n) / lam * (1 + L) * T := by
    calc (lam * n)⁻¹ * (log N + J * log ρ) ≤ (lam * n)⁻¹ * (p * (θ * log (exp 1 / θ) + √θ * L)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (p / n) / lam * (θ * log (exp 1 / θ) + √θ * L) := by field_simp
      _ ≤ (p / n) / lam * (1 + L) * T := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [T]; nlinarith
  have hsJ : √(4 * s2 * J) ≤ 2 * √s2 * (√θ * √(p : ℝ)) := by
    rw [show (4 : ℝ) * s2 * J = (2 * 2) * (s2 * J) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_mul_self
      (by norm_num), Real.sqrt_mul hs2, ← Real.sqrt_mul hθ0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJθ) (Real.sqrt_nonneg _))
      (by norm_num)
  have hsp : √(4 * s2 * p) = 2 * √s2 * √(p : ℝ) := by
    rw [show (4 : ℝ) * s2 * p = (2 * 2) * (s2 * p) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_mul_self
      (by norm_num), Real.sqrt_mul hs2, mul_assoc]
  have hspp := Real.sqrt_pos.2 hpr
  have hsnn := Real.sqrt_pos.2 hnr
  have t2 : (n : ℝ)⁻¹ * ∫ ω, D ω ∂gam n p k ≤
      (2 * a * √s2 * √((32 * g + 1) * (1 + p / n)) + 128 * b * s2 * g * (1 + p / n)) * √θ := by
    refine (mul_le_mul_of_nonneg_left hDint (by positivity)).trans ?_
    have e1 : √((32 * g + 1) * (n + p)) = √((32 * g + 1) * (1 + p / n)) * √(n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have k1 : a * √(n : ℝ) / √(p : ℝ) * √(4 * s2 * J) ≤ a * √(n : ℝ) / √(p : ℝ) * (2 * √s2 * (√θ * √(p : ℝ))) :=
      mul_le_mul_of_nonneg_left hsJ (by positivity)
    have k2 : b / p * √(4 * s2 * J) * √(4 * s2 * p) ≤ b / p * (2 * √s2 * (√θ * √(p : ℝ))) * (2 * √s2 * √(p : ℝ)) := by
      rw [hsp]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsJ (by positivity)) (by positivity)
    have hA : 0 ≤ √((32 * g + 1) * (n + p)) := Real.sqrt_nonneg _
    have hB : 0 ≤ 2 * 16 * g * (n + p) := by positivity
    calc (n : ℝ)⁻¹ * (a * √(n : ℝ) / √(p : ℝ) * √(4 * s2 * J) * √((32 * g + 1) * (n + p)) +
          b / p * √(4 * s2 * J) * √(4 * s2 * p) * (2 * 16 * g * (n + p))) ≤
        (n : ℝ)⁻¹ * (a * √(n : ℝ) / √(p : ℝ) * (2 * √s2 * (√θ * √(p : ℝ))) * √((32 * g + 1) * (n + p)) +
          b / p * (2 * √s2 * (√θ * √(p : ℝ))) * (2 * √s2 * √(p : ℝ)) * (2 * 16 * g * (n + p))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right k1 hA)
            (mul_le_mul_of_nonneg_right k2 hB)) (by positivity)
      _ = _ := by
          rw [e1]
          have hs2' : √s2 * √s2 = s2 := Real.mul_self_sqrt hs2
          generalize √((32 * g + 1) * (1 + (p : ℝ) / n)) = A'
          field_simp
          simp only [Real.sq_sqrt hpr.le, Real.sq_sqrt hnr.le]
          linear_combination (128 * √θ * (p : ℝ) * g * (n + p) * b) * hs2'
  have hT1 : √θ ≤ T := by simp only [T]; linarith
  have hGa : 0 ≤ 2 * a * √s2 * √((32 * g + 1) * (1 + p / n)) + 128 * b * s2 * g * (1 + p / n) := by positivity
  calc (lam * n)⁻¹ * (log N + J * log ρ) + (n : ℝ)⁻¹ * ∫ ω, D ω ∂gam n p k ≤
      (p / n) / lam * (1 + L) * T +
        (2 * a * √s2 * √((32 * g + 1) * (1 + p / n)) + 128 * b * s2 * g * (1 + p / n)) * T :=
        add_le_add t1 (t2.trans (mul_le_mul_of_nonneg_left hT1 hGa))
    _ = _ := by simp only [Grate]; ring


/-- **`lem:typemod`** (continuity in the type): for `u` Lipschitz or quadratic,
`|F_{n,ν} − F_{n,ν'}| ≤ C(√θ + θ log(e/θ)) + o(1)`, `θ = ½‖ν − ν'‖₁`, uniformly over types. -/
theorem lem_typemod {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) {u : (Fin k → ℝ) → ℝ}
    (hu : (∃ c, LipschitzWith c u) ∨ ∃ H : KM k, H.IsSymm ∧ u = quadU H) :
    ∃ C > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p → ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 0) ∧
      ∀ j, ∀ ν ν' : Fin m → ℝ, IsType (p j) ν → IsType (p j) ν' → ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
        |Fnu (n j) (p j) lam V μ u ν - Fnu (n j) (p j) lam V μ u ν'| ≤
          C * (√θ + θ * log (exp 1 / θ)) + κ j := by
  obtain ⟨a, b, ha, hb, hcont, hab⟩ := loss_bound hu
  set L := log m + log (∏ y, μ y)⁻¹
  set G := Grate lam a b (s2V V) L
  have hP : 0 < ∏ y, μ y := Finset.prod_pos fun y _ => hV.pos y
  have hle : ∀ x, μ x ≤ 1 := fun x => by
    rw [← hV.sum]; exact Finset.single_le_sum (f := μ) (fun y _ => (hV.pos y).le) (mem_univ x)
  have hρ : 1 ≤ (∏ y, μ y)⁻¹ :=
    one_le_inv_iff₀.2 ⟨hP, Finset.prod_le_one₀ (fun y _ => (hV.pos y).le) fun y _ => hle y⟩
  have hL : 0 ≤ L := add_nonneg (Real.log_nonneg (by exact_mod_cast hV.ne)) (Real.log_nonneg hρ)
  have hG0 : 0 ≤ G α⁻¹ := by
    simp only [G, Grate]
    have := GaussianComparison.Gauss.gm_nonneg 1
    have := s2V_nonneg V
    positivity
  refine ⟨G α⁻¹ + 1, by linarith, fun {n p} hs => ?_⟩
  refine ⟨fun j => 2 * |G ((p j : ℝ) / n j) - G α⁻¹|, ?_, fun j ν ν' hν hν' θ hθ => ?_⟩
  · have hpn : Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 α⁻¹) := by
      have := hs.ratio.inv₀ hα.ne'
      refine this.congr fun j => ?_
      simp only [inv_div]
    have hGc : Continuous G := by
      show Continuous fun x => Grate lam a b (s2V V) L x
      unfold Grate; fun_prop
    have := ((((hGc.tendsto α⁻¹).comp hpn).sub_const (G α⁻¹)).abs).const_mul 2
    rwa [sub_self, abs_zero, mul_zero] at this
  obtain ⟨hn, hp⟩ := hs.pos j
  have h1 := typemod_one hn hp hlam hcont ha hb (hab (n j)) hV hν hν' hθ
  have hθ' : θ = 1 / 2 * ∑ x, |ν' x - ν x| := by
    rw [hθ]; congr 1; exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
  have h2 := typemod_one hn hp hlam hcont ha hb (hab (n j)) hV hν' hν hθ'
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := hθ ▸ theta_le_one hν hν' hp
  set T := √θ + θ * log (exp 1 / θ)
  have hT0 : 0 ≤ T := add_nonneg (Real.sqrt_nonneg _) (xlogx_nonneg hθ0 hθ1)
  have hT2 : T ≤ 2 := by
    have : √θ ≤ 1 := Real.sqrt_le_one.mpr hθ1
    have := xlogx_le_one hθ0 hθ1
    simp only [T]; linarith
  have hb' : |Fnu (n j) (p j) lam V μ u ν - Fnu (n j) (p j) lam V μ u ν'| ≤ G ((p j : ℝ) / n j) * T := by
    rw [abs_le]; constructor <;> linarith
  refine hb'.trans ?_
  have hd : G ((p j : ℝ) / n j) ≤ G α⁻¹ + |G ((p j : ℝ) / n j) - G α⁻¹| := by
    linarith [le_abs_self (G ((p j : ℝ) / n j) - G α⁻¹)]
  have habs := abs_nonneg (G ((p j : ℝ) / n j) - G α⁻¹)
  nlinarith [mul_le_mul_of_nonneg_right hd hT0]

/-- **`lem:typemod`, at every size** (the form now stated in the paper): there is a continuous `G ≥ 0` on `[0,∞)`,
depending only on `λ, u, Λ, μ`, with `|F_{n,ν} − F_{n,ν'}| ≤ G(p/n)(√θ + θ log(e/θ))` for all `n, p ≥ 1`. -/
theorem lem_typemod_fixed {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) {lam : ℝ} (hlam : 0 < lam)
    {u : (Fin k → ℝ) → ℝ} (hu : (∃ c, LipschitzWith c u) ∨ ∃ H : KM k, H.IsSymm ∧ u = quadU H) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ x, 0 ≤ x → 0 ≤ G x) ∧
      ∀ n p : ℕ, 0 < n → 0 < p → ∀ ν ν' : Fin m → ℝ, IsType p ν → IsType p ν' →
        ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
          |Fnu n p lam V μ u ν - Fnu n p lam V μ u ν'| ≤ G ((p : ℝ) / n) * (√θ + θ * log (exp 1 / θ)) := by
  obtain ⟨a, b, ha, hb, hcont, hab⟩ := loss_bound hu
  set L := log m + log (∏ y, μ y)⁻¹
  refine ⟨Grate lam a b (s2V V) L, by unfold Grate; fun_prop, fun x hx => ?_, fun n p hn hp ν ν' hν hν' θ hθ => ?_⟩
  · have hP : 0 < ∏ y, μ y := Finset.prod_pos fun y _ => hV.pos y
    have hle : ∀ x, μ x ≤ 1 := fun x => by
      rw [← hV.sum]; exact Finset.single_le_sum (f := μ) (fun y _ => (hV.pos y).le) (mem_univ x)
    have hρ : 1 ≤ (∏ y, μ y)⁻¹ :=
      one_le_inv_iff₀.2 ⟨hP, Finset.prod_le_one₀ (fun y _ => (hV.pos y).le) fun y _ => hle y⟩
    have hL : 0 ≤ L := add_nonneg (Real.log_nonneg (by exact_mod_cast hV.ne)) (Real.log_nonneg hρ)
    have := GaussianComparison.Gauss.gm_nonneg 1
    have := s2V_nonneg V
    unfold Grate; positivity
  have h1 := typemod_one hn hp hlam hcont ha hb (hab n) hV hν hν' hθ
  have hθ' : θ = 1 / 2 * ∑ x, |ν' x - ν x| := by
    rw [hθ]; congr 1; exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
  have h2 := typemod_one hn hp hlam hcont ha hb (hab n) hV hν' hν hθ'
  rw [abs_le]; constructor <;> linarith

end GaussianComparison.Cascade
