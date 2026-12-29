/-
Paper V, `thm:conc_k`, Step 3 of the proof (`app:conc`): the block argument.

Given the per-level estimates of Steps 1–2 of the paper as hypotheses (on the level fluctuations `V_l`, the
conditional covariances through `Ct_l = p⁻²tr(C_l^v)²`, `Ht_l = p⁻²tr(H_l^v)²`, `HC_l = p⁻²tr(H_l^vC_l^v)`, the covariance
matrix `K` of the variables `L_l`, and the martingale means `g_l`), this file proves `eq:Wv`:
`δ Σ_l V_l ≤ 26 d²/j + 9 j² δ Σ_l Ht_l` for `1 ≤ j`, `2j ≤ r + 1`.

The blocks are `Δ_b = [t_b, t_{b+1})`, `t_b = ⌈b(r+1)/j⌉`, `b < j`; they are the paper's `Δ_{b+1}`.
Everything here is finite algebra; no probability is used: the variance of a block average is the quadratic form of `K`.
-/
import Mathlib

open Finset Real

namespace GaussianComparison.Cascade.ConcBlocks

/-- `t_b = ⌈b N / j⌉`. -/
noncomputable def tb (N j b : ℕ) : ℕ := ⌈(b : ℝ) * N / j⌉₊

lemma tb_bounds (N j b : ℕ) (hj : 0 < j) :
    (b : ℝ) * N / j ≤ tb N j b ∧ (tb N j b : ℝ) < b * N / j + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

lemma tb_zero (N j : ℕ) : tb N j 0 = 0 := by simp [tb]

lemma tb_last (N j : ℕ) (hj : 0 < j) : tb N j j = N := by
  unfold tb
  have : (j : ℝ) * N / j = N := by field_simp
  rw [this, Nat.ceil_natCast]

lemma tb_mono (N j : ℕ) (hj : 0 < j) : Monotone (tb N j) := fun a b hab => by
  unfold tb
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

/-- Blocks split a sum over `[0, N)`. -/
lemma sum_blocks (N j : ℕ) (hj : 0 < j) (f : ℕ → ℝ) :
    ∑ l ∈ range N, f l = ∑ b ∈ range j, ∑ l ∈ Ico (tb N j b) (tb N j (b + 1)), f l := by
  have key : ∀ m, ∑ l ∈ Ico 0 (tb N j m), f l = ∑ b ∈ range m, ∑ l ∈ Ico (tb N j b) (tb N j (b + 1)), f l := by
    intro m
    induction m with
    | zero => simp [tb_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive _ (Nat.zero_le _)
        (tb_mono N j hj (Nat.le_succ m))]
  rw [← key j, tb_last N j hj, Finset.range_eq_Ico]

lemma card_block (N j b : ℕ) (hj : 0 < j) :
    ((N : ℝ) / j - 1 < (Ico (tb N j b) (tb N j (b + 1))).card) ∧
      ((Ico (tb N j b) (tb N j (b + 1))).card : ℝ) < N / j + 1 := by
  rw [Nat.card_Ico, Nat.cast_sub (tb_mono N j hj (Nat.le_succ b))]
  obtain ⟨a1, a2⟩ := tb_bounds N j b hj
  obtain ⟨b1, b2⟩ := tb_bounds N j (b + 1) hj
  push_cast at b1 b2
  have e : ((b : ℝ) + 1) * N / j = b * N / j + N / j := by ring
  rw [e] at b1 b2
  constructor <;> linarith

/-- The variance decomposition of a block: `Σ_I K_ll = |I|⁻¹ ΣΣK + (2|I|)⁻¹ ΣΣ(K_ll + K_l'l' − 2K_ll')`. -/
lemma diag_decomp (I : Finset ℕ) (hI : I.Nonempty) (K : ℕ → ℕ → ℝ) :
    ∑ l ∈ I, K l l = (I.card : ℝ)⁻¹ * ∑ l ∈ I, ∑ l' ∈ I, K l l' +
      (2 * I.card : ℝ)⁻¹ * ∑ l ∈ I, ∑ l' ∈ I, (K l l + K l' l' - 2 * K l l') := by
  have hm : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have e : ∑ l ∈ I, ∑ l' ∈ I, (K l l + K l' l' - 2 * K l l') =
      2 * I.card * ∑ l ∈ I, K l l - 2 * ∑ l ∈ I, ∑ l' ∈ I, K l l' := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [e]; field_simp; ring

/-- **Step 3 of `thm:conc_k`** (`eq:Wv`), the block argument. Here `N = r + 1`, `δ = 1/N`, and `N ≤ l j` means
`ζ_l ≥ 1/j`. -/
theorem block_bound {N j : ℕ} (hj : 1 ≤ j) (hjN : 2 * j ≤ N) {d : ℝ} (hd : 0 ≤ d)
    (V Ct Ht HC : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (hg : Monotone g) (hg0 : ∀ l, 0 ≤ g l)
    (hgd : ∀ l, g l ≤ d)
    (hV : ∀ l < N, V l ≤ Ct l + K l l)
    (hCd : ∀ l < N, Ct l ≤ d ^ 2)
    (hCH : ∀ l < N, N ≤ l * j → Ct l ≤ j ^ 2 * Ht l)
    (hHC : ∀ l < N, N ≤ l * j → HC l ≤ j * Ht l)
    (hHt : ∀ l, 0 ≤ Ht l)
    (hK : ∀ l < N, K l l ≤ 4 * d ^ 2)
    (hKd : ∀ l < N, ∀ l' < N, K l l + K l' l' - 2 * K l l' ≤ 16 * d * |g l - g l'|)
    (hBL : ∀ I ⊆ range N, ∑ l ∈ I, ∑ l' ∈ I, K l l' ≤ 4 * N * ∑ l ∈ I, HC l) :
    (N : ℝ)⁻¹ * ∑ l ∈ range N, V l ≤ 26 * d ^ 2 / j + 9 * j ^ 2 * ((N : ℝ)⁻¹ * ∑ l ∈ range N, Ht l) := by
  have hj0 : 0 < j := hj
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hN : (0 : ℝ) < N := by have : 0 < N := by omega
                              exact_mod_cast this
  have hjNr : (2 : ℝ) * j ≤ N := by exact_mod_cast hjN
  set t := tb N j
  set Δ : ℕ → Finset ℕ := fun b => Ico (t b) (t (b + 1))
  have hΔN : ∀ b < j, ∀ l ∈ Δ b, l < N := fun b hb l hl => by
    have := (Finset.mem_Ico.1 hl).2
    have h2 : t (b + 1) ≤ t j := tb_mono N j hj0 (by omega)
    rw [show t j = N from tb_last N j hj0] at h2
    omega
  have hcard : ∀ b, (N : ℝ) / (2 * j) ≤ (Δ b).card ∧ ((Δ b).card : ℝ) ≤ 2 * N / j := fun b => by
    obtain ⟨h1, h2⟩ := card_block N j b hj0
    have hNj : (2 : ℝ) ≤ N / j := by rw [le_div_iff₀ (by positivity)]; linarith
    have e1 : (N : ℝ) / (2 * j) = N / j / 2 := by field_simp
    have e2 : 2 * (N : ℝ) / j = 2 * (N / j) := by ring
    constructor <;> [rw [e1]; rw [e2]] <;> [linarith; linarith]
  have hne : ∀ b, (Δ b).Nonempty := fun b => by
    have h := (hcard b).1
    have : (0 : ℝ) < (Δ b).card := lt_of_lt_of_le (by positivity) h
    exact Finset.card_pos.1 (by exact_mod_cast this)
  -- outside the first block, `ζ_l ≥ 1/j`
  have hfar : ∀ b, 1 ≤ b → ∀ l ∈ Δ b, N ≤ l * j := fun b hb l hl => by
    have h1 := (Finset.mem_Ico.1 hl).1
    have h2 : t 1 ≤ t b := tb_mono N j hj0 hb
    have h3 := (tb_bounds N j 1 hj0).1
    have : (N : ℝ) ≤ l * j := by
      have : ((t 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast h2.trans h1
      have := h3.trans this
      rw [Nat.cast_one, one_mul, div_le_iff₀ (by positivity)] at this
      exact this
    exact_mod_cast this
  -- oscillation of `g` on a block
  have hosc : ∀ b, ∀ l ∈ Δ b, ∀ l' ∈ Δ b, |g l - g l'| ≤ g (t (b + 1)) - g (t b) := fun b l hl l' hl' => by
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 hl
    obtain ⟨b1, b2⟩ := Finset.mem_Ico.1 hl'
    rw [abs_le]
    constructor
    · linarith [hg a1, hg a2.le, hg b1, hg b2.le]
    · linarith [hg a1, hg a2.le, hg b1, hg b2.le]
  have htel : ∑ b ∈ range j, (g (t (b + 1)) - g (t b)) ≤ d := by
    rw [Finset.sum_range_sub (fun b => g (t b))]
    linarith [hgd (t j), hg0 (t 0)]
  -- the three sums
  set SH := (N : ℝ)⁻¹ * ∑ l ∈ range N, Ht l
  -- (1) the `Ct` part
  have hC : (N : ℝ)⁻¹ * ∑ l ∈ range N, Ct l ≤ 2 * d ^ 2 / j + j ^ 2 * SH := by
    rw [sum_blocks N j hj0 Ct, show range j = insert 0 ((range j).erase 0) by
      rw [Finset.insert_erase (Finset.mem_range.2 hj0)], Finset.sum_insert (Finset.notMem_erase 0 _)]
    have h0 : ∑ l ∈ Δ 0, Ct l ≤ (Δ 0).card * d ^ 2 := by
      have := Finset.sum_le_sum fun l hl => hCd l (hΔN 0 hj0 l hl)
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have h1 : ∑ b ∈ (range j).erase 0, ∑ l ∈ Δ b, Ct l ≤ ∑ b ∈ (range j).erase 0, ∑ l ∈ Δ b, j ^ 2 * Ht l :=
      Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun l hl => by
        obtain ⟨hb0, hbj⟩ := Finset.mem_erase.1 hb
        exact hCH l (hΔN b (Finset.mem_range.1 hbj) l hl) (hfar b (Nat.one_le_iff_ne_zero.2 hb0) l hl)
    have h2 : ∑ b ∈ (range j).erase 0, ∑ l ∈ Δ b, j ^ 2 * Ht l ≤ j ^ 2 * ∑ l ∈ range N, Ht l := by
      rw [sum_blocks N j hj0 Ht, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun b _ _ =>
        Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (hHt l)
    have hc0 := (hcard 0).2
    have : (N : ℝ)⁻¹ * ((Δ 0).card * d ^ 2) ≤ 2 * d ^ 2 / j := by
      rw [inv_mul_le_iff₀ hN]
      calc ((Δ 0).card : ℝ) * d ^ 2 ≤ 2 * N / j * d ^ 2 := mul_le_mul_of_nonneg_right hc0 (by positivity)
        _ = _ := by ring
    have hSH : (N : ℝ)⁻¹ * (j ^ 2 * ∑ l ∈ range N, Ht l) = j ^ 2 * SH := by simp only [SH]; ring
    rw [mul_add]
    have := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hN.le)
    have := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hN.le)
    linarith
  -- (2) the `K` part
  have hKb0 : (N : ℝ)⁻¹ * ∑ l ∈ Δ 0, K l l ≤ 8 * d ^ 2 / j := by
    have h0 : ∑ l ∈ Δ 0, K l l ≤ (Δ 0).card * (4 * d ^ 2) := by
      have := Finset.sum_le_sum fun l hl => hK l (hΔN 0 hj0 l hl)
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    rw [inv_mul_le_iff₀ hN]
    calc _ ≤ _ := h0
      _ ≤ 2 * N / j * (4 * d ^ 2) := mul_le_mul_of_nonneg_right (hcard 0).2 (by positivity)
      _ = _ := by ring
  have hKb : ∀ b, 1 ≤ b → b < j → (N : ℝ)⁻¹ * ∑ l ∈ Δ b, K l l ≤
      8 * j ^ 2 * ((N : ℝ)⁻¹ * ∑ l ∈ Δ b, Ht l) + 8 * d * (2 / j) * (g (t (b + 1)) - g (t b)) := by
    intro b hb hbj
    set m : ℝ := ((Δ b).card : ℝ) with hmdef
    have hm : 0 < m := by simp only [m]; exact_mod_cast (hne b).card_pos
    have hsub : Δ b ⊆ range N := fun l hl => Finset.mem_range.2 (hΔN b hbj l hl)
    have hbl := hBL (Δ b) hsub
    have hHCb : ∑ l ∈ Δ b, HC l ≤ j * ∑ l ∈ Δ b, Ht l := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l hl => hHC l (hΔN b hbj l hl) (hfar b hb l hl)
    have hpair : ∑ l ∈ Δ b, ∑ l' ∈ Δ b, (K l l + K l' l' - 2 * K l l') ≤
        m * m * (16 * d * (g (t (b + 1)) - g (t b))) := by
      have := Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun l' hl' =>
        (hKd l (hΔN b hbj l hl) l' (hΔN b hbj l' hl')).trans
          (mul_le_mul_of_nonneg_left (hosc b l hl l' hl') (by positivity))
      simpa [Finset.sum_const, nsmul_eq_mul, m, mul_assoc] using this
    rw [diag_decomp (Δ b) (hne b) K]
    have hosc0 : 0 ≤ g (t (b + 1)) - g (t b) := sub_nonneg.2 (hg (tb_mono N j hj0 (Nat.le_succ b)))
    have hHt0 : 0 ≤ ∑ l ∈ Δ b, Ht l := Finset.sum_nonneg fun l _ => hHt l
    have t1 : (m : ℝ)⁻¹ * ∑ l ∈ Δ b, ∑ l' ∈ Δ b, K l l' ≤ (m : ℝ)⁻¹ * (4 * N * (j * ∑ l ∈ Δ b, Ht l)) :=
      mul_le_mul_of_nonneg_left (hbl.trans (mul_le_mul_of_nonneg_left hHCb (by positivity)))
        (inv_nonneg.2 hm.le)
    have t2 : (2 * m : ℝ)⁻¹ * ∑ l ∈ Δ b, ∑ l' ∈ Δ b, (K l l + K l' l' - 2 * K l l') ≤
        (2 * m : ℝ)⁻¹ * (m * m * (16 * d * (g (t (b + 1)) - g (t b)))) :=
      mul_le_mul_of_nonneg_left hpair (by positivity)
    have hm1 : (N : ℝ) / (2 * j) ≤ m := (hcard b).1
    have hm2 : m ≤ 2 * N / j := (hcard b).2
    have u1 : (N : ℝ)⁻¹ * ((m : ℝ)⁻¹ * (4 * N * (j * ∑ l ∈ Δ b, Ht l))) ≤
        8 * j ^ 2 * ((N : ℝ)⁻¹ * ∑ l ∈ Δ b, Ht l) := by
      have e : (N : ℝ)⁻¹ * ((m : ℝ)⁻¹ * (4 * N * (j * ∑ l ∈ Δ b, Ht l))) = 4 * j / m * ∑ l ∈ Δ b, Ht l := by
        field_simp
      rw [e]
      have : 4 * (j : ℝ) / m ≤ 8 * j ^ 2 / N := by
        rw [div_le_div_iff₀ hm hN]
        have := mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ 8 * j ^ 2 by positivity)
        have e2 : 8 * (j : ℝ) ^ 2 * (N / (2 * j)) = 4 * j * N := by field_simp; ring
        nlinarith
      calc 4 * (j : ℝ) / m * ∑ l ∈ Δ b, Ht l ≤ 8 * j ^ 2 / N * ∑ l ∈ Δ b, Ht l :=
            mul_le_mul_of_nonneg_right this hHt0
        _ = _ := by ring
    have u2 : (N : ℝ)⁻¹ * ((2 * m : ℝ)⁻¹ * (m * m * (16 * d * (g (t (b + 1)) - g (t b))))) ≤
        8 * d * (2 / j) * (g (t (b + 1)) - g (t b)) := by
      have e : (N : ℝ)⁻¹ * ((2 * m : ℝ)⁻¹ * (m * m * (16 * d * (g (t (b + 1)) - g (t b))))) =
          (m / N) * (8 * d * (g (t (b + 1)) - g (t b))) := by field_simp; ring
      rw [e]
      have : m / N ≤ 2 / j := by rw [div_le_iff₀ hN]; calc m ≤ 2 * N / j := hm2
                                                         _ = 2 / j * N := by ring
      have h8 : 0 ≤ 8 * d * (g (t (b + 1)) - g (t b)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this h8]
    have := mul_le_mul_of_nonneg_left t1 (inv_nonneg.2 hN.le)
    have := mul_le_mul_of_nonneg_left t2 (inv_nonneg.2 hN.le)
    rw [mul_add]
    linarith
  have hKall : (N : ℝ)⁻¹ * ∑ l ∈ range N, K l l ≤ 24 * d ^ 2 / j + 8 * j ^ 2 * SH := by
    rw [sum_blocks N j hj0, show range j = insert 0 ((range j).erase 0) by
      rw [Finset.insert_erase (Finset.mem_range.2 hj0)], Finset.sum_insert (Finset.notMem_erase 0 _), mul_add,
      Finset.mul_sum (s := (range j).erase 0)]
    have h1 : ∑ b ∈ (range j).erase 0, (N : ℝ)⁻¹ * ∑ l ∈ Δ b, K l l ≤ ∑ b ∈ (range j).erase 0,
        (8 * j ^ 2 * ((N : ℝ)⁻¹ * ∑ l ∈ Δ b, Ht l) + 8 * d * (2 / j) * (g (t (b + 1)) - g (t b))) :=
      Finset.sum_le_sum fun b hb => by
        obtain ⟨hb0, hbj⟩ := Finset.mem_erase.1 hb
        exact hKb b (Nat.one_le_iff_ne_zero.2 hb0) (Finset.mem_range.1 hbj)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum (s := (range j).erase 0) (a := 8 * (j : ℝ) ^ 2),
      ← Finset.mul_sum (s := (range j).erase 0) (a := 8 * d * (2 / (j : ℝ)))] at h1
    have h2 : ∑ b ∈ (range j).erase 0, (N : ℝ)⁻¹ * ∑ l ∈ Δ b, Ht l ≤ SH := by
      rw [← Finset.mul_sum]
      simp only [SH]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hN.le)
      rw [sum_blocks N j hj0 Ht]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun b _ _ =>
        Finset.sum_nonneg fun l _ => hHt l
    have h3 : ∑ b ∈ (range j).erase 0, (g (t (b + 1)) - g (t b)) ≤ d :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun b _ _ =>
        sub_nonneg.2 (hg (tb_mono N j hj0 (Nat.le_succ b)))) htel
    have hcoef : 0 ≤ 8 * d * (2 / (j : ℝ)) := by positivity
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 * j ^ 2 by positivity)
    have := mul_le_mul_of_nonneg_left h3 hcoef
    have e : 8 * d * (2 / (j : ℝ)) * d = 16 * d ^ 2 / j := by ring
    have e2 : 24 * d ^ 2 / (j : ℝ) = 8 * d ^ 2 / j + 16 * d ^ 2 / j := by ring
    linarith
  have hVs : ∑ l ∈ range N, V l ≤ ∑ l ∈ range N, Ct l + ∑ l ∈ range N, K l l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l hl => hV l (Finset.mem_range.1 hl)
  have := mul_le_mul_of_nonneg_left hVs (inv_nonneg.2 hN.le)
  have e : 26 * d ^ 2 / (j : ℝ) = 2 * d ^ 2 / j + 24 * d ^ 2 / j := by ring
  rw [mul_add] at this
  linarith

/-- **The choice of `j`** in the proof of `thm:conc_k`: if `W ≤ D` always, and `W ≤ D'(26/j + 9j²𝗌)` for every
`1 ≤ j` with `2j ≤ N`, where `𝗌 ≥ 2/N`, then `W ≤ 62 max(D, D') 𝗌^{1/3}` (take `j = ⌈𝗌^{−1/3}⌉`). -/
theorem choose_j {N : ℕ} (hN : 0 < N) {W D D' s : ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D') (hs : 0 < s) (hsN : 2 / (N : ℝ) ≤ s)
    (hW0 : W ≤ D) (hW : ∀ j : ℕ, 1 ≤ j → 2 * j ≤ N → W ≤ D' * (26 / j + 9 * j ^ 2 * s)) :
    W ≤ 62 * max D D' * s ^ (1 / 3 : ℝ) := by
  have hc : 0 < s ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hs _
  have hM : D ≤ max D D' := le_max_left _ _
  have hM' : D' ≤ max D D' := le_max_right _ _
  have hM0 : 0 ≤ max D D' := hD.trans hM
  by_cases h1 : 1 ≤ s
  · have : 1 ≤ s ^ (1 / 3 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    nlinarith
  push Not at h1
  set x := s ^ (-(1 / 3) : ℝ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs h1.le (by norm_num)
  have hxc : x * s ^ (1 / 3 : ℝ) = 1 := by
    rw [hx, ← Real.rpow_add hs]; norm_num
  have hx2 : x ^ 2 * s = s ^ (1 / 3 : ℝ) := by
    have : s = (s ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    have e : x ^ 2 * s = (x * s ^ (1 / 3 : ℝ)) ^ 2 * s ^ (1 / 3 : ℝ) := by
      conv_lhs => rw [this]
      ring
    rw [e, hxc]; ring
  set j := ⌈x⌉₊
  have hj1 : x ≤ j := Nat.le_ceil x
  have hj2 : (j : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hjpos : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := hx1.trans hj1
    exact_mod_cast this
  by_cases h2 : 2 * j ≤ N
  · have hb := hW j hjpos h2
    have hjr : (0 : ℝ) < j := by exact_mod_cast hjpos
    have t1 : 26 / (j : ℝ) ≤ 26 * s ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ hjr]
      have := mul_le_mul_of_nonneg_left hj1 hc.le
      nlinarith
    have t2 : 9 * (j : ℝ) ^ 2 * s ≤ 36 * s ^ (1 / 3 : ℝ) := by
      have hj2' : (j : ℝ) ≤ 2 * x := by linarith
      have : (j : ℝ) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
      nlinarith
    have : W ≤ D' * (62 * s ^ (1 / 3 : ℝ)) :=
      hb.trans (mul_le_mul_of_nonneg_left (by linarith) hD')
    nlinarith
  · push Not at h2
    -- `2j > N` forces `𝗌` to be of order one
    have hNr : (N : ℝ) < 2 * j := by exact_mod_cast h2
    have hjr : (0 : ℝ) < j := by exact_mod_cast hjpos
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hsj : 1 / (j : ℝ) < s := by
      calc 1 / (j : ℝ) < 2 / N := by rw [div_lt_div_iff₀ hjr hN0]; linarith
        _ ≤ s := hsN
    -- s > 1/j ≥ 1/(2x)`, so `s^{1/3} = x² s ≥ x/2 ≥ 1/2`
    have : (1 : ℝ) / 2 ≤ s ^ (1 / 3 : ℝ) := by
      have hj2' : (j : ℝ) ≤ 2 * x := by linarith
      have h3 : 1 / (2 * x) ≤ 1 / (j : ℝ) := one_div_le_one_div_of_le hjr hj2'
      have h4 : 1 / (2 * x) < s := h3.trans_lt hsj
      rw [div_lt_iff₀ (by positivity)] at h4
      nlinarith
    nlinarith

end GaussianComparison.Cascade.ConcBlocks
