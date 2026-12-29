import GaussianComparison.Attention.ShortcutClaims

/-! Deterministic implications for Paper VII. -/
namespace GaussianComparison.Attention.Shortcut

theorem swap_gap : SwapClaim := by
  intro A B C q s m c hA hB hAB hC hm hc
  have gap : 0 < (A^2-1) - 8*(B^2-1) := by
    rcases le_or_gt B 1 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+B by linarith)]
    · have pos : 0 < (A-1-8*(B-1))*(A+1) :=
        mul_pos (by linarith) (by linarith)
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < A-B by linarith)]
  unfold cubic
  convert div_pos (mul_pos (mul_pos (mul_pos hC (sq_pos_of_ne_zero hc))
    (sq_pos_of_ne_zero hm)) gap) (by norm_num : (0:ℝ) < 16) using 1
  ring

theorem clock_gap : ClockClaim := by
  intro P H U R K hu hh hp _hr
  have h : 0 < H := hu.trans hh
  have p : 0 < P := h.trans hp
  have d : 0 < P-U := sub_pos.mpr (hh.trans hp)
  dsimp
  refine ⟨div_pos (sub_pos.mpr hp) (mul_pos h d), ?_, ?_⟩
  · apply (div_lt_div_iff₀ (mul_pos h d) h).mpr
    nlinarith
  · field_simp
    ring

theorem tube_bound : TubeClaim := by
  intro e q b r x base pos step cert n
  induction n with
  | zero => exact base
  | succ i ih =>
    obtain ⟨hx,hq,hb⟩ := pos i
    exact (step i).trans (le_trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hq))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx ih 2) hb)) (cert i))

theorem energy_bound : EnergyClaim := by
  intro f E J a C ha he hj mono nonneg step sub n
  have allSteps (i : ℕ) :
      2*(f i-f 0) ≤ -(a-0.59)*E i + 0.101*J i := by
    induction i with
    | zero => rw [he,hj]; simp
    | succ i ih => linarith [step i]
  obtain ⟨N,hn,hjN⟩ := sub n
  apply (mono hn).trans
  apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
  linarith [allSteps N, nonneg N]

open Filter Topology

/-- Accumulated squared step lengths with the cofinal bound have vanishing increments. -/
theorem energy_increments {f E J : ℕ → ℝ} {a C : ℝ} (ha : 0.994 < a)
    (he : E 0 = 0) (hj : J 0 = 0) (mono : Monotone E) (nonneg : ∀ i, 0 ≤ f i)
    (step : ∀ i, 2*(f (i+1)-f i) ≤ -(a-0.59)*(E (i+1)-E i) +
      0.101*(J (i+1)-J i))
    (sub : ∀ n, ∃ N ≥ n, J N ≤ 4*E N + C) :
    Tendsto (fun i => E (i+1) - E i) atTop (𝓝 0) := by
  have ht := tendsto_atTop_ciSup mono
    ⟨_, Set.forall_mem_range.mpr (energy_bound f E J a C ha he hj mono nonneg step sub)⟩
  simpa [Function.comp_def] using (ht.comp (tendsto_add_atTop_nat 1)).sub ht

open List

private theorem move_on (score : List Bool → ℝ) (T : ℕ)
    (swap : ∀ l r : List Bool, l.length + 2 + r.length = T →
      score (l ++ true :: false :: r) < score (l ++ false :: true :: r))
    (n : ℕ) (l r : List Bool) (len : l.length + 1 + n + r.length = T) :
    score (l ++ true :: (replicate n false ++ r)) ≤
      score (l ++ (replicate n false ++ true :: r)) ∧
    (n ≠ 0 → score (l ++ true :: (replicate n false ++ r)) <
      score (l ++ (replicate n false ++ true :: r))) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    have h := swap l (replicate n false ++ r) (by simp; omega)
    have hh := (ih (l ++ [false]) (by simp; omega)).1
    simp only [append_assoc, singleton_append] at hh
    rw [replicate_succ, cons_append, cons_append]
    exact ⟨(h.trans_le hh).le, fun _ => h.trans_le hh⟩

theorem optimal_order : OrderClaim := by
  intro score T swap s hs
  induction s generalizing score T with
  | nil => simp
  | cons b s ih =>
    have h := ih (fun t => score (b :: t)) s.length (by
      intro l r len
      exact swap (b :: l) r (by simp at hs ⊢; omega)) rfl
    let z := replicate (s.count false) false ++ replicate (s.count true) true
    have weak : score (b :: s) ≤ score (b :: z) := by
      by_cases e : s = z
      · exact le_of_eq (congrArg (fun t => score (b :: t)) e)
      · exact (h e).le
    cases b with
    | false =>
      simp [replicate_succ]
      exact fun ne => h ne
    | true =>
      have len : s.count false + s.count true = s.length := by
        clear h weak ih hs z
        induction s with
        | nil => simp
        | cons a s h => cases a <;> simp <;> omega
      have mv := move_on score T swap (s.count false) [] (replicate (s.count true) true)
        (by simp at hs ⊢; omega)
      simp only [nil_append] at mv
      simp [replicate_succ]
      intro ne
      by_cases e : s = z
      · apply weak.trans_lt
        apply mv.2
        intro eq
        apply ne
        simp [z, eq] at e ⊢
        exact e
      · exact (h e).trans_le mv.1

end GaussianComparison.Attention.Shortcut

namespace GaussianComparison.Attention.Shortcut
open Filter Topology

theorem axial_return : ReturnClaim := by
  intro a r ha _hr bound x init step
  have dec (i : ℕ) (hi : x i ∈ Set.Icc 1 r) : 1 ≤ x (i+1) ∧ x (i+1) ≤ x i := by
    obtain ⟨h1,h2⟩ := hi
    have h3 : a*x i*(1+x i) ≤ a*r*(1+r) := by gcongr
    rw [step]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (h3.trans bound.le))]
    · have hx : 0 < x i := by linarith
      have hh : 0 ≤ a*x i*(1+x i) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) hh]
  have mem (i : ℕ) : x i ∈ Set.Icc 1 r := by
    induction i with
    | zero => exact init
    | succ i ih => exact ⟨(dec i ih).1, (dec i ih).2.trans ih.2⟩
  have ht := tendsto_atTop_ciInf (antitone_nat_of_succ_le (fun i => (dec i (mem i)).2))
    ⟨1, Set.forall_mem_range.mpr (fun i => (mem i).1)⟩
  let l := ⨅ i, x i
  have lo : 1 ≤ l := le_ciInf (fun i => (mem i).1)
  have eq : l = l * (1+a-a*l^2) := by
    apply tendsto_nhds_unique (ht.comp (tendsto_add_atTop_nat 1))
    simp only [Function.comp_def, step]
    exact ht.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul (ht.pow 2)))
  have hl : l = 1 := by
    by_contra ne
    have h : 1 < l := lt_of_le_of_ne lo (Ne.symm ne)
    have hlp : 0 < l := by linarith
    have hdiff : 0 < l-1 := by linarith
    have : 0 < a*l*(1+l)*(l-1) := by positivity
    linarith
  rw [← hl]
  exact ht

end GaussianComparison.Attention.Shortcut
