import GaussianComparison.Attention.ShortcutSimplexDuration

/-! Paper VII. A signed positional clock test for exponentially separated coordinates. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
noncomputable section

variable {ρ M S p γ a b A B : ℝ} {f s : ℝ → Plane}

theorem shrink_negligible (h : b < γ) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, C*shrinkBy γ L < ε*shrinkBy b L := by
  have ht := (shrinkBy_zero (sub_pos.mpr h)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with L hl
  have hi := mul_lt_mul_of_pos_right hl (shrinkBy_pos b L)
  change C*shrinkBy (γ-b) L*shrinkBy b L < _ at hi
  rw [mul_assoc,show shrinkBy (γ-b) L*shrinkBy b L = shrinkBy γ L by
    unfold shrinkBy; rw [← exp_add]; congr 1; ring] at hi
  exact hi

theorem signed_box_start (hg : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ z : Plane, A*shrinkBy b L ≤ z.1 →
      z.1 ≤ shrinkBy b L → |z.2| ≤ B*shrinkBy a L → ShortStart (shrinkBy γ L) z := by
  have ht := mul_pos (by norm_num : (0:ℝ) < 0.45) (log_pos (by norm_num : (1:ℝ) < 1.08))
  have hu := (shrinkBy_zero ha).const_mul B
  rw [mul_zero] at hu
  have hcost := (shrink_cost b hg).sub (((shrinkBy_zero hg).pow 2).const_mul (log A))
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hcost
  have he : (0:ℝ) < 0.01 := by norm_num
  filter_upwards [hu.eventually (gt_mem_nhds he),(shrinkBy_zero hb).eventually (gt_mem_nhds he),
    hcost.eventually (gt_mem_nhds ht)] with L h₁ h₂ h₃ z hm hm' hc
  have hp := mul_pos hA (shrinkBy_pos b L)
  have hx : A*shrinkBy b L ≤ ‖z‖ := hm.trans ((le_abs_self _).trans (norm_fst_le z))
  refine ⟨hp.trans_le hx,?_,?_⟩
  · rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hp.trans_le hm)]
    exact max_lt (hm'.trans_lt h₂) (hc.trans_lt h₁)
  · have hi := log_le_log hp hx
    rw [log_mul hA.ne' (shrinkBy_pos b L).ne',shrinkBy_log] at hi
    change b*L*shrinkBy γ L^2-log A*shrinkBy γ L^2 < _ at h₃
    linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (shrinkBy γ L))]

theorem SignedBranches.signed_box (h : SignedBranches ρ M S f s)
    (hg : 0 < γ) (ha : 0 < a) (hb : 0 < b) (hd : b < γ)
    (hgap : slowRate ρ*b < fastRate ρ*a) (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ z : Plane, A*shrinkBy b L ≤ z.1 →
      z.1 ≤ shrinkBy b L → |z.2| ≤ B*shrinkBy a L →
      reaches (signedPlane ρ (shrinkBy γ L) 1) z (f (shrinkBy γ L)) := by
  obtain ⟨e,he,ht⟩ := h.basins
  have hc : Tendsto (fun L : ℝ => (fastRate ρ*a-slowRate ρ*b)*L) atTop atTop :=
    tendsto_id.const_mul_atTop (sub_pos.mpr hgap)
  have hy := (shrinkBy_zero ha).const_mul B
  rw [mul_zero] at hy
  filter_upwards [(shrinkBy_zero hg).eventually ht,signed_box_start hg ha hb hA B,
    shrink_negligible hd 8 hA,hy.eventually (gt_mem_nhds zero_lt_one),
    hc.eventually (eventually_gt_atTop
      (-fastRate ρ*log (e/4)-slowRate ρ*log A+fastRate ρ*log B))] with
    L h₁ h₂ h₃ h₄ h₅ z hm hm' hz
  have hp := mul_pos hA (shrinkBy_pos b L)
  have hx := mul_pos hB (shrinkBy_pos a L)
  apply h₁.signed (h₂ z hm hm' hz) (hp.trans_le hm) hx hz
  · rw [abs_of_pos (shrinkBy_pos γ L)]
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) (shrinkBy_pos γ L).le)
      (hz.trans h₄.le)).trans (h₃.le.trans hm)
  · have hi := log_le_log hp hm
    rw [log_mul hA.ne' (shrinkBy_pos b L).ne',shrinkBy_log] at hi
    rw [signedClock,log_mul hB.ne' (shrinkBy_pos a L).ne',shrinkBy_log]
    linarith [mul_le_mul_of_nonneg_left hi h.rates.order.1.le]


theorem ceil_decay {k L : ℝ} (hr : 0 < ρ) (hu : ρ < 1) (hk : 0 ≤ k*L) :
    ρ*shrinkBy (-log ρ*k) L ≤ ρ^⌈k*L⌉₊ ∧ ρ^⌈k*L⌉₊ ≤ shrinkBy (-log ρ*k) L := by
  have hp := shrinkBy_pos (-log ρ*k) L
  have hn := log_neg hr hu
  rw [← log_le_log_iff (mul_pos hr hp) (by positivity),
    ← log_le_log_iff (by positivity) hp,log_mul hr.ne' hp.ne',log_pow,shrinkBy_log]
  constructor
  · linarith [mul_le_mul_of_nonpos_right (Nat.ceil_lt_add_one hk).le hn.le]
  · linarith [mul_le_mul_of_nonpos_right (Nat.le_ceil (k*L)) hn.le]

theorem ceil_growth {C k L : ℝ} (hc : 1 < C) (hk : 0 ≤ k*L) (γ : ℝ) :
    C^⌈k*L⌉₊*shrinkBy γ L ≤ C*shrinkBy (γ-log C*k) L := by
  have hp : 0 < C := by linarith
  rw [← log_le_log_iff (mul_pos (by positivity) (shrinkBy_pos _ _)) (mul_pos hp (shrinkBy_pos _ _)),
    log_mul (by positivity) (shrinkBy_pos _ _).ne',log_mul hp.ne' (shrinkBy_pos _ _).ne',
    log_pow,shrinkBy_log,shrinkBy_log]
  linarith [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hk).le (log_pos hc).le]

theorem SimplexRates.reverse_exponents (h : SimplexRates ρ) {k : ℝ} (hk : 0 < k)
    (hu : k < γ/(slowRate ρ*(1-log ρ/fastRate ρ))) :
    0 < γ-slowRate ρ*k ∧ 0 < -log ρ*k ∧ -log ρ*k < γ ∧
      slowRate ρ*(-log ρ*k) < fastRate ρ*(γ-slowRate ρ*k) := by
  obtain ⟨hs,hf,hr,ht⟩ := h.order
  have hp := hs.trans hf
  have hn := div_neg_of_neg_of_pos hr hp
  rw [lt_div_iff₀ (mul_pos hs (by linarith))] at hu
  have he := mul_lt_mul_of_pos_right hu hp
  have hb := mul_pos (neg_pos.mpr hr) hk
  have hi : slowRate ρ*(-log ρ*k) < fastRate ρ*(γ-slowRate ρ*k) := by
    have hm := congrArg (fun x => k*slowRate ρ*x) (div_mul_cancel₀ (log ρ) hp.ne')
    linarith
  have ha := pos_of_mul_pos_right ((mul_pos hs hb).trans hi) hp.le
  exact ⟨ha,hb,by linarith [mul_lt_mul_of_pos_right ht hk],hi⟩

end
end GaussianComparison.Attention.Shortcut
