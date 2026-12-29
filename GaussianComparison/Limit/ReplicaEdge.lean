/- The original endpoint at the optimal parameters below the window. -/
import GaussianComparison.Limit.ReplicaSpectral
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank

theorem below_us {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ))) : us α (sq α γ) = ue α := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hrpow : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by rw [rpow_neg hα0.le, ← sqrt_eq_rpow]
  have hsq := (sq_spec hα hγ).1
  set s := sq α γ
  have hs_pos : 0 < s := lt_trans (wm_pos hα) hsq.1
  have h2 : s < (√α - 1) / √α := by
    rw [hrpow] at hbelow
    have : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
    linarith
  have hus : us α s = ue α := by
    rw [us]
    apply min_eq_left
    rw [ue, le_sub_iff_add_le, le_div_iff₀ hs_pos]
    have h1 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
    rw [h1]
    have h3 : s * √α < √α - 1 := (lt_div_iff₀ (by linarith : 0 < √α)).1 h2
    have h4 : √α / (√α - 1) * s < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by linarith : 0 < √α - 1)]; linarith
    linarith
  exact hus

theorem optimal_original {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ))) :
    A0star α γ = wm α * B0star α γ / sq α γ ∧
    (sq α γ-wm α) / √(sq α γ) = 1/(α*kstar α γ) := by
  have ha : 0 < α := by linarith
  have hq := (sq_spec hα hγ).1.1
  have hpos := (wm_pos hα).trans hq
  have h := below_us hα hγ hbelow
  have hκ : kstar α γ = √(sq α γ)/(α*(sq α γ-wm α)) := by rw [kstar,h,zu_ue' hα]
  have hB : 1-B0star α γ = α * ue α * (sq α γ-wm α) := by
    rw [B0star,h,zu_ue' hα]; ring
  have hroot : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have he : wm α * α * (ue α)^2 = 1 := by
    have hr : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by rw [rpow_neg ha.le, ← sqrt_eq_rpow]
    rw [wm,hr,ue]
    field_simp [show √α - 1 ≠ 0 by linarith]
    nlinarith [sq_sqrt ha.le]
  have hk := (hier_opt hα hγ).2.2.2.1
  have hb := sub_pos.mpr (hier_opt hα hγ).2.1
  have hd := sub_pos.mpr hq
  constructor
  · have hid : kstar α γ * (1-B0star α γ) = √(sq α γ)*ue α := by
      rw [hκ,hB]; field_simp
    rw [A0star,div_eq_div_iff (by positivity) hpos.ne']
    rw [mul_assoc α,← mul_pow,hid,mul_pow,sq_sqrt hpos.le]
    linear_combination -(B0star α γ * sq α γ) * he
  · rw [hκ]; field_simp

set_option maxHeartbeats 800000 in
theorem original_edge_limits {dimB : ℕ → ℕ} (growth : Tendsto dimB atTop atTop) (n m : ℕ → ℕ) (r : ℕ → ℝ) {γ α β : ℝ} (T : Test)
    (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < β)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hn : ∀ j, 0 < n j) (hr : ∀ j, 0 < r j)
    (hsize : ∀ j, r j * (↑(dimB j+1 : ℕ):ℝ) = n j) (hr' : Tendsto r atTop (𝓝 α))
    (hM : ∀ j, Mcode γ (dimB j+1) = m j+1)
    (G : ∀ j, Set (Mat (n j) (dimB j+1))) (hg : ∀ j, (G j).Nonempty)
    (hm : ∀ j, MeasurableSet (G j))
    (hbad : ProbTo0 (fun j => Xlaw (n j) (dimB j+1)) (fun j => (G j)ᶜ))
    (hedge : ∀ X : ∀ j, Mat (n j) (dimB j+1), (∀ j, X j ∈ G j) →
      ∃ (o : ∀ j : ℕ, Fin (dimB j+1)) (L U : ℝ) (g : ℕ → ℝ),
      let l := fun j => dW (r j) (X j) (o j)
      let D := fun j i => dW (r j) (X j) ((o j).succAbove i)
      0 < L ∧ (∀ j i, l j ≤ dW (r j) (X j) i) ∧ (∀ j i, dW (r j) (X j) i ∈ Icc L U) ∧
      Tendsto l atTop (𝓝 (wm α)) ∧ (∀ C : ℝ, ∀ᶠ j : ℕ in atTop, C * log (dimB j) ≤ g j * dimB j) ∧
      (∀ᶠ j in atTop, 0 < g j ∧ ∀ i, g j ≤ D j i - l j) ∧
      Tendsto (fun j => (∑ i, 1/(D j i-l j))/dimB j) atTop (𝓝 (mpG α (wm α)))) :
    Tendsto (fun j => orig0 γ β (n j) (dimB j+1) fun _ _ i k => if i = k then 1 else 0)
      atTop (𝓝 (1 - kstar α γ/β)) ∧
    Tendsto (fun j => joint T γ β (n j) (dimB j+1) /
      (1 - orig0 γ β (n j) (dimB j+1) fun _ _ i k => if i = k then 1 else 0))
      atTop (𝓝 (target T.F (A0star α γ) (B0star α γ))) := by
  obtain ⟨hlq,_,hB,hpos,hcond⟩ := mval hα hγ hbelow
  obtain ⟨he,hscale⟩ := optimal_original hα hγ hbelow
  have hl := wm_pos hα
  have hq := hl.trans hlq
  have hB' : B0star α γ ∈ Icc (0:ℝ) 1 :=
    ⟨(hier_opt hα hγ).1,(hier_opt hα hγ).2.1.le⟩
  have hA : A0star α γ ∈ Icc (0:ℝ) 1 := by
    rw [he]
    exact ⟨div_nonneg (mul_nonneg hl.le hB'.1) hq.le,
      (div_le_one hq).mpr ((mul_le_of_le_one_right hl.le hB'.2).trans hlq.le)⟩
  refine original_spectral_limits growth n m r T hα hγ hb hA hB' he hscale hn hr hsize hr' hM
    G hg hm hbad ?_
  intro X hx d _ ht
  obtain ⟨o,L,U,g,hL,hmin,hbounds,hbot,hg',hgap,hst⟩ := hedge X hx
  let b := fun j => (√(sq α γ)-d j)^2
  let c := fun j => (√(sq α γ)+d j)^2
  let a := fun j => b j - 1/√(dimB j:ℝ)
  have hlo : Tendsto b atTop (𝓝 (sq α γ)) := by
    simpa [b,sq_sqrt hq.le] using (ht.const_sub (√(sq α γ))).pow 2
  have hhi : Tendsto c atTop (𝓝 (sq α γ)) := by
    simpa [c,sq_sqrt hq.le] using (ht.const_add (√(sq α γ))).pow 2
  have hrt : Tendsto (fun j : ℕ => √(dimB j:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp growth)
  have ha : Tendsto a atTop (𝓝 (sq α γ)) := by
    simpa [a] using hlo.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hrt)
  have hw : Tendsto (fun j => (b j-a j)*dimB j) atTop atTop := by
    apply hrt.congr'
    filter_upwards [growth.eventually (eventually_gt_atTop 0)] with j hj
    simp only [a,sub_sub_cancel]
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  exact ⟨spectralBand growth o _ a b c _ g hl hlq hcond ha hlo hhi hbot hw hg' hgap hst,
    L,U,hL,hB,fun _ => rfl,fun _ => rfl,hmin,hbounds,hbot,fun _ => rfl,fun _ => rfl⟩
end GaussianComparison.Limit.Replica
