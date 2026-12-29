import GaussianComparison.Attention.ShortcutSelection
import GaussianComparison.Attention.ShortcutHorizon
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v x : E}
    {ρ f s b : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Axes.total_upper (h : Axes u v) (x : E) : totalSize u v x ≤ 3*‖x‖ := by
  have hd := normal_decomp u v h.unitU h.unitV h.orth x
  have hr : ‖normalPart u v x‖ ≤ ‖x‖ := by
    nlinarith [norm_nonneg x,sq_nonneg ⟪u,x⟫_ℝ,sq_nonneg ⟪v,x⟫_ℝ]
  have hm := (le_abs_self _).trans (abs_real_inner_le_norm u x)
  have hc := (le_abs_self _).trans (abs_real_inner_le_norm v x)
  rw [h.unitU] at hm
  rw [h.unitV] at hc
  unfold totalSize
  linarith

theorem logistic_first_radius (h : Axes u v) (ho : GainOrder ρ) (hs : ExitScale u ρ f s)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) (hx : totalSize u v x < s)
    (hb : 3*b ≤ s) (K : ℕ) :
    ∃ n : ℕ, let y := blockPath u v ρ K x n
      ReachesRadius (fun i => ‖blockPath u v ρ K x i‖) b n ∧
      b ≤ totalSize u v y ∧ totalSize u v y ≤ 2*s ∧ LogTrack u v ρ f K x n y := by
  classical
  obtain ⟨n,pre,lo,up,_⟩ := logistic_first_exit h ho hs hm hc hx K
  have hn : b ≤ ‖blockPath u v ρ K x n‖ := by linarith [h.total_upper (blockPath u v ρ K x n)]
  have ex : ∃ i, b ≤ ‖blockPath u v ρ K x i‖ := ⟨n,hn⟩
  have hi := Nat.find_min' ex hn
  have ht := logistic_track h ho hs hm hc K (Nat.find ex) (fun i t => pre i (t.trans_le hi))
  refine ⟨Nat.find ex,⟨Nat.find_spec ex,fun i t => lt_of_not_ge (Nat.find_min ex t)⟩,
    (Nat.find_spec ex).trans (totalSize_bound h ht.pos ht.sem),?_,ht⟩
  rcases hi.eq_or_lt with e|lt
  · rw [e]; exact up
  · exact (pre _ lt).le.trans (by linarith [hs.radius])

theorem logistic_radius_band (h : Axes u v) (ho : GainOrder ρ) (hs : ExitScale u ρ f s)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) (hb : 3*b ≤ s) (hb₀ : 0 < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : ℕ,
      ∃ n : ℕ, let y := blockPath u v ρ K (ε • x) n
        ReachesRadius (fun i => ‖blockPath u v ρ K (ε • x) i‖) b n ∧
        0 < ⟪u,y⟫_ℝ ∧ 0 < ⟪v,y⟫_ℝ ∧ b ≤ totalSize u v y ∧ totalSize u v y ≤ 2*s ∧
        ‖normalPart u v y‖ < δ ∧
        ((K:ℝ) ≤ logisticCritical ρ * log (1/ε)-D → ⟪v,y⟫_ℝ < δ) ∧
        (logisticCritical ρ * log (1/ε)+D ≤ (K:ℝ) → ⟪u,y⟫_ℝ < δ) ∧
        (n ≤ K → ⟪u,y⟫_ℝ < δ) := by
  let P := log (positionGain ρ true)
  let H := log (teacherGain ρ)
  let U := log (offGain ρ)
  let L := curvatureMax u/f*(2*s)^2
  let B := log (2*s)
  let m := log ⟪u,x⟫_ℝ + L
  let c := log ⟪v,x⟫_ℝ + L
  let r := log ‖normalPart u v x‖ + L
  let a := log δ
  obtain ⟨hu,hh,hp⟩ := ho.logs
  change 0 < U at hu
  change U < H at hh
  change H < P at hp
  have hQ : 0 < H*(P-U) := mul_pos (hu.trans hh) (sub_pos.mpr (hh.trans hp))
  let v₁ := P*c-H*m+H*(2*L)+H*B-P*a
  let v₂ := H*m-P*c+P*(2*L)+P*B-H*a
  obtain ⟨D,d⟩ := exists_gt (max 0 (max v₁ v₂ / (H*(P-U))))
  obtain ⟨hD,d'⟩ := max_lt_iff.mp d
  have dd := (div_lt_iff₀ hQ).mp d'
  rw [mul_comm D] at dd
  obtain ⟨d1,d2⟩ := max_lt_iff.mp dd
  let b₁ := H*m-U*c+U*(2*L)+U*B-H*a
  let b₂ := H*r-U*c+U*(2*L)+U*B-H*a
  have hx : 0 < totalSize u v x := add_pos_of_pos_of_nonneg (add_pos hm hc) (norm_nonneg _)
  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hs.radius hx)),
    log_scale.eventually (eventually_gt_atTop (max b₁ b₂/(H-U)))] with ε hε ha ht
  change 0 < ε at hε
  have he := (div_lt_iff₀ (sub_pos.mpr hh)).mp ht
  rw [mul_comm _ (H-U)] at he
  obtain ⟨late,late'⟩ := max_lt_iff.mp he
  have heq (z : ℝ) (hz : 0 < z) : log (ε*z) = log z - log (1/ε) := by
    rw [log_mul hε.ne' hz.ne',one_div,log_inv]; ring
  have init : totalSize u v (ε • x) < s := by
    rw [totalSize_scale _ _ _ hε]
    exact (lt_div_iff₀ hx).mp ha
  intro K
  obtain ⟨n,hradius,low,up,t⟩ := logistic_first_radius h ho hs
    (by rw [inner_smul_right]; exact mul_pos hε hm)
    (by rw [inner_smul_right]; exact mul_pos hε hc) init hb K
  let y := blockPath u v ρ K (ε • x) n
  refine ⟨n,hradius,t.pos,t.sem,low,up,?_⟩
  have mx : log ⟪u,y⟫_ℝ ≤ B := log_le_log t.pos (by
    unfold totalSize at up
    unfold y
    linarith [t.sem,norm_nonneg (normalPart u v (blockPath u v ρ K (ε • x) n))])
  have cy : log ⟪v,y⟫_ℝ ≤ B := log_le_log t.sem (by
    unfold totalSize at up
    unfold y
    linarith [t.pos,norm_nonneg (normalPart u v (blockPath u v ρ K (ε • x) n))])
  have cost : charge u f y v ≤ L := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hb₀.le.trans low) up 2)
    (div_nonneg (curvatureMax_nonneg _) hs.drift.le)
  have hm' := abs_le.mp t.position
  have hc' := abs_le.mp t.teacher
  rw [inner_smul_right,heq _ hm,blockGain,Nat.cast_min] at hm'
  rw [inner_smul_right,heq _ hc] at hc'
  have lx : m-log (1/ε)+P*n-(P-U)*min (n:ℝ) K-2*L ≤ log ⟪u,y⟫_ℝ := by
    unfold m P U y at *
    linarith only [hm',cost]
  have ux : log ⟪u,y⟫_ℝ ≤ m-log (1/ε)+P*n-(P-U)*min (n:ℝ) K := by
    unfold m P U y at *
    linarith only [hm',cost]
  have ly : c-log (1/ε)+H*n-2*L ≤ log ⟪v,y⟫_ℝ := by
    unfold c H y at *
    linarith only [hc',cost]
  have uy : log ⟪v,y⟫_ℝ ≤ c-log (1/ε)+H*n := by
    unfold c H y at *
    linarith only [hc',cost]
  have cmp := compare_clocks hu hh hp mx cy lx ux ly uy d1 d2 late
  refine ⟨?_,fun hk => (log_lt_log_iff t.sem hδ).mp (cmp.1 hk),
    fun hk => (log_lt_log_iff t.pos hδ).mp (cmp.2.1 hk),
    fun hk => (log_lt_log_iff t.pos hδ).mp (cmp.2.2 (by exact_mod_cast hk))⟩
  · by_cases hy : 0 < ‖normalPart u v y‖
    · obtain ⟨hi,hr⟩ := t.residual hy
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hε] at hi hr
      rw [heq _ (pos_of_mul_pos_right hi hε.le)] at hr
      have hz : log ‖normalPart u v y‖ ≤ r - log (1/ε) + U*n := by
        unfold y U r at *
        linarith only [hr,cost]
      apply (log_lt_log_iff hy hδ).mp
      apply lt_of_mul_lt_mul_left _ (hu.trans hh).le
      change H*_ < H*a
      unfold b₂ at late'
      linarith only [late',mul_le_mul_of_nonneg_left hz (hu.trans hh).le,
        mul_le_mul_of_nonneg_left ly hu.le,mul_le_mul_of_nonneg_left cy hu.le]
    · exact (le_of_not_gt hy).trans_lt hδ
end
end GaussianComparison.Attention.Shortcut
