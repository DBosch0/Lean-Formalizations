import GaussianComparison.Attention.ShortcutEscape
import GaussianComparison.Attention.ShortcutProofs

/-! Paper VII, Section 4. The reverse schedule and matched exposure in the normal form. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set Metric
noncomputable section

theorem axial_above {F : Plane → Plane} {p k M u : ℝ} (hp : 0 < p) (hM : k * M ^ 2 = p)
  (hm : 0 < M) (hu : M ≤ u) (hr : k * u * (M + u) < 1) (ha : ∀ (t : ℝ), F (t, 0) = (t * (1 + p - k * t ^ 2), 0)) :
  reaches F (u, 0) (M, 0) := by
  let x (n : ℕ) := (fun t : ℝ => t*(1+p-p*t^2))^[n] (u/M)
  have hb : p*(u/M)*(1+u/M) < 1 := by
    rw [← hM,show k*M^2*(u/M)*(1+u/M) = k*u*(M+u) by field_simp]
    exact hr
  have hl := (one_le_div hm).mpr hu
  have ht := axial_return p (u/M) hp hl hb x ⟨hl,le_rfl⟩
    (fun i => Function.iterate_succ_apply' _ _ _)
  have he (n : ℕ) : F^[n] (u,0) = (M*x n,0) := by
    induction n with
    | zero => simp [x,mul_div_cancel₀ _ hm.ne']
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,ha]
      unfold x
      rw [Function.iterate_succ_apply']
      conv_lhs => rw [← hM]
      conv_rhs => rw [← hM]
      congr 1; ring
  simp only [reaches,he]
  simpa using (ht.const_mul M).prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))

def offPt : ℝ → Plane :=
fun e => (√(16 * e), 0)

theorem axial_cycle {a b e : ℝ} (h : bandParams a b e)
  (ret : 31 / 16 * √(16 * e) * (√(16 * a / 31) + √(16 * e)) < 1) :
  reaches (offMap e b) (posPt a) (offPt e) ∧ reaches (onMap a b) (offPt e) (posPt a) := by
  obtain ⟨he,heb,hba,hu,_⟩ := h
  have ha := (he.trans heb).trans hba
  let M := √(16*a/31)
  let N := √(16*e)
  have hp : 0 < M := by unfold M; positivity
  have hq : 0 < N := by unfold N; positivity
  have hm : 31/16*M^2 = a := by unfold M; rw [sq_sqrt (by positivity)]; ring
  have hn : 1/16*N^2 = e := by unfold N; rw [sq_sqrt (by positivity)]; ring
  have hf (t : ℝ) : onMap a b (t,0) = (t*(1+a-31/16*t^2),0) := by
    ext <;> simp only [onMap] <;> ring
  have hg (t : ℝ) : offMap e b (t,0) = (t*(1+e-1/16*t^2),0) := by
    ext <;> simp only [offMap] <;> ring
  rcases le_total M N with hl|hl
  · exact ⟨(axial_lift (by norm_num) hn (by linarith) hp hl (fun x => (x,0)) (by fun_prop) hg).1,
      axial_above ha hm hp hl ret hf⟩
  · have hx := mul_le_mul_of_nonneg_left hl hp.le
    exact ⟨axial_above he hn hq hl (by nlinarith) hg,
      (axial_lift (by norm_num) hm hu hq hl (fun x => (x,0)) (by fun_prop) hf).1⟩

theorem orbit_tube {G : Plane → Plane} {z w : Plane} (cg : ContDiff ℝ 1 G) (hz : reaches G z w) :
  ∃ D, 1 < D ∧ ∀ (y : Plane) (n : ℕ), D ^ n * dist y z < 1 → dist (G^[n] y) (G^[n] z) ≤ D ^ n * dist y z := by
  obtain ⟨R,hR⟩ := isBounded_iff_subset_closedBall w |>.mp
    (isBounded_range_of_tendsto _ hz)
  obtain ⟨C,hC⟩ := cg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall w (R+1)) (isCompact_closedBall _ _)
  let D := (C:ℝ)+2
  have hp := C.coe_nonneg
  have hd : 1 < D := by unfold D; linarith
  refine ⟨D,hd,fun y n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    intro ht
    have he : D^n*dist y z < 1 :=
      lt_of_le_of_lt (le_mul_of_one_le_left (mul_nonneg (pow_nonneg (by linarith) _) dist_nonneg) hd.le) ht
    have hu : dist (G^[n] z) w ≤ R := hR (mem_range_self n)
    have hv : dist (G^[n] y) w ≤ R+1 :=
      (dist_triangle _ (G^[n] z) _).trans (by linarith [ih he])
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (hC.dist_le_mul _ (mem_closedBall.mpr hv) _
      (mem_closedBall.mpr (by linarith : dist (G^[n] z) w ≤ R+1))).trans
      (mul_le_mul (by unfold D; linarith) (ih he) dist_nonneg (by linarith))

theorem uniform_entry {X : Type*} [MetricSpace X] {F : X → X} {z : X} {r q : ℝ}
  (hf : Continuous F) (hr : 0 < r) (hq1 : q < 1) (step : ∀ (y : X), dist y z < r → dist (F y) z ≤ q * dist y z)
  {s : Set X} (hs : IsCompact s) (basin : ∀ x ∈ s, reaches F x z) :
  ∃ n, ∃ δ > 0, ∀ x ∈ s, ∀ (y : X), dist y x < δ → dist (F^[n] y) z < r := by
  let U (n : ℕ) := {x | dist (F^[n] x) z < r}
  have ho (n : ℕ) : IsOpen (U n) :=
    isOpen_lt ((hf.iterate n).dist continuous_const) continuous_const
  have he : s ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (basin x hx) r hr).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  have hm : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n y hy
    change dist (F^[n+1] y) z < r
    rw [Function.iterate_succ_apply']
    exact lt_of_le_of_lt ((step _ hy).trans (mul_le_of_le_one_left dist_nonneg hq1.le)) hy
  obtain ⟨n,hn⟩ := hs.elim_directed_cover U ho he hm.directed_le
  obtain ⟨δ,hδ,ht⟩ := hs.exists_thickening_subset_open (ho n) hn
  exact ⟨n,δ,hδ,fun x hx y hy => ht (mem_thickening_iff.mpr ⟨x,hx,hy⟩)⟩

theorem reverse_budget_of_tube {X : Type*} [MetricSpace X] {F G : X → X} {z w : X}
  {r q : ℝ} (hf : Continuous F)
  (hg : ∃ D, 1 < D ∧ ∀ (y : X) (n : ℕ), D ^ n * dist y z < 1 → dist (G^[n] y) (G^[n] z) ≤ D ^ n * dist y z) (hr : 0 < r)
  (hq : 0 ≤ q) (hq1 : q < 1) (step : ∀ (y : X), dist y z < r → dist (F y) z ≤ q * dist y z) (hz : reaches G z w)
  (hw : reaches F w z) : ∃ L K₀ : ℕ, ∀ K ≥ K₀, ∀ (x : X), dist x z < r → ∀ J ≥ L * K, reaches F (G^[K] (F^[J] x)) z := by
  have ha : attracts F z := ⟨r,q,hr,hq,hq1,step⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (ha.open_basin hf hw)
  obtain ⟨D,hD,hg⟩ := hg
  have hp : 0 < D := by linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul D
  rw [mul_zero] at ht
  obtain ⟨L,hL⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hn : 0 ≤ D*q^L := by positivity
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hn hL).mul_const r
  rw [zero_mul] at hl
  obtain ⟨K₀,hK⟩ := eventually_atTop.mp ((hl.eventually (gt_mem_nhds
    (lt_min zero_lt_one (half_pos hδ)))).and (Metric.tendsto_nhds.mp hz _ (half_pos hδ)))
  refine ⟨L,K₀,fun K hk x hx J hJ => ?_⟩
  obtain ⟨h₁,h₂⟩ := hK K hk
  have he : D^K*dist (F^[J] x) z < min 1 (δ/2) := by
    change (D*q^L)^K*r < min 1 (δ/2) at h₁
    rw [mul_pow,mul_assoc,← pow_mul] at h₁
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((geometric hq hq1 step hx J).1.trans
      (mul_le_mul (pow_le_pow_of_le_one hq hq1.le hJ) hx.le dist_nonneg (by positivity)))
      (by positivity)) h₁
  have hh := (hg _ K (lt_min_iff.mp he).1).trans_lt (lt_min_iff.mp he).2
  apply hb
  apply mem_ball.mpr
  change dist (G^[K] z) w < δ/2 at h₂
  exact (dist_triangle _ (G^[K] z) _).trans_lt (by linarith)

theorem reverse_budget {F G : Plane → Plane} {z w : Plane} {r q : ℝ} (hf : Continuous F)
  (hg : ContDiff ℝ 1 G) (hr : 0 < r) (hq : 0 ≤ q) (hq1 : q < 1)
  (step : ∀ (y : Plane), dist y z < r → dist (F y) z ≤ q * dist y z) (hz : reaches G z w) (hw : reaches F w z) :
  ∃ L K₀ : ℕ, ∀ K ≥ K₀, ∀ (x : Plane), dist x z < r → ∀ J ≥ L * K, reaches F (G^[K] (F^[J] x)) z := by
  exact reverse_budget_of_tube hf (orbit_tube hg hz) hr hq hq1 step hz hw

theorem log_scale : Tendsto (fun ε => log (1 / ε)) (𝓝[>] 0) atTop := by
  simp only [one_div,log_inv]
  exact tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero


theorem on_exit {a b e m c r δ : ℝ} (h : bandParams a b e) (hm : 0 < m) (hc : 0 < c)
  (hr : Small e r) (hd : 0 < δ) :
  ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
    ∃ n : ℕ,
      (n:ℝ) ≤ 2 / log (1 + a) * log (1 / ε) ∧ ∃ t ∈ Icc (r / 2) (2 * r), dist ((onMap a b)^[n] (ε * m, ε * c)) (t, 0) < δ := by
  let P := log (1+a)
  let H := log (1+b)
  let B := log (2*r)+6/e*(2*r)-log m
  let s := min δ (r/2)
  have he := h.1
  have hb := he.trans h.2.1
  have hh : 0 < H := log_pos (by linarith)
  have hp : H < P := log_lt_log (by linarith) (by linarith [h.2.2.1])
  have pp := hh.trans hp
  have ps : 0 < s := lt_min hd (half_pos hr.pos)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (div_pos hr.pos (add_pos hm hc))),
    log_scale.eventually (eventually_ge_atTop B),
    log_scale.eventually (eventually_gt_atTop ((P*log c+H*B-P*log s)/(P-H)))]
    with ε hε hs hB ht
  change 0 < ε at hε
  have small : mass (ε*m,ε*c) < r := by
    unfold mass
    change ε < r/(m+c) at hs
    simpa only [mul_add] using (lt_div_iff₀ (add_pos hm hc)).mp hs
  obtain ⟨n,_,low,up,t⟩ := first_escape h hr (mul_pos hε hm) (mul_pos hε hc) small 0
  let y := (onMap a b)^[n] (ε*m,ε*c)
  have hy : path a b e 0 (ε*m,ε*c) n = y := by simp [path,y]
  rw [hy] at low up t
  have cost := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 6/e)
  have mx := t.mlo
  have cy := t.chi
  simp only [gain,min_zero,Nat.cast_zero,mul_zero,sub_zero,log_mul hε.ne' hm.ne',
    log_mul hε.ne' hc.ne'] at mx cy
  have hu : log y.1 ≤ log (2*r) := log_le_log t.pos (by unfold mass at up; linarith [t.sem])
  have heq : log (1/ε) = -log ε := by rw [one_div,log_inv]
  have ht' : P*n ≤ log (1/ε)+B := by unfold P B; linarith
  have hc' : log y.2 < log s := by
    apply lt_of_mul_lt_mul_left _ pp.le
    have hw := (div_lt_iff₀ (sub_pos.mpr hp)).mp ht
    change log y.2 ≤ log ε+log c+H*n at cy
    linarith [mul_le_mul_of_nonneg_left ht' hh.le,mul_le_mul_of_nonneg_left cy pp.le,
      congrArg (fun t => P*t) heq]
  have ht'' := lt_min_iff.mp ((log_lt_log_iff t.sem ps).mp hc')
  refine ⟨n,?_,y.1,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ pp]
    linarith
  · unfold mass at low up
    exact ⟨by linarith [ht''.2],by linarith [t.sem]⟩
  · change dist y (y.1,0) < δ
    simp [Prod.dist_eq,abs_of_pos t.sem,ht''.1,hd]

theorem reverse_linear {a b e m c : ℝ} (h : bandParams a b e)
  (ret : 31 / 16 * √(16 * e) * (√(16 * a / 31) + √(16 * e)) < 1) (hm : 0 < m) (hc : 0 < c) :
  ∃ L K₀ : ℕ,
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      ∀ K ≥ K₀,
        ∀ (J : ℕ),
          (2 / log (1 + a) + 1) * log (1 / ε) + (L:ℝ) * (K:ℝ) ≤ (J:ℝ) →
            reaches (onMap a b) ((offMap e b)^[K] ((onMap a b)^[J] (ε * m, ε * c))) (posPt a) := by
  obtain ⟨he,heb,hba,ha,hab,hb'⟩ := h
  have hb := he.trans heb
  have pa := hb.trans hba
  have hf : Continuous (onMap a b) := by unfold onMap; fun_prop
  have hg : ContDiff ℝ 1 (offMap e b) := by unfold offMap; fun_prop
  obtain ⟨r,q,hr,hq,hq1,step⟩ := pos_attracts pa (by linarith) hb hb'
  obtain ⟨hz,hw⟩ := axial_cycle ⟨he,heb,hba,ha,hab,hb'⟩ ret
  obtain ⟨L,K₀,hl⟩ := reverse_budget hf hg hr hq hq1 step hz hw
  obtain ⟨s,hs,hu,_⟩ := select_radius pa hb he
  let S := (fun t : ℝ => (t,(0:ℝ))) '' Icc (s/2) (2*s)
  have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
  have ht : ∀ x ∈ S, reaches (onMap a b) x (posPt a) := by
    rintro _ ⟨t,⟨h₁,h₂⟩,rfl⟩
    exact (positional_near pa ha hb hb' ((half_pos hs.pos).trans_le h₁)
      (h₂.trans hu)).self_of_nhds
  obtain ⟨N,δ,hδ,hN⟩ := uniform_entry hf hr hq1 step hS ht
  refine ⟨L,K₀,?_⟩
  filter_upwards [on_exit ⟨he,heb,hba,ha,hab,hb'⟩ hm hc hs hδ,
    log_scale.eventually (eventually_ge_atTop (N:ℝ))] with ε hi hn K hk J hj
  obtain ⟨i,hi,t,ht,hd⟩ := hi
  have he' := hN (t,0) ⟨t,ht,rfl⟩ _ hd
  rw [← Function.iterate_add_apply] at he'
  have hu' : N+i+L*K ≤ J := by
    have hb : (N:ℝ)+i+L*K ≤ J := by linarith
    exact_mod_cast hb
  have hJ : L*K ≤ J-(N+i) := by omega
  have hv := hl K hk _ he' _ hJ
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : N+i ≤ J)] at hv
  exact hv


def critical : ℝ → ℝ → ℝ → ℝ :=
fun a b e => (log (1 + a) - log (1 + b)) / (log (1 + b) * (log (1 + a) - log (1 + e)))

theorem critical_range {a b e : ℝ} (h : bandParams a b e) :
  0 < critical a b e ∧ critical a b e < 1 / log (1 + b) := by
  obtain ⟨he,heb,hba,_⟩ := h
  have hu : 0 < log (1+e) := log_pos (by linarith)
  have hh : log (1+e) < log (1+b) := log_lt_log (by linarith) (by linarith)
  have hp : log (1+b) < log (1+a) := log_lt_log (by linarith) (by linarith)
  have hg := clock_gap _ _ _ 1 0 hu hh hp zero_lt_one
  exact ⟨hg.1,hg.2.1⟩

theorem matched_linear {a b e m c : ℝ} (h : bandParams a b e)
  (ret : 31 / 16 * √(16 * e) * (√(16 * a / 31) + √(16 * e)) < 1) (hm : 0 < m) (hc : 0 < c) :
  ∃ (D : ℝ) (L : ℕ),
    0 < D ∧
      ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
        ∀ (K J : ℕ),
          critical a b e * log (1 / ε) + D ≤ (K:ℝ) →
            (2 / log (1 + a) + 1) * log (1 / ε) + (L:ℝ) * (K:ℝ) ≤ (J:ℝ) →
              reaches (onMap a b) ((onMap a b)^[J] ((offMap e b)^[K] (ε * m, ε * c))) (semPt b) ∧
                reaches (onMap a b) ((offMap e b)^[K] ((onMap a b)^[J] (ε * m, ε * c))) (posPt a) := by
  obtain ⟨L,K₀,hr⟩ := reverse_linear h ret hm hc
  obtain ⟨D,hD,hd⟩ := duration_wide h hm hc
  refine ⟨D+K₀,L,by positivity,?_⟩
  filter_upwards [hr,hd,log_scale.eventually (eventually_ge_atTop 0)] with ε hr' hd' ht K J hk hj
  have hp := mul_nonneg (critical_range h).1.le ht
  have hl : (K₀:ℝ) ≤ K := by linarith
  refine ⟨(shift_reaches _ _ _ J).mpr ((hd' K).2 ?_),hr' K (by exact_mod_cast hl) J hj⟩
  change critical a b e*log (1/ε)+D ≤ K
  linarith [Nat.cast_nonneg (α := ℝ) K₀]

theorem matched_wide {a b e m c k : ℝ} (h : bandParams a b e)
  (ret : 31 / 16 * √(16 * e) * (√(16 * a / 31) + √(16 * e)) < 1) (hm : 0 < m) (hc : 0 < c) (hk : critical a b e < k) :
  ∀ᶠ (j : ℝ) in atTop,
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      have R := log (1 / ε);
      have F := onMap a b;
      have G := offMap e b;
      have x := (ε * m, ε * c);
      reaches F (F^[⌈j * R⌉₊] (G^[⌈k * R⌉₊] x)) (semPt b) ∧ reaches F (G^[⌈k * R⌉₊] (F^[⌈j * R⌉₊] x)) (posPt a) := by
  obtain ⟨D,L,hD,ht⟩ := matched_linear h ret hm hc
  filter_upwards [eventually_ge_atTop (2/log (1+a)+1+L*(k+1))] with j hj
  filter_upwards [ht,log_scale.eventually (eventually_ge_atTop 1),
    log_scale.eventually (eventually_ge_atTop (D/(k-critical a b e)))] with ε he hr hu
  let R := log (1/ε)
  have hR : 0 ≤ R := zero_le_one.trans hr
  have pk := (critical_range h).1.trans hk
  apply he
  · apply le_trans _ (Nat.le_ceil _)
    have hh := (div_le_iff₀ (sub_pos.mpr hk)).mp hu
    linarith
  · apply le_trans _ (Nat.le_ceil _)
    have hi := Nat.ceil_lt_add_one (mul_nonneg pk.le hR)
    have hb : (⌈k*R⌉₊:ℝ) ≤ (k+1)*R := by change 1 ≤ R at hr; linarith
    change (2/log (1+a)+1)*R+(L:ℝ)*(⌈k*R⌉₊:ℝ) ≤ j*R
    linarith [mul_le_mul_of_nonneg_right hj hR,
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) L)]

theorem matched : MatchedClaim := by
  intro a b e m c k h hm hc hk
  obtain ⟨he,heb,hba,ha,hab,hb,_,hret⟩ := h
  have ht : bandParams a b e := ⟨he,heb,hba,by linarith,hab,hb⟩
  apply matched_wide ht _ hm hc ((critical_range ht).2.trans hk)
  have pa := (he.trans heb).trans hba
  have hp : 0 < √(16*a/31) := by positivity
  have heq : 31/16*(√(16*a/31))^2 = a := by rw [sq_sqrt (by positivity)]; ring
  have eq : 31/16*√(16*e)*(√(16*a/31)+√(16*e)) =
      a*(√(16*e)/√(16*a/31))*(1+√(16*e)/√(16*a/31)) := by
    field_simp
    nlinarith [congrArg (fun x => x*(√(16*a/31)+√(16*e))) heq]
  exact eq.trans_lt hret

end
end GaussianComparison.Attention.Shortcut
