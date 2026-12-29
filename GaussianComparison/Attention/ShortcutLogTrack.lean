import GaussianComparison.Attention.ShortcutCurvature

/-! Paper VII, Theorem 5.1. First exit for a logistic trajectory, including
arbitrary initial residuals. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

structure GainOrder (ρ : ℝ) : Prop where
  first : 1 < offGain ρ
  second : offGain ρ < teacherGain ρ
  third : teacherGain ρ < positionGain ρ true
  upper : positionGain ρ true < 2

variable {ρ f s : ℝ}

theorem GainOrder.bounds (h : GainOrder ρ) (b : Bool) :
    offGain ρ ≤ positionGain ρ b ∧ positionGain ρ b ≤ positionGain ρ true := by
  have he : positionGain ρ false = offGain ρ := by simp [positionGain]
  cases b
  · rw [he]; exact ⟨le_rfl,(h.second.trans h.third).le⟩
  · exact ⟨(h.second.trans h.third).le,le_rfl⟩

theorem GainOrder.logs (h : GainOrder ρ) :
    0 < log (offGain ρ) ∧ log (offGain ρ) < log (teacherGain ρ) ∧
    log (teacherGain ρ) < log (positionGain ρ true) := by
  have hp := zero_lt_one.trans h.first
  exact ⟨log_pos h.first,log_lt_log hp h.second,log_lt_log (hp.trans h.second) h.third⟩

private theorem log_ratio {x y k : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hk : 0 ≤ k) (hb : x - y ≤ k) : log x - log y ≤ k := by
  have hp := zero_lt_one.trans_le hy
  rw [← log_div (zero_lt_one.trans_le hx).ne' hp.ne']
  apply (log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le hx) hp)).trans
  exact sub_le_iff_le_add.mpr ((div_le_iff₀ hp).mpr (by nlinarith))

private theorem positive_step {x y A k : ℝ} (hx : 0 ≤ x) (hf : 0 < f)
    (hk : 0 ≤ k) (ha : 1+f ≤ A-k) (hu : A+k ≤ 2) (he : |y-A*x| ≤ k*x) :
    (1+f)*x ≤ y ∧ y ≤ 2*x ∧
    (0 < x → |log y-(log x + log A)| ≤ k) := by
  obtain ⟨hm,hp⟩ := abs_le.mp he
  have lo : (1+f)*x ≤ y := by linarith [mul_le_mul_of_nonneg_right ha hx]
  refine ⟨lo,by linarith [mul_le_mul_of_nonneg_right hu hx],fun h => ?_⟩
  have hr : 1 ≤ y/x := (le_div_iff₀ h).mpr (by nlinarith)
  have hA : 1 ≤ A := by linarith
  have h1 := log_ratio hr hA hk (sub_le_iff_le_add.mpr ((div_le_iff₀ h).mpr (by linarith)))
  have h2 := log_ratio hA hr hk (by
    have H : A-k ≤ y/x := (le_div_iff₀ h).mpr (by linarith)
    linarith)
  have hy := lt_of_lt_of_le (mul_pos (by linarith : 0 < 1+f) h) lo
  rw [log_div hy.ne' h.ne'] at h1 h2
  rw [abs_le]
  constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v x y : E}

def totalSize (u v x : E) := ⟪u,x⟫_ℝ + ⟪v,x⟫_ℝ + ‖normalPart u v x‖

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem totalSize_bound (h : Axes u v) (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) :
    ‖x‖ ≤ totalSize u v x := by
  unfold totalSize
  nlinarith [normal_decomp u v h.unitU h.unitV h.orth x,
    norm_nonneg x,norm_nonneg (normalPart u v x),mul_pos hm hc,
    mul_nonneg (add_pos hm hc).le (norm_nonneg (normalPart u v x))]

structure ExitScale (u : E) (ρ f s : ℝ) : Prop where
  drift : 0 < f
  radius : 0 < s
  low : 1+f ≤ offGain ρ - curvatureMax u*s^2
  high : positionGain ρ true + curvatureMax u*s^2 ≤ 2

theorem GainOrder.scale (h : GainOrder ρ) (u : E) :
    ∃ f s, ExitScale u ρ f s ∧ 2*s ≤ 1/2 := by
  let f := (offGain ρ-1)/2
  have hf : 0 < f := by unfold f; linarith [h.first]
  have ht : Tendsto (fun r : ℝ => curvatureMax u*r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi 0) (tendsto_id (α := ℝ) (x := 𝓝 0))).pow 2).const_mul (curvatureMax u)
  have H : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1/4 ∧
      curvatureMax u*r^2 < min f (2-positionGain ρ true) := by
    exact eventually_mem_nhdsWithin.and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).and
      (ht.eventually (gt_mem_nhds (lt_min hf (sub_pos.mpr h.upper)))))
  obtain ⟨r,hr,hr',hd⟩ := H.exists
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hd
  refine ⟨f,r,⟨hf,hr,?_,by linarith⟩,by linarith⟩
  unfold f at *
  linarith

def charge (u : E) (f : ℝ) (x : E) (v : E) := curvatureMax u/f * (totalSize u v x)^2

theorem curvatureMax_nonneg (u : E) : 0 ≤ curvatureMax u :=
  (curvature_bound u true).1.trans (curvature_bound u true).2

theorem logistic_increment (h : Axes u v) (ho : GainOrder ρ) (hs : ExitScale u ρ f s)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) (hx : totalSize u v x < s)
    (b : Bool) (he : y = logisticMap u v ρ b x) :
    let e := charge u f y v - charge u f x v
    0 < ⟪u,y⟫_ℝ ∧ 0 < ⟪v,y⟫_ℝ ∧
    (1+f)*totalSize u v x ≤ totalSize u v y ∧ totalSize u v y ≤ 2*totalSize u v x ∧
    |log ⟪u,y⟫_ℝ - (log ⟪u,x⟫_ℝ + log (positionGain ρ b))| ≤ e ∧
    |log ⟪v,y⟫_ℝ - (log ⟪v,x⟫_ℝ + log (teacherGain ρ))| ≤ e ∧
    (0 < ‖normalPart u v y‖ → 0 < ‖normalPart u v x‖ ∧
      log ‖normalPart u v y‖ ≤ log ‖normalPart u v x‖ + log (offGain ρ) + e) := by
  intro e
  subst y
  let y := logisticMap u v ρ b x
  have hf := hs.drift
  have hp := curvatureMax_nonneg u
  let k := curvatureMax u * ‖x‖^2
  have hk : 0 ≤ k := by unfold k; positivity
  have ht := totalSize_bound h hm hc
  have hk' : k ≤ curvatureMax u*s^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ht.trans hx.le) 2) hp
  have l := hs.low
  have r := hs.high
  obtain ⟨a,c,d⟩ := relative_step h ρ b x (zero_lt_one.trans ho.first).le
  rw [abs_of_pos hm] at a
  rw [abs_of_pos hc] at c
  obtain ⟨hl,hu⟩ := ho.bounds b
  obtain ⟨ma,mb,mc⟩ := positive_step hm.le hf hk (by linarith : 1+f ≤ positionGain ρ b-k)
    (by linarith) a
  obtain ⟨ca,cb,cc⟩ := positive_step hc.le hf hk
    (by linarith [ho.second] : 1+f ≤ teacherGain ρ-k) (by linarith [ho.third]) c
  obtain ⟨ra,rb,rc⟩ := positive_step (norm_nonneg _) hf hk
    (by linarith : 1+f ≤ offGain ρ-k) (by linarith [ho.second,ho.third]) d
  have lo : (1+f)*totalSize u v x ≤ totalSize u v y := by
    unfold totalSize y
    linarith only [ma,ca,ra]
  have hi : totalSize u v y ≤ 2*totalSize u v x := by
    unfold totalSize y
    linarith only [mb,cb,rb]
  have fee : k ≤ e := by
    have hx' := (norm_nonneg _).trans ht
    have h1 := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1+f) hx') lo 2
    have h2 : f*‖x‖^2 ≤ totalSize u v y ^ 2 - totalSize u v x ^ 2 := by
      nlinarith only [h1,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hf.le,
        mul_nonneg hf.le (sq_nonneg (totalSize u v x)),sq_nonneg (f*totalSize u v x)]
    unfold e charge
    rw [← mul_sub,div_mul_eq_mul_div]
    apply (le_div_iff₀ hf).mpr
    exact (le_of_eq (by unfold k; ring : k*f = curvatureMax u*(f*‖x‖^2))).trans
      (mul_le_mul_of_nonneg_left h2 hp)
  refine ⟨(mul_pos (by linarith : 0 < 1+f) hm).trans_le ma,
    (mul_pos (by linarith : 0 < 1+f) hc).trans_le ca,lo,hi,(mc hm).trans fee,
    (cc hc).trans fee,fun hr => ?_⟩
  have hpos : 0 < ‖normalPart u v x‖ := by linarith only [hr,rb]
  exact ⟨hpos,by linarith only [(abs_le.mp (rc hpos)).2,fee]⟩


def blockPath (u v : E) (ρ : ℝ) (K : ℕ) (x : E) (n : ℕ) :=
  (logisticMap u v ρ true)^[n-K] ((logisticMap u v ρ false)^[min n K] x)

theorem block_zero (u v : E) (ρ : ℝ) (K : ℕ) (x : E) :
    blockPath u v ρ K x 0 = x := by simp [blockPath]

theorem block_succ (u v : E) (ρ : ℝ) (K : ℕ) (x : E) (n : ℕ) :
    blockPath u v ρ K x (n+1) =
    logisticMap u v ρ (decide (K ≤ n)) (blockPath u v ρ K x n) := by
  unfold blockPath
  by_cases hn : K ≤ n
  · rw [show n+1-K = (n-K)+1 by omega,min_eq_right (by omega : K ≤ n+1),min_eq_right hn,
      Function.iterate_succ_apply',decide_eq_true hn]
  · rw [Nat.sub_eq_zero_of_le (by omega : n+1 ≤ K),
        Nat.sub_eq_zero_of_le (by omega : n ≤ K), min_eq_left (by omega : n+1 ≤ K),
        min_eq_left (by omega : n ≤ K),decide_eq_false hn]
    simp only [Function.iterate_zero_apply,Function.iterate_succ_apply']

def blockGain (ρ : ℝ) (K n : ℕ) :=
  log (positionGain ρ true)*n - (log (positionGain ρ true)-log (offGain ρ))*(min n K : ℕ)

theorem blockGain_succ (ρ : ℝ) (K n : ℕ) :
    blockGain ρ K (n+1) = blockGain ρ K n + log (positionGain ρ (decide (K ≤ n))) := by
  unfold blockGain
  by_cases hn : K ≤ n
  · rw [min_eq_right (by omega : K ≤ n+1),min_eq_right hn,decide_eq_true hn]
    push_cast
    ring
  · rw [min_eq_left (by omega : n+1 ≤ K),min_eq_left (by omega : n ≤ K),
      decide_eq_false hn,show positionGain ρ false = offGain ρ by simp [positionGain]]
    push_cast
    ring

structure LogTrack (u v : E) (ρ f : ℝ) (K : ℕ) (x : E) (n : ℕ) (y : E) : Prop where
  pos : 0 < ⟪u,y⟫_ℝ
  sem : 0 < ⟪v,y⟫_ℝ
  growth : (1+f)^n * totalSize u v x ≤ totalSize u v y
  position : |log ⟪u,y⟫_ℝ - (log ⟪u,x⟫_ℝ + blockGain ρ K n)| ≤ charge u f y v
  teacher : |log ⟪v,y⟫_ℝ - (log ⟪v,x⟫_ℝ + log (teacherGain ρ)*n)| ≤ charge u f y v
  residual : 0 < ‖normalPart u v y‖ → 0 < ‖normalPart u v x‖ ∧
    log ‖normalPart u v y‖ ≤ log ‖normalPart u v x‖ + log (offGain ρ)*n + charge u f y v

theorem logistic_track (h : Axes u v) (ho : GainOrder ρ) (hs : ExitScale u ρ f s)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) (K n : ℕ)
    (pre : ∀ i < n, totalSize u v (blockPath u v ρ K x i) < s) :
    LogTrack u v ρ f K x n (blockPath u v ρ K x n) := by
  induction n with
  | zero =>
    have hn : 0 ≤ charge u f x v :=
      mul_nonneg (div_nonneg (curvatureMax_nonneg u) hs.drift.le) (sq_nonneg _)
    rw [block_zero]
    refine ⟨hm,hc,by simp,by simp [blockGain,hn],by simp [hn],fun hr => ⟨hr,?_⟩⟩
    simp [hn]
  | succ n ih =>
    have t := ih (fun i hi => pre i (by omega))
    obtain ⟨p,c,g,_,m1,c1,r1⟩ := logistic_increment h ho hs t.pos t.sem
      (pre n (by omega)) _ (block_succ u v ρ K x n)
    refine ⟨p,c,?_,?_,?_,fun hr => ?_⟩
    · rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left t.growth (by linarith [hs.drift])).trans g
    · rw [blockGain_succ,abs_le]
      constructor <;> linarith only [abs_le.mp t.position,abs_le.mp m1]
    · rw [abs_le]
      push_cast
      constructor <;> linarith only [abs_le.mp t.teacher,abs_le.mp c1]
    · obtain ⟨hr',hu⟩ := r1 hr
      obtain ⟨hr0,hb⟩ := t.residual hr'
      refine ⟨hr0,?_⟩
      push_cast
      linarith only [hu,hb]

theorem logistic_first_exit (h : Axes u v) (ho : GainOrder ρ) (hs : ExitScale u ρ f s)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) (hx : totalSize u v x < s) (K : ℕ) :
    ∃ n : ℕ, let y := blockPath u v ρ K x n
      (∀ i < n, totalSize u v (blockPath u v ρ K x i) < s) ∧
      s ≤ totalSize u v y ∧ totalSize u v y ≤ 2*s ∧ LogTrack u v ρ f K x n y := by
  classical
  have ex : ∃ n, s ≤ totalSize u v (blockPath u v ρ K x n) := by
    by_contra! hn
    have hp : 0 < totalSize u v x := add_pos_of_pos_of_nonneg (add_pos hm hc) (norm_nonneg _)
    obtain ⟨n,hN⟩ := pow_unbounded_of_one_lt (s/totalSize u v x)
      (show 1 < 1+f by linarith [hs.drift])
    exact (hn n).not_ge (((div_lt_iff₀ hp).mp hN).le.trans
      (logistic_track h ho hs hm hc K n (fun i _ => hn i)).growth)
  let n := Nat.find ex
  have first : s ≤ totalSize u v (blockPath u v ρ K x n) := Nat.find_spec ex
  have pre : ∀ i < n, totalSize u v (blockPath u v ρ K x i) < s :=
    fun i hi => lt_of_not_ge (Nat.find_min ex hi)
  refine ⟨n,pre,first,?_,logistic_track h ho hs hm hc K n pre⟩
  generalize n = j at pre first ⊢
  cases j with
  | zero => rw [block_zero] at first; exact (hx.not_ge first).elim
  | succ j =>
    have t := logistic_track h ho hs hm hc K j (fun i hi => pre i (by omega))
    have bj := pre j (by omega)
    have up := (logistic_increment h ho hs t.pos t.sem bj _ (block_succ u v ρ K x j)).2.2.2.1
    exact up.trans (by gcongr)


def logisticCritical (ρ : ℝ) :=
  (log (positionGain ρ true)-log (teacherGain ρ)) /
    (log (teacherGain ρ)*(log (positionGain ρ true)-log (offGain ρ)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem totalSize_scale (u v x : E) {ε : ℝ} (hε : 0 < ε) :
    totalSize u v (ε • x) = ε * totalSize u v x := by
  simp only [totalSize,inner_smul_right,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hε,mul_add]

theorem logistic_exit_band (h : Axes u v) (ho : GainOrder ρ) (hs : ExitScale u ρ f s)
    (hm : 0 < ⟪u,x⟫_ℝ) (hc : 0 < ⟪v,x⟫_ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D T : ℝ, 0 < D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : ℕ,
      ∃ n : ℕ, let y := blockPath u v ρ K (ε • x) n
        0 < ⟪u,y⟫_ℝ ∧ 0 < ⟪v,y⟫_ℝ ∧ s ≤ totalSize u v y ∧ totalSize u v y ≤ 2*s ∧
        ‖normalPart u v y‖ < δ ∧
        ((K:ℝ) ≤ logisticCritical ρ * log (1/ε)-D → ⟪v,y⟫_ℝ < δ) ∧
        (logisticCritical ρ * log (1/ε)+D ≤ (K:ℝ) → ⟪u,y⟫_ℝ < δ) ∧
        (n ≤ K → ⟪u,y⟫_ℝ < δ) ∧
        (K = 0 → log (positionGain ρ true)*n ≤ log (1/ε)+T) := by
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
  refine ⟨D,B-m+2*L,hD,?_⟩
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
  obtain ⟨n,_,low,up,t⟩ := logistic_first_exit h ho hs
    (by rw [inner_smul_right]; exact mul_pos hε hm)
    (by rw [inner_smul_right]; exact mul_pos hε hc) init K
  let y := blockPath u v ρ K (ε • x) n
  refine ⟨n,t.pos,t.sem,low,up,?_⟩
  have mx : log ⟪u,y⟫_ℝ ≤ B := log_le_log t.pos (by
    unfold totalSize at up
    unfold y
    linarith [t.sem,norm_nonneg (normalPart u v (blockPath u v ρ K (ε • x) n))])
  have cy : log ⟪v,y⟫_ℝ ≤ B := log_le_log t.sem (by
    unfold totalSize at up
    unfold y
    linarith [t.pos,norm_nonneg (normalPart u v (blockPath u v ρ K (ε • x) n))])
  have cost : charge u f y v ≤ L := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hs.radius.le.trans low) up 2)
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
    fun hk => (log_lt_log_iff t.pos hδ).mp (cmp.2.2 (by exact_mod_cast hk)),?_⟩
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
  · intro hk
    rw [hk,Nat.cast_zero,min_eq_right (Nat.cast_nonneg n)] at lx
    change P*_ ≤ _
    linarith only [lx,mx]

end
end GaussianComparison.Attention.Shortcut
