import GaussianComparison.Attention.ShortcutBasin

/-! Paper VII. Uniform logarithmic tracking through first exit. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Real
noncomputable section

/-- No return from the off positional root is needed in the duration problem. -/
def bandParams (a b e : ℝ) : Prop :=
  0 < e ∧ e < b ∧ b < a ∧ a ≤ 1/2 ∧ a < 8*b ∧ b < 8*a/31

def path (a b e : ℝ) (K : ℕ) (x : Plane) (n : ℕ) : Plane :=
  (onMap a b)^[n-K] ((offMap e b)^[min n K] x)

@[simp] theorem path_zero (a b e : ℝ) (K : ℕ) (x : Plane) :
    path a b e K x 0 = x := by simp [path]

theorem path_step (a b e : ℝ) (K : ℕ) (x : Plane) (n : ℕ) :
    path a b e K x (n+1) =
    (if n < K then offMap e b else onMap a b) (path a b e K x n) := by
  unfold path
  split
  · rw [Nat.sub_eq_zero_of_le (by omega : n+1 ≤ K),
        Nat.sub_eq_zero_of_le (by omega : n ≤ K), min_eq_left (by omega : n+1 ≤ K),
        min_eq_left (by omega : n ≤ K)]
    exact Function.iterate_succ_apply' _ _ _
  · rw [show n+1-K = (n-K)+1 by omega, min_eq_right (by omega : K ≤ n+1),
        min_eq_right (by omega : K ≤ n), Function.iterate_succ_apply']

/-- Charge the log loss to the increase of the sum of the coordinates. -/
private theorem log_charge {u A d E v : ℝ} (hu : 0 < u) (hd : 0 ≤ d)
    (ha : 1 ≤ A-d) (hv : v = u*(A-d)) (hE : d ≤ E) :
    log u + log A - E ≤ log v ∧ log v ≤ log u + log A := by
  have ha' : 0 < A-d := by linarith
  have hA : 0 < A := by linarith
  rw [hv,log_mul hu.ne' ha'.ne']
  have h := log_le_sub_one_of_pos (div_pos hA ha')
  rw [log_div hA.ne' ha'.ne'] at h
  have hd' : A/(A-d) ≤ 1+d := (div_le_iff₀ ha').mpr (by nlinarith)
  exact ⟨by linarith, add_le_add_right (log_le_log ha' (by linarith)) _⟩

def mass (x : Plane) := x.1+x.2

structure Small (e r : ℝ) : Prop where
  pos : 0 < r
  one : r ≤ 1
  small : 6*r^2 ≤ e

private theorem step_bounds {a b e r : ℝ} (h : bandParams a b e) (hr : Small e r)
    {x y : Plane} (hx : 0 < x.1) (hy : 0 < x.2) (hm : mass x < r)
    (gate : Prop) [Decidable gate] (step : y = (if gate then offMap e b else onMap a b) x) :
    0 < y.1 ∧ 0 < y.2 ∧ (1+e/2)*mass x ≤ mass y ∧ mass y ≤ 2*mass x ∧
    (let A := if gate then 1+e else 1+a
     let E := 6/e*(mass y-mass x)
     (log x.1 + log A - E ≤ log y.1 ∧ log y.1 ≤ log x.1 + log A) ∧
     (log x.2 + log (1+b) - E ≤ log y.2 ∧ log y.2 ≤ log x.2 + log (1+b))) := by
  obtain ⟨he,heb,hba,ha,_⟩ := h
  let A := if gate then 1+e else 1+a
  let d := if gate then (x.1^2+x.2^2)/16 else 31*x.1^2/16+x.2^2/2
  let f := if gate then (x.1^2+x.2^2)/16 else x.1^2/2+x.2^2/16
  have eq : y.1 = x.1*(A-d) ∧ y.2 = x.2*(1+b-f) := by
    rw [step]
    by_cases g : gate <;> simp [g,A,d,f,offMap,onMap]; ring_nf; simp
  have bd : 0 ≤ d ∧ d ≤ 3*(mass x)^2 ∧ 0 ≤ f ∧ f ≤ 3*(mass x)^2 := by
    have pp := mul_pos hx hy
    unfold d f mass
    split <;> constructor <;> first | positivity | (refine ⟨?_,by positivity,?_⟩ <;> nlinarith)
  have ba : 1+e ≤ A ∧ A ≤ 2 := by unfold A; split <;> constructor <;> linarith
  have pm : 0 < mass x := add_pos hx hy
  have sm : 6*(mass x)^2 ≤ e := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ pm.le hm.le 2) (by norm_num : (0:ℝ) ≤ 6)).trans hr.small
  have m1 : 1+e/2 ≤ A-d := by linarith
  have m2 : 1+e/2 ≤ 1+b-f := by linarith
  have low : (1+e/2)*mass x ≤ mass y := by
    unfold mass
    rw [eq.1,eq.2,mul_add]
    nlinarith [mul_le_mul_of_nonneg_left m1 hx.le,mul_le_mul_of_nonneg_left m2 hy.le]
  have up : mass y ≤ 2*mass x := by
    unfold mass
    rw [eq.1,eq.2]
    nlinarith [mul_le_mul_of_nonneg_left (show A-d ≤ 2 by linarith) hx.le,
      mul_le_mul_of_nonneg_left (show 1+b-f ≤ 2 by linarith) hy.le]
  have ch : 3*(mass x)^2 ≤ 6/e*(mass y-mass x) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_right
      (show (mass x)^2 ≤ mass x by nlinarith [hr.one]) he.le]
  exact ⟨eq.1.symm ▸ mul_pos hx (by linarith : 0 < A-d),
    eq.2.symm ▸ mul_pos hy (by linarith : 0 < 1+b-f),low,up,
    log_charge hx bd.1 (by linarith) eq.1 (bd.2.1.trans ch),
    log_charge hy bd.2.2.1 (by linarith) eq.2 (bd.2.2.2.trans ch)⟩

def gain (a e : ℝ) (K n : ℕ) : ℝ :=
  log (1+a)*n - (log (1+a)-log (1+e))*(min n K : ℕ)

private theorem gain_step (a e : ℝ) (K n : ℕ) :
    gain a e K (n+1) = gain a e K n + log (if n < K then 1+e else 1+a) := by
  unfold gain
  split
  · rw [min_eq_left (by omega : n+1 ≤ K), min_eq_left (by omega : n ≤ K)]
    push_cast
    ring
  · rw [min_eq_right (by omega : K ≤ n+1), min_eq_right (by omega : K ≤ n)]
    push_cast
    ring

structure Track (a b e : ℝ) (K : ℕ) (x : Plane) (n : ℕ) (y : Plane) : Prop where
  pos : 0 < y.1
  sem : 0 < y.2
  growth : (1+e/2)^n * mass x ≤ mass y
  mlo : log x.1 + gain a e K n - 6/e*mass y ≤ log y.1
  mhi : log y.1 ≤ log x.1 + gain a e K n
  clo : log x.2 + log (1+b)*n - 6/e*mass y ≤ log y.2
  chi : log y.2 ≤ log x.2 + log (1+b)*n

theorem track_path {a b e r : ℝ} (h : bandParams a b e) (hr : Small e r)
    {x : Plane} (hx : 0 < x.1) (hy : 0 < x.2) (K n : ℕ)
    (pre : ∀ i < n, mass (path a b e K x i) < r) :
    Track a b e K x n (path a b e K x n) := by
  induction n with
  | zero =>
    have he := h.1
    have hm : 0 ≤ 6/e*mass x := mul_nonneg (by positivity) (add_pos hx hy).le
    rw [path_zero]
    constructor <;> simp [gain,hx,hy,hm]
  | succ n ih =>
    have t := ih (fun i hi => pre i (by omega))
    obtain ⟨p,s,g,_,⟨l,u⟩,⟨v,w⟩⟩ :=
      step_bounds h hr t.pos t.sem (pre n (by omega)) (n < K) (path_step a b e K x n)
    refine ⟨p,s,?_,?_,?_,?_,?_⟩
    · rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left t.growth (by linarith [h.1])).trans g
    · rw [gain_step]; linarith only [l,t.mlo]
    · rw [gain_step]; linarith only [u,t.mhi]
    · push_cast; linarith only [v,t.clo]
    · push_cast; linarith only [w,t.chi]

theorem first_escape {a b e r : ℝ} (h : bandParams a b e) (hr : Small e r)
    {x : Plane} (hx : 0 < x.1) (hy : 0 < x.2) (small : mass x < r) (K : ℕ) :
    ∃ n : ℕ, (∀ i < n, mass (path a b e K x i) < r) ∧
      r ≤ mass (path a b e K x n) ∧ mass (path a b e K x n) ≤ 2*r ∧
      Track a b e K x n (path a b e K x n) := by
  classical
  have ex : ∃ n : ℕ, r ≤ mass (path a b e K x n) := by
    by_contra! hn
    have hm : 0 < mass x := add_pos hx hy
    obtain ⟨n,hN⟩ := pow_unbounded_of_one_lt (r/mass x) (show 1 < 1+e/2 by linarith [h.1])
    exact (hn n).not_ge (((div_lt_iff₀ hm).mp hN).le.trans
      (track_path h hr hx hy K n (fun i _ => hn i)).growth)
  let n := Nat.find ex
  have first : r ≤ mass (path a b e K x n) := Nat.find_spec ex
  have pre : ∀ i < n, mass (path a b e K x i) < r :=
    fun i hi => lt_of_not_ge (Nat.find_min ex hi)
  refine ⟨n,pre,first,?_,track_path h hr hx hy K n pre⟩
  generalize n = j at pre first ⊢
  cases j with
  | zero => rw [path_zero] at first; exact (small.not_ge first).elim
  | succ j =>
    have t := track_path h hr hx hy K j (fun i hi => pre i (by omega))
    have bj := pre j (by omega)
    have up := (step_bounds h hr t.pos t.sem bj (j < K) (path_step a b e K x j)).2.2.2.1
    linarith


/-- Eliminate time when comparing the two accumulated gains. -/
theorem compare_clocks {P H U R m c x y t K L B s D : ℝ}
    (hu : 0 < U) (hh : U < H) (hp : H < P)
    (upx : x ≤ B) (upy : y ≤ B)
    (lx : m-R+P*t-(P-U)*min t K-L ≤ x)
    (ux : x ≤ m-R+P*t-(P-U)*min t K)
    (ly : c-R+H*t-L ≤ y) (uy : y ≤ c-R+H*t)
    (d1 : P*c-H*m+H*L+H*B-P*s < H*(P-U)*D)
    (d2 : H*m-P*c+P*L+P*B-H*s < H*(P-U)*D)
    (late : H*m-U*c+U*L+U*B-H*s < (H-U)*R) :
    let center := (P-H)/(H*(P-U))*R
    (K ≤ center-D → y < s) ∧ (center+D ≤ K → x < s) ∧ (t ≤ K → x < s) := by
  intro center
  have hH := hu.trans hh
  have hP := hH.trans hp
  have hQ : 0 < H*(P-U) := mul_pos hH (sub_pos.mpr (hh.trans hp))
  have id : H*(P-U)*center = (P-H)*R := by
    unfold center
    have hd := sub_pos.mpr (hh.trans hp)
    field_simp
  have last (h : t ≤ K) : x < s := by
    rw [min_eq_left h] at ux
    apply lt_of_mul_lt_mul_left _ hH.le
    linarith only [late,mul_le_mul_of_nonneg_left ux hH.le,
      mul_le_mul_of_nonneg_left ly hu.le,mul_le_mul_of_nonneg_left upy hu.le]
  refine ⟨fun early => ?_,fun after => ?_,last⟩
  · apply lt_of_mul_lt_mul_left _ hP.le
    linarith only [d1,id,mul_le_mul_of_nonneg_left lx hH.le,
      mul_le_mul_of_nonneg_left upx hH.le,mul_le_mul_of_nonneg_left uy hP.le,
      mul_le_mul_of_nonneg_left ((min_le_right t K).trans early) hQ.le]
  · rcases le_total t K with hk|hk
    · exact last hk
    rw [min_eq_right hk] at ux
    apply lt_of_mul_lt_mul_left _ hH.le
    linarith only [d2,id,mul_le_mul_of_nonneg_left ux hH.le,
      mul_le_mul_of_nonneg_left ly hP.le,mul_le_mul_of_nonneg_left upy hP.le,
      mul_le_mul_of_nonneg_left after hQ.le]

theorem compact_near {X : Type*} [MetricSpace X] {A : X → Prop} {axis : ℝ → X} (hc : Continuous axis)
    {r s : ℝ} (h : ∀ t ∈ Set.Icc r s, ∀ᶠ y in 𝓝 (axis t), A y) :
    ∃ δ > 0, ∀ t ∈ Set.Icc r s, ∀ y, dist y (axis t) < δ → A y := by
  have sub : axis '' Set.Icc r s ⊆ interior {y | A y} := by
    rintro _ ⟨t,ht,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨δ,hδ,small⟩ := (isCompact_Icc.image hc).exists_thickening_subset_open
    isOpen_interior sub
  exact ⟨δ,hδ,fun t ht y hy => interior_subset (small
    (Metric.mem_thickening_iff.mpr ⟨axis t,⟨t,ht,rfl⟩,hy⟩))⟩


def boundary (a b e ε : ℝ) : ℝ :=
  (log (1+a)-log (1+b))/(log (1+b)*(log (1+a)-log (1+e)))*log (1/ε)

theorem exit_band {a b e m c r δ : ℝ} (h : bandParams a b e)
    (hm : 0 < m) (hc : 0 < c) (hr : Small e r) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : ℕ,
      ∃ n : ℕ, let y := path a b e K (ε*m, ε*c) n
               0 < y.1 ∧ 0 < y.2 ∧ r ≤ mass y ∧ mass y ≤ 2*r ∧
               ((K:ℝ) ≤ boundary a b e ε-D → y.2 < δ) ∧
               (boundary a b e ε+D ≤ (K:ℝ) → y.1 < δ) ∧ (n ≤ K → y.1 < δ) := by
  let P := log (1+a)
  let H := log (1+b)
  let U := log (1+e)
  let L := 6/e*(2*r)
  let B := log (2*r)
  let s := log δ
  have he := h.1
  have hu : 0 < U := log_pos (by linarith)
  have hh : U < H := log_lt_log (by linarith) (by linarith [h.2.1])
  have hp : H < P := log_lt_log (by linarith [h.2.1]) (by linarith [h.2.2.1])
  have hQ : 0 < H*(P-U) := mul_pos (hu.trans hh) (sub_pos.mpr (hh.trans hp))
  let v := P*log c-H*log m+H*L+H*B-P*s
  let w := H*log m-P*log c+P*L+P*B-H*s
  obtain ⟨D,d⟩ := exists_gt (max 0 (max v w / (H*(P-U))))
  obtain ⟨hD,d'⟩ := max_lt_iff.mp d
  have dd := (div_lt_iff₀ hQ).mp d'
  rw [mul_comm D] at dd
  obtain ⟨d1,d2⟩ := max_lt_iff.mp dd
  refine ⟨D,hD,?_⟩
  have limit : Tendsto (fun ε : ℝ => log (1/ε)) (𝓝[>] 0) atTop := by
    simp only [one_div, log_inv]
    exact tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hr.pos (add_pos hm hc))),
    limit.eventually (eventually_gt_atTop ((H*log m-U*log c+U*L+U*B-H*s)/(H-U)))]
    with ε hε hs hl
  change 0 < ε at hε
  have small : mass (ε*m,ε*c) < r := by
    unfold mass
    change ε < r/(m+c) at hs
    simpa only [mul_add] using (lt_div_iff₀ (add_pos hm hc)).mp hs
  intro K
  obtain ⟨n,_,low,up,t⟩ := first_escape h hr (mul_pos hε hm) (mul_pos hε hc) small K
  let y := path a b e K (ε*m,ε*c) n
  refine ⟨n,t.pos,t.sem,low,up,?_⟩
  have mx : log y.1 ≤ B := log_le_log t.pos (by unfold mass at up; linarith [t.sem])
  have cy : log y.2 ≤ B := log_le_log t.sem (by unfold mass at up; linarith [t.pos])
  have cost : 6/e*mass y ≤ L := mul_le_mul_of_nonneg_left up (by positivity)
  have late := (div_lt_iff₀ (sub_pos.mpr hh)).mp hl
  rw [mul_comm _ (H-U)] at late
  have eqm : log (ε*m) = log m - log (1/ε) := by
    rw [log_mul hε.ne' hm.ne',one_div,log_inv]; ring
  have eqc : log (ε*c) = log c - log (1/ε) := by
    rw [log_mul hε.ne' hc.ne',one_div,log_inv]; ring
  obtain ⟨p,q,_,l,u,g,j⟩ := t
  change log (ε*m) + gain a e K n - 6/e*mass y ≤ log y.1 at l
  change log y.1 ≤ log (ε*m) + gain a e K n at u
  change log (ε*c) + H*n - 6/e*mass y ≤ log y.2 at g
  change log y.2 ≤ log (ε*c) + H*n at j
  simp only [gain, Nat.cast_min,eqm,eqc,← add_sub_assoc] at l u g j
  have cmp := compare_clocks (t := (n:ℝ)) (K := (K:ℝ)) hu hh hp mx cy
    (by linarith only [l,cost]) (by linarith only [u])
    (by linarith only [g,cost]) j d1 d2 late
  exact ⟨fun hk => (log_lt_log_iff q hδ).mp (cmp.1 hk),
    fun hk => (log_lt_log_iff p hδ).mp (cmp.2.1 hk),
    fun hk => (log_lt_log_iff p hδ).mp (cmp.2.2 (by exact_mod_cast hk))⟩


theorem select_radius {a b e : ℝ} (pa : 0 < a) (hb : 0 < b) (he : 0 < e) :
    ∃ r, Small e r ∧ 2*r ≤ √(16*a/31) ∧ 2*r ≤ √(16*b) := by
  have hm' : 0 < √(16*a/31) := by positivity
  have hs' : 0 < √(16*b) := by positivity
  let r := min 1 (min (√(e/6)) (min (√(16*a/31)/2) (√(16*b)/2)))
  have pr : 0 < r := by unfold r; positivity
  have hroot := (min_le_right (1:ℝ) (min (√(e/6)) (min (√(16*a/31)/2) (√(16*b)/2))))
  have rs : r ≤ √(e/6) := hroot.trans (min_le_left _ _)
  have rm : 2*r ≤ √(16*a/31) := by
    have ht : r ≤ √(16*a/31)/2 := hroot.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [ht]
  have rc : 2*r ≤ √(16*b) := by
    have ht : r ≤ √(16*b)/2 := hroot.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [ht]
  refine ⟨r, ⟨pr,min_le_left _ _,?_⟩, rm, rc⟩
  linarith only [pow_le_pow_left₀ pr.le rs 2, Real.sq_sqrt (show 0 ≤ e/6 by positivity)]

theorem basin_sizes {a b e : ℝ} (h : bandParams a b e) :
    ∃ r δ : ℝ, Small e r ∧ 0 < δ ∧ δ ≤ r/2 ∧
      ∀ y : Plane, 0 < y.1 → 0 < y.2 → r ≤ mass y → mass y ≤ 2*r →
      (y.2 < δ → reaches (onMap a b) y (posPt a)) ∧
      (y.1 < δ → ∀ i : ℕ, reaches (onMap a b) ((offMap e b)^[i] y) (semPt b)) := by
  have ⟨he,heb,hba,ha,hab,hba'⟩ := h
  have hb := he.trans heb
  have pa := hb.trans hba
  obtain ⟨r,hr,rm,rc⟩ := select_radius pa hb he
  have pr := hr.pos
  obtain ⟨d,hd,pos⟩ := compact_near
    (axis := fun t => (t,0)) (r := r/2) (s := 2*r)
    (A := fun y => reaches (onMap a b) y (posPt a)) (by fun_prop)
    (fun t ht => positional_near pa (by linarith) hb hba'
      (lt_of_lt_of_le (by positivity) ht.1) (ht.2.trans rm))
  obtain ⟨f,hf,sem⟩ := compact_near
    (axis := fun t => (0,t)) (r := r/2) (s := 2*r)
    (A := fun y => ∀ i : ℕ, reaches (onMap a b) ((offMap e b)^[i] y) (semPt b))
    (by fun_prop)
    (fun t ht => semantic_near he heb (by linarith) hab (by linarith)
      (lt_of_lt_of_le (by positivity) ht.1) (ht.2.trans rc))
  refine ⟨r,min (r/2) (min d f),hr,by positivity,min_le_left _ _,?_⟩
  intro y p q lo up
  unfold mass at lo up
  constructor
  · intro sm
    have l := (lt_min_iff.mp sm).1
    have sd := (lt_min_iff.mp (lt_min_iff.mp sm).2).1
    apply pos y.1 ⟨by linarith only [lo,l],by linarith only [up,q]⟩
    simp [Prod.dist_eq,abs_of_pos q,hd,sd]
  · intro sm
    have l := (lt_min_iff.mp sm).1
    have sf := (lt_min_iff.mp (lt_min_iff.mp sm).2).2
    apply sem y.2 ⟨by linarith only [lo,l],by linarith only [up,p]⟩
    simp [Prod.dist_eq,abs_of_pos p,hf,sf]

theorem restore_after {a b e : ℝ} {K n : ℕ} {x z : Plane} (h : K ≤ n)
    (hy : reaches (onMap a b) (path a b e K x n) z) :
    reaches (onMap a b) ((offMap e b)^[K] x) z := by
  apply (shift_reaches (onMap a b) z ((offMap e b)^[K] x) (n-K)).mp
  simpa only [path,min_eq_right h] using hy

private theorem chain_off {X : Type} (F G : X → X) (x : X) {K n : ℕ} (nk : n ≤ K) :
    G^[K-n] (F^[n-K] (G^[min n K] x)) = G^[K] x := by
  rw [Nat.sub_eq_zero_of_le nk,Function.iterate_zero_apply,min_eq_left nk,
      ← Function.iterate_add_apply,Nat.sub_add_cancel nk]

theorem restore_any {a b e : ℝ} {K n : ℕ} {x z : Plane}
    (hy : ∀ i : ℕ, reaches (onMap a b) ((offMap e b)^[i] (path a b e K x n)) z) :
    reaches (onMap a b) ((offMap e b)^[K] x) z := by
  rcases le_total K n with kn|nk
  · have hz := hy 0
    rw [Function.iterate_zero_apply] at hz
    exact restore_after kn hz
  have endpt := hy (K-n)
  have eq : (offMap e b)^[K-n] (path a b e K x n) = (offMap e b)^[K] x :=
    chain_off (onMap a b) (offMap e b) x nk
  exact congrArg (fun y => reaches (onMap a b) y z) eq |>.mp endpt

/-- Theorem 4.2. All integer suppression durations share a single transition band. -/
theorem duration_wide {a b e m c : ℝ} (h : bandParams a b e) (hm : 0 < m) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : ℕ,
      let y := (offMap e b)^[K] (ε*m,ε*c)
      ((K:ℝ) ≤ boundary a b e ε-D → reaches (onMap a b) y (posPt a)) ∧
      (boundary a b e ε+D ≤ (K:ℝ) → reaches (onMap a b) y (semPt b)) := by
  obtain ⟨r,δ,hr,hδ,sm,basins⟩ := basin_sizes h
  obtain ⟨D,hD,band⟩ := exit_band h hm hc hr hδ
  refine ⟨D,hD,?_⟩
  filter_upwards [band] with ε hε
  intro K
  obtain ⟨n,p,q,lo,up,early,late,before⟩ := hε K
  have move := basins _ p q lo up
  constructor
  · intro hh
    have kn : K ≤ n := by
      by_contra! hn
      have pl := (before hn.le).trans_le sm
      have ql := (early hh).trans_le sm
      unfold mass at lo
      linarith only [lo,pl,ql]
    exact restore_after kn (move.1 (early hh))
  · intro hh
    exact restore_any (move.2 (late hh))

theorem duration : DurationClaim := by
  intro a b e m c h hm hc
  obtain ⟨he,heb,hba,ha,hab,hba',_⟩ := h
  exact duration_wide ⟨he,heb,hba,by linarith,hab,hba'⟩ hm hc

end
end GaussianComparison.Attention.Shortcut
