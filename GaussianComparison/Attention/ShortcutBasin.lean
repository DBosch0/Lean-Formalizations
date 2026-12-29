import GaussianComparison.Attention.ShortcutClaims

/-! Geometric attraction and invariant axial segments in Paper VII. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology
noncomputable section
abbrev Plane := ℝ × ℝ

/-- Local contraction of distance to a specified point. -/
def attracts {X : Type*} [MetricSpace X] (F : X → X) (z : X) : Prop :=
  ∃ r q : ℝ, 0 < r ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ x, dist x z < r → dist (F x) z ≤ q * dist x z

theorem geometric {X : Type*} [MetricSpace X] {F : X → X} {z x : X} {r q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1)
    (step : ∀ y, dist y z < r → dist (F y) z ≤ q * dist y z)
    (hx : dist x z < r) (n : ℕ) :
    dist (F^[n] x) z ≤ q^n * dist x z ∧ dist (F^[n] x) z < r := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have h := step _ ih.2
    exact ⟨h.trans (mul_le_mul_of_nonneg_left ih.1 hq),
      lt_of_le_of_lt (h.trans (mul_le_of_le_one_left dist_nonneg hq1.le)) ih.2⟩

theorem attracts.local_reaches {X : Type*} [MetricSpace X] {F : X → X} {z : X} (h : attracts F z) :
    ∀ᶠ x in 𝓝 z, reaches F x z := by
  obtain ⟨r,q,hr,hq,hq1,step⟩ := h
  filter_upwards [Metric.ball_mem_nhds z hr] with x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (dist x z)
  rw [zero_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => dist_nonneg) (fun n => (geometric hq hq1 step hx n).1)

theorem shift_reaches {X : Type*} [MetricSpace X] (F : X → X) (z x : X) (n : ℕ) :
    reaches F (F^[n] x) z ↔ reaches F x z := by
  unfold reaches
  simpa only [Function.iterate_add_apply] using
    (tendsto_add_atTop_iff_nat (f := fun k => F^[k] x) (l := 𝓝 z) n)

theorem attracts.open_basin {X : Type*} [MetricSpace X] {F : X → X} {x z : X} (h : attracts F z)
    (hc : Continuous F) (hx : reaches F x z) :
    ∀ᶠ y in 𝓝 x, reaches F y z := by
  obtain ⟨r,q,hr,hq,hq1,step⟩ := h
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hx r hr).exists
  have near : ∀ᶠ y in 𝓝 x, dist (F^[n] y) z < r :=
    ((hc.iterate n).dist continuous_const).continuousAt.eventually_lt
      continuousAt_const hn
  filter_upwards [near] with y hy
  apply (shift_reaches F z y n).mp
  apply tendsto_iff_dist_tendsto_zero.mpr
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (dist (F^[n] y) z)
  rw [zero_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => dist_nonneg) (fun k => (geometric hq hq1 step hy k).1)

/-- An exact two-coordinate expansion about a target with diagonal linear part. -/
theorem diagonal_attracts (F : Plane → Plane) (z : Plane)
    (a b c d : Plane → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d)
    (h₁ : ∀ x, (F x).1-z.1 = a x*(x.1-z.1)+b x*(x.2-z.2))
    (h₂ : ∀ x, (F x).2-z.2 = c x*(x.1-z.1)+d x*(x.2-z.2))
    (p : |a z| + |b z| < 1) (s : |c z| + |d z| < 1) : attracts F z := by
  let t (x : Plane) := max (|a x|+|b x|) (|c x|+|d x|)
  have ht : Continuous t := (ha.abs.add hb.abs).max (hc.abs.add hd.abs)
  obtain ⟨q,hq,hq1⟩ := exists_between (show t z < 1 from max_lt p s)
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp (ht.continuousAt.preimage_mem_nhds
    (Iio_mem_nhds hq))
  refine ⟨r,q,hr,le_trans (le_max_of_le_left (by positivity)) hq.le,hq1,?_⟩
  intro x hx
  have small : t x < q := near hx
  have row (u v : ℝ) (hu : |u| + |v| ≤ q) :
      |u*(x.1-z.1)+v*(x.2-z.2)| ≤ q*dist x z := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
  rw [Prod.dist_eq (x := F x), Real.dist_eq, Real.dist_eq, h₁, h₂]
  exact max_le (row _ _ (le_trans (le_max_left _ _) small.le))
    (row _ _ (le_trans (le_max_right _ _) small.le))


def posPt (a : ℝ) : Plane := (Real.sqrt (16*a/31),0)
def semPt (b : ℝ) : Plane := (0,Real.sqrt (16*b))

theorem pos_attracts {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (h : b < 8*a/31) : attracts (onMap a b) (posPt a) := by
  let M := Real.sqrt (16*a/31)
  have hm : M^2 = 16*a/31 := Real.sq_sqrt (by positivity)
  change attracts _ (M,0)
  apply diagonal_attracts _ _ (fun x => 1-31/16*x.1*(x.1+M))
    (fun x => -x.1*x.2/2) (fun _ => 0) (fun x => 1+b-x.1^2/2-x.2^2/16)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · intro x
    simp only [onMap]
    linear_combination -31/16*x.1*hm
  · intro x
    simp only [onMap]
    ring
  · simp only [mul_zero,zero_div,abs_zero,add_zero]
    rw [abs_lt]
    constructor <;> nlinarith
  · simp only [abs_zero,zero_add]
    rw [abs_lt]
    constructor <;> nlinarith

theorem sem_attracts {a b : ℝ} (hb : 0 < b)
    (hb' : b < 1) (h : a < 8*b) (hl : 8*b < a+2) : attracts (onMap a b) (semPt b) := by
  let S := Real.sqrt (16*b)
  have hs : S^2 = 16*b := Real.sq_sqrt (by positivity)
  change attracts _ (0,S)
  apply diagonal_attracts _ _ (fun x => 1+a-31*x.1^2/16-x.2^2/2)
    (fun _ => 0) (fun x => -x.2*x.1/2) (fun x => 1-x.2*(x.2+S)/16)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · intro x
    simp only [onMap]
    ring
  · intro x
    simp only [onMap]
    linear_combination -x.2/16*hs
  · simp only [abs_zero,add_zero]
    rw [abs_lt]
    constructor <;> nlinarith
  · simp only [mul_zero,zero_div,abs_zero,zero_add]
    rw [abs_lt]
    constructor <;> nlinarith

theorem off_attracts {e b : ℝ} (he : 0 < e) (h : e < b)
    (hb' : b < 1) : attracts (offMap e b) (semPt b) := by
  let S := Real.sqrt (16*b)
  have hs : S^2 = 16*b := Real.sq_sqrt (by linarith)
  change attracts _ (0,S)
  apply diagonal_attracts _ _ (fun x => 1+e-(x.1^2+x.2^2)/16)
    (fun _ => 0) (fun x => -x.2*x.1/16) (fun x => 1-x.2*(x.2+S)/16)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · intro x
    simp only [offMap]
    ring
  · intro x
    simp only [offMap]
    linear_combination -x.2/16*hs
  · simp only [abs_zero,add_zero]
    rw [abs_lt]
    constructor <;> nlinarith
  · simp only [mul_zero,zero_div,abs_zero,zero_add]
    rw [abs_lt]
    constructor <;> nlinarith


/-- A single neighbourhood works for every length of the remaining off block. -/
theorem common_basin {X : Type*} [MetricSpace X] {F G : X → X} {x z : X}
    (hF : attracts F z) (hG : attracts G z)
    (cf : Continuous F) (cg : Continuous G) (hx : reaches G x z)
    (all : ∀ i : ℕ, reaches F (G^[i] x) z) :
    ∀ᶠ y in 𝓝 x, ∀ i : ℕ, reaches F (G^[i] y) z := by
  obtain ⟨r,q,hr,hq,hq1,step⟩ := hG
  obtain ⟨s,hs,ball⟩ := Metric.mem_nhds_iff.mp hF.local_reaches
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hx _ (lt_min hr hs)).exists
  have near : ∀ᶠ y in 𝓝 x, dist (G^[n] y) z < min r s :=
    ((cg.iterate n).dist continuous_const).continuousAt.eventually_lt
      continuousAt_const hn
  have fin : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, reaches F (G^[i.val] y) z :=
    eventually_all.mpr (fun i =>
      ((cg.iterate i.val).tendsto x).eventually (hF.open_basin cf (all i.val)))
  filter_upwards [near,fin] with y hy hyfin i
  rcases lt_or_ge i n with h|h
  · exact hyfin ⟨i,h⟩
  rw [← Nat.sub_add_cancel h,Function.iterate_add_apply]
  apply ball
  have hsmall := lt_min_iff.mp hy
  exact lt_of_le_of_lt ((geometric hq hq1 step hsmall.1 (i-n)).1.trans
    (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ hq hq1.le))) hsmall.2


/-- Monotone axial convergence below a root, including the endpoint. -/
theorem axis_below {p k M : ℝ} (hk : 0 < k) (hM : k*M^2=p) (hp : p ≤ 1/2)
    {x : ℕ → ℝ} (hx : 0 < x 0) (h0 : x 0 ≤ M)
    (step : ∀ i, x (i+1) = x i*(1+p-k*(x i)^2)) :
    (∀ i, x i ∈ Set.Icc (x 0) M) ∧ Tendsto x atTop (𝓝 M) := by
  have inc (i : ℕ) (hi : x i ∈ Set.Icc (x 0) M) : x i ≤ x (i+1) ∧ x (i+1) ≤ M := by
    obtain ⟨h1,h2⟩ := hi
    have hMpos := hx.trans_le h0
    have h3 : k*x i*(x i+M) ≤ k*M*(M+M) := by gcongr ; linarith
    have h4 : k*(x i)^2 ≤ k*M^2 := by gcongr ; linarith
    rw [step, ← hM]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ x i by linarith) (sub_nonneg.mpr h4)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 1-k*x i*(x i+M) by nlinarith)]
  have mem (i : ℕ) : x i ∈ Set.Icc (x 0) M := by
    induction i with
    | zero => exact ⟨le_rfl,h0⟩
    | succ i ih => exact ⟨ih.1.trans (inc i ih).1,(inc i ih).2⟩
  refine ⟨mem,?_⟩
  have bd : BddAbove (Set.range x) := ⟨M, Set.forall_mem_range.mpr (fun i => (mem i).2)⟩
  have ht := tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun i => (inc i (mem i)).1)) bd
  let l := ⨆ i, x i
  have lo : 0 < l := hx.trans_le (le_ciSup bd 0)
  have eq : l = l * (1+p-k*l^2) := by
    apply tendsto_nhds_unique (ht.comp (tendsto_add_atTop_nat 1))
    simp only [Function.comp_def, step]
    exact ht.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul (ht.pow 2)))
  have same : k*M^2 = k*l^2 := by
    have hh : 1 = 1+p-k*l^2 := mul_left_cancel₀ lo.ne' (by simpa using eq)
    linarith
  have hl : l = M := by nlinarith [mul_left_cancel₀ hk.ne' same]
  exact hl ▸ ht


theorem axial_lift {F : Plane → Plane} {p k M u : ℝ} (hk : 0 < k)
    (hM : k*M^2=p) (hp : p ≤ 1/2) (hu : 0 < u) (huM : u ≤ M)
    (axis : ℝ → Plane) (hc : Continuous axis)
    (ha : ∀ t, F (axis t) = axis (t*(1+p-k*t^2))) :
    reaches F (axis u) (axis M) ∧
    ∀ i : ℕ, ∃ v ∈ Set.Icc u M, F^[i] (axis u) = axis v := by
  let x := fun i : ℕ => (fun t : ℝ => t*(1+p-k*t^2))^[i] u
  have sol := axis_below hk hM hp (x := x) hu huM
    (fun i => Function.iterate_succ_apply' _ i u)
  have path (i : ℕ) : F^[i] (axis u) = axis (x i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,ha]; unfold x; rw [Function.iterate_succ_apply']
  refine ⟨?_,fun i => ⟨x i,sol.1 i,path i⟩⟩
  unfold reaches
  simp only [path]
  exact (hc.tendsto M).comp sol.2

theorem semantic_near {a b e u : ℝ} (he : 0 < e) (heb : e < b)
    (hb : b ≤ 1/2) (ha : a < 8*b) (hal : 8*b < a+2)
    (hu : 0 < u) (hus : u ≤ Real.sqrt (16*b)) :
    ∀ᶠ y in 𝓝 ((0,u) : Plane), ∀ i : ℕ,
      reaches (onMap a b) ((offMap e b)^[i] y) (semPt b) := by
  have hroot : 1/16*(Real.sqrt (16*b))^2=b := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  have off := axial_lift (F := offMap e b) (by norm_num) hroot hb hu hus
    (fun t => (0,t)) (by fun_prop) (by intro t; simp only [offMap]; congr 1 <;> ring)
  apply common_basin (sem_attracts (he.trans heb) (by linarith) ha hal)
    (off_attracts he heb (by linarith)) (by unfold onMap; fun_prop)
    (by unfold offMap; fun_prop) off.1
  intro i
  obtain ⟨v,hv,eq⟩ := off.2 i
  rw [eq]
  exact (axial_lift (F := onMap a b) (by norm_num) hroot hb (hu.trans_le hv.1) hv.2
    (fun t => (0,t)) (by fun_prop) (by intro t; simp only [onMap]; congr 1 <;> ring)).1

theorem positional_near {a b u : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (hb : 0 < b) (h : b < 8*a/31) (hu : 0 < u) (hum : u ≤ Real.sqrt (16*a/31)) :
    ∀ᶠ y in 𝓝 ((u,0) : Plane), reaches (onMap a b) y (posPt a) := by
  have hroot : 31/16*(Real.sqrt (16*a/31))^2=a := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  apply (pos_attracts ha (by linarith) hb h).open_basin (by unfold onMap; fun_prop)
  exact (axial_lift (F := onMap a b) (by norm_num) hroot ha' hu hum
    (fun t => (t,0)) (by fun_prop) (by intro t; simp only [onMap]; congr 1 <;> ring)).1

end
end GaussianComparison.Attention.Shortcut
