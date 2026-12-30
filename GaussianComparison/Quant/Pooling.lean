import GaussianComparison.Quant.Pilot

/-! Averaging pairs halves coordinate variances. This gives a direct pooling argument
for a continuous score affine on the fibres of the fitting data. -/
namespace GaussianComparison.Quant.Pooling
open Finset Filter Topology
noncomputable section

/-- Compactness gives a finite list of tests. Their weights may depend on ε. -/
theorem tests {X J : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (F : X → ℝ) (hf : Continuous F) (L : J → X → ℝ) (hl : ∀ j, Continuous (L j))
    (hz : ∀ x ∈ K, (∀ j, L j x = 0) → F x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ T : Finset (J × ℕ), ∀ x ∈ K, F x ≤ ε + ∑ a ∈ T, (a.2:ℝ)*(L a.1 x)^2 := by
  let U := fun a : J × ℕ => {x | F x < (a.2:ℝ)*(L a.1 x)^2}
  have ho (a : J × ℕ) : IsOpen (U a) :=
    isOpen_lt hf (by fun_prop)
  have hc := hk.inter_right (isClosed_le (continuous_const (y:=ε)) hf)
  have h : K ∩ {x | ε ≤ F x} ⊆ ⋃ a, U a := by
    rintro x ⟨hx,hf⟩
    have : ∃ j, L j x ≠ 0 := by
      by_contra! h
      exact he.not_ge (hf.trans_eq (hz x hx h))
    obtain ⟨j,hj⟩ := this
    obtain ⟨n,hn⟩ := exists_nat_gt (F x / (L j x)^2)
    exact Set.mem_iUnion.mpr ⟨(j,n),(div_lt_iff₀ (sq_pos_of_ne_zero hj)).mp hn⟩
  obtain ⟨T,ht⟩ := hc.elim_finite_subcover U ho h
  refine ⟨T,fun x hx => ?_⟩
  have hn (a : J × ℕ) (_ : a ∈ T) : 0 ≤ (a.2:ℝ)*(L a.1 x)^2 := by positivity
  by_cases h' : ε ≤ F x
  · obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (ht ⟨hx,h'⟩)
    obtain ⟨hi,hu⟩ := Set.mem_iUnion.mp ha
    exact (le_of_lt hu).trans ((single_le_sum hn hi).trans (le_add_of_nonneg_left he.le))
  exact (le_of_not_ge h').trans (le_add_of_nonneg_right (sum_nonneg hn))

structure Cloud (X : Type*) where
  size : ℕ
  w : Fin size → ℝ
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  x : Fin size → X

namespace Cloud
variable {X : Type*}

def avg (c : Cloud X) (f : X → ℝ) := ∑ i, c.w i * f (c.x i)

def pair (c : Cloud X) (mid : X → X → X) : Cloud X where
  size := c.size*c.size
  w a := c.w (finProdFinEquiv.symm a).1 * c.w (finProdFinEquiv.symm a).2
  pos _ := mul_nonneg (c.pos _) (c.pos _)
  mass := by
    rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
    simp [← mul_sum,c.mass]
  x a := mid (c.x (finProdFinEquiv.symm a).1) (c.x (finProdFinEquiv.symm a).2)

theorem pair_avg (c : Cloud X) (mid : X → X → X) (f : X → ℝ) :
    (c.pair mid).avg f =
      ∑ i, c.w i * ∑ j, c.w j * f (mid (c.x i) (c.x j)) := by
  unfold avg pair
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp [mul_sum,mul_assoc]

theorem linear (c : Cloud X) {mid : X → X → X} {f : X → ℝ}
    (h : ∀ i j, f (mid (c.x i) (c.x j)) = (f (c.x i) + f (c.x j))/2) :
    (c.pair mid).avg f = c.avg f := by
  rw [pair_avg]
  simp only [h, mul_div_assoc',mul_add,← sum_div,sum_add_distrib,← sum_mul,c.mass,one_mul]
  unfold avg
  ring

theorem halve (c : Cloud X) {mid : X → X → X} {f : X → ℝ}
    (h : ∀ i j, f (mid (c.x i) (c.x j)) = (f (c.x i) + f (c.x j))/2)
    (hz : c.avg f = 0) :
    (c.pair mid).avg (fun x => f x ^ 2) = c.avg (fun x => f x ^ 2)/2 := by
  rw [pair_avg]
  have he (x y : ℝ) : ((x+y)/2)^2 = x^2/4 + y*x/2 + y^2/4 := by ring
  unfold avg at hz ⊢
  simp only [h,he,mul_add,← mul_div_assoc,← sum_div,← mul_assoc,sum_add_distrib,← sum_mul,
    hz,c.mass,one_mul,zero_mul,zero_div,add_zero]
  ring


variable {J I : Type*}

def penalty (T : Finset (J × ℕ)) (L : J → X → ℝ) (b x : X) :=
  ∑ a ∈ T, (a.2:ℝ)*(L a.1 x - L a.1 b)^2

theorem expand (c : Cloud X) (T : Finset (J × ℕ)) (L : J → X → ℝ) (b : X) :
    c.avg (penalty T L b) =
      ∑ a ∈ T, (a.2:ℝ)*c.avg (fun x => (L a.1 x - L a.1 b)^2) := by
  unfold avg penalty
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem decay (c : Cloud X) (T : Finset (J × ℕ)) (L : J → X → ℝ) (b : X)
    {mid : X → X → X} (hl : ∀ a i j,
      L a (mid (c.x i) (c.x j)) = (L a (c.x i)+L a (c.x j))/2)
    (hb : ∀ a, c.avg (L a) = L a b) :
    (c.pair mid).avg (penalty T L b) = c.avg (penalty T L b)/2 := by
  rw [expand,expand,sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [halve (f := fun x => L a.1 x - L a.1 b),mul_div_assoc']
  · intro i j
    rw [hl]
    ring
  · simp only [avg,mul_sub,sum_sub_distrib,← sum_mul,c.mass,one_mul]
    exact sub_eq_zero.mpr (hb _)

theorem bound {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i = 1) (f g : ι → ℝ) (a b : ℝ)
    (h : ∀ i, |f i - a| ≤ b + g i) :
    |(∑ i, w i * f i) - a| ≤ b + ∑ i, w i * g i := by
  have hp := (abs_sum_le_sum_abs (fun i => w i * (f i - a)) univ).trans
    (sum_le_sum fun i _ => show |w i * (f i - a)| ≤ w i * (b + g i) by
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (h i) (hw i))
  simpa only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hm,one_mul] using hp

theorem step (c : Cloud X) (mid : X → X → X) (F P : X → ℝ) (ε : ℝ)
    (h : ∀ i j, |(F (c.x i) + F (c.x j))/2 - F (mid (c.x i) (c.x j))| ≤
      ε + 2*P (c.x i) + 2*P (c.x j)) :
    |c.avg F - (c.pair mid).avg F| ≤ ε + 4*c.avg P := by
  let w := fun a : Fin c.size × Fin c.size => c.w a.1*c.w a.2
  have hm : ∑ a, w a = 1 := by simp [w,Fintype.sum_prod_type,← mul_sum,c.mass]
  have hp := bound w (fun a => mul_nonneg (c.pos _) (c.pos _)) hm
    (fun a => (F (c.x a.1)+F (c.x a.2))/2 - F (mid (c.x a.1) (c.x a.2)))
    (fun a => 2*P (c.x a.1) + 2*P (c.x a.2)) 0 ε
    (fun a => by rw [sub_zero,← add_assoc]; exact h _ _)
  rw [pair_avg]
  unfold avg
  simp only [sub_zero,w,Fintype.sum_prod_type,mul_sub,sum_sub_distrib,mul_assoc,mul_add,
    mul_div_assoc',← sum_div,sum_add_distrib,← sum_mul,c.mass,one_mul,
    show ∀ x y : ℝ, x * (2*y) = 2*(x*y) from fun x y => by ring,← mul_sum] at hp
  convert hp using 2 <;> ring


def Aff (S : Set X) (m : X → X → X) (L : J → X → ℝ) :=
  ∀ a x, x ∈ S → ∀ y, y ∈ S → L a (m x y) = (L a x + L a y)/2

theorem rounds (S : Set X) (m : X → X → X) (F : X → ℝ)
    (L : J → X → ℝ) (D : I → X → ℝ) (T : Finset (J × ℕ)) (U : Finset (I × ℕ))
    (b : X) (ε η : ℝ) (hm : ∀ x ∈ S, ∀ y ∈ S, m x y ∈ S)
    (hl : Aff S m L) (hd : Aff S m D)
    (hf : ∀ x ∈ S, |F x - F b| ≤ η + penalty U D b x)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |(F x + F y)/2 - F (m x y)| ≤ ε + penalty T L y x)
    (k : ℕ) (c : Cloud X) (hc : ∀ i, c.x i ∈ S)
    (ha : ∀ j, c.avg (L j) = L j b) (hb : ∀ j, c.avg (D j) = D j b) :
    |c.avg F - F b| ≤ k*ε + η + 8*c.avg (penalty T L b) +
      (1/2:ℝ)^k*c.avg (penalty U D b) := by
  have hn : 0 ≤ c.avg (penalty T L b) :=
    sum_nonneg fun i _ => mul_nonneg (c.pos _) (sum_nonneg fun _ _ => by positivity)
  induction k generalizing c with
  | zero =>
    have h := bound c.w c.pos c.mass (F ∘ c.x) (penalty U D b ∘ c.x) (F b) η
      (fun i => hf _ (hc i))
    change |c.avg F - F b| ≤ η + c.avg (penalty U D b) at h
    simp only [Nat.cast_zero,pow_zero]
    linarith
  | succ k ih =>
    have h1 := fun j i l => hl j _ (hc i) _ (hc l)
    have h2 := fun j i l => hd j _ (hc i) _ (hc l)
    have hs := ih (c.pair m) (fun _ => hm _ (hc _) _ (hc _))
      (fun j => (c.linear (h1 j)).trans (ha j)) (fun j => (c.linear (h2 j)).trans (hb j))
      (by rw [decay c T L b h1 ha]; exact div_nonneg hn (by norm_num))
    rw [decay c T L b h1 ha,decay c U D b h2 hb] at hs
    have ht := c.step m F (penalty T L b) ε (fun i j => by
      refine (hg _ (hc i) _ (hc j)).trans ?_
      rw [add_assoc]
      apply add_le_add_right
      unfold penalty
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      have H := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.2)
        (sq_nonneg (L a.1 (c.x i)+L a.1 (c.x j)-2*L a.1 b))
      linarith)
    refine (abs_sub_le _ ((c.pair m).avg F) _).trans ?_
    rw [Nat.cast_succ,pow_succ]
    linarith

end Cloud


open Cloud
variable {X J I : Type*} [TopologicalSpace X] [CompactSpace X]
  {F : X → ℝ} {L : J → X → ℝ} {D : I → X → ℝ}

/-- D records all coordinates, L only the fitting coordinates and common data. -/
structure Score (F : X → ℝ) (L : J → X → ℝ) (D : I → X → ℝ) : Prop where
  cont : Continuous F
  fit : ∀ j, Continuous (L j)
  data : ∀ j, Continuous (D j)
  sep : ∀ x y, (∀ i, D i x = D i y) → F x = F y
  affine : ∀ x y z, (∀ i, D i z = (D i x+D i y)/2) →
    (∀ j, L j x = L j y) → (F x + F y)/2 = F z

structure Group (L : J → X → ℝ) (D : I → X → ℝ) where
  c : Cloud X
  b : X
  S : Set X
  m : X → X → X
  atoms : ∀ i, c.x i ∈ S
  closed : ∀ x ∈ S, ∀ y ∈ S, m x y ∈ S
  fit : Aff S m L
  data : Aff S m D
  meanL : ∀ j, c.avg (L j) = L j b
  meanD : ∀ i, c.avg (D i) = D i b

theorem uniform (h : Score F L D) {δ : ℝ} (he : 0 < δ) :
    ∃ T : Finset (J × ℕ), ∀ g : Group L D,
      |g.c.avg F - F g.b| ≤ δ + 8*g.c.avg (penalty T L g.b) := by
  have hp : 0 < δ/3 := by positivity
  obtain ⟨U,hu⟩ := tests (isCompact_univ (X:=X × X))
    (fun a => |F a.1 - F a.2|) ((h.cont.comp continuous_fst).sub
      (h.cont.comp continuous_snd)).abs
    (fun i a => D i a.1 - D i a.2)
    (fun i => ((h.data i).comp continuous_fst).sub ((h.data i).comp continuous_snd))
    (fun a _ ha => by rw [h.sep _ _ (fun i => sub_eq_zero.mp (ha i)),sub_self,abs_zero]) hp
  have ht : Continuous (fun a : X × X => penalty U D a.2 a.1) := by
    unfold penalty
    have := h.data
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_univ.image ht).bddAbove
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:= (1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_const B
  rw [zero_mul] at hh
  obtain ⟨k,hk⟩ := (hh.eventually (gt_mem_nhds hp)).exists
  change (1/2:ℝ)^k * B < δ/3 at hk
  let K := {a : X × X × X | ∀ i, D i a.2.2 = (D i a.1+D i a.2.1)/2}
  have hc : IsCompact K := by
    apply IsClosed.isCompact
    unfold K
    rw [Set.ofPred_forall]
    have := h.data
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
  have hf := h.cont
  have hl := h.fit
  obtain ⟨T,ht⟩ := tests hc (fun a => |(F a.1+F a.2.1)/2-F a.2.2|) (by fun_prop)
    (fun j a => L j a.1 - L j a.2.1) (fun j => by fun_prop)
    (fun a ha hb => by
      rw [h.affine _ _ _ ha (fun j => sub_eq_zero.mp (hb j)),sub_self,abs_zero])
    (show 0 < δ/3/(k+1:ℝ) by positivity)
  refine ⟨T,fun g => ?_⟩
  have hs := rounds g.S g.m F L D T U g.b (δ/3/(k+1:ℝ)) (δ/3) g.closed g.fit g.data
    (fun x _ => hu (x,g.b) trivial)
    (fun x hx y hy => ht (x,y,g.m x y) (fun i => g.data i x hx y hy))
    k g.c g.atoms g.meanL g.meanD
  have hb : g.c.avg (penalty U D g.b) ≤ B := by
    calc
      _ ≤ ∑ i, g.c.w i * B := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hB ⟨(g.c.x i,g.b),trivial,rfl⟩) (g.c.pos i)
      _ = B := by rw [← sum_mul,g.c.mass,one_mul]
  have ha : (k:ℝ)*(δ/3/(k+1:ℝ)) ≤ δ/3 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (1/2:ℝ)^k by positivity)]


/-- The group law and the number of columns in each group may vary freely. -/
theorem limit (h : Score F L D) (G : ℕ → Cloud (Group L D))
    (hv : ∀ j, Tendsto (fun n => (G n).avg fun g =>
      g.c.avg fun x => (L j x - L j g.b)^2) atTop (𝓝 0)) :
    Tendsto (fun n => (G n).avg fun g => |g.c.avg F - F g.b|) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨T,ht⟩ := uniform h (half_pos hd)
  have hh : Tendsto (fun n => ∑ a ∈ T, (a.2:ℝ)*(G n).avg (fun g =>
      g.c.avg fun x => (L a.1 x - L a.1 g.b)^2)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum T (fun a _ => (hv a.1).const_mul (a.2:ℝ))
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < δ/16 by positivity))] with n hn
  let c := G n
  have he : c.avg (fun g => g.c.avg (penalty T L g.b)) < δ/16 := by
    simp only [Cloud.expand]
    rw [avg]
    simp only [mul_sum]
    rw [sum_comm]
    simp only [show ∀ f, (G n).avg f = ∑ i, c.w i * f (c.x i) from fun _ => rfl,mul_sum] at hn
    convert hn using 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [Real.dist_eq,sub_zero,avg,abs_of_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (c.pos i) (abs_nonneg _))]
  refine lt_of_le_of_lt (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (ht (c.x i)) (c.pos i)) ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,c.mass,one_mul,
    show ∀ x y : ℝ, x*(8*y) = 8*(x*y) from fun x y => by ring,← mul_sum]
  rw [avg] at he
  linarith

end
end GaussianComparison.Quant.Pooling

