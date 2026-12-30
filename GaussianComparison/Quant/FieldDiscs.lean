import GaussianComparison.Quant.DriftFields
import GaussianComparison.Quant.FieldUniqueness

namespace GaussianComparison.Quant.FieldDiscs
open DriftFields DiscEstimate DriftAlgebra FieldUniqueness Filter Topology Set Metric
noncomputable section

inductive Tag | R | J | L | B | K
abbrev Index := Tag × ℂ × ℂ
def read (X : State) : Index → ℂ
  | (.R,z,_) => X.R z
  | (.J,z,_) => X.J z
  | (.L,z,_) => X.L z
  | (.B,_,_) => X.B
  | (.K,z,y) => X.K z y

def box (r : ℝ) : Set Index := {i | i.2.1 ∈ disc r ∧ i.2.2 ∈ disc r}

def diff (X Y : ℝ → State) (t : ℝ) (i : Index) := read (X t) i - read (Y t) i

structure Regular (X : ℝ → State) (T V M : ℝ) : Prop where
  cap : ∀ t ∈ Icc 0 T, ∀ i ∈ box V, ‖read (X t) i‖ ≤ M
  left : ∀ t ∈ Icc 0 T, ∀ j y, y ∈ disc V →
    AnalyticOnNhd ℂ (fun z => read (X t) (j,z,y)) (disc V)
  right : ∀ t ∈ Icc 0 T, ∀ j z, z ∈ disc V →
    AnalyticOnNhd ℂ (fun y => read (X t) (j,z,y)) (disc V)

variable {X Y : ℝ → State} {T V M r R : ℝ}

theorem extend {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (disc V))
    (hg : AnalyticOnNhd ℂ g (disc V)) (hr : 0 < r) (hv : r ≤ V)
    (he : EqOn f g (disc r)) : EqOn f g (disc V) := by
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_closedBall _ _).isPreconnected
    (mem_closedBall_self (hr.le.trans hv))
  exact Filter.eventually_of_mem (closedBall_mem_nhds _ hr) fun _ hx => he hx

theorem distance (hx : Regular X T V M) (hy : Regular Y T V M)
    (hR : R ≤ V) {t : ℝ} (ht : t ∈ Icc 0 T) {i : Index} (hi : i ∈ box R) :
    ‖diff X Y t i‖ ≤ size box (diff X Y) R t := by
  have hb : BddAbove (Set.range fun j : box R => ‖diff X Y t j‖) := by
    refine ⟨M+M,?_⟩
    rintro _ ⟨j,rfl⟩
    have hj : j.val ∈ box V := ⟨closedBall_subset_closedBall hR j.property.1,
      closedBall_subset_closedBall hR j.property.2⟩
    exact (norm_sub_le _ _).trans (add_le_add (hx.cap _ ht _ hj) (hy.cap _ ht _ hj))
  exact le_ciSup (f:=fun j : box R => ‖diff X Y t j‖) hb ⟨i,hi⟩

theorem restart (hx : Regular X T V M) (hy : Regular Y T V M)
    (hr : 0 < r) (hv : r ≤ V) {t : ℝ} (ht : t ∈ Icc 0 T)
    (he : size box (diff X Y) r t = 0) : ∀ i ∈ box V, diff X Y t i = 0 := by
  have h0 (j : Tag) (x y : ℂ) (h1 : x ∈ disc r) (h2 : y ∈ disc r) :
      read (X t) (j,x,y) = read (Y t) (j,x,y) := by
    have hh := distance hx hy hv ht (i:=(j,x,y)) ⟨h1,h2⟩
    rw [he] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  rintro ⟨j,x,y⟩ ⟨hx',hy'⟩
  apply sub_eq_zero.mpr
  apply extend (hx.right t ht j x hx') (hy.right t ht j x hx') hr hv _ hy'
  intro z hz
  have hz' := closedBall_subset_closedBall hv hz
  exact extend (hx.left t ht j z hz') (hy.left t ht j z hz') hr hv
    (fun _ hw => h0 _ _ _ hw hz) hx'

structure Probe (T r R : ℝ) where
  t : ℝ
  ht : t ∈ Icc 0 T
  u : ℝ
  hu : u ∈ Icc r R
  v : ℝ
  hv : v ∈ Icc r R
  gap : u < v
  i : Index
  hi : i ∈ box u

def scale (X Y : ℝ → State) (p : Probe T r R) :=
  size box (diff X Y) p.v p.t / (p.v-p.u)

theorem major (hx : Regular X T V M) (hy : Regular Y T V M)
    (hv : R < V) (p : Probe T r R) {i : Index} (hi : i ∈ box p.v) :
    ‖diff X Y p.t i‖ ≤ scale X Y p * (p.v-p.u) := by
  rw [scale,div_mul_cancel₀ _ (sub_pos.mpr p.gap).ne']
  exact distance hx hy (p.hv.2.trans hv.le) p.ht hi

variable (hx : Regular X T V M) (hy : Regular Y T V M) (hv : R < V) (hm : 0 < M)
include hx hy hv hm

theorem left (j : Tag) (y : Probe T r R → ℂ) (h : ∀ p, y p ∈ disc p.u) :
    Slice (scale X Y) Probe.u Probe.v R V M
      (fun p z => read (X p.t) (j,z,y p)) (fun p z => read (Y p.t) (j,z,y p)) := by
  have he (p : Probe T r R) : y p ∈ disc V :=
    closedBall_subset_closedBall (p.hu.2.trans hv.le) (h p)
  refine ⟨hm,hv,fun p => ⟨p.gap,p.hv.2⟩,fun p z hz =>
    ⟨(hx.left _ p.ht j _ (he p) z hz).differentiableAt,
      (hy.left _ p.ht j _ (he p) z hz).differentiableAt⟩,
    fun p z hz => ⟨hx.cap _ p.ht _ ⟨hz,he p⟩,hy.cap _ p.ht _ ⟨hz,he p⟩⟩,fun p z hz => ?_⟩
  exact major hx hy hv p (i:=(j,z,y p)) ⟨hz,closedBall_subset_closedBall p.gap.le (h p)⟩

theorem right (j : Tag) (x : Probe T r R → ℂ) (h : ∀ p, x p ∈ disc p.u) :
    Slice (scale X Y) Probe.u Probe.v R V M
      (fun p z => read (X p.t) (j,x p,z)) (fun p z => read (Y p.t) (j,x p,z)) := by
  have he (p : Probe T r R) : x p ∈ disc V :=
    closedBall_subset_closedBall (p.hu.2.trans hv.le) (h p)
  refine ⟨hm,hv,fun p => ⟨p.gap,p.hv.2⟩,fun p z hz =>
    ⟨(hx.right _ p.ht j _ (he p) z hz).differentiableAt,
      (hy.right _ p.ht j _ (he p) z hz).differentiableAt⟩,
    fun p z hz => ⟨hx.cap _ p.ht _ ⟨he p,hz⟩,hy.cap _ p.ht _ ⟨he p,hz⟩⟩,fun p z hz => ?_⟩
  exact major hx hy hv p (i:=(j,x p,z)) ⟨closedBall_subset_closedBall p.gap.le (h p),hz⟩

theorem bounds (hr : 0 ≤ r) {s : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hs : ∀ t ∈ Icc 0 T, a ≤ ‖s t‖ ∧ ‖s t‖ ≤ M)
    (hl : ∀ t ∈ Icc 0 T, ∀ z ∈ disc R, a ≤ ‖(X t).R z‖ ∧ a ≤ ‖(Y t).R z‖) :
    Bounds (scale X Y) (Probe.u (T:=T) (r:=r) (R:=R)) Probe.v R V M a
      (fun p => X p.t) (fun p => Y p.t) (fun p => s p.t) := by
  have hn (p : Probe T r R) := hr.trans p.hu.1
  have hz (p : Probe T r R) : (0:ℂ) ∈ disc p.u := mem_closedBall_self (hn p)
  refine ⟨hn,ha,left hx hy hv hm .R _ hz,left hx hy hv hm .J _ hz,left hx hy hv hm .L _ hz,
    value (left hx hy hv hm .B _ hz) hn hz,left hx hy hv hm .K,right hx hy hv hm .K,
    fun p z h => hl _ p.ht z (closedBall_subset_closedBall p.hu.2 h),?_,fun p => (hs _ p.ht).1⟩
  refine ⟨M,hm,fun p => ⟨(hs _ p.ht).2,(hs _ p.ht).2,?_⟩⟩
  rw [sub_self,norm_zero]
  exact mul_nonneg hm.le (div_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)
    (sub_nonneg.mpr p.gap.le))
end
end GaussianComparison.Quant.FieldDiscs
