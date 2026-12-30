import GaussianComparison.Quant.ProfileGroup
import GaussianComparison.Quant.SpectralProfile

/-! The pooling implication for actual groups. The column losses may be
arbitrarily dependent. Only variation at positive rational shifts is used. -/
namespace GaussianComparison.Quant.PooledRisk
open Profile ProfileSpace ProfileGroup Pooling Consistency BlockData Filter Topology MeasureTheory
noncomputable section
variable {a h v : ℝ}

structure Batch (a h v : ℝ) where
  base : Data a h v
  r : ℕ
  [ne : NeZero r]
  w : Fin r → base.P → ℝ
  hw : ∀ i, avg (fun j => w i j ^ 2) = 1
  t : Fin r → ℝ
  ht : ∀ i, 0 ≤ t i
  hs : ∑ i, t i = 1

attribute [instance] Batch.ne
def pack (B : Batch a h v) := group B.base B.w B.hw B.t B.ht B.hs
def col (B : Batch a h v) := atom B.base B.w B.hw
def groups (B : Cloud (Batch a h v)) : Cloud (Group (fitting (a:=a) (h:=h) (v:=v)) ProfileGroup.all) :=
  ⟨B.size,B.w,B.pos,B.mass,fun i => pack (B.x i)⟩

def varL (z : ℝ) (B : Batch a h v) :=
  ∑ i, B.t i * (L B.base.l (B.w i) z - ∑ k, B.t k * L B.base.l (B.w k) z)^2

theorem shift_test (B : ℕ → Cloud (Batch a h v))
    (hv : ∀ q : ℚ, 0 < q → Tendsto (fun n => (B n).avg (varL (q:ℝ))) atTop (𝓝 0))
    (j : Fit) :
    Tendsto (fun n => (groups (B n)).avg fun g =>
      g.c.avg fun x => (fitting j x - fitting j g.b)^2) atTop (𝓝 0) := by
  have he (n : ℕ) : (groups (B n)).avg (fun g =>
      g.c.avg fun x => (fitting j x - fitting j g.b)^2) = (B n).avg (varL (shift j)) := by
    unfold Cloud.avg
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun z => (B n).w i * z) (variance _ _ _ _ _ _ j)
  simp_rw [he]
  by_cases hz : shift j = 0
  · have h0 (b : Batch a h v) : varL 0 b = 0 := by simp [varL,L,BlockData.avg]
    simp [hz,Cloud.avg,h0]
  rcases j with i|q|q
  · exact (hz rfl).elim
  · exact (hz rfl).elim
  have hp : 0 < |q| := abs_pos.mpr (fun hq => hz (by simp [shift,hq]))
  simpa [shift] using hv |q| hp

theorem predict (F : space a h v → ℝ)
    (ha : ∀ x y z : space a h v, (∀ i, z.val i = (x.val i+y.val i)/2) →
      (∀ i, x.val (idx i) = y.val (idx i)) → (F x+F y)/2 = F z)
    {Λ : Data a h v → Type*} [∀ A, MeasurableSpace (Λ A)] (ρ : ∀ A, Measure (Λ A))
    [∀ A, IsProbabilityMeasure (ρ A)] (X : ∀ A, Λ A → ℝ) (hx : ∀ A, Integrable (X A) (ρ A))
    (hc : ∀ (A : ℕ → Data a h v) (x : space a h v), Tendsto (dim ∘ A) atTop atTop →
      Tendsto (point ∘ A) atTop (𝓝 x) →
      Tendsto (fun n => risk (ρ (A n)) (X (A n)) (F x)) atTop (𝓝 0))
    (B : ℕ → Cloud (Batch a h v))
    (hv : ∀ q : ℚ, 0 < q → Tendsto (fun n => (B n).avg (varL (q:ℝ))) atTop (𝓝 0))
    (hd : ∀ N, ∀ᶠ n in atTop, ∀ i, N ≤ dim ((B n).x i).base)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)]
    (Y : ∀ n i, Fin ((B n).x i).r → Ω n → ℝ)
    (hy : ∀ n i j, Integrable (Y n i j) (ν n))
    (hr : ∀ n i j t, risk (ν n) (Y n i j) t =
      risk (ρ (col ((B n).x i) j)) (X (col ((B n).x i) j)) t) :
    Tendsto (fun n => risk (ν n) (Consistency.mix (B n) fun i =>
      Consistency.mix (pack ((B n).x i)).c (Y n i))
      ((B n).avg fun b => F (pack b).b)) atTop (𝓝 0) := by
  let : MetricSpace (space a h v) := TopologicalSpace.metrizableSpaceMetric _
  have hm := Consistency.model (F:=F) (dense a h v) repeatable ρ X hx hc
  have hl := Pooling.limit (score F (Consistency.continuous hm) ha) (groups ∘ B) (shift_test B hv)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := Consistency.uniform hm (half_pos he)
  filter_upwards [hd N,hl.eventually (gt_mem_nhds (half_pos he))] with n hn hg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg]
  swap
  · exact integral_nonneg fun _ => abs_nonneg _
  refine (grouped (groups (B n)) (Y n) (hy n) F (ε:=ε/2) ?_).trans_lt ?_
  · intro i j
    exact (hr n i j _).trans_le (hN (col ((B n).x i) j) (hn i)).le
  exact (add_lt_add_right hg _).trans_eq (add_halves ε)
end
end GaussianComparison.Quant.PooledRisk
