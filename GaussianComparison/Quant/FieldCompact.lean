import GaussianComparison.Quant.FeatureRegular
import GaussianComparison.Quant.LocalCompact

namespace GaussianComparison.Quant.FieldCompact
open ShiftFeature FeatureLimit FeatureState FeatureRegular FieldDiscs
open Filter Metric Set Topology
noncomputable section
variable {a A : ℝ}
abbrev Pair := ℝ × ℝ
def atPair (X : Values) (j : Tag) (x : Pair) := X j |x.1| |x.2|
def arg (a x : ℝ) := feature a (↑|x|)

theorem cont (ha : 0 < a) : Continuous (arg a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (ShiftFeature.analytic ha (realRegion ha ⟨|x|,mem_Ici.mpr (abs_nonneg x),rfl⟩)).continuousAt.comp
    (f:=fun y : ℝ => (↑|y| : ℂ)) ((Complex.continuous_ofReal.comp continuous_abs).continuousAt)

theorem near (ha : 0 < a) (x : Pair) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ X : Values, Represents a A X → ∀ j, ∀ y ∈ ball x δ,
      dist (atPair X j y) (atPair X j x) < ε := by
  let b := arg a
  let D := fun y : Pair => A*‖b y.1 - b x.1‖*‖b y.2‖ + A*‖b x.1‖*‖b y.2 - b x.2‖
  have hc : Continuous b := cont ha
  have h : Continuous D := by unfold D; fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    ((h.continuousAt (x:=x)).preimage_mem_nhds (gt_mem_nhds (show D x < ε by simpa [D] using he)))
  refine ⟨δ,hδ,fun X hx j y hy => ?_⟩
  obtain ⟨L,hL,hv⟩ := hx j
  have h1 (u : Pair) : (atPair X j u : ℂ) = L (b u.1) (b u.2) :=
    (hv _ (abs_nonneg _) _ (abs_nonneg _)).symm
  rw [dist_eq_norm_sub,← Complex.norm_real,Complex.ofReal_sub,h1,h1]
  have h2 : D y < ε := hd hy
  refine lt_of_le_of_lt ?_ h2
  have h3 := add_le_add (hL (b y.1-b x.1) (b y.2)) (hL (b x.1) (b y.2-b x.2))
  refine le_trans ?_ h3
  rw [map_sub,LinearMap.sub_apply,map_sub]
  simpa only [dist_eq_norm_sub] using dist_triangle (L (b y.1) (b y.2)) (L (b x.1) (b y.2)) (L (b x.1) (b x.2))

variable {T : Type*} [MetricSpace T] [TopologicalSpace.SeparableSpace T] [Nonempty T]
    {X : ℕ → T → Values}

def test (q : ℚ × ℚ) : Pair := (q.1,q.2)

def Controlled (X : ℕ → T → Values) :=
  ∀ j q, ∃ (C : ℝ) (D : ℕ → T → ℝ), 0 < C ∧
    (∀ n u v, dist (D n u) (D n v) ≤ C*dist u v) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u, dist (atPair (X n u) j (test q)) (D n u) ≤ ε

def seqField (X : T → Values) (j : Tag) (x : T × Pair) := atPair (X x.1) j x.2

theorem extract (ha : 0 < a)
    (h : ∀ n u, Represents a A (X n u)) (hp : ∀ n u, Proper (X n u)) (hc : Controlled X) :
    ∃ (φ : ℕ → ℕ) (Y : T → Values), StrictMono φ ∧
      (∀ u, Represents a A (Y u) ∧ Proper (Y u)) ∧
      ∀ j, Continuous (fun v : T × Pair => Y v.1 j v.2.1 v.2.2) ∧
        ∀ K, IsCompact K → TendstoUniformlyOn (fun n => seqField (X (φ n)) j)
          (fun v => Y v.1 j v.2.1 v.2.2) atTop K := by
  have hd : DenseRange test := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  let t := TopologicalSpace.denseSeq T
  have ht : DenseRange t := TopologicalSpace.denseRange_denseSeq T
  have hn : LocalCompact.Near (fun n => seqField (X n))
      (fun p : ℕ × ℚ × ℚ => (t p.1,test p.2)) := by
    refine LocalCompact.samples hd ht ?_ ?_
    · intro j x ε he
      obtain ⟨δ,hδ,hh⟩ := near (A:=A) ha x ε he
      exact ⟨δ,hδ,fun n w => hh _ (h n w) j⟩
    intro j i
    obtain ⟨C,D,hC,hl,he⟩ := hc j i
    exact LocalCompact.modulus hC hl he
  have : Countable Tag := by
    let c : Tag → ℕ := fun j => match j with
      | .R => 0 | .J => 1 | .L => 2 | .B => 3 | .K => 4
    exact Function.Injective.countable (f:=c) (by intro i j; cases i <;> cases j <;> simp [c])
  obtain ⟨φ,g,hφ,hg⟩ := LocalCompact.extract hn (by
    intro j i
    let b := test i.2
    refine ⟨A*‖arg a b.1‖*‖arg a b.2‖,fun n => ?_⟩
    obtain ⟨L,hL,he⟩ := h n (t i.1) j
    change abs (X n (t i.1) j |b.1| |b.2|) ≤ _
    rw [← Real.norm_eq_abs,← Complex.norm_real,← he _ (abs_nonneg _) _ (abs_nonneg _)]
    exact hL _ _)
  refine ⟨φ,fun u j z y => g j (u,z,y),hφ,fun u => ?_,hg⟩
  refine FeatureState.limit (fun n => h (φ n) u) (fun n => hp (φ n) u) ?_
  intro j z hz y hy
  have hu := ((hg j).2 {(u,z,y)} isCompact_singleton).tendsto_at (mem_singleton (u,z,y))
  simpa only [seqField,atPair,abs_of_nonneg hz,abs_of_nonneg hy] using hu
end
end GaussianComparison.Quant.FieldCompact
