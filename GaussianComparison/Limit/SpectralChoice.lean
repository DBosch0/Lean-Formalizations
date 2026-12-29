import GaussianComparison.Limit.SpectralI
import GaussianComparison.Limit.Haar

/-! Borel selection of orthogonal frames. No simplicity of the singular spectrum is required. -/
noncomputable section

open MeasureTheory Topology Filter TopologicalSpace Matrix Set Real
namespace GaussianComparison.Limit

private theorem compactSelector {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] (s : Set (X × Y)) (hc : IsClosed s)
    (ht : ∀ x, ∃ y, (x,y) ∈ s) : ∃ f : X → Y, Measurable f ∧ ∀ x, (x,f x) ∈ s := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨d,hd⟩ := exists_dense_seq Y
  let r (n : ℕ) := (1/2:ℝ)^n
  let good (n : ℕ) (x : X) (z : Y) := ∃ y, (x,y) ∈ s ∧ dist y z ≤ r n
  have hm (n : ℕ) (z : Y) : MeasurableSet {x | good n x z} := by
    have he : {x | good n x z} = Prod.fst '' (s ∩ {p : X × Y | dist p.2 z ≤ r n}) := by
      ext x
      exact ⟨fun ⟨y,h⟩ => ⟨(x,y),h,rfl⟩,fun ⟨⟨a,y⟩,h,e⟩ => by
        change a = x at e
        subst a
        exact ⟨y,h⟩⟩
    rw [he]
    exact (isClosedMap_fst_of_compactSpace _ (hc.inter (isClosed_le
      (continuous_snd.dist continuous_const) continuous_const))).measurableSet
  let F (n : ℕ) := {f : X → Y // Measurable f ∧ ∀ x, good n x (f x)}
  have init : Nonempty (F 0) := by
    have he (x : X) : ∃ i, good 0 x (d i) := by
      obtain ⟨y,hy⟩ := ht x
      obtain ⟨i,hi⟩ := hd.exists_dist_lt y (show 0 < r 0 by unfold r; positivity)
      exact ⟨i,y,hy,hi.le⟩
    exact ⟨⟨fun x => d (Nat.find (he x)), (measurable_of_countable d).comp
      (measurable_find he (fun i => hm 0 (d i))), fun x => Nat.find_spec (he x)⟩⟩
  have step (n : ℕ) (f : F n) : ∃ g : F (n+1), ∀ x, dist (f.val x) (g.val x) ≤ 2 * r n := by
    let P (x : X) (i : ℕ) := good (n+1) x (d i) ∧ dist (f.val x) (d i) ≤ 2 * r n
    have he (x : X) : ∃ i, P x i := by
      obtain ⟨y,hy,h⟩ := f.property.2 x
      obtain ⟨i,hi⟩ := hd.exists_dist_lt y (show 0 < r (n+1) by unfold r; positivity)
      refine ⟨i,⟨y,hy,hi.le⟩,(dist_triangle _ y _).trans ?_⟩
      rw [dist_comm] at h
      unfold r at *
      rw [pow_succ] at hi
      linarith [dist_nonneg (x := y) (y := d i)]
    have hme (i : ℕ) : MeasurableSet {x | P x i} :=
      (hm _ _).inter (measurableSet_le (f.property.1.dist measurable_const) measurable_const)
    exact ⟨⟨fun x => d (Nat.find (he x)), (measurable_of_countable d).comp
      (measurable_find he hme), fun x => (Nat.find_spec (he x)).1⟩,fun x => (Nat.find_spec (he x)).2⟩
  let f : ∀ n, F n := Nat.rec init.some (fun n g => (step n g).choose)
  have lim (x : X) : ∃ y, Tendsto (fun n => (f n).val x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
      fun n => (step n (f n)).choose_spec x)
  choose g hg using lim
  refine ⟨g,measurable_of_tendsto_metrizable (fun n => (f n).property.1)
    (tendsto_pi_nhds.2 hg),fun x => ?_⟩
  choose y hy hy' using fun n => (f n).property.2 x
  have ht' : Tendsto y atTop (𝓝 (g x)) := (hg x).congr_dist (by
    simp_rw [dist_comm]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (fun _ => dist_nonneg) hy')
  exact hc.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds ht') (.of_forall hy)


variable {n p : ℕ}
open GaussianComparison.Static (Mat)
private abbrev Frames (n p : ℕ) := ↥(orthogonalGroup (Fin n) ℝ : Set (Mat n n)) × ↥(orthogonalGroup (Fin p) ℝ : Set (Mat p p))

/-- A rectangular nonnegative diagonal matrix, including either aspect ratio. -/
def SingularDiagonal (D : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ i j, 0 ≤ D i j ∧ (i.val ≠ j.val → D i j = 0)

private lemma tall (h : p ≤ n) (X : Mat n p) :
    ∃ (U : Mat n n) (V : Mat p p), U * Uᵀ = 1 ∧ V * Vᵀ = 1 ∧
      SingularDiagonal (Uᵀ * X * V) := by
  let e : Fin n ≃ Fin p ⊕ Fin (n-p) :=
    (finCongr (show n = p + (n-p) by omega)).trans finSumFinEquiv.symm
  obtain ⟨U,V,hU,hU',hV,hV',he⟩ := Ridge.exists_svd e X
  refine ⟨U,V,hU',hV',?_⟩
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    Matrix.mul_assoc, hV, Matrix.mul_one]
  intro i j
  have hh : (e.symm (Sum.inl j)).val = j.val := by simp [e]
  simp only [Ridge.Sg]
  split
  · next hi => exact ⟨sqrt_nonneg _,fun hn => (hn ((congrArg Fin.val hi).trans hh)).elim⟩
  · simp

private def middle (X : Mat n p) (w : Frames n p) : Mat n p :=
  w.1.valᵀ * X * w.2.val

private lemma middle_exists (X : Mat n p) : ∃ w, SingularDiagonal (middle X w) := by
  rcases le_total p n with h|h
  · obtain ⟨U,V,hu,hv,hd⟩ := tall h X
    exact ⟨(⟨U,(mem_orthogonalGroup_iff _ _).2 hu⟩,⟨V,(mem_orthogonalGroup_iff _ _).2 hv⟩),hd⟩
  obtain ⟨V,U,hv,hu,hd⟩ := tall h Xᵀ
  refine ⟨(⟨U,(mem_orthogonalGroup_iff _ _).2 hu⟩,⟨V,(mem_orthogonalGroup_iff _ _).2 hv⟩),?_⟩
  have he : Vᵀ * Xᵀ * U = (Uᵀ * X * V)ᵀ := by simp [Matrix.mul_assoc]
  rw [he] at hd
  exact fun i j => ⟨(hd j i).1,fun h => (hd j i).2 (Ne.symm h)⟩

private lemma middle_cont : Continuous (fun z : Mat n p × Frames n p => middle z.1 z.2) :=
  ((continuous_snd.fst.subtypeVal.matrix_transpose).matrix_mul continuous_fst).matrix_mul
    continuous_snd.snd.subtypeVal
private lemma selectFrames (n p : ℕ) :
    ∃ w : Mat n p → Frames n p, Measurable w ∧ ∀ X, SingularDiagonal (middle X (w X)) := by
  let s := {z : Mat n p × Frames n p | SingularDiagonal (middle z.1 z.2)}
  have hc : IsClosed s := by
    unfold s SingularDiagonal
    simp only [ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    have he : Continuous (fun z : Mat n p × Frames n p => middle z.1 z.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp middle_cont)
    by_cases h : i.val = j.val
    · simp only [h,ne_eq,not_true_eq_false,false_implies,and_true]
      exact isClosed_le continuous_const he
    · simp only [ne_eq, h,not_false_eq_true,true_implies]
      exact (isClosed_le continuous_const he).inter (isClosed_eq he continuous_const)
  have mn : MetrizableSpace (Mat n n) := inferInstanceAs (MetrizableSpace (Fin n → Fin n → ℝ))
  have mp : MetrizableSpace (Mat p p) := inferInstanceAs (MetrizableSpace (Fin p → Fin p → ℝ))
  have cn : CompactSpace ↥(orthogonalGroup (Fin n) ℝ : Set (Mat n n)) := compactSpace_orthogonalGroup
  have cp : CompactSpace ↥(orthogonalGroup (Fin p) ℝ : Set (Mat p p)) := compactSpace_orthogonalGroup
  exact compactSelector s hc middle_exists

private lemma reassemble (X : Mat n p) (U : Mat n n) (V : Mat p p)
    (hu : U ∈ orthogonalGroup (Fin n) ℝ) (hv : V ∈ orthogonalGroup (Fin p) ℝ) :
    X = U * (Uᵀ * X * V) * Vᵀ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,(mem_orthogonalGroup_iff _ _).1 hu,
    Matrix.one_mul, Matrix.mul_assoc,(mem_orthogonalGroup_iff _ _).1 hv,Matrix.mul_one]


private lemma frameMeas {w : Mat n p → Frames n p} (hw : Measurable w) :
    Measurable (fun X => (w X).1.val) ∧ Measurable (fun X => middle X (w X)) ∧
    Measurable (fun X => (w X).2.val) := by
  have h1 : Measurable (fun X => (w X).1.val) := measurable_subtypeVal.comp hw.fst
  have h2 : Measurable (fun X => (w X).2.val) := measurable_subtypeVal.comp hw.snd
  have h3 : Measurable (fun X : Mat n p => (w X).1.valᵀ * X) :=
    measurable_mul_pair.comp ((measurable_transpose_mat.comp h1).prodMk measurable_id)
  exact ⟨h1, measurable_mul_pair.comp (h3.prodMk h2), h2⟩

private lemma frameProp (X : Mat n p) (w : Frames n p) (h : SingularDiagonal (middle X w)) :
    w.1.val ∈ orthogonalGroup (Fin n) ℝ ∧ w.2.val ∈ orthogonalGroup (Fin p) ℝ ∧
    SingularDiagonal (middle X w) ∧ X = w.1.val * middle X w * w.2.valᵀ :=
  ⟨w.1.property,w.2.property,h,reassemble X _ _ w.1.property w.2.property⟩

/-- A Borel SVD, with no restriction on dimension order or multiplicities. -/
theorem measurable_svd (n p : ℕ) :
    ∃ (U : Mat n p → Mat n n) (D : Mat n p → Mat n p) (V : Mat n p → Mat p p),
      Measurable U ∧ Measurable D ∧ Measurable V ∧
      ∀ X, U X ∈ orthogonalGroup (Fin n) ℝ ∧ V X ∈ orthogonalGroup (Fin p) ℝ ∧
        SingularDiagonal (D X) ∧ X = U X * D X * (V X)ᵀ := by
  obtain ⟨w,hw,h⟩ := selectFrames n p
  obtain ⟨hu,hd,hv⟩ := frameMeas hw
  exact ⟨_,_,_,hu,hd,hv,fun X => frameProp X (w X) (h X)⟩

end GaussianComparison.Limit
