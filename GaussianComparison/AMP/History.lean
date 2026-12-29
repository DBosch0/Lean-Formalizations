import GaussianComparison.AMP.Stein

/-! Gaussian histories, with and without an independent initial coordinate. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open GaussianComparison.Limit GaussianComparison.Cascade
noncomputable section
namespace GaussianComparison.AMP

variable {K d : ℕ} {C : Sq K}

def split (x : Vec (K+1)) : ℝ × Vec K := (x 0, fun i => x i.succ)
def join (x : ℝ × Vec K) : Vec (K+1) := Fin.cons x.1 x.2

lemma mp_split : MeasurePreserving split (std (K+1)) ((gaussianReal 0 1).prod (std K)) := by
  convert measurePreserving_piFinSuccAbove (fun _ : Fin (K+1) => gaussianReal (0 : ℝ) 1) 0 using 1
  funext x
  apply Prod.ext rfl
  funext i
  change x i.succ = x (Fin.succAbove 0 i)
  simp

lemma mp_join : MeasurePreserving join ((gaussianReal 0 1).prod (std K)) (std (K+1)) := by
  have hm : Measurable (@join K) := measurable_pi_iff.2 fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [join] using (measurable_fst : Measurable (Prod.fst : ℝ × Vec K → ℝ))
    · simp only [join, Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, ?_⟩
  rw [← mp_split.map_eq, Measure.map_map hm mp_split.measurable]
  have e : (@join K) ∘ split = id := by
    funext x i; cases i using Fin.cases <;> simp [join, split]
  rw [e, Measure.map_id]

def histY (T : Factor C) := T.L.mulVecLin.toContinuousLinearMap

def histU (T : Factor C) : Vec (K+1) →L[ℝ] Vec (K+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => join (x 0, histY T (fun i => x i.succ))
    map_add' := by
      intro x y
      funext i; cases i using Fin.cases <;> simp only [join, Fin.cons_zero, Fin.cons_succ, Pi.add_apply]
      exact congrFun (map_add (histY T) (fun i => x i.succ) (fun i => y i.succ)) _
    map_smul' := by
      intro a x
      funext i; cases i using Fin.cases <;> simp only [join, Fin.cons_zero, Fin.cons_succ, RingHom.id_apply, Pi.smul_apply]
      exact congrFun (map_smul (histY T) a (fun i => x i.succ)) _ }

lemma histU_zero (T : Factor C) (x : Vec (K+1)) : histU T x 0 = x 0 := by simp [histU, join]
lemma histU_succ (T : Factor C) (x : Vec (K+1)) (i : Fin K) :
    histU T x i.succ = histY T (fun k => x k.succ) i := by simp [histU, join]

lemma mp_histY (T : Factor C) (hc : C.PosDef) :
    MeasurePreserving (histY T) (std K) (gaussCov C) :=
  ⟨(histY T).continuous.measurable, gaussCov_eq_map_of_mul_transpose hc.posSemidef T.L T.gram⟩

lemma mp_histU (T : Factor C) (hc : C.PosDef) :
    MeasurePreserving (histU T) (std (K+1)) (lawU C) := by
  have h := ((MeasurePreserving.id (gaussianReal 0 1)).prod (mp_histY T hc)).comp mp_split
  exact (show MeasurePreserving join _ (lawU C) from ⟨mp_join.measurable, rfl⟩).comp h

lemma ontoY (T : Factor C) : Function.Surjective (histY T) := by
  intro y
  refine ⟨T.L⁻¹ *ᵥ y, ?_⟩
  change T.L *ᵥ T.L⁻¹ *ᵥ y = y
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ T.unit, one_mulVec]

lemma ontoU (T : Factor C) : Function.Surjective (histU T) := by
  intro y
  obtain ⟨x,hx⟩ := ontoY T (fun i => y i.succ)
  refine ⟨join (y 0,x), ?_⟩
  funext i; cases i using Fin.cases <;> simp [histU_zero, histU_succ, join, hx]

def historyMap (j : ℕ) (D : Vec d →L[ℝ] Vec d) : Vec d →L[ℝ] Vec (j+1) :=
  ContinuousLinearMap.pi fun i => if h : i.val < d then
    (ContinuousLinearMap.proj (⟨i.val,h⟩ : Fin d)).comp D else 0

lemma prefix_eq (j : ℕ) (D : Vec d →L[ℝ] Vec d) (x : Vec d) : historyMap j D x = Cascade.rs j (D x) := by
  funext i; by_cases h : i.val < d <;> simp [historyMap, Cascade.rs, h]

def coeff (K : ℕ) (b : ℕ → ℕ → ℝ) : Sq K :=
  Matrix.of fun j i => if i ≤ j then b j i else 0

theorem prefix_stein (D : Vec d →L[ℝ] Vec d) (hD : Function.Surjective D)
    {μ : Measure (Vec d)} (hm : MeasurePreserving D (std d) μ)
    (j : Fin d) {F : Vec (j.val+1) → ℝ} {c} (hf : LipschitzWith c F)
    (b : ℕ → ℝ) (a : ℝ)
    (hb : ∀ i : Fin (j.val+1), b i = a * ∫ x, fderiv ℝ F (Cascade.rs j x) (Pi.single i 1) ∂μ)
    (k : Fin d) :
    a * (∫ x, x k * F (historyMap j D x) ∂std d) =
      ∑ i : Fin d, (if i ≤ j then b i else 0) * D (Pi.single k 1) i := by
  have hs : Function.Surjective (historyMap j D) := by
    intro x
    obtain ⟨y,hy⟩ := hD (fun i => if h : i.val < j.val+1 then x ⟨_,h⟩ else 0)
    refine ⟨y, ?_⟩
    rw [prefix_eq, hy]; funext i
    simp [Cascade.rs, show i.val < d by omega]; omega
  obtain ⟨B,hB⟩ := LinearMap.exists_rightInverse_of_surjective (historyMap j D).toLinearMap
    (LinearMap.range_eq_top.mpr hs)
  rw [stein hf _ B.toContinuousLinearMap (fun x => DFunLike.congr_fun hB x), Finset.mul_sum]
  simp only [ite_mul, zero_mul, ← sum_filter]
  refine sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin d)) (by intro i _; exact mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ i.isLt⟩)
    (by intro i _ k _ e; exact Fin.ext (congrArg (@Fin.val d) e)) ?_ ?_
  · intro i hi
    simp at hi
    exact ⟨⟨i.val, by omega⟩, mem_univ _, rfl⟩
  intro i _
  have hrs : Measurable (Cascade.rs (d := d) j) := by
    have e : Cascade.rs (d := d) j = historyMap j (ContinuousLinearMap.id ℝ _) := by
      funext x; exact (prefix_eq j (ContinuousLinearMap.id ℝ (Vec d)) x).symm
    rw [e]; exact (historyMap _ _).continuous.measurable
  simp only [hb i, ← hm.map_eq, prefix_eq]
  rw [integral_map hm.measurable.aemeasurable (show AEStronglyMeasurable (fun x => fderiv ℝ F (Cascade.rs j x) (Pi.single i 1)) ((std d).map D) from ((measurable_fderiv_apply_const ℝ F (Pi.single i 1)).comp hrs).aestronglyMeasurable)]
  simp only [Cascade.rs, dite_eq_left (show i.val < d by omega)]
  ring

def lag (K : ℕ) (b : ℕ → ℕ → ℝ) : Sq K :=
  Matrix.of fun j i => if i < j then b j (i.val+1) else 0

lemma steinY (T : Factor C) (hc : C.PosDef) (j : Fin K)
    {G : Vec (j.val+1) → ℝ} {c} (hg : LipschitzWith c G)
    (b : ℕ → ℕ → ℝ) (a : ℝ)
    (hb : ∀ i : Fin (j.val+1), b j i = a * ∫ x, fderiv ℝ G (Cascade.rs j x) (Pi.single i 1) ∂gaussCov C)
    (k : Fin K) :
    a * (∫ x, G (historyMap j (histY T) x) * x k ∂std K) =
      (coeff K b * T.L) j k := by
  simp_rw [mul_comm (G _)]
  rw [prefix_stein _ (ontoY T) (mp_histY T hc) j hg _ a hb, Matrix.mul_apply]
  change (∑ i, _ * (T.L *ᵥ Pi.single k 1) i) = _
  rw [mulVec_single_one]; rfl

lemma steinU (T : Factor C) (hc : C.PosDef) (j : Fin K)
    {G : Vec (j.val+1) → ℝ} {c} (hg : LipschitzWith c G)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ i : Fin (j.val+1), b j i = ∫ x, fderiv ℝ G (Cascade.rs j x) (Pi.single i 1) ∂lawU C)
    (k : Fin K) :
    (∫ x, G (historyMap j (histU T) x) * x k.succ ∂std (K+1)) =
      (lag K b * T.L) j k := by
  simp_rw [mul_comm (G _)]
  have he := prefix_stein _ (ontoU T) (mp_histU T hc) j.castSucc hg (b j) 1
    (fun i => (hb i).trans (one_mul _).symm) k.succ
  rw [one_mul, Fin.sum_univ_succ, histU_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm, mul_zero, zero_add] at he
  refine he.trans ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [histU_succ]
  have e : (fun r : Fin K => (Pi.single k.succ (1 : ℝ) : Vec (K+1)) r.succ) = Pi.single k 1 := by
    funext r; simp [Pi.single_apply]
  rw [e, show histY T (Pi.single k 1) = T.L.col k from mulVec_single_one T.L k]
  have h : i.succ ≤ j.castSucc ↔ i < j := by change i.val + 1 ≤ j.val ↔ i.val < j.val; omega
  simp [lag, h, Matrix.col]

end GaussianComparison.AMP
