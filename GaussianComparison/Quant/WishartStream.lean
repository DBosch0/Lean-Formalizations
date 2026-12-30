import GaussianComparison.Quant.ClipLimit

namespace GaussianComparison.Quant.WishartStream
open MeasureTheory ProbabilityTheory Innovation ClipMoments GaussianComparison.Gauss
open ClipProcess ClipLimit ClipODE Set Filter Topology
noncomputable section
def pivot (d i : ℕ) := (gaussPi (d+i+1)).map Chi.stat
instance (d i : ℕ) : IsProbabilityMeasure (pivot d i) :=
  (Measure.isProbabilityMeasure_map_iff (by apply Measurable.aemeasurable; unfold Chi.stat; fun_prop)).mpr inferInstance

def pairs := Measure.infinitePi (fun _ : ℕ => law)
instance : IsProbabilityMeasure pairs := by unfold pairs; infer_instance
def stream (d : ℕ) : Measure Past := (Measure.infinitePi (pivot d)).prod pairs
instance (d) : IsProbabilityMeasure (stream d) := by unfold stream; infer_instance

def cut (j : ℕ) (u : ℕ → Pair) := fun i => if i < j then u i else 0
theorem cut_meas (j : ℕ) : Measurable (cut j) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i < j <;> simp [cut,hi] ; fun_prop

theorem independent (j : ℕ) :
    MeasurePreserving (fun u => (cut j u,u j)) pairs ((pairs.map (cut j)).prod law) := by
  have hi := iIndepFun_infinitePi (P:=fun _ : ℕ => law) (X:=fun _ => id)
    (fun _ => measurable_id)
  have hh := hi.indepFun_finset (Finset.range j) {j} (by simp) (fun i => measurable_pi_apply i)
  let F := fun (x : ↥(Finset.range j) → Pair) (i : ℕ) =>
    if h : i < j then x ⟨i,Finset.mem_range.mpr h⟩ else 0
  have hf : Measurable F := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i < j <;> simp [F,h] ; fun_prop
  have he : IndepFun (cut j) (fun u => u j) pairs := by
    have hm := hh.comp hf (measurable_pi_apply (⟨j,by simp⟩ : ↥({j} : Finset ℕ)))
    have eq : (F ∘ fun u : ℕ → Pair => fun i : ↥(Finset.range j) => id (u i)) = cut j := by
      ext u i <;> by_cases h : i < j <;> simp [F,h,cut]
    rw [eq] at hm
    exact hm
  refine ⟨(cut_meas j).prodMk (measurable_pi_apply j),?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (cut_meas j).aemeasurable
    (measurable_pi_apply j).aemeasurable).mp he]
  rw [show pairs.map (fun u => u j) = law from Measure.infinitePi_map_eval _ _]

theorem sample (d : ℕ → ℕ) : ClipField.Sample d (stream ∘ d) := by
  constructor
  · intro p j _
    let μ := Measure.infinitePi (pivot (d p))
    have hm : IsProbabilityMeasure (pairs.map (cut j)) :=
      (Measure.isProbabilityMeasure_map_iff (cut_meas j).aemeasurable).mpr inferInstance
    have he : (stream (d p)).map (before j) = μ.prod (pairs.map (cut j)) :=
      ((MeasurePreserving.id μ).prod (show MeasurePreserving (cut j) pairs
        (pairs.map (cut j)) from ⟨cut_meas j,rfl⟩)).map_eq
    simp only [Function.comp_apply,he]
    exact ((measurePreserving_prodAssoc μ (pairs.map (cut j)) law).symm.comp
      ((MeasurePreserving.id μ).prod (independent j))).map_eq
  intro p i
  refine ⟨by fun_prop,by apply Measurable.aemeasurable; unfold Chi.stat; fun_prop,?_⟩
  change ((Measure.infinitePi (pivot (d p))).prod pairs).map
    ((fun x : ℕ → ℝ => x i.val) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pi_apply _) measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul,Measure.infinitePi_map_eval]
  rfl

theorem wishart {rd : ℝ → ℝ} {B α : ℝ} (hr : Measurable rd) (hb : ∀ y, |rd y| ≤ B)
    (ha : 1 < α) {d : ℕ → ℕ} (hd : Tendsto (fun p => ((d p:ℝ)+p)/p) atTop (𝓝 α)) :
    ∃ r, solution rd α r ∧ (∀ q, solution rd α q → EqOn r q (Icc 0 1)) ∧
      ∀ ε > 0, Tendsto (fun p => (stream (d p)).real {x |
        (∃ t ∈ Icc (0:ℝ) 1, ε < |state rd ⌊p*t⌋₊ x/p - r t|) ∨
          ε < |total rd false (d p+p) p x / p - calibration rd α r|}) atTop (𝓝 0) :=
  convergence hr hb ha (sample d) hd
end
end GaussianComparison.Quant.WishartStream
