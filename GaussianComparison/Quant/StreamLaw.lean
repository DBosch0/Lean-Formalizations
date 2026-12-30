import GaussianComparison.Quant.WishartStream
import GaussianComparison.Quant.Suffix
import GaussianComparison.Cascade.TreeGG

namespace GaussianComparison.Quant.StreamLaw
open MeasureTheory ProbabilityTheory Innovation WishartStream GaussianComparison.Cascade
noncomputable section

theorem exchange {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun x : A × B × C => (x.2.1,x.1,x.2.2)) (μ.prod (ν.prod ρ))
      (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc ν μ ρ).comp
    (((show MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) from
      ⟨measurable_swap,Measure.prod_swap⟩).prod (MeasurePreserving.id ρ)).comp
        (measurePreserving_prodAssoc μ ν ρ).symm)

abbrev normal := gaussianReal 0 1
abbrev weights := Measure.infinitePi (fun _ : ℕ => normal)
abbrev noise (d : ℕ) := Measure.infinitePi fun i => (pivot d i).prod normal

def merge (x : (ℕ → ℝ) × (ℕ → Pair)) : Past :=
  (fun i => (x.2 i).1,fun i => (x.1 i,(x.2 i).2))

theorem merged (d : ℕ) : MeasurePreserving merge (weights.prod (noise d)) (stream d) := by
  let f := fun x : ℝ × Pair => (x.2.1,x.1,x.2.2)
  have h : MeasurePreserving (fun x : ℕ → ℝ × Pair => fun i => f (x i))
      (Measure.infinitePi fun i => normal.prod ((pivot d i).prod normal))
      (Measure.infinitePi fun i => (pivot d i).prod ClipMoments.law) := by
    refine ⟨by unfold f; fun_prop,?_⟩
    rw [Measure.infinitePi_map_pi (fun i => normal.prod ((pivot d i).prod normal)) (f:=fun _ => f) (fun _ => by unfold f; fun_prop)]
    exact congrArg Measure.infinitePi (funext fun i => (exchange normal (pivot d i) normal).map_eq)
  have hh := h.comp (infinitePi_zip (fun _ => normal) (fun i => (pivot d i).prod normal))
  let g := fun u : ℕ → ℝ × Pair => (fun i => (u i).1,fun i => (u i).2)
  have hg : Measurable g := by unfold g; fun_prop
  have hz := infinitePi_zip (pivot d) (fun _ => ClipMoments.law)
  have hl : MeasurePreserving g (Measure.infinitePi fun i => (pivot d i).prod ClipMoments.law)
      (stream d) := by
    refine ⟨hg,?_⟩
    rw [← hz.map_eq,Measure.map_map hg hz.measurable]
    exact Measure.map_id
  exact hl.comp hh

theorem split (d j : ℕ) :
    MeasurePreserving (fun x => (cut j x,x j)) (noise d)
      (((noise d).map (cut j)).prod ((pivot d j).prod normal)) := by
  have hi := iIndepFun_infinitePi (P:=fun i => (pivot d i).prod normal) (X:=fun _ => id)
    (fun _ => measurable_id)
  have hh := hi.indepFun_finset (Finset.range j) {j} (by simp) (fun i => measurable_pi_apply i)
  let F := fun (x : ↥(Finset.range j) → Pair) (i : ℕ) =>
    if h : i < j then x ⟨i,Finset.mem_range.mpr h⟩ else 0
  have hf : Measurable F := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i < j <;> simp [F,h]
    fun_prop
  have he : IndepFun (cut j) (fun u => u j) (noise d) := by
    have hm := hh.comp hf (measurable_pi_apply (⟨j,by simp⟩ : ↥({j} : Finset ℕ)))
    have eq : (F ∘ fun u : ℕ → Pair => fun i : ↥(Finset.range j) => id (u i)) = cut j := by
      ext u i <;> by_cases h : i < j <;> simp [F,h,cut]
    rw [eq] at hm
    exact hm
  refine ⟨(cut_meas j).prodMk (measurable_pi_apply j),?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (cut_meas j).aemeasurable
    (measurable_pi_apply j).aemeasurable).mp he,Measure.infinitePi_map_eval]

end
end GaussianComparison.Quant.StreamLaw
