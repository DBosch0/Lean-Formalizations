import GaussianComparison.AMP.BothFields
import GaussianComparison.AMP.Stability
import GaussianComparison.Attention.AchTools

/-! Adapted Gram–Schmidt directions and the joint law of matrix and seed. -/
open MeasureTheory ProbabilityTheory Matrix Finset Real
open GaussianComparison.Attention.Explore GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.AMP
variable {K n p d : ℕ} {C D : Sq K}

abbrev Space (K n p : ℕ) := Vec p × Aux (Fin p) (Fin n) K
abbrev law (K n p : ℕ) := (std p).prod (auxLaw (Fin p) (Fin n) K)
def scale (p : ℕ) := (√(p : ℝ))⁻¹
def zY (h : Fin K → Vec n) (r : Fin n) : Vec K := fun j => h j r
def zU (t : Vec p) (g : Fin K → Vec p) (r : Fin p) : Vec (K+1) :=
  join (t r, fun j => g j r)

lemma lawY : MeasurePreserving (fun x : Space K n p => zY x.2.1) (law K n p)
    (Measure.pi fun _ : Fin n => std K) :=
  mp_transp.comp (measurePreserving_fst.comp measurePreserving_snd)

lemma lawZ : MeasurePreserving (fun x : Space K n p => zU x.1 x.2.2.1) (law K n p)
    (Measure.pi fun _ : Fin p => std (K+1)) := by
  have h : MeasurePreserving (fun x : Space K n p => (x.1,x.2.2.1)) (law K n p)
      ((std p).prod (Measure.pi fun _ : Fin K => std p)) :=
    (MeasurePreserving.id _).prod (measurePreserving_fst.comp measurePreserving_snd)
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (K+1) => std p) 0).symm
  convert mp_transp.comp (h1.comp h) using 1
  funext x r i
  cases i using Fin.cases <;> simp [zU,join,MeasurableEquiv.piFinSuccAbove]

def mv (s : ℝ) (F : Rule) (L : Vec d →L[ℝ] Vec d) (z : Fin n → Vec d) (j : Fin K) : Vec n :=
  s • fun r => message F L j (z r)

def dir (s : ℝ) (T : Factor C) (F : Rule) (L : Vec d →L[ℝ] Vec d) (z : Fin n → Vec d) :=
  gs (act T.L⁻¹ (mv s F L z))

private lemma dir_meas {Ω : Type} [MeasurableSpace Ω] (s : ℝ) (T : Factor C) (F : Rule)
    (hf : ∀ i, ∃ c, LipschitzWith c (F i)) (L : Vec d →L[ℝ] Vec d)
    {z : Ω → Fin n → Vec d} (hz : Measurable z) (j : Fin K) :
    Measurable fun x => dir s T F L (z x) j := by
  refine measurable_gs (a := fun x => act T.L⁻¹ (mv s F L (z x))) ?_ _ j rfl
  refine measurable_pi_iff.mpr fun i => Finset.measurable_fun_sum _ fun k _ => ?_
  exact (measurable_const (a := T.L⁻¹ i k)).smul ((measurable_const (a := s)).smul (measurable_pi_iff.mpr fun r =>
    (message_lip hf L k).choose_spec.continuous.measurable.comp ((measurable_pi_apply r).comp hz)))

private lemma dir_eq (s : ℝ) (T : Factor C) (F : Rule) (L : Vec d →L[ℝ] Vec d)
    {z w : Fin n → Vec d} (j : Fin K)
    (h : ∀ r (i : Fin d), i.val ≤ j.val → L (z r) i = L (w r) i) :
    dir s T F L z j = dir s T F L w j := by
  refine gs_congr _ _ _ j rfl fun i hi => sum_congr rfl fun k _ => ?_
  rcases lt_or_ge i k with e|e
  · rw [T.inv_lower i k e,zero_smul,zero_smul]
  have he : mv s F L z k = mv s F L w k := by
    funext r
    have hh : historyMap k L (z r) = historyMap k L (w r) := by
      rw [prefix_eq,prefix_eq]; funext t
      unfold Cascade.rs; split
      · exact h r _ (by simp; omega)
      · rfl
    simp [mv,message,hh]
  rw [he]

private lemma hist_eq (T : Factor C) (x y : Vec K) (i : Fin K)
    (h : ∀ j ≤ i, x j = y j) : histY T x i = histY T y i := by
  change T.L i ⬝ᵥ x = T.L i ⬝ᵥ y
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_ge i j with e|e
  · rw [T.lower i j e,zero_mul,zero_mul]
  rw [h j e]

lemma mp_scaled : MeasurePreserving (scaled (ι := Fin p) (κ := Fin n) (scale p))
    (gaussV 1) (Xlaw n p) := by
  have h := mp_relabel (Equiv.prodComm (Fin n) (Fin p))
  refine (show MeasurePreserving (fun x => scale p • Static.Xof x) (gaussV 1) (Xlaw n p) from ⟨?_,rfl⟩).comp h
  have hm : Measurable (Static.Xof : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j)
  exact hm.const_smul (scale p)

theorem coupling (n p : ℕ) (T : Factor C) (U : Factor D) (F G : Rule)
    (hf : ∀ i, ∃ c, LipschitzWith c (F i)) (hg : ∀ i, ∃ c, LipschitzWith c (G i)) :
    ∃ B : Space K n p → Fin p × Fin n → ℝ,
      MeasurePreserving (fun x => (scaled (scale p) (B x), x.1)) (law K n p) ((Xlaw n p).prod (std p)) ∧
      ∀ x j, Explored (B x) (dir (scale p) T F (histU U) (zU x.1 x.2.2.1)) x.2.2.1
        (dir (scale p) U G (histY T) (zY x.2.1)) x.2.1 j := by
  let w := fun (t : Vec p) (j : Fin K) g => dir (scale p) T F (histU U) (zU t g) j
  let v := fun (_ : Vec p) (j : Fin K) (h : Fin K → Vec n) => dir (scale p) U G (histY T) (zY h) j
  have hw : ∀ j, Measurable fun q : Vec p × (Fin K → Vec p) => w q.1 j q.2 :=
    fun j => dir_meas _ _ _ hf _ (z := fun q : Vec p × (Fin K → Vec p) => zU q.1 q.2)
      (measurable_pi_iff.mpr fun r => mp_join.measurable.comp (by fun_prop)) j
  have hv : ∀ j, Measurable fun q : Vec p × (Fin K → Vec n) => v q.1 j q.2 :=
    fun j => dir_meas _ _ _ hg _ (z := fun q : Vec p × (Fin K → Vec n) => zY q.2)
      (by unfold zY; fun_prop) j
  have hc (t) : Causal K (w t) (v t) := by
    refine ⟨fun _ _ => gs_self _ _, fun _ _ => gs_self _ _, fun _ _ _ e => gs_orth _ e,
      fun _ _ _ e => gs_orth _ e, ?_, ?_⟩
    · intro j g g' h
      refine dir_eq _ _ _ _ j fun r i hi => ?_
      cases i using Fin.cases with
      | zero => simp [histU_zero,zU,join]
      | succ i =>
        rw [histU_succ,histU_succ]
        refine hist_eq U _ _ _ fun k hk => ?_
        change i.val + 1 ≤ j.val at hi
        simp [zU,join,h k (by omega)]
    · intro j g g' h
      refine dir_eq _ _ _ _ j fun r i hi => hist_eq T _ _ _ fun k hk => ?_
      simp [zY,h k (hk.trans hi)]
  obtain ⟨B,hB,hm,he⟩ := exploreBoth K _ w v hw hv hc
  refine ⟨Function.uncurry B, ?_, fun x => he x.1 x.2⟩
  have hp := (MeasurePreserving.id (std p)).skew_product hB (ae_of_all _ fun t => (hm t).map_eq)
  exact (mp_scaled.prod (MeasurePreserving.id _)).comp (Measure.measurePreserving_swap.comp hp)

end GaussianComparison.AMP
