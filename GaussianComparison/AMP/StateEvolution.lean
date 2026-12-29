import GaussianComparison.AMP.Samples
import GaussianComparison.AMP.Normalized
import GaussianComparison.AMP.RowLimit

/-! State evolution for finite memory AMP with rectangular Gaussian data. -/
open MeasureTheory Matrix Finset
open GaussianComparison.AMP GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.Cascade

set_option maxHeartbeats 460000 in
/-- State evolution under the original assumptions of the hypercube argument. -/
theorem ampSEFact : AmpSEFact := by
  intro Ω _ P α n p X u0 arr K F G hf hg CY CU hY hU cy cu b c hb hc y u f g hi hy hu
  have := arr.prob
  obtain ⟨T⟩ := factor_exists hY
  obtain ⟨U⟩ := factor_exists hU
  choose B hm he using fun i => coupling (n i) (p i) T U F G hf hg
  let A := fun i => Space K (n i) (p i)
  let μ := fun i => law K (n i) (p i)
  let s := fun (t : Σ i, A i) => scale (p t.1)
  let Z : ∀ i, A i → Input (n i) (p i) := fun i w => (scaled (scale (p i)) (B i w),w.1)
  let M := fun (t : Σ i, A i) => (Z t.1 t.2).1
  let Q := fun (t : Σ i, A i) => run F G b c (Z t.1 t.2) K
  let Y := fun (t : Σ i, A i) => ideal (histY T) (zY t.2.2.1)
  let V := fun (t : Σ i, A i) => ideal (histU U) (zU t.2.1 t.2.2.2.1)
  have hop : BoundedOp (complete μ) M := op_complete arr.hα arr.sizes arr.mono
    (M := fun i w => (Z i w).1) (fun i => measurePreserving_fst.comp (hm i))
  have sy := sampleY (K := K) arr.hα arr.sizes arr.mono
  have su := sampleU (K := K) arr.sizes arr.mono
  have ff := su.messages F hf _ (mp_histU U hU) (C := CY) (fun i j => by rw [one_mul]; exact cy i j)
  have gg := sy.messages G hg _ (mp_histY T hY) cu
  have hb0 : ∀ j i, j ≤ i → lag K b j i = 0 := fun j i h => by simp [lag,not_lt.mpr h]
  have hc0 : ∀ j i, j < i → coeff K c j i = 0 := fun j i h => by simp [coeff,not_le.mpr h]
  have noise := su.noises Fin.succ
  have cross := su.crossU F hf U hU b hb
  have en : batch (fun i => scale (p i)) (fun (i : ℕ) (x : A i) => zU x.1 x.2.2.1)
      (fun j : Fin K => fun x => x j.succ) = fun t => s t • t.2.2.2.1 := by
    funext t j r
    simp [batch,zU,AMP.join,s]
  rw [en] at noise cross
  have fields := both_fields (X := Σ i, A i) (I := fun t => Fin (p t.1)) (J := fun t => Fin (n t.1)) (s := s) (A := fun t : Σ i, A i => B t.1 t.2)
    (g := fun t => t.2.2.2.1) (h := fun t => t.2.2.1)
    hop T U ff gg noise (sy.noises id)
    (lag K b) (coeff K c) cross (sy.crossY G hg T hY c hc)
    hb0 hc0 (fun t => he t.1 t.2)
  have sol (t : Σ i, A i) : Solves F G b c (Z t.1 t.2) K (Q t) := run_solves _ _ _ _ _
  have near := stability (s := s) hop F G hf hg (lag K b) (coeff K c) hb0 hc0
    (fun t => takeV K (Q t).1) Y (fun t => takeV (K+1) (Q t).2) V
    (fun t => by
      change (Q t).2 0 = _
      rw [(sol t).init]
      funext r
      simp [V,ideal,histU_zero,zU,AMP.join,Z])
    (fun j t => (sol t).normY j _) (fun j t => (sol t).normU j _)
    (fun j => by
      simp only [V,Y,msg_ideal,← act_ideal]
      exact fields.1 j)
    (fun j => by
      simp only [V,Y,msg_ideal,← act_initial]
      exact fields.2 j)
  have hx (i) : MeasurePreserving (fun w => (X i w,u0 i w)) P
      ((Xlaw (n i) (p i)).prod (std (p i))) := ⟨(arr.measX i).prodMk (arr.measu i),arr.law i⟩
  have eq (i) (w : Ω) := run_unique F G b c (x := (X i w,u0 i w)) (K := K)
    (q := (fun j => y i j w,fun j => u i j w))
    ⟨congrFun (hi i) w,fun j hj => hy i j hj w,fun j hj => hu i j hj w⟩
  have yl (i) := same_rows (hx i) (hm i)
    (f := fun w r (j : Fin K) => y i j w r)
    (g := fun x r (j : Fin K) => (run F G b c x K).1 j r)
    (measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply r).comp ((measurable_pi_apply j.val).comp (run_cont F G b c hf hg K).fst.measurable))
    (fun w => funext fun r => funext fun j => congrFun ((eq i w).1 j j.isLt).symm r)
  have ul (i) := same_rows (hx i) (hm i)
    (f := fun w r (j : Fin (K+1)) => u i j w r)
    (g := fun x r (j : Fin (K+1)) => (run F G b c x K).2 j r)
    (measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply r).comp ((measurable_pi_apply j.val).comp (run_cont F G b c hf hg K).snd.measurable))
    (fun w => funext fun r => funext fun j => congrFun ((eq i w).2 j (Nat.le_of_lt_succ j.isLt)).symm r)
  exact (sy.limit arr.hα _ (mp_histY T hY)
    (x := fun i w r j => y i j w r) (y := fun i w r j => (Q ⟨i,w⟩).1 j r)
    (fun i => (yl i).1) (fun i => (yl i).2.1) (fun i => (yl i).2.2) near.1).and
    (su.limit one_pos _ (mp_histU U hU)
      (x := fun i w r j => u i j w r) (y := fun i w r j => (Q ⟨i,w⟩).2 j r)
      (fun i => (ul i).1) (fun i => (ul i).2.1) (fun i => (ul i).2.2) near.2)

end GaussianComparison.Cascade
