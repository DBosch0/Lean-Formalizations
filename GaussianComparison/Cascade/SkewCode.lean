/- Generation of all measurable exponents by sequential limits of coded regular exponents. -/
import GaussianComparison.Cascade.SkewPass
open MeasureTheory Filter Topology Finset
noncomputable section
namespace GaussianComparison.Cascade.SkPass

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ}

def Code (f : Branch M r × S → ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : MeasurableSpace E)
    (_ : BorelSpace E) (_ : SecondCountableTopology E)
    (u : M → E) (D : ℝ) (g : Branch E r → S → ℝ) (K B : ℝ),
    Measurable u ∧ (∀ x, ‖u x‖ ≤ D) ∧ HOK g K B ∧ ∀ x, f x = g (fun i => u (x.1 i)) x.2

variable {f g : Branch M r × S → ℝ}

lemma Code.meas (h : Code f) : Measurable f := by
  obtain ⟨E,_,_,_,_,_,u,_,G,_,_,hu,_,hg,e⟩ := h
  rw [funext e]
  exact hg.meas.comp ((measurable_pi_iff.mpr fun i => hu.comp ((measurable_pi_apply i).comp
    measurable_fst)).prodMk measurable_snd)

lemma Code.spin {b : S → ℝ} (hb : Measurable b) {C : ℝ} (hc : ∀ s, |b s| ≤ C) :
    Code (M := M) (r := r) fun x => b x.2 := by
  refine ⟨ℝ,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    fun _ => 0,0,fun _ s => b s,0,C,measurable_const,fun _ => by simp,?_,fun _ => rfl⟩
  exact ⟨le_rfl,hb.comp measurable_snd,fun s _ _ => by simp,hc⟩

lemma Code.mark {b : M → ℝ} (hb : Measurable b) {C : ℝ} (hc : ∀ s, |b s| ≤ C) (i : Fin (r+1)) :
    Code (S := S) fun x => b (x.1 i) := by
  refine ⟨ℝ,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    b,C,fun w _ => w i,1,0,hb,hc,?_,fun _ => rfl⟩
  refine ⟨zero_le_one,(measurable_pi_apply i).comp measurable_fst,fun s a d => ?_,fun _ => by simp⟩
  have h := Finset.single_le_sum (f := fun j => ‖a j - d j‖) (fun _ _ => norm_nonneg _) (mem_univ i)
  rw [one_mul]; linarith [le_abs_self (a i - d i),Real.norm_eq_abs (a i - d i)]

lemma Code.bin (hf : Code f) (hg : Code g) (op : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry op))
    {L : ℝ} (hl : 0 ≤ L) (hp : ∀ a b c d, |op a b - op c d| ≤ L * (|a-c| + |b-d|)) :
    Code fun x => op (f x) (g x) := by
  obtain ⟨E,_,_,_,_,_,u,U,F,K,A,hu,ub,ha,ef⟩ := hf
  obtain ⟨D,_,_,_,_,_,v,V,G,J,B,hv,vb,hb,eg⟩ := hg
  refine ⟨E × D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    fun x => (u x,v x),max U V,fun w s => op (F (fun i => (w i).1) s) (G (fun i => (w i).2) s),
    L * (K+J), |op 0 0| + L*(A+B),hu.prodMk hv,fun x => ?_,?_,fun x => congrArg₂ op (ef x) (eg x)⟩
  · rw [Prod.norm_def]; exact max_le_max (ub x) (vb x)
  refine ⟨mul_nonneg hl (add_nonneg ha.hK hb.hK),?_,fun s a b => ?_,fun s => ?_⟩
  · exact hm.comp ((ha.meas.comp ((measurable_pi_iff.mpr fun i => measurable_fst.comp
      ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd)).prodMk
      (hb.meas.comp ((measurable_pi_iff.mpr fun i => measurable_snd.comp
      ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd)))
  · rw [← sub_le_iff_le_add',mul_assoc,add_mul]
    refine (le_abs_self _).trans ((hp _ _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
      ((ha.lip s).abs_sub_le _ _ |>.trans (mul_le_mul_of_nonneg_left ?_ ha.hK))
      ((hb.lip s).abs_sub_le _ _ |>.trans (mul_le_mul_of_nonneg_left ?_ hb.hK))) hl))
    · exact Finset.sum_le_sum fun i _ => norm_fst_le (a i - b i)
    · exact Finset.sum_le_sum fun i _ => norm_snd_le (a i - b i)
  · have e := hp (F 0 s) (G 0 s) 0 0
    rw [sub_zero,sub_zero] at e
    have h := (abs_sub_abs_le_abs_sub (op (F 0 s) (G 0 s)) (op 0 0)).trans (e.trans (mul_le_mul_of_nonneg_left (add_le_add (ha.bd0 s) (hb.bd0 s)) hl))
    change |op (F 0 s) (G 0 s)| ≤ _; linarith

inductive SkSeq : (Branch M r × S → ℝ) → Prop
  | basic {f : Branch M r × S → ℝ} (h : Code f) : SkSeq f
  | lim {f : Branch M r × S → ℝ} (u : ℕ → Branch M r × S → ℝ) (a : ∀ n, SkSeq (u n))
      (b : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : SkSeq f

lemma SkSeq.meas (h : SkSeq f) : Measurable f := by
  induction h with
  | basic h => exact h.meas
  | lim _ _ b ih => exact measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.mpr b)

lemma SkSeq.bin (hf : SkSeq f) (hg : SkSeq g) (op : ℝ → ℝ → ℝ) (hm : Continuous (Function.uncurry op))
    {L : ℝ} (hl : 0 ≤ L) (hp : ∀ a b c d, |op a b - op c d| ≤ L * (|a-c| + |b-d|)) :
    SkSeq fun x => op (f x) (g x) := by
  induction hf with
  | basic h =>
    induction hg with
    | basic j => exact .basic (h.bin j op hm.measurable hl hp)
    | lim u _ b ih => exact .lim _ ih (fun x => (hm.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (b x)))
  | lim u _ b ih => exact .lim _ ih (fun x => (hm.tendsto _).comp ((b x).prodMk_nhds tendsto_const_nhds))

lemma SkSeq.const (a : ℝ) : SkSeq (M := M) (S := S) (r := r) fun _ => a :=
  .basic (Code.spin (b := fun _ => a) measurable_const (C := |a|) fun _ => le_rfl)

lemma SkSeq.add (a : SkSeq f) (b : SkSeq g) : SkSeq fun x => f x + g x := by
  refine a.bin b (· + ·) (continuous_fst.add continuous_snd) zero_le_one fun x y z w => ?_
  rw [one_mul,show x+y-(z+w)=x-z+(y-w) by ring]; exact abs_add_le _ _

lemma SkSeq.scale (a : SkSeq f) (c : ℝ) : SkSeq fun x => c * f x := by
  refine a.bin a (fun x _ => c*x) (continuous_const.mul continuous_fst) (abs_nonneg c) fun x y z w => ?_
  rw [← mul_sub,abs_mul]; gcongr; exact le_add_of_nonneg_right (abs_nonneg _)

lemma SkSeq.mx (a : SkSeq f) (b : SkSeq g) : SkSeq fun x => max (f x) (g x) := by
  refine a.bin b max (continuous_fst.max continuous_snd) zero_le_one fun x y z w => ?_
  rw [one_mul]; simp only [max_def]; split_ifs <;>
    exact abs_le.mpr (by constructor <;> linarith [le_abs_self (x-z),neg_le_abs (x-z),le_abs_self (y-w),neg_le_abs (y-w)])

def flag {Y : Type*} (s : Set Y) := s.indicator fun _ => (1 : ℝ)
lemma flag_bd {Y : Type*} (s : Set Y) (x : Y) : |flag s x| ≤ 1 := by
  by_cases h : x ∈ s <;> simp [flag,h]

@[instance_reducible] def testSpace (M S : Type*) [MeasurableSpace M] [MeasurableSpace S] (r : ℕ) :
    MeasurableSpace (Branch M r × S) where
  MeasurableSet' t := SkSeq (flag t)
  measurableSet_empty := by simpa [flag] using SkSeq.const (M := M) (S := S) (r := r) 0
  measurableSet_compl t ht := by
    have e : flag tᶜ = fun x => 1 + (-1)*flag t x := by
      funext x; by_cases h : x ∈ t <;> simp [flag,h]
    rw [e]; exact (SkSeq.const 1).add (ht.scale (-1))
  measurableSet_iUnion a ha := by
    let u (n : ℕ) := ⋃ i < n, a i
    have hu (n) : SkSeq (flag (u n)) := by
      induction n with
      | zero => simpa [u,flag] using SkSeq.const (M := M) (S := S) (r := r) 0
      | succ n ih =>
        have e : flag (u (n+1)) = fun x => max (flag (u n) x) (flag (a n) x) := by
          have eq : u (n+1) = u n ∪ a n := by simp [u,Set.biUnion_lt_succ]
          rw [eq]; funext x
          by_cases h : x ∈ u n <;> by_cases k : x ∈ a n <;> simp [flag,h,k]
        rw [e]; exact ih.mx (ha n)
    refine SkSeq.lim _ hu fun x => tendsto_const_nhds.congr' ?_
    by_cases h : x ∈ ⋃ i, a i
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      filter_upwards [eventually_gt_atTop i] with n hn
      have hh : x ∈ u n := Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hn,hi⟩⟩
      simp [flag,h,hh]
    · exact Eventually.of_forall fun n => by
        have hh : x ∉ u n := fun hx => h (by
          obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨i,(Set.mem_iUnion.mp hi).choose_spec⟩)
        simp [flag,h,hh]

lemma flag_seq {s : Set (Branch M r × S)} (hs : MeasurableSet s) : SkSeq (flag s) := by
  have hh : (inferInstance : MeasurableSpace (Branch M r × S)) ≤ testSpace M S r := by
    change MeasurableSpace.comap Prod.fst MeasurableSpace.pi ⊔
      MeasurableSpace.comap Prod.snd _ ≤ _
    refine sup_le (MeasurableSpace.comap_le_iff_le_map.mpr ?_) (MeasurableSpace.comap_le_iff_le_map.mpr ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      apply MeasurableSpace.generateFrom_le
      rintro _ ⟨i,a,ha,rfl⟩
      exact SkSeq.basic (Code.mark (b := flag a) (measurable_const.indicator ha) (flag_bd a) i)
    · intro a ha
      exact SkSeq.basic (Code.spin (b := flag a) (measurable_const.indicator ha) (flag_bd a))
  exact hh s hs

lemma all_seq (hf : Measurable f) : SkSeq f := by
  have he (v : SimpleFunc (Branch M r × S) ℝ) : SkSeq v := by
    induction v using SimpleFunc.induction with
    | @const c s hs =>
      have e : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const _ c) (SimpleFunc.const _ (0:ℝ))) =
          fun x => c * flag s x := by
        funext x; by_cases h : x ∈ s <;> simp [SimpleFunc.piecewise_apply,flag,h]
      rw [e]; exact (flag_seq hs).scale c
    | add _ a b => exact a.add b
  exact SkSeq.lim (fun n => hf.stronglyMeasurable.approx n) (fun _ => he _) hf.stronglyMeasurable.tendsto_approx

end GaussianComparison.Cascade.SkPass
