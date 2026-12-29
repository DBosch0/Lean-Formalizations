import GaussianComparison.Attention.ShortcutOpenRank
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Metric Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n K T N J : ℕ}
    {X : Fin n → Example E} {u v w z : E} {s p : Bool} {r : ℝ}

theorem run_switched (X : Fin n → Example E) (r : ℝ) (u w : E) (K m : ℕ) :
    switchRun X r u w K (m+K) =
      (update X r u)^[m] ((update X r 0)^[K] w) := by
  have hi (i : ℕ) (hi : i ≤ K) : switchRun X r u w K i = (update X r 0)^[i] w := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [switchRun,switchGate,ite_eq_left (by omega),ih (by omega),Function.iterate_succ_apply']
  induction m with
  | zero => rw [zero_add,hi K le_rfl,Function.iterate_zero_apply]
  | succ m ih =>
    rw [Nat.succ_add,restored_step _ _ _ _ (by omega),ih,Function.iterate_succ_apply']

theorem StableRank.switched (h : StableRank (update X r u) u v s ((update X r 0)^[K] w)) :
    RankedLimit (update X r u) u v s (switchRun X r u w K) := by
  obtain ⟨z,hz,hr,ht⟩ := h
  refine ⟨z,hz.fixed,hr,(tendsto_add_atTop_iff_nat K).mp ?_,hz.stable.local_reaches⟩
  simpa only [run_switched,reaches] using ht

variable [CompleteSpace E]

theorem SingleWitness.stable (h : SingleWitness X r u v w K T N p s) (ha : Axes u v) :
    (0.1 < ‖switchRun X r u w K T‖) ∧
    StableRank (update X r u) u v s ((update X r 0)^[K] w) := by
  obtain ⟨b,hk,ht,hi,hb,hh,hf⟩ := h
  have hw := hb.track (w := switchRun X r u w K) hi (fun _ _ => rfl)
  constructor
  · have he := mem_closedBall.mp (hw T ht)
    rw [dist_comm,dist_eq_norm] at he
    linarith [norm_le_norm_sub_add (b.center T) (switchRun X r u w K T),hh.1]
  · have he := hf.sink (smooth_gate _ _ _) ha (hw N le_rfl)
    apply StableRank.pull (N := N-K)
    rwa [← run_switched,Nat.sub_add_cancel hk]

theorem TailWitness.stable (h : TailWitness X r u v w J N) (ha : Axes u v) :
    ∃ x, StrongSink (update X r 0) x ∧ reaches (update X r 0) w x ∧
      StableRank (update X r u) u v true x ∧
      ∀ K ≥ J, StableRank (update X r u) u v true ((update X r 0)^[K] w) := by
  obtain ⟨b,a,hi,hb,hx,hr,⟨y,e,q,B,he⟩,ha',hf⟩ := h
  let G := update X r 0
  have hJ := hb.track (w := fun i => G^[i] w) hi
    (fun i _ => Function.iterate_succ_apply' G i w) J le_rfl
  rw [hx] at hJ
  have h₀ := closedBall_subset_closedBall hr hJ
  obtain ⟨x,hx',hs,ht⟩ := he.sink (smooth_gate _ _ _)
  have H (z : E) (hz : z ∈ closedBall (a.center 0) (a.rad 0)) :
      StableRank (update X r u) u v true z := by
    apply StableRank.pull (N := N)
    exact hf.sink (smooth_gate _ _ _) ha (ha'.track
      (w := fun i => (update X r u)^[i] z) hz
      (fun i _ => Function.iterate_succ_apply' _ i z) N le_rfl)
  refine ⟨x,hs,(tendsto_add_atTop_iff_nat J).mp ?_,H _ hx',?_⟩
  · simpa only [reaches,Function.iterate_add_apply] using ht _ h₀
  · intro K hk
    apply H
    rw [← Nat.sub_add_cancel hk,Function.iterate_add_apply]
    exact he.trap.inv.iterate _ h₀

variable {d : ℝ} {Y : Fin n → E × E}

omit [CompleteSpace E] in
theorem run_raw_cont (u v w : E) (d r : ℝ) (K i : ℕ) :
    Continuous (fun Z : Fin n → E × E => switchRun (sampleDesign v d Z) r u w K i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    exact (raw_smooth v (switchGate u K i) d r).continuous.comp (continuous_id.prodMk ih)

theorem SingleWitness.near (h : SingleWitness (sampleDesign v d Y) r u v w K T N p s)
    (ha : Axes u v) :
    ∀ᶠ Z in 𝓝 Y, SwitchResult (sampleDesign v d Z) r u v w K T p s := by
  obtain ⟨hh,hr⟩ := h.stable ha
  obtain ⟨⟨_,pre⟩,hp,_⟩ := h.sound ha
  have ht := (run_raw_cont u v w d r K T (n := n)).tendsto Y
  have hpre : ∀ᶠ Z in 𝓝 Y, ∀ i ∈ Finset.range T,
      ‖switchRun (sampleDesign v d Z) r u w K i‖ < 0.1 := by
    apply (eventually_all_finset _).mpr
    intro i hi
    exact ((run_raw_cont u v w d r K i).norm.tendsto Y).eventually
      (gt_mem_nhds (pre i (Finset.mem_range.mp hi)))
  have hs := StableRank.near (G := rawUpdate v d r u) (a := Y) hr (raw_smooth v u d r)
  have hc := tendsto_id.prodMk_nhds ((parametric_iterate
    (raw_smooth v 0 d r).continuous w K).tendsto Y)
  filter_upwards [ht.norm.eventually (lt_mem_nhds hh),ht.eventually hp.near,hpre,
    hc.eventually hs] with Z h₁ h₂ h₃ h₄
  exact ⟨⟨le_of_lt h₁,fun i hi => h₃ i (Finset.mem_range.mpr hi)⟩,h₂,StableRank.switched h₄⟩

theorem TailWitness.near (h : TailWitness (sampleDesign v d Y) r u v w J N)
    (ha : Axes u v) :
    ∀ᶠ Z in 𝓝 Y, ∀ K ≥ J, RankedLimit (update (sampleDesign v d Z) r u) u v true
      (switchRun (sampleDesign v d Z) r u w K) := by
  obtain ⟨x,hx,hw,hr,ht⟩ := h.stable ha
  have hg := StableRank.uniform (G := rawUpdate v d r u) (H := rawUpdate v d r 0)
    (a := Y) (raw_smooth v u d r) (raw_smooth v 0 d r) hx hw hr ht
  filter_upwards [hg] with Z hz K hk
  exact StableRank.switched (hz K hk)

abbrev PassageArray := Fin 512 → PassageSpace × PassageSpace

def rawPassage (s : PassageSeed) : PassageArray := fun i =>
  ((2:ℝ) • passageToken s i 0,(2:ℝ) • passageToken s i 1)

def CaptureAt (s : PassageSeed) (Z : PassageArray) :=
  let D := sampleDesign passageV 128 Z
  (∀ j ∈ captureRows, j.seed = s →
    SwitchResult D 0.0025 passageU passageV passageStart
      j.switchAt j.hit j.semanticHit j.semanticLimit) ∧
  ∀ K ≥ offIndex s, RankedLimit (update D 0.0025 passageU) passageU passageV true
    (switchRun D 0.0025 passageU passageStart K)

theorem CaptureChecks.open_positive (h : CaptureChecks) (s : PassageSeed) :
    ∃ U ∈ 𝓝 (rawPassage s), IsOpen U ∧
      0 < MeasureTheory.Measure.pi (fun _ : Fin 512 => tokenLaw PassageSpace) U ∧
      ∀ Z ∈ U, CaptureAt s Z := by
  classical
  apply raw_open_positive
  have ht := TailWitness.near (Y := rawPassage s) (d := 128) (r := 0.0025)
    (w := passageStart) (J := offIndex s) (N := restoreLength s) (h.2 s) passage_axes
  have hs : ∀ᶠ Z in 𝓝 (rawPassage s), ∀ j ∈ captureRows.toFinset, j.seed = s →
      SwitchResult (sampleDesign passageV 128 Z) 0.0025 passageU passageV passageStart
        j.switchAt j.hit j.semanticHit j.semanticLimit := by
    apply (eventually_all_finset _).mpr
    intro j hj
    by_cases he : j.seed = s
    · subst s
      have hh : SingleWitness (sampleDesign passageV 128 (rawPassage j.seed))
          0.0025 passageU passageV passageStart j.switchAt j.hit
          (j.switchAt+j.afterSwitch) j.semanticHit j.semanticLimit :=
        h.1 j (List.mem_toFinset.mp hj)
      exact (hh.near passage_axes).mono fun _ hh' _ => hh'
    · exact Eventually.of_forall fun _ he' => (he he').elim
  filter_upwards [hs,ht] with Z hz hk
  exact ⟨fun j hj => hz j (List.mem_toFinset.mpr hj),hk⟩
end
end GaussianComparison.Attention.Shortcut
