import GaussianComparison.MSR.MaskJoint
open Matrix Finset RealInnerProductSpace GaussianComparison.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 125000

namespace GaussianComparison.MSR

open GaussianComparison.Bridge

variable {M : ℕ}

namespace MaskPop
open PopProb

private lemma rowsAgree {A B : SGDPop M} (hg : A.G = B.G) (hb : A.b = B.b)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ω : ((ι → Inp M) × (κ → Inp M)) × (Fin (NC ι κ (SK M) + 1) → ℝ)) (r : ι ⊕ κ) :
    A.pop.rows ω r = B.pop.rows ω r := by
  let p := A.path A.pop.fp ω.1.1 ω.1.2
  let q := B.path B.pop.fp ω.1.1 ω.1.2
  have hr : ∀ a, p.rw a = q.rw a := by
    rintro (i|j)
    · exact (rows_congr hg hb (ω.1.1 i)).1
    · exact (rows_congr hg hb (ω.1.2 j)).2
  have hS : ∀ (D : SGDPop M) (V : KP (sgdCols M)), (D.path V ω.1.1 ω.1.2).S = sgdCols M := fun _ _ => rfl
  have h := (one_congr p q ((hS A A.pop.fp).trans (hS B B.pop.fp).symm) hr ω.2).1
  have e : (Frozen.Core.thS 1 ω.2 : Frozen.Par (NC ι κ (SK M))) = (1,0,ω.2) := by
    simp [Frozen.Core.thS, Frozen.Core.th]
  change rowL r (p.core.X (Frozen.Core.thS 1 ω.2)) = rowL r (q.core.X (Frozen.Core.thS 1 ω.2))
  rw [e, h]

variable {D : MaskPop}
variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [ProperSpace E] {a : Inp M → E}

lemma agreeL {πL πR πL' πR' : Measure (Pat M)} [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]
    [IsProbabilityMeasure πL'] [IsProbabilityMeasure πR'] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (a : Inp M → E)
    (ω : ((ι → Inp M) × (κ → Inp M)) × (Fin (NC ι κ (SK M) + 1) → ℝ)) (i : ι) :
    (D.sgd πL πR).pop.pairJL a ω i = (D.sgd πL' πR').pop.pairJL a ω i :=
  congrArg (fun z => (a (ω.1.1 i), z)) (rowsAgree (A := D.sgd πL πR) (B := D.sgd πL' πR') rfl rfl ω (Sum.inl i))

theorem jointContL (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    (ha : Continuous a) (hmom : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μy) {πL πR : Measure (Pat M)} [IsProbabilityMeasure πL]
    [IsProbabilityMeasure πR] {πL' πR' : ℕ → Measure (Pat M)} [∀ k, IsProbabilityMeasure (πL' k)]
    [∀ k, IsProbabilityMeasure (πR' k)] (hL : Tendsto (fun k => l1 (πL' k) πL) atTop (𝓝 0))
    (hR : Tendsto (fun k => l1 (πR' k) πR) atTop (𝓝 0)) :
    Tendsto (fun k => W2.W2 ((D.sgd (πL' k) (πR' k)).pop.limJLj a) ((D.sgd πL πR).pop.limJLj a)) atTop (𝓝 0) := by
  -- i.i.d. patterns from the `k`-th law, at size `n`
  let N : ∀ k n, Measure ((ι n → Pat M) × (κ n → Pat M)) := fun k n =>
    (Measure.pi fun _ : ι n => πL' k).prod (Measure.pi fun _ : κ n => πR' k)
  have hq : (0 : ENNReal) < 1 / 4 := by simp
  have hε : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  -- a size at which the empirical law is close to the `k`-th DMFT law
  have hex : ∀ k : ℕ, ∃ n, k ≤ n ∧ (D.law (N k n)).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
      {ω | ENNReal.ofReal ((1 / ((k:ℝ) + 1)) ^ 2) ≤ W2.W2sq
        (empM fun j : ι n => (D.sgd (πL' k) (πR' k)).pop.pairJL a ω j) ((D.sgd (πL' k) (πR' k)).pop.limJLj a)} ≤ 1 / 4 := fun k => by
    have hl : ∀ π : Measure (Pat M), Tendsto (fun _ : ℕ => l1 π π) atTop (𝓝 0) := fun π => by
      simp_rw [l1_self]; exact tendsto_const_nhds
    have hF : Freqs (ι := ι) (κ := κ) (πL' k) (πR' k) (N k) :=
      freqs_iid Z.hn (grow_p Z) (πL' := fun _ => πL' k) (πR' := fun _ => πR' k) (hl _) (hl _)
    have h := masksJointL Z hM hF ha hmom _ (pow_pos (hε k) 2)
    obtain ⟨n, h1, h2⟩ := ((h.eventually (ge_mem_nhds hq)).and (eventually_ge_atTop k)).exists
    exact ⟨n, h2, h1⟩
  choose m hmk hm using hex
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hmk tendsto_id
  have Z' := grow_sub Z hmt
  have hF' : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) πL πR fun k => N k (m k) :=
    freqs_iid (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) Z'.hn (grow_p Z') hL hR
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε0
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal (e + e) ≤ ε := by
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε0
    refine ⟨r / 2, by have : (0:ℝ) < r := by exact_mod_cast hr0
                      positivity, ?_⟩
    rw [add_halves, ENNReal.ofReal_coe_nnreal]
    exact hr.le
  have h2 := masksJointL (N := fun k => N k (m k)) Z' hM hF' ha hmom (e ^ 2) (pow_pos he0 2)
  have h3 : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h2.eventually (ge_mem_nhds hq), h3.eventually (gt_mem_nhds he0)] with k hk1 hk2
  obtain ⟨ω, hA, hB⟩ := exists_not_not (hm k) hk1
  have hA' := w2_lt (hε k) hA
  have hB' := w2_lt he0 hB
  have ht : (fun j : ι (m k) => (D.sgd (πL' k) (πR' k)).pop.pairJL a ω j) = fun j => (D.sgd πL πR).pop.pairJL a ω j :=
    funext fun j => agreeL (D := D) a ω j
  rw [ht, W2.W2_comm] at hA'
  have hp := empM_prob (α := ι (m k)) fun j => (D.sgd πL πR).pop.pairJL a ω j
  refine (W2.W2_triangle _ (empM fun j : ι (m k) => (D.sgd πL πR).pop.pairJL a ω j) _).trans
    ((add_le_add hA' hB').trans ?_)
  rw [← ENNReal.ofReal_add (hε k).le he0.le]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans he
theorem movingJointL (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    (ha : Continuous a) (hmom : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μy) (s : ∀ n, ι n → Pat M) (c : ∀ n, κ n → Pat M)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (D.law (Measure.dirac (s n, c n))).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
      {ω | ENNReal.ofReal ε < W2.W2 (empM fun j : ι n => (D.sgd (emp (s n)) (emp (c n))).pop.pairJL a ω j)
        ((D.sgd (emp (s n)) (emp (c n))).pop.limJLj a)}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, φ, hv, hφ, hvl⟩ := exists_subseq fun k => s (ns k)
  obtain ⟨v', φ', hv', hφ', hvl'⟩ := exists_subseq fun k => c (ns (φ k))
  have := mkπ_prob hv
  have := mkπ_prob hv'
  let m : ℕ → ℕ := fun k => ns (φ (φ' k))
  have hmt : Tendsto m atTop atTop := hns.comp (hφ.tendsto_atTop.comp hφ'.tendsto_atTop)
  have hvl2 : Tendsto (fun k => l1 (emp (s (m k))) (mkπ v)) atTop (𝓝 0) := hvl.comp hφ'.tendsto_atTop
  have hvl2' : Tendsto (fun k => l1 (emp (c (m k))) (mkπ v')) atTop (𝓝 0) := hvl'
  refine ⟨fun k => φ (φ' k), ?_⟩
  have Z' := grow_sub Z hmt
  have hF : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (mkπ v) (mkπ v')
      fun k => Measure.dirac (s (m k), c (m k)) :=
    freqs_det (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (fun k => s (m k)) (fun k => c (m k)) hvl2 hvl2'
  have h1 := masksJointL (N := fun k => Measure.dirac (s (m k), c (m k))) Z' hM hF ha hmom ((ε / 2) ^ 2) (by positivity)
  have h2 := jointContL Z hM ha hmom hvl2 hvl2'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => bot_le) ?_
  have hε2 : (0 : ENNReal) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [h2.eventually (ge_mem_nhds hε2)] with k hk
  refine measure_mono fun ω hω => ?_
  by_contra hno
  have hB := w2_lt (half_pos hε) hno
  have ht : (fun j : ι (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.pairJL a ω j) =
      fun j => (D.sgd (mkπ v) (mkπ v')).pop.pairJL a ω j := funext fun j => agreeL (D := D) a ω j
  have hp := empM_prob (α := ι (m k)) fun j => (D.sgd (mkπ v) (mkπ v')).pop.pairJL a ω j
  have hω' : ENNReal.ofReal ε < W2.W2 (empM fun j : ι (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.pairJL a ω j)
        ((D.sgd (emp (s (m k))) (emp (c (m k)))).pop.limJLj a) := hω
  rw [ht] at hω'
  refine absurd hω' (not_lt.2 ?_)
  rw [W2.W2_comm] at hk
  have := limJLj_prob (P := (D.sgd (mkπ v) (mkπ v')).pop) ha
  refine (W2.W2_triangle _ ((D.sgd (mkπ v) (mkπ v')).pop.limJLj a) _).trans ((add_le_add hB hk).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

lemma agreeR {πL πR πL' πR' : Measure (Pat M)} [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]
    [IsProbabilityMeasure πL'] [IsProbabilityMeasure πR'] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (a : Inp M → E)
    (ω : ((ι → Inp M) × (κ → Inp M)) × (Fin (NC ι κ (SK M) + 1) → ℝ)) (i : κ) :
    (D.sgd πL πR).pop.pairJR a ω i = (D.sgd πL' πR').pop.pairJR a ω i :=
  congrArg (fun z => (a (ω.1.2 i), z)) (rowsAgree (A := D.sgd πL πR) (B := D.sgd πL' πR') rfl rfl ω (Sum.inr i))

theorem jointContR (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    (ha : Continuous a) (hmom : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μw) {πL πR : Measure (Pat M)} [IsProbabilityMeasure πL]
    [IsProbabilityMeasure πR] {πL' πR' : ℕ → Measure (Pat M)} [∀ k, IsProbabilityMeasure (πL' k)]
    [∀ k, IsProbabilityMeasure (πR' k)] (hL : Tendsto (fun k => l1 (πL' k) πL) atTop (𝓝 0))
    (hR : Tendsto (fun k => l1 (πR' k) πR) atTop (𝓝 0)) :
    Tendsto (fun k => W2.W2 ((D.sgd (πL' k) (πR' k)).pop.limJRj a) ((D.sgd πL πR).pop.limJRj a)) atTop (𝓝 0) := by
  -- i.i.d. patterns from the `k`-th law, at size `n`
  let N : ∀ k n, Measure ((ι n → Pat M) × (κ n → Pat M)) := fun k n =>
    (Measure.pi fun _ : ι n => πL' k).prod (Measure.pi fun _ : κ n => πR' k)
  have hq : (0 : ENNReal) < 1 / 4 := by simp
  have hε : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  -- a size at which the empirical law is close to the `k`-th DMFT law
  have hex : ∀ k : ℕ, ∃ n, k ≤ n ∧ (D.law (N k n)).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
      {ω | ENNReal.ofReal ((1 / ((k:ℝ) + 1)) ^ 2) ≤ W2.W2sq
        (empM fun j : κ n => (D.sgd (πL' k) (πR' k)).pop.pairJR a ω j) ((D.sgd (πL' k) (πR' k)).pop.limJRj a)} ≤ 1 / 4 := fun k => by
    have hl : ∀ π : Measure (Pat M), Tendsto (fun _ : ℕ => l1 π π) atTop (𝓝 0) := fun π => by
      simp_rw [l1_self]; exact tendsto_const_nhds
    have hF : Freqs (ι := ι) (κ := κ) (πL' k) (πR' k) (N k) :=
      freqs_iid Z.hn (grow_p Z) (πL' := fun _ => πL' k) (πR' := fun _ => πR' k) (hl _) (hl _)
    have h := masksJointR Z hM hF ha hmom _ (pow_pos (hε k) 2)
    obtain ⟨n, h1, h2⟩ := ((h.eventually (ge_mem_nhds hq)).and (eventually_ge_atTop k)).exists
    exact ⟨n, h2, h1⟩
  choose m hmk hm using hex
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hmk tendsto_id
  have Z' := grow_sub Z hmt
  have hF' : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) πL πR fun k => N k (m k) :=
    freqs_iid (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) Z'.hn (grow_p Z') hL hR
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε0
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal (e + e) ≤ ε := by
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε0
    refine ⟨r / 2, by have : (0:ℝ) < r := by exact_mod_cast hr0
                      positivity, ?_⟩
    rw [add_halves, ENNReal.ofReal_coe_nnreal]
    exact hr.le
  have h2 := masksJointR (N := fun k => N k (m k)) Z' hM hF' ha hmom (e ^ 2) (pow_pos he0 2)
  have h3 : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h2.eventually (ge_mem_nhds hq), h3.eventually (gt_mem_nhds he0)] with k hk1 hk2
  obtain ⟨ω, hA, hB⟩ := exists_not_not (hm k) hk1
  have hA' := w2_lt (hε k) hA
  have hB' := w2_lt he0 hB
  have ht : (fun j : κ (m k) => (D.sgd (πL' k) (πR' k)).pop.pairJR a ω j) = fun j => (D.sgd πL πR).pop.pairJR a ω j :=
    funext fun j => agreeR (D := D) a ω j
  rw [ht, W2.W2_comm] at hA'
  have hp := empM_prob (α := κ (m k)) fun j => (D.sgd πL πR).pop.pairJR a ω j
  refine (W2.W2_triangle _ (empM fun j : κ (m k) => (D.sgd πL πR).pop.pairJR a ω j) _).trans
    ((add_le_add hA' hB').trans ?_)
  rw [← ENNReal.ofReal_add (hε k).le he0.le]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans he
theorem movingJointR (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M)
    (ha : Continuous a) (hmom : ∀ p, MemLp (fun y => ‖a (y,p)‖ ^ 2) 2 D.μw) (s : ∀ n, ι n → Pat M) (c : ∀ n, κ n → Pat M)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (D.law (Measure.dirac (s n, c n))).prod (gaussPi (NC (ι n) (κ n) (SK M) + 1))
      {ω | ENNReal.ofReal ε < W2.W2 (empM fun j : κ n => (D.sgd (emp (s n)) (emp (c n))).pop.pairJR a ω j)
        ((D.sgd (emp (s n)) (emp (c n))).pop.limJRj a)}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, φ, hv, hφ, hvl⟩ := exists_subseq fun k => s (ns k)
  obtain ⟨v', φ', hv', hφ', hvl'⟩ := exists_subseq fun k => c (ns (φ k))
  have := mkπ_prob hv
  have := mkπ_prob hv'
  let m : ℕ → ℕ := fun k => ns (φ (φ' k))
  have hmt : Tendsto m atTop atTop := hns.comp (hφ.tendsto_atTop.comp hφ'.tendsto_atTop)
  have hvl2 : Tendsto (fun k => l1 (emp (s (m k))) (mkπ v)) atTop (𝓝 0) := hvl.comp hφ'.tendsto_atTop
  have hvl2' : Tendsto (fun k => l1 (emp (c (m k))) (mkπ v')) atTop (𝓝 0) := hvl'
  refine ⟨fun k => φ (φ' k), ?_⟩
  have Z' := grow_sub Z hmt
  have hF : Freqs (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (mkπ v) (mkπ v')
      fun k => Measure.dirac (s (m k), c (m k)) :=
    freqs_det (ι := fun k => ι (m k)) (κ := fun k => κ (m k)) (fun k => s (m k)) (fun k => c (m k)) hvl2 hvl2'
  have h1 := masksJointR (N := fun k => Measure.dirac (s (m k), c (m k))) Z' hM hF ha hmom ((ε / 2) ^ 2) (by positivity)
  have h2 := jointContR Z hM ha hmom hvl2 hvl2'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => bot_le) ?_
  have hε2 : (0 : ENNReal) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [h2.eventually (ge_mem_nhds hε2)] with k hk
  refine measure_mono fun ω hω => ?_
  by_contra hno
  have hB := w2_lt (half_pos hε) hno
  have ht : (fun j : κ (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.pairJR a ω j) =
      fun j => (D.sgd (mkπ v) (mkπ v')).pop.pairJR a ω j := funext fun j => agreeR (D := D) a ω j
  have hp := empM_prob (α := κ (m k)) fun j => (D.sgd (mkπ v) (mkπ v')).pop.pairJR a ω j
  have hω' : ENNReal.ofReal ε < W2.W2 (empM fun j : κ (m k) => (D.sgd (emp (s (m k))) (emp (c (m k)))).pop.pairJR a ω j)
        ((D.sgd (emp (s (m k))) (emp (c (m k)))).pop.limJRj a) := hω
  rw [ht] at hω'
  refine absurd hω' (not_lt.2 ?_)
  rw [W2.W2_comm] at hk
  have := limJRj_prob (P := (D.sgd (mkπ v) (mkπ v')).pop) ha
  refine (W2.W2_triangle _ ((D.sgd (mkπ v) (mkπ v')).pop.limJRj a) _).trans ((add_le_add hB hk).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end MaskPop
end GaussianComparison.MSR
