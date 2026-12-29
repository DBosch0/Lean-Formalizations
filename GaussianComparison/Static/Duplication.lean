import GaussianComparison.Static.Near

/-! A counting proof of duplication. If a distinguished vertex has only low
overlaps, the probability of avoiding high overlaps for m vertices decays
strictly more slowly than 1/m by GG. Without a low-overlap duplicate, at
most one of the exchangeable candidates can realize this event. -/

open MeasureTheory Finset Filter Topology
noncomputable section
namespace GaussianComparison.Static.Dup

abbrev Arr := ℕ → ℕ → ℝ
def sw (a b : ℕ) (w : Arr) : Arr := fun i j => w (Equiv.swap a b i) (Equiv.swap a b j)
lemma msw (a b : ℕ) : Measurable (sw a b) := by unfold sw; fun_prop

def LocalOn (s : ℕ) (E : Set Arr) : Prop :=
  ∀ w v : Arr, (∀ i j, i < s → j < s → i ≠ j → w i j = v i j) → w ∈ E → v ∈ E

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {z : ℕ → ℕ → Ω → ℝ}
def arr (z : ℕ → ℕ → Ω → ℝ) (ω : Ω) : Arr := fun i j => z i j ω
def law (P : Measure Ω) (z : ℕ → ℕ → Ω → ℝ) := P.map (arr z)

lemma law_swap (h : GGArray P z) (a b : ℕ) {S : Set Arr} (hS : MeasurableSet S) :
    law P z (sw a b ⁻¹' S) = law P z S := by
  have hm : Measurable (arr z) := measurable_arr h
  unfold law
  rw [← Measure.map_apply (msw a b) hS, Measure.map_map (msw a b) hm]
  exact congrArg (fun m : Measure Arr => m S) (h.exch a b)

variable [IsProbabilityMeasure P]

private def crop (m : ℕ) (x : Fin m → Fin m → ℝ) : Arr :=
  fun i j => if hi : i < m then if hj : j < m then x ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

private lemma first (h : GGArray P z) {m : ℕ} (hm : 2 ≤ m)
    {E : Set Arr} (he : MeasurableSet E) (hl : LocalOn m E)
    {t : ℝ} (hb : ∀ w ∈ E, ∀ j < m, j ≠ 0 → w 0 j < t) :
    (law P z).real (E ∩ {w | w 0 m < t}) =
      (law P z).real E * ((m : ℝ) - 1 + P.real (z 0 1 ⁻¹' Set.Iio t)) / m := by
  have hc : Measurable (crop m) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    unfold crop
    split_ifs <;> fun_prop
  let A := Set.Iio t
  have ha : MeasurableSet A := measurableSet_Iio
  let B := arr z ⁻¹' E
  have hB : MeasurableSet B := he.preimage (measurable_arr h)
  let φ := (crop m ⁻¹' E).indicator (1 : (Fin m → Fin m → ℝ) → ℝ)
  have heq : ∀ ω, φ (resArr z m ω) = B.indicator 1 ω := by
    intro ω
    have hh : ∀ i j, i < m → j < m → i ≠ j →
        crop m (resArr z m ω) i j = arr z ω i j := by
      intro i j hi hj hij
      simp [crop, hi, hj, resArr, Fin.ext_iff, hij, arr]
    have iff : resArr z m ω ∈ crop m ⁻¹' E ↔ ω ∈ B :=
      ⟨hl _ _ hh, hl _ _ (fun i j hi hj hij => (hh i j hi hj hij).symm)⟩
    by_cases hh' : ω ∈ B
    · simp [φ, hh', iff.mpr hh']
    · simp [φ, hh', mt iff.mp hh']
  have hg := h.gg m hm φ (measurable_one.indicator (he.preimage hc))
    ⟨1, fun w => by unfold φ Set.indicator; split_ifs <;> simp⟩
    (Aᶜ.indicator 1) (measurable_one.indicator ha.compl)
    ⟨1, fun x => by unfold Set.indicator; split_ifs <;> simp⟩
  simp only [heq, ind_comp] at hg
  rw [integral_ind_mul hB (ha.compl.preimage (h.meas 0 m)), integral_indicator_one hB,
    integral_indicator_one (ha.compl.preimage (h.meas 0 1))] at hg
  have hz : ∑ l ∈ Ico 1 m, ∫ ω, B.indicator (1 : Ω → ℝ) ω *
      (z 0 l ⁻¹' Aᶜ).indicator 1 ω ∂P = 0 := by
    refine sum_eq_zero fun l hl' => ?_
    rw [integral_ind_mul hB (ha.compl.preimage (h.meas 0 l))]
    have h0 : B ∩ z 0 l ⁻¹' Aᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hw
      exact hw.2 (hb (arr z ω) hw.1 l (mem_Ico.mp hl').2 (Nat.ne_of_gt (mem_Ico.mp hl').1))
    rw [h0, measureReal_empty]
  rw [hz, mul_zero, add_zero, Set.preimage_compl, Set.preimage_compl,
    probReal_compl_eq_one_sub (ha.preimage (h.meas 0 1))] at hg
  have hmz : Measurable (arr z) := measurable_arr h
  have he' : MeasurableSet {w : Arr | w 0 m < t} := measurableSet_lt (by fun_prop) measurable_const
  rw [law, measureReal_def, measureReal_def, Measure.map_apply hmz (he.inter he'),
    Measure.map_apply hmz he]
  change P.real (B ∩ z 0 m ⁻¹' A) = P.real B * ((m : ℝ) - 1 + P.real (z 0 1 ⁻¹' A)) / m
  have hs := measureReal_sdiff_add_inter (μ := P) (s := B) (ha.preimage (h.meas 0 m))
  rw [Set.sdiff_eq] at hs
  rw [hg] at hs
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  field_simp at hs ⊢
  linarith

private lemma step (h : GGArray P z) {m i : ℕ} (hm : 2 ≤ m) (hi : i < m)
    {E : Set Arr} (he : MeasurableSet E) (hl : LocalOn m E)
    {t : ℝ} (hb : ∀ w ∈ E, ∀ j < m, j ≠ i → w i j < t) :
    (law P z).real (E ∩ {w | w i m < t}) =
      (law P z).real E * ((m : ℝ) - 1 + P.real (z 0 1 ⁻¹' Set.Iio t)) / m := by
  have lt : ∀ j, j < m → Equiv.swap 0 i j < m := by
    intro j hj; simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have loc : LocalOn m (sw 0 i ⁻¹' E) := by
    intro w v hw
    exact hl (sw 0 i w) (sw 0 i v) fun a b ha hb hab =>
      hw _ _ (lt _ ha) (lt _ hb) ((Equiv.swap 0 i).injective.ne hab)
  have low : ∀ w ∈ sw 0 i ⁻¹' E, ∀ j < m, j ≠ 0 → w 0 j < t := by
    intro w hw j hj hj0
    have hn := (Equiv.swap 0 i).injective.ne hj0
    simpa [sw] using hb (sw 0 i w) hw _ (lt _ hj) (by simpa using hn)
  have e := first h hm (he.preimage (msw 0 i)) loc low
  have ee : sw 0 i ⁻¹' (E ∩ {w | w i m < t}) = sw 0 i ⁻¹' E ∩ {w | w 0 m < t} := by
    ext w; simp [sw, Equiv.swap_apply_of_ne_of_ne (by omega : m ≠ 0) hi.ne']
  rw [← ee, measureReal_def, law_swap h _ _ (he.inter (measurableSet_lt (by fun_prop) measurable_const)),
    measureReal_def, law_swap h _ _ he] at e
  exact e

private lemma growth {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (u : ℕ → ℝ)
    (hu : 0 < u n) (hu1 : ∀ m, u m ≤ 1) (hu0 : ∀ m, 0 ≤ u m)
    (recU : ∀ m ≥ n, u (m+1) = u m * ((m : ℝ) - 1 + p) / m) :
    ∃ m ≥ n, 1 < ((m : ℝ) - n) * u m := by
  by_contra! h
  let b := fun m : ℕ => ((m : ℝ) - 1) * u m
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hb : 0 < b n := mul_pos (by linarith) hu
  have dif : ∀ m ≥ n, b (m+1) = b m + p * u m := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    unfold b; rw [recU m hm]; push_cast; field_simp; ring
  have mono : ∀ m ≥ n, b n ≤ b m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => rw [dif m hm]; exact ih.trans (le_add_of_nonneg_right (mul_nonneg hp.le (hu0 m)))
  let d := p * b n / n
  have hd : 0 < d := by unfold d; positivity
  have lower : ∀ k : ℕ, d * (∑ i ∈ range k, (1 / (i + 1) : ℝ)) ≤ b (n+k) := by
    intro k
    induction k with
    | zero => simpa using hb.le
    | succ k ih =>
      rw [sum_range_succ, mul_add, ← Nat.add_assoc, dif _ (by omega)]
      refine add_le_add ih ?_
      unfold d
      have hh := mono (n+k) (by omega)
      have hk : b n ≤ (n : ℝ) * (k + 1) * u (n+k) := by
        refine hh.trans (mul_le_mul_of_nonneg_right ?_ (hu0 _))
        push_cast; nlinarith
      rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hk hp.le]
  obtain ⟨k,hk⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    ((n : ℝ) / d)).exists
  have hh := ((div_lt_iff₀ hd).mp hk)
  rw [mul_comm] at hh
  have bad := hh.trans_le (lower k)
  unfold b at bad
  nlinarith [h (n+k) (by omega), mul_le_mul_of_nonneg_left (hu1 (n+k)) (sub_nonneg.mpr hn'.le)]

/-- A positive finite pattern with row i below t can be realized together
with a copy of that row at the next vertex, the two vertices also below t. -/
theorem duplicate (h : GGArray P z) {n i : ℕ} (hn : 2 ≤ n) (hi : i < n)
    {E : Set Arr} (he : MeasurableSet E) (hl : LocalOn n E) (hpos : 0 < (law P z).real E)
    {t : ℝ} (hp : 0 < P.real (z 0 1 ⁻¹' Set.Iio t))
    (hb : ∀ w ∈ E, ∀ j < n, j ≠ i → w i j < t) :
    0 < (law P z).real (E ∩ sw i n ⁻¹' E ∩ {w | w i n < t}) := by
  let μ := law P z
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (measurable_arr h).aemeasurable).2 inferInstance
  let U := fun m : ℕ => E ∩ {w : Arr | ∀ j < m, j ≠ i → w i j < t}
  have um : ∀ m, MeasurableSet (U m) := by
    intro m
    unfold U
    refine he.inter ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) measurable_const
  have ue : U n = E := Set.inter_eq_self_of_subset_left fun w hw => hb w hw
  have ur : ∀ m ≥ n, μ.real (U (m+1)) = μ.real (U m) * ((m : ℝ) - 1 +
      P.real (z 0 1 ⁻¹' Set.Iio t)) / m := by
    intro m hm
    have e : U (m+1) = U m ∩ {w | w i m < t} := by
      ext w
      exact ⟨fun hw => ⟨⟨hw.1, fun j hj => hw.2 j (by omega)⟩, hw.2 m (by omega) (by omega)⟩,
        fun hw => ⟨hw.1.1, fun j hj hji => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
          · exact hw.1.2 j hj hji
          · exact hw.2⟩⟩
    rw [e]
    refine step h (hn.trans hm) (hi.trans_le hm) (um m) ?_ (fun _ hw => hw.2)
    intro w v eq hw
    exact ⟨hl w v (fun a b ha hb => eq a b (by omega) (by omega)) hw.1,
      fun j hj hji => (eq i j (by omega) hj hji.symm) ▸ hw.2 j hj hji⟩
  obtain ⟨m,hm,hbig⟩ := growth hn hp (fun m => μ.real (U m)) (by rw [ue]; exact hpos)
    (fun m => (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (fun _ => measureReal_nonneg) ur
  let F := fun k => sw i k ⁻¹' U m
  have fm : ∀ k, MeasurableSet (F k) := fun k => (um m).preimage (msw _ _)
  have fe : ∀ k, μ.real (F k) = μ.real (U m) := fun k =>
    congrArg ENNReal.toReal (law_swap h i k (um m))
  let D := E ∩ sw i n ⁻¹' E ∩ {w | w i n < t}
  have dm : MeasurableSet D := (he.inter (he.preimage (msw i n))).inter
    (measurableSet_lt (by fun_prop) measurable_const)
  by_contra! hbad
  have null : μ D = 0 := (measureReal_eq_zero_iff (measure_ne_top μ D)).mp
    (le_antisymm hbad measureReal_nonneg)
  have dis : Set.Pairwise (↑(Ico n m)) (fun k l => AEDisjoint μ (F k) (F l)) := by
    intro k hk l hl' hkl
    obtain ⟨hnk,hkm⟩ := mem_Ico.mp hk
    obtain ⟨hnl,hlm⟩ := mem_Ico.mp hl'
    have hz : μ (sw i k ⁻¹' (sw n l ⁻¹' D)) = 0 := by
      rw [show μ = law P z from rfl, law_swap h _ _ (dm.preimage (msw n l)), law_swap h _ _ dm]
      exact null
    refine measure_mono_null (s := F k ∩ F l) ?_ hz
    intro w hw
    have hk' : sw i k w ∈ U m := hw.1
    have hl'' : sw i l w ∈ U m := hw.2
    have fix : ∀ a < n, Equiv.swap n l a = a := fun a ha =>
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have rep : ∀ a < n, Equiv.swap i k (Equiv.swap n l (Equiv.swap i n a)) = Equiv.swap i l a := by
      intro a ha
      by_cases e : a = i
      · subst a; simp [Equiv.swap_apply_of_ne_of_ne (by omega : l ≠ i) hkl.symm]
      simp only [Equiv.swap_apply_def]; split_ifs <;> omega
    refine ⟨⟨hl (sw i k w) (sw n l (sw i k w)) ?_ hk'.1,
      hl (sw i l w) (sw i n (sw n l (sw i k w))) ?_ hl''.1⟩, ?_⟩
    · intro a b ha hb _; simp only [sw, fix a ha, fix b hb]
    · intro a b ha hb _; simp only [sw, rep a ha, rep b hb]
    · change sw i k w (Equiv.swap n l i) (Equiv.swap n l n) < t
      rw [fix i hi, Equiv.swap_apply_left]
      exact hk'.2 l hlm (by omega)
  have bound : μ.real (⋃ k ∈ Ico n m, F k) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [measureReal_biUnion_finset₀ dis (fun k _ => (fm k).nullMeasurableSet)] at bound
  simp only [fe, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm] at bound
  exact hbig.not_ge bound

end GaussianComparison.Static.Dup
