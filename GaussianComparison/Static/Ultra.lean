import GaussianComparison.Static.Duplication

/-! Scalar ultrametricity via duplication of the two ends of a maximal edge. -/
open MeasureTheory Finset Matrix Filter Topology
noncomputable section
namespace GaussianComparison.Static.Dup

-- Vertex 0 is fixed. Odd vertices copy 1 and positive even vertices copy 2.
private def color (i : ℕ) : ℕ := if i = 0 then 0 else if i % 2 = 1 then 1 else 2
private def cell (a b d t : ℝ) (i j : ℕ) : Set ℝ :=
  Set.Iio t ∩ (if i = 0 ∧ j = 1 then Set.Ioi d else
    if i = 0 ∧ j = 2 then Set.Iio b else
    if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then Set.Ioi a else Set.univ)

private def pat (a b d t : ℝ) (n : ℕ) : Set Arr :=
  {w | ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → w i j ∈ cell a b d t (color i) (color j)}

private lemma pat_open (a b d t : ℝ) (n : ℕ) : IsOpen (pat a b d t n) := by
  unfold pat
  simp only [Set.ofPred_forall]
  refine isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ =>
    isOpen_iInter_of_finite fun _ => ?_
  have h : IsOpen (cell a b d t (color i) (color j)) := by
    unfold cell
    refine isOpen_Iio.inter ?_
    split_ifs <;> first | exact isOpen_Ioi | exact isOpen_Iio | exact isOpen_univ
  exact h.preimage (show Continuous (fun w : Arr => w i j) by fun_prop)

private lemma extend {a b d t : ℝ} {n i : ℕ} (hi : i < n) (hc : color i = color n)
    (hn : 3 ≤ n) {w : Arr} (sym : ∀ j k, w j k = w k j)
    (hw : w ∈ pat a b d t n) (hv : sw i n w ∈ pat a b d t n) (ht : w i n < t) :
    w ∈ pat a b d t (n+1) := by
  have self : cell a b d t (color n) (color n) = Set.Iio t := by
    have h : color n ≠ 0 := by unfold color; split_ifs <;> omega
    simp [cell, h]
  intro j hj k hk hjk
  rw [mem_range] at hj hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk|rfl
  · exact hw _ (mem_range.mpr hj) _ (mem_range.mpr hk) hjk
  · by_cases h : j = i
    · subst j; rw [hc, self]; exact ht
    simpa [sw, Equiv.swap_apply_of_ne_of_ne h hj.ne, hc] using
      hv j (mem_range.mpr hj) i (mem_range.mpr hi) h
  · by_cases h : k = i
    · subst k; rw [hc, self, sym]; exact ht
    simpa [sw, Equiv.swap_apply_of_ne_of_ne h hk.ne, hc] using
      hv i (mem_range.mpr hi) k (mem_range.mpr hk) (Ne.symm h)
  · exact (hjk rfl).elim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {z : ℕ → ℕ → Ω → ℝ}

private lemma grow (h : GGArray P z) {a b d t : ℝ}
    (h3 : 0 < (law P z).real (pat a b d t 3)) :
    ∀ n ≥ 3, 0 < (law P z).real (pat a b d t n) := by
  have hm : Measurable (arr z) := measurable_arr h
  have hp : 0 < P.real (z 0 1 ⁻¹' Set.Iio t) := by
    rw [law, measureReal_def, Measure.map_apply hm (pat_open _ _ _ _ _).measurableSet] at h3
    exact h3.trans_le (measureReal_mono (μ := P) (s₁ := arr z ⁻¹' pat a b d t 3)
      fun ω hw => (hw 0 (by decide) 1 (by decide) (by decide)).1)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h3
  | succ n hn ih =>
    let i := color n
    have hi : i < n := by unfold i color; split_ifs <;> omega
    have hc : color i = color n := by
      unfold i; unfold color; split_ifs <;> omega
    have hl : LocalOn n (pat a b d t n) := by
      intro w v eq hw j hj k hk hjk
      rw [← eq j k (mem_range.mp hj) (mem_range.mp hk) hjk]
      exact hw j hj k hk hjk
    have he := (pat_open a b d t n).measurableSet
    have hd := duplicate h (by omega : 2 ≤ n) hi he hl ih hp
      (fun w hw j hj hj' => (hw i (mem_range.mpr hi) j (mem_range.mpr hj) hj'.symm).1)
    have hm' : MeasurableSet {w : Arr | w i n < t} := measurableSet_lt (by fun_prop) measurable_const
    rw [law, measureReal_def, Measure.map_apply hm ((he.inter (he.preimage (msw i n))).inter hm')] at hd
    rw [law, measureReal_def, Measure.map_apply hm (pat_open _ _ _ _ _).measurableSet]
    refine hd.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hw => ?_))
    exact extend hi hc hn (fun j k => h.symm j k ω) hw.1.1 hw.1.2 hw.2

-- Test the Gram matrix on weights (-K, 1,...,1, -1,...,-1).
private lemma gram {m : ℕ} {w : Arr} {c a b d t K : ℝ}
    (ps : (Matrix.of fun i j : Fin (2*m+1) => w i j).PosSemidef)
    (diag : ∀ i, w i i = c) (sym : ∀ i j, w i j = w j i)
    (hw : w ∈ pat a b d t (2*m+1)) (hK : 0 < K) :
    0 ≤ K^2*c + 2*(m : ℝ)*(c - t + m*(t-a) - K*(d-b)) := by
  let L : Fin m → ℕ := fun i => 2*i.val+1
  let R : Fin m → ℕ := fun i => 2*i.val+2
  have hl : ∀ i, L i ∈ range (2*m+1) := fun i => mem_range.mpr (by unfold L; omega)
  have hr : ∀ i, R i ∈ range (2*m+1) := fun i => mem_range.mpr (by unfold R; omega)
  have h0 : 0 ∈ range (2*m+1) := mem_range.mpr (by omega)
  have cl : ∀ i, color (L i) = 1 := by intro i; unfold color L; split_ifs <;> omega
  have cr : ∀ i, color (R i) = 2 := by intro i; unfold color R; split_ifs <;> omega
  have left : ∀ i, d ≤ w 0 (L i) := by
    intro i
    have h := (hw 0 h0 _ (hl i) (by unfold L; omega)).2
    exact (show d < w 0 (L i) by simpa [cl, show color 0 = 0 by rfl] using h).le
  have right : ∀ i, w 0 (R i) ≤ b := by
    intro i
    have h := (hw 0 h0 _ (hr i) (by unfold R; omega)).2
    exact (show w 0 (R i) < b by simpa [cr, show color 0 = 0 by rfl] using h).le
  have cross : ∀ i j, a ≤ w (L i) (R j) := by
    intro i j
    have h := (hw _ (hl i) _ (hr j) (by unfold L R; omega)).2
    exact (show a < w (L i) (R j) by simpa [cl, cr] using h).le
  have same (f : Fin m → ℕ) (hf : ∀ i, f i ∈ range (2*m+1)) (hin : Function.Injective f)
      (i : Fin m) : (∑ j, w (f i) (f j)) ≤ c - t + m*t := by
    calc
      _ ≤ ∑ j : Fin m, ((if j = i then c - t else 0) + t) := by
        refine sum_le_sum fun j _ => ?_
        by_cases e : j = i
        · subst j; simp [diag]
        simpa [e] using (hw _ (hf i) _ (hf j) (hin.ne (Ne.symm e))).1.le
      _ = _ := by simp [sum_add_distrib]
  let I := Unit ⊕ Fin m ⊕ Fin m
  let f : I → Fin (2*m+1) := Sum.elim (fun _ => ⟨0,mem_range.mp h0⟩)
    (Sum.elim (fun i => ⟨L i,mem_range.mp (hl i)⟩) (fun i => ⟨R i,mem_range.mp (hr i)⟩))
  let v : I → ℝ := Sum.elim (fun _ => -K) (Sum.elim (fun _ => 1) (fun _ => -1))
  have hs := (ps.submatrix f).dotProduct_mulVec_nonneg v
  let D := fun i => w i 0 * -K + ((∑ j, w i (L j)) - ∑ j, w i (R j))
  have hs' : 0 ≤ -K * D 0 + ((∑ i, D (L i)) + ∑ i, -D (R i)) := by
    simpa [I, dotProduct, mulVec, Pi.star_apply, Fintype.sum_sum_type, f, v, D, sub_eq_add_neg] using hs
  have ls : (m : ℝ)*d ≤ ∑ j, w 0 (L j) := by
    simpa using sum_le_sum (s := univ) (fun j _ => left j)
  have rs : (∑ j, w 0 (R j)) ≤ (m : ℝ)*b := by
    simpa using sum_le_sum (s := univ) (fun j _ => right j)
  have dl : ∀ i, D (L i) ≤ -K*d + (c-t+m*t-m*a) := by
    intro i
    have x : (m : ℝ)*a ≤ ∑ j, w (L i) (R j) := by simpa using sum_le_sum (s := univ) (fun j _ => cross i j)
    unfold D; rw [sym (L i) 0]
    nlinarith [same L hl (by intro i j e; unfold L at e; omega) i, left i]
  have dr : ∀ i, -D (R i) ≤ K*b + (c-t+m*t-m*a) := by
    intro i
    have x : (m : ℝ)*a ≤ ∑ j, w (R i) (L j) := by
      simp_rw [fun j => sym (R i) (L j)]
      simpa using sum_le_sum (s := univ) (fun j _ => cross j i)
    unfold D; rw [sym (R i) 0]
    nlinarith [same R hr (by intro i j e; unfold R at e; omega) i, right i]
  have sl := sum_le_sum (s := univ) fun i _ => dl i
  have sr := sum_le_sum (s := univ) fun i _ => dr i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sl sr
  have d0 : -K * D 0 ≤ -K * (c * -K + (m*d-m*b)) := by
    unfold D; rw [diag]; exact mul_le_mul_of_nonpos_left (by linarith) (by linarith)
  exact (hs'.trans (add_le_add d0 (add_le_add sl sr))).trans_eq (by ring)

omit [IsProbabilityMeasure P] in
lemma swap_support (h : GGArray P z) {w : Arr} (hw : w ∈ (law P z).support) (i j : ℕ) :
    sw i j w ∈ (law P z).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hu
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp hu
  refine lt_of_lt_of_le ?_ (measure_mono hv)
  rw [← law_swap h i j ho.measurableSet]
  have hc : Continuous (sw i j) := by unfold sw; fun_prop
  exact (Measure.mem_support_iff_forall _).mp hw _ ((ho.preimage hc).mem_nhds hm)

private lemma no_bad (h : GGArray P z) {c : ℝ} (hc : 0 < c) (hd : ∀ i ω, z i i ω = c)
    (ps : ∀ n ω, (Matrix.of fun i j : Fin n => z i j ω).PosSemidef)
    {w : Arr} (hw : w ∈ (law P z).support) (sym : ∀ i j, w i j = w j i)
    (hy : w 0 2 < w 0 1) (hx : w 0 1 ≤ w 1 2) : False := by
  obtain ⟨b,hb,hb'⟩ := exists_between hy
  obtain ⟨d,hbd,hd'⟩ := exists_between hb'
  let q := w 1 2
  obtain ⟨K,hK⟩ := exists_gt (max 0 ((c - q + 4) / (d-b)))
  have hk0 := (le_max_left _ _).trans_lt hK
  have hk := (div_lt_iff₀ (sub_pos.mpr hbd)).mp ((le_max_right _ _).trans_lt hK)
  obtain ⟨m,hm⟩ := exists_nat_gt (K^2*c)
  have hm0 : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm1 : 0 < m := by exact_mod_cast hm0
  let t := q + 1/m
  let a := q - 1/m
  have hqt : w 1 2 < t := lt_add_of_pos_right _ (by positivity)
  have haq : a < w 1 2 := sub_lt_self _ (by positivity)
  have h3 : w ∈ pat a b d t 3 := by
    intro i hi j hj hij
    rw [mem_range] at hi hj
    have e10 := sym 1 0
    have e20 := sym 2 0
    have e21 := sym 2 1
    interval_cases i <;> interval_cases j <;> first | contradiction |
      (norm_num [cell, color]; constructor <;> linarith) | (norm_num [cell, color]; linarith)
  have pos := (Measure.mem_support_iff_forall _).mp hw _ ((pat_open _ _ _ _ _).mem_nhds h3)
  have : IsProbabilityMeasure (law P z) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_arr h).aemeasurable).2 inferInstance
  have big := grow h (ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)) (2*m+1) (by omega)
  rw [law, measureReal_def, Measure.map_apply (show Measurable (arr z) from measurable_arr h)
    (pat_open _ _ _ _ _).measurableSet] at big
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero (ENNReal.toReal_pos_iff.mp big).1.ne'
  have hg := gram (w := arr z ω) (ps (2*m+1) ω) (fun i => hd i ω) (fun i j => h.symm i j ω)
    (show arr z ω ∈ pat a b d t (2*m+1) from hω) hk0
  have he : (m : ℝ)*(t-a) = 2 := by unfold t a; field_simp; ring
  rw [he] at hg
  have hh : c - t + 2 - K*(d-b) < -1 := by unfold t; linarith [one_div_pos.mpr hm0]
  nlinarith [mul_lt_mul_of_pos_left hh hm0]

/-- At every symmetric support point, unequal overlaps with the anchor
force the third overlap to be the smaller one. -/
theorem ultra_support (h : GGArray P z) {c : ℝ} (hc : 0 < c) (hd : ∀ i ω, z i i ω = c)
    (ps : ∀ n ω, (Matrix.of fun i j : Fin n => z i j ω).PosSemidef)
    {w : Arr} (hw : w ∈ (law P z).support) (sym : ∀ i j, w i j = w j i)
    (hy : w 0 2 < w 0 1) : w 1 2 = w 0 2 := by
  have hq := lt_of_not_ge (no_bad h hc hd ps hw sym hy)
  have h2 := swap_support h hw 0 2
  have hs : ∀ i j, sw 0 2 w i j = sw 0 2 w j i := fun i j => sym _ _
  rcases lt_trichotomy (w 1 2) (w 0 2) with e|e|e
  · have h3 := swap_support h h2 1 2
    exfalso
    apply no_bad h hc hd ps h3 (fun i j => hs _ _)
    · simpa [sw, Equiv.swap_apply_def, sym 2 1, sym 2 0]
    · simpa [sw, Equiv.swap_apply_def, sym 2 0] using hy.le
  · exact e
  · exfalso
    apply no_bad h hc hd ps h2 hs
    · simpa [sw, Equiv.swap_apply_def, sym 2 1, sym 2 0] using e
    · simpa [sw, Equiv.swap_apply_def, sym 2 1, sym 1 0] using hq.le

end GaussianComparison.Static.Dup
