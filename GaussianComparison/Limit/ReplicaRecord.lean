/- The record law of a word chosen from an actual random code. -/
import GaussianComparison.Limit.ReplicaRadius

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica

variable {p n m : ℕ}

theorem rad_pos (hp : 0 < p) : ∀ᵐ z ∂gaussPi p, 0 < rad z := by
  let i : Fin p := ⟨0,hp⟩
  have hn : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := gaussianReal 0 1) (0:ℝ))
  filter_upwards [(measurePreserving_eval (fun _ : Fin p => gaussianReal (0:ℝ) 1) i).quasiMeasurePreserving.ae hn]
    with z hz
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hz) (single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i))

def coord (o : Fin p) (z : Fin p → ℝ) := z o ^ 2 / rad z
def other (o : Fin (p+1)) (z : Fin (p+1) → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => if k = o then 0 else coord k z)

def record (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ) (z : Fin (p+1) → ℝ) : Record :=
  ![l,ray o l d z,coord o z,other o z]

theorem coord_unit (o : Fin p) (z : Fin p → ℝ) : coord o z ∈ Icc (0:ℝ) 1 := by
  have h := rad_nn z
  exact ⟨div_nonneg (sq_nonneg _) h, div_le_one_of_le₀
    (single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ o)) h⟩

theorem other_unit (o : Fin (p+1)) (z : Fin (p+1) → ℝ) : other o z ∈ Icc (0:ℝ) 1 := by
  unfold other
  constructor
  · exact le_trans (by simp : (0:ℝ) ≤ if o = o then 0 else coord o z)
      (Finset.le_sup' (fun k => if k = o then 0 else coord k z) (Finset.mem_univ o))
  · apply Finset.sup'_le
    intro k _
    split
    · norm_num
    · exact (coord_unit k z).2

theorem record_meas (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ) : Measurable (record o l d) := by
  have ht : Measurable (other o) := by
    have hh : ∀ k ∈ Finset.univ, Measurable (fun z => if k = o then (0:ℝ) else coord k z) := by
      intro k _
      by_cases h : k = o
      · simp [h]
      · simp only [h,↓reduceIte]; unfold coord rad; fun_prop
    have he := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty hh
    convert he using 1
    funext z; simp [other,Finset.sup'_apply]
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact measurable_const
  · exact (show Measurable (ray o l d) by unfold ray; fun_prop)
  · exact (show Measurable (coord o) by unfold coord rad; fun_prop)
  · exact ht

theorem record_bad (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    record o l d ⁻¹' {r | ε < |r 2 - B| ∨ ε < r 3} = bad o B ε := by
  ext z
  change (ε < |coord o z-B| ∨ ε < other o z) ↔
    (ε < |coord o z-B| ∨ ∃ j, ε < coord (o.succAbove j) z)
  rw [other, Finset.lt_sup'_iff]
  apply or_congr_right
  constructor
  · rintro ⟨i,_,hi⟩
    split at hi
    · linarith
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ‹i ≠ o›
      exact ⟨k,hi⟩
  · rintro ⟨j,hj⟩
    exact ⟨o.succAbove j, Finset.mem_univ _, by simpa [Fin.succAbove_ne] using hj⟩

def selected (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ) (M : ℝ) (f : ℝ → ℝ) :=
  ((gaussPi (p+1)).withDensity (fun z => ENNReal.ofReal (M * f (ray o l d z)))).map
    (record o l d)

theorem selected_int (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ)
    {M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {g : Record → ℝ} (hg : Measurable g) :
    (∫ r, g r ∂selected o l d M f) =
    M * ∫ z, f (ray o l d z) * g (record o l d z) ∂gaussPi (p+1) := by
  have hr : Measurable (ray o l d) := by unfold ray; fun_prop
  have hm : Measurable fun z => ENNReal.ofReal (M * f (ray o l d z)) := by fun_prop
  rw [selected,integral_map (record_meas ..).aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _,
    ← integral_const_mul]
  simp only [ENNReal.toReal_ofReal (mul_nonneg hM (hn _)),smul_eq_mul,mul_assoc]

theorem selected_event {dimB : ℕ → ℕ} (s : Band dimB) (j : ℕ)
    {M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {A : Set Record} (ha : MeasurableSet A) :
    (selected (s.o j) (s.l j) (s.d j) M f).real A =
    M * s.test j f (record (s.o j) (s.l j) (s.d j) ⁻¹' A) := by
  rw [← integral_indicator_one ha, selected_int _ _ _ hM hf hn (measurable_one.indicator ha)]
  unfold Band.test
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : record (s.o j) (s.l j) (s.d j) z ∈ A <;> simp [h]

theorem selected_prob {dimB : ℕ → ℕ} (s : Band dimB) (j : ℕ)
    {M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (h : M * s.test j f Set.univ = 1) :
    IsProbabilityMeasure (selected (s.o j) (s.l j) (s.d j) M f) := by
  let μ := selected (s.o j) (s.l j) (s.d j) M f
  have ht : μ.real Set.univ = 1 := by
    simpa only [Set.preimage_univ,h] using selected_event s j hM hf hn MeasurableSet.univ
  constructor
  change μ Set.univ = 1
  have hfin : μ Set.univ ≠ ⊤ := by
    intro he
    rw [measureReal_def,he,ENNReal.toReal_top] at ht
    norm_num at ht
  exact (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.one_ne_top).mp (by simpa [measureReal_def] using ht)

theorem selected_ae (o : Fin (p+1)) (l : ℝ) (d : Fin p → ℝ) (M : ℝ) (f : ℝ → ℝ)
    {P : Record → Prop} (hp : MeasurableSet {r | P r})
    (h : ∀ᵐ z ∂gaussPi (p+1), P (record o l d z)) :
    ∀ᵐ r ∂selected o l d M f, P r := by
  rw [selected,ae_map_iff (record_meas ..).aemeasurable hp]
  rw [ae_iff] at h ⊢
  exact withDensity_absolutelyContinuous _ _ h

/- Selection without abstract probability-law hypotheses. -/
set_option maxHeartbeats 800000 in
def of_weight {dimB : ℕ → ℕ} (s : Band dimB) {l q : ℝ} (f : ℕ → ℝ → ℝ) (M : ℕ → ℝ)
    (hf : ∀ j, Continuous (f j) ∧ Antitone (f j) ∧ ∀ x, f j x ∈ Icc (0:ℝ) 1)
    (hm : ∀ j, 0 ≤ M j) (hn : ∀ j, M j * s.test j (f j) Set.univ = 1)
    (hloc : Tendsto (fun j => M j * s.test j (f j) (s.inside j)ᶜ) atTop (𝓝 0))
    (hL : Tendsto s.l atTop (𝓝 l)) (hb : Tendsto s.b atTop (𝓝 q)) (hc : Tendsto s.c atTop (𝓝 q)) :
    Selection s l q where
  f := f
  M := M
  μ j := selected (s.o j) (s.l j) (s.d j) (M j) (f j)
  prob j := selected_prob s j (hm j) (hf j).1.measurable (fun x => ((hf j).2.2 x).1) (hn j)
  hc j := (hf j).1
  hf j := (hf j).2.1
  hb j := (hf j).2.2
  hm := hm
  norm := hn
  localisation := hloc
  bottom := hL
  lower := hb
  upper := hc
  spec := by
    filter_upwards with j
    apply selected_ae
    · exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
        (measurableSet_le measurable_const (measurable_pi_apply _))
    exact ae_of_all _ fun z => ⟨rfl,(other_unit _ z).1⟩
  qlaw j := selected_event s j (hm j) (hf j).1.measurable (fun x => ((hf j).2.2 x).1)
    (A := {z | z 1 ∉ Icc (s.b j) (s.c j)}) (((measurable_pi_apply 1) measurableSet_Icc).compl)
  angular := by
    intro j ε he
    have hh : MeasurableSet {z : Record | ε < |z 2 - (1-s.h)| ∨ ε < z 3} :=
      by
        change MeasurableSet ({z : Record | ε < |z 2 - (1-s.h)|} ∪ {z : Record | ε < z 3})
        apply MeasurableSet.union
        · apply measurableSet_lt <;> fun_prop
        · apply measurableSet_lt <;> fun_prop
    rw [selected_event s j (hm j) (hf j).1.measurable (fun x => ((hf j).2.2 x).1) hh,
      record_bad _ _ _ _ he]

theorem ray_bounds {o : Fin (p+1)} {l L U : ℝ} {d : Fin p → ℝ}
    (hd : ∀ i, dfull o l d i ∈ Icc L U) {z : Fin (p+1) → ℝ} (hz : 0 < rad z) :
    ray o l d z ∈ Icc L U := by
  unfold ray
  unfold rad at hz
  rw [Set.mem_Icc, le_div_iff₀ hz, div_le_iff₀ hz,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i).1 (sq_nonneg _),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i).2 (sq_nonneg _)⟩

theorem selected_bounds {o : Fin (p+1)} {l L U : ℝ} {d : Fin p → ℝ}
    (hd : ∀ i, dfull o l d i ∈ Icc L U) (M : ℝ) (f : ℝ → ℝ) :
    ∀ᵐ r ∂selected o l d M f, r ∈ Icc ![L,L,0,0] ![U,U,1,1] := by
  apply selected_ae _ _ _ _ _ measurableSet_Icc
  filter_upwards [rad_pos (Nat.succ_pos p)] with z hz
  have hh : l ∈ Icc L U := by simpa [dfull,ins] using hd o
  have hq := ray_bounds hd hz
  have hu := coord_unit o z
  have hv := other_unit o z
  constructor
  · intro i; fin_cases i
    · exact hh.1
    · exact hq.1
    · exact hu.1
    · exact hv.1
  · intro i; fin_cases i
    · exact hh.2
    · exact hq.2
    · exact hu.2
    · exact hv.2

end GaussianComparison.Limit.Replica
