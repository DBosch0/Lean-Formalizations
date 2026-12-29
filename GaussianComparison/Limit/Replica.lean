/- Paper III. Gibbs selection in the condensed phase, in spectral coordinates. -/
import GaussianComparison.Limit.RootCond
import GaussianComparison.Gaussian.IBP

open Real MeasureTheory Set Filter Topology Finset ProbabilityTheory
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Limit.Replica

-- l is the lowest eigenvalue and D is the unnormalised bulk excess.
def energy (l D S z : ℝ) := √(l + D / (z^2 + S))
def mass (S z : ℝ) := z^2 / (z^2 + S)
def weight (b Z x : ℝ) := 1 / (1 + Z * exp (b*x))
def score (l D S z : ℝ) := mass S z * (D / (z^2 + S)) / energy l D S z

private theorem w_bounds {Z : ℝ} (hZ : 0 ≤ Z) (b x : ℝ) :
    0 ≤ weight b Z x ∧ weight b Z x ≤ 1 := by
  unfold weight
  exact ⟨by positivity, div_le_self zero_le_one (by simp; positivity)⟩

private theorem score_bounds {l D S : ℝ} (hl : 0 < l) (hD : 0 ≤ D) (hS : 0 < S) (z : ℝ) :
    0 ≤ score l D S z ∧ score l D S z ≤ D / S / √l := by
  have ht : 0 < z^2 + S := by positivity
  have ha : mass S z ≤ 1 := by unfold mass; rw [div_le_iff₀ ht]; linarith
  unfold score energy
  refine ⟨by unfold mass; positivity, div_le_div₀ (by positivity) ?_ (by positivity) ?_⟩
  · exact (mul_le_of_le_one_left (by positivity) ha).trans
      (div_le_div_of_nonneg_left hD hS (by nlinarith))
  · exact sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

private theorem diff_weight {l D S Z : ℝ} (hl : 0 < l) (hD : 0 ≤ D) (hS : 0 < S)
    (hZ : 0 ≤ Z) (b z : ℝ) :
    HasDerivAt (fun t => t * weight b Z (energy l D S t))
      (weight b Z (energy l D S z) + b * score l D S z *
        weight b Z (energy l D S z) * (1 - weight b Z (energy l D S z))) z := by
  have ht : 0 < z^2 + S := by positivity
  have hu : 0 < l + D / (z^2 + S) := by positivity
  have hx := (((hasDerivAt_const z D).div (((hasDerivAt_id' z).pow 2).add_const S) ht.ne').const_add l).sqrt hu.ne'
  have hw := (hasDerivAt_const z (1 : ℝ)).div (((hx.const_mul b).exp.const_mul Z).const_add 1) (by dsimp; positivity)
  unfold score mass energy weight
  convert (hasDerivAt_id' z).mul hw using 1
  dsimp
  field_simp
  ring

/-- Conditional on the entire bulk and every competing codeword. -/
theorem stein_weight {l D S Z : ℝ} (hl : 0 < l) (hD : 0 ≤ D) (hS : 0 < S)
    (hZ : 0 ≤ Z) (b : ℝ) :
    let w := fun z => weight b Z (energy l D S z)
    (∫ z, z * (z * w z) ∂gaussianReal 0 1) =
      ∫ z, w z + b * score l D S z * w z * (1 - w z) ∂gaussianReal 0 1 := by
  intro w
  have hw : Measurable w := by unfold w weight energy; fun_prop
  have hi := (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have hi2 : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  have hw1 : ∀ z, |w z| ≤ 1 := fun z => abs_le.mpr
    ⟨by linarith [(w_bounds hZ b (energy l D S z)).1], (w_bounds hZ b _).2⟩
  apply stein_gauss (diff_weight hl hD hS hZ b)
  · refine hi2.mono' (by unfold weight energy; fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, ← mul_assoc, ← pow_two, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (hw1 z)
  · refine (integrable_const (1 + |b| * (D / S / √l))).mono' ?_ (ae_of_all _ fun z => ?_)
    · unfold weight score mass energy; fun_prop
    rw [Real.norm_eq_abs]
    refine (abs_add_le ..).trans (add_le_add (hw1 z) ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (score_bounds hl hD hS z).1]
    have h1 : |1 - w z| ≤ 1 := by
      obtain ⟨a,c⟩ := w_bounds hZ b (energy l D S z)
      unfold w; rw [abs_le]; constructor <;> linarith
    have := (score_bounds hl hD hS z).1
    exact (mul_le_of_le_one_right (by positivity) h1).trans
      ((mul_le_of_le_one_right (by positivity) (hw1 z)).trans
        (mul_le_mul_of_nonneg_left (score_bounds hl hD hS z).2 (abs_nonneg _)))
  · refine (hi.integrable one_le_two).norm.mono' (by unfold weight energy; fun_prop) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw1 z)

/-- Transfer a uniform window estimate through the actual one-site Gibbs weight.
The lower buffer [a,b] avoids ever needing estimates for arbitrarily thin shells. -/
theorem select_window {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hq : Measurable q) {B : Set Ω} (hB : MeasurableSet B)
    {a b c ε : ℝ} (hab : a ≤ b) (he : 0 ≤ ε)
    {f : ℝ → ℝ} (hc : Continuous f) (hf : Antitone f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (hw : ∀ r ∈ Icc b c, μ.real (q ⁻¹' Icc a r ∩ B) ≤ ε * μ.real (q ⁻¹' Icc a r)) :
    ∫ y, (q ⁻¹' Icc b c ∩ B).indicator (f ∘ q) y ∂μ ≤ ε * ∫ y, f (q y) ∂μ := by
  let T := q ⁻¹' Icc b c ∩ B
  have ht : MeasurableSet T := (hq measurableSet_Icc).inter hB
  have hi : Integrable (f ∘ q) μ :=
    (integrable_const (1:ℝ)).mono' (hc.measurable.comp hq).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa [abs_of_nonneg (hb (q y)).1] using (hb (q y)).2)
  have hn : 0 ≤ᵐ[μ] (f ∘ q) := ae_of_all _ fun y => (hb _).1
  have hn' : 0 ≤ᵐ[μ] T.indicator (f ∘ q) := ae_of_all _ fun y =>
    Set.indicator_nonneg (fun z _ => (hb _).1) _
  change (∫ y, T.indicator (f ∘ q) y ∂μ) ≤ ε * ∫ y, (f ∘ q) y ∂μ
  rw [(hi.indicator ht).integral_eq_integral_Ioc_meas_le hn'
    (ae_of_all _ fun y => by
      by_cases hy : y ∈ T
      · rw [indicator_of_mem hy]; exact (hb _).2
      · rw [indicator_of_notMem hy]; exact zero_le_one),
    hi.integral_eq_integral_Ioc_meas_le hn (ae_of_all _ fun y => (hb _).2),
    ← MeasureTheory.integral_const_mul]
  have hi' (g : Ω → ℝ) : IntegrableOn (fun t => μ.real {y | t ≤ g y}) (Ioc 0 1) := by
    have hm : Antitone (fun t => μ.real {y | t ≤ g y}) :=
      fun _ _ h => measureReal_mono (fun _ hy => h.trans hy)
    exact (integrableOn_const measure_Ioc_lt_top.ne (C := μ.real univ)).mono'
      hm.measurable.aestronglyMeasurable (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _))
  refine integral_mono_ae (hi' _) ((hi' _).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  let U := Icc b c ∩ f ⁻¹' Ici t
  by_cases hu : U.Nonempty
  · obtain ⟨r, hr, hmax⟩ := (isCompact_Icc.inter_right (isClosed_Ici.preimage hc)).exists_isMaxOn hu
      (f := id) continuousOn_id
    refine le_trans (measureReal_mono ?_) ((hw r hr.1).trans (mul_le_mul_of_nonneg_left
      (measureReal_mono ?_) he))
    · intro y hy
      change t ≤ T.indicator (f ∘ q) y at hy
      have hyT : y ∈ T := by
        by_contra h; rw [indicator_of_notMem h] at hy; exact ht'.1.not_ge hy
      rw [indicator_of_mem hyT] at hy
      exact ⟨⟨hab.trans hyT.1.1, hmax (show q y ∈ U from ⟨hyT.1,hy⟩)⟩,hyT.2⟩
    · intro y hy
      exact le_trans (show t ≤ f r from hr.2) (hf hy.2)
  · have hem : {y | t ≤ T.indicator (f ∘ q) y} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      change t ≤ T.indicator (f ∘ q) y at hy
      by_cases h : y ∈ T
      · rw [indicator_of_mem h] at hy; exact hu ⟨q y, h.1, hy⟩
      · rw [indicator_of_notMem h] at hy; exact ht'.1.not_ge hy
    rw [hem, measureReal_empty]
    exact mul_nonneg he measureReal_nonneg

variable {n : ℕ}

def peak (δ : ℝ) : Set (Fin n → ℝ) := {z | ∃ j, δ * n ≤ z j ^ 2}

private theorem peak_meas (δ : ℝ) : MeasurableSet (peak (n := n) δ) := by
  simp only [peak, ofPred_exists]
  exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const (by fun_prop)

/-- A bound for the largest bulk coordinate, uniform in the choice of upper energy. -/
theorem peak_tail {κ : Fin n → ℝ} {k δ : ℝ} (hk : 0 < k) (hm : ∀ j, k ≤ κ j) (hd : 0 < δ) :
    (tiltPi κ).real (peak δ) ≤ n * ((1 - 2 * (1/4:ℝ)) ^ (-(1/2:ℝ)) *
      exp (-(1/4) * (k * (δ * n)))) := by
  have hh : ∀ j, 0 < κ j := fun j => hk.trans_le (hm j)
  rw [tilt_real_eq hh (peak_meas δ)]
  let V := {x : ℝ | k * (δ * n) ≤ x^2}
  have hv : MeasurableSet V := measurableSet_le measurable_const (by fun_prop)
  refine (measureReal_mono (μ := gaussPi n) (s₂ := ⋃ j : Fin n, (fun w : Fin n → ℝ => w j) ⁻¹' V)
    ?_ (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  · rintro w ⟨j,hj⟩
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rw [sq_tilt (hh j), ← div_eq_inv_mul, le_div_iff₀ (hh j)] at hj
    exact (mul_le_mul_of_nonneg_right (hm j) (by positivity : 0 ≤ δ * n)).trans
      (by rw [mul_comm]; exact hj)
  · conv_rhs => rw [← nsmul_eq_mul, ← Fintype.card_fin n, ← Finset.card_univ, ← Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fin]
    apply Finset.sum_le_sum
    intro j _
    have h := (measurePreserving_eval (fun _ : Fin n => gaussianReal (0:ℝ) 1) j).measure_preimage
      hv.nullMeasurableSet
    rw [measureReal_def, show gaussPi n ((fun w => w j) ⁻¹' V) = _ from h]
    exact gauss_sq_ge_le (t := 1/4) (by norm_num) (by norm_num) _

/-- Simultaneous failure of either desired bound is counted as a bad sample. -/
def bad (i : Fin (n+1)) (m ε : ℝ) : Set (Fin (n+1) → ℝ) :=
  Dset i m ε ∪ {y | ∃ j, ε < y (i.succAbove j) ^ 2 / ∑ k, y k ^ 2}

private theorem bad_incl {i : Fin (n+1)} {l a r m ε δ : ℝ} {d : Fin n → ℝ}
    (ha : 0 < a) (hl : l < a) (hr : a ≤ r) (hd : δ ≤ 1/2) (he : 2*δ ≤ ε)
    (hdev : ∀ z ∈ goodSet (kap d l r) δ, ∀ ζ : ℝ, Aq d l r z ≤ ζ ^ 2 → ζ ^ 2 ≤ Aq' d l a z →
      |ζ ^ 2 / (ζ ^ 2 + ∑ j, z j ^ 2) - m| ≤ ε) :
    Wset i l d a r ∩ bad i m ε ⊆ Wset i l d a r ∩
      blk i ⁻¹' ((goodSet (kap d l r) δ)ᶜ ∪ peak δ) := by
  rintro y ⟨hy,hb|hb⟩
  · exact ⟨hy, Or.inl ((core_incl ha hl hr hdev ⟨hy,hb⟩).2)⟩
  refine ⟨hy, ?_⟩
  obtain ⟨ζ,z,rfl⟩ : ∃ ζ z, y = ins i ζ z :=
    ⟨y i, blk i y, (Fin.insertNth_self_removeNth i y).symm⟩
  rw [Set.mem_preimage, blk_ins]
  by_cases hg : z ∈ goodSet (kap d l r) δ
  · right
    obtain ⟨j,hj⟩ := hb
    rw [sumsq_insertNth, show ins i ζ z (i.succAbove j) = z j by simp [ins]] at hj
    simp only [Wset, Set.mem_ofPred_eq, quad_ins, sumsq_insertNth] at hy
    have hp : 0 < ζ ^ 2 + ∑ j, z j ^ 2 := by
      by_contra! h
      rw [le_antisymm h (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)),div_zero] at hy
      exact ha.not_ge hy.1
    have h1 := ((window_iff hl hr hp).mp hy).1
    change Aq d l r z ≤ _ at h1
    rw [Aq_eq_Cq d (hl.trans_le hr), Cq_eq_cqk] at h1
    rw [lt_div_iff₀ hp] at hj
    refine ⟨j, ?_⟩
    have hn := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hδ : 0 ≤ δ := by
      by_contra! h
      have hh := (abs_nonneg _).trans hg.1
      have hnp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by intro h0; have := j.isLt; omega)
      exact (mul_neg_of_neg_of_pos h hnp).not_ge hh
    have ht : (n:ℝ)/2 ≤ ζ ^ 2 + ∑ j, z j ^ 2 := by nlinarith [(abs_le.mp hg.1).1]
    nlinarith
  · exact Or.inl hg

def tail (n : ℕ) (k δ : ℝ) :=
  2 * exp (-(δ^2 * n / 16)) + 2 * exp (-(k * δ^2 * n / (16 * 2))) +
  n * ((1 - 2 * (1/4:ℝ)) ^ (-(1/2:ℝ)) * exp (-(1/4) * (k * (δ * n))))

def loss (n : ℕ) (k δ : ℝ) :=
  exp 2 * tail n k δ + exp (-(((n:ℝ)+1)/2) + (n:ℝ)/2 * log 2)

def pref := (√(2 * π))⁻¹ * exp (-(3 / 2))

set_option maxHeartbeats 1200000 in
/-- Uniform deterministic estimate. The two conditions involving the endpoints are
local, and the same k, δ and loss work for the whole family of windows. -/
theorem window {i : Fin (n+1)} {l a r h ε δ η k : ℝ} {d : Fin n → ℝ}
    (ha : 0 < a) (hl : l < a) (hr : a < r) (hd : ∀ j, l < d j)
    (hn : 4 ≤ (n:ℝ)+1) (hk : 0 < k) (hm : ∀ j, k ≤ kap d l r j)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hη : η ≤ 1/2) (he : 2*δ ≤ ε)
    (hh : ε < 1-h) (hsize : 1 ≤ (n:ℝ)/2*(1-h-ε))
    (hwidth : 3 ≤ ((r-l)/(a-l)-1)*((n:ℝ)/2))
    (hst : |(∑ j, (kap d l r j)⁻¹) / n - h| ≤ η)
    (hrr : |(r-l)/(a-l)-1| ≤ η)
    (hpert : ∀ x y t u : ℝ, |x-h| ≤ η → |y-1| ≤ η → 0 ≤ t → t ≤ η →
      (x-t)/(1+t) ≤ u → u ≤ (x+t)/(1-t) → |u-h| ≤ ε ∧ |u/y-h| ≤ ε) :
    pref * (√(2*((n:ℝ)+1)))⁻¹ * (1-tail n k δ) *
      (gaussPi (n+1)).real (Wset i l d a r ∩ bad i (1-h) ε) ≤
    √((n:ℝ)+1) * loss n k δ * (gaussPi (n+1)).real (Wset i l d a r) := by
  have hn0 : (0:ℝ) < n := by linarith
  have good := good_props hl hr hd (by exact_mod_cast hn0) hpert hδ hδη (hδη.trans hη) hh hst hrr
  have hM : ∑ j, (kap d l r j)⁻¹ ≤ 2*n := by
    rw [← div_le_iff₀ hn0]; linarith [(abs_le.mp hst).2]
  let κ := kap d l r
  have hκ : ∀ j, 0 < κ j := fun j => hk.trans_le (hm j)
  let G := goodSet κ δ
  have hG := measurableSet_goodSet κ δ
  let B := Gᶜ ∪ peak δ
  have hB : MeasurableSet B := hG.compl.union (peak_meas δ)
  have ht : (tiltPi κ).real B ≤ tail n k δ := by
    refine (measureReal_union_le (μ := tiltPi κ) Gᶜ (peak δ)).trans (add_le_add ?_ (peak_tail hk hm hδ))
    exact tilt_bad_le hκ hk hm (by norm_num : (1:ℝ) ≤ 2) hM hδ (by linarith)
  have hc : 0 < pref := by unfold pref; positivity
  have ht0 := measureReal_nonneg.trans ht
  have hv : 0 ≤ loss n k δ := by unfold loss; positivity
  let P := (n:ℝ)+1
  let K := ∏ j, κ j ^ (-(1/2:ℝ))
  have hK : 0 ≤ K := prod_nonneg fun j _ => rpow_nonneg (hκ j).le _
  let W := Wset i l d a r
  let H := W ∩ bad i (1-h) ε
  have hu : (gaussPi (n+1)).real H ≤ √P * K * loss n k δ := by
    have hu := core_upper (i0 := i) ha hl hr.le hd hB
    rw [Cq_eq_cqk] at hu
    have h1 := measure_mono (μ := gaussPi (n+1)) (bad_incl (i := i) ha hl hr.le
      (hδη.trans hη) he (fun z hz => (good z hz).1))
    have h2 := h1.trans (hu.trans (mul_le_mul_right ((tilt_bad_exp hκ hB hn).trans
      (ENNReal.ofReal_le_ofReal (show _ ≤ loss n k δ by
        unfold loss; exact add_le_add_left (mul_le_mul_of_nonneg_left ht (exp_pos _).le) _))) _))
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at h2
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal (by positivity)] at h3
    exact h3
  have hlow : ∀ z ∈ G, 1 ≤ Aq d l r z ∧ Aq d l r z + 3 ≤ Aq' d l a z ∧ Aq d l r z ≤ 2*P := by
    intro z hz
    obtain ⟨-,h1,h2⟩ := good z hz
    refine ⟨hsize.trans h1, by linarith, (Aq_le_Cq d (hl.trans hr) z).trans ?_⟩
    rw [Cq_eq_cqk]
    change cqk κ z ≤ 2*((n:ℝ)+1)
    nlinarith only [hn0, hδη.trans hη, (abs_le.mp hz.1).2]
  have hL : pref * (√(2*P))⁻¹ * K * (tiltPi κ).real G ≤ (gaussPi (n+1)).real W := by
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (core_lower (i0 := i) hl hr.le hd hG hlow)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hK] at h3
    simpa [measureReal_def, pref, mul_assoc] using h3
  have hQ : 1-tail n k δ ≤ (tiltPi κ).real G := by
    have h1 : (tiltPi κ).real Gᶜ ≤ tail n k δ := (measureReal_mono (μ := tiltPi κ) (s₂ := B) (Set.subset_union_left ..) (measure_ne_top _ _)).trans ht
    rw [measureReal_def, prob_compl_eq_one_sub hG, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top] at h1
    simpa [measureReal_def] using sub_le_comm.mp (by simpa using h1 : 1 - (tiltPi κ G).toReal ≤ tail n k δ)
  calc
    _ ≤ pref * (√(2*P))⁻¹ * (tiltPi κ).real G * (gaussPi (n+1)).real H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) measureReal_nonneg
    _ ≤ pref * (√(2*P))⁻¹ * (tiltPi κ).real G * (√P * K * loss n k δ) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = √P * loss n k δ * (pref * (√(2*P))⁻¹ * K * (tiltPi κ).real G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)

def ray (i : Fin (n+1)) (l : ℝ) (d : Fin n → ℝ) (y : Fin (n+1) → ℝ) :=
  (∑ j, dfull i l d j * y j ^ 2) / (∑ j, y j ^ 2)

private theorem bad_meas (i : Fin (n+1)) (m ε : ℝ) : MeasurableSet (bad i m ε) := by
  apply (measurableSet_Dset ..).union
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (by fun_prop)

set_option maxHeartbeats 600000 in
theorem gibbs_window {i : Fin (n+1)} {l a b c h ε δ η k u : ℝ} {d : Fin n → ℝ}
    (ha : 0 < a) (hl : l < a) (hab : a < b) (hd : ∀ j, l < d j)
    (hn : 4 ≤ (n:ℝ)+1) (hk : 0 < k)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hη : η ≤ 1/2) (he : 2*δ ≤ ε)
    (hh : ε < 1-h) (hsize : 1 ≤ (n:ℝ)/2*(1-h-ε))
    (hwidth : 3 ≤ ((b-l)/(a-l)-1)*((n:ℝ)/2))
    (hs : ∀ r ∈ Icc b c, (∀ j, k ≤ kap d l r j) ∧ |(∑ j, (kap d l r j)⁻¹) / n - h| ≤ η ∧
        |(r-l)/(a-l)-1| ≤ η)
    (hpert : ∀ x y t v : ℝ, |x-h| ≤ η → |y-1| ≤ η → 0 ≤ t → t ≤ η →
      (x-t)/(1+t) ≤ v → v ≤ (x+t)/(1-t) → |v-h| ≤ ε ∧ |v/y-h| ≤ ε)
    (hu : 0 ≤ u) (ht : tail n k δ < 1)
    (hloss : √2 * ((n:ℝ)+1) * loss n k δ ≤ u * pref * (1-tail n k δ))
    {f : ℝ → ℝ} (hc : Continuous f) (hf : Antitone f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ y, ((ray i l d ⁻¹' Icc b c) ∩ bad i (1-h) ε).indicator (f ∘ ray i l d) y ∂gaussPi (n+1)) ≤
      u * ∫ y, f (ray i l d y) ∂gaussPi (n+1) := by
  refine select_window _ (by unfold ray; fun_prop) (bad_meas ..) hab.le hu hc hf hb ?_
  intro r hr
  obtain ⟨hm,hst,hrr⟩ := hs r hr
  have hw : 3 ≤ ((r-l)/(a-l)-1)*((n:ℝ)/2) := by
    refine hwidth.trans (mul_le_mul_of_nonneg_right (sub_le_sub ?_ le_rfl) (by positivity))
    exact div_le_div_of_nonneg_right (sub_le_sub hr.1 le_rfl) (by linarith)
  have w := window (i := i) ha hl (hab.trans_le hr.1) hd hn hk hm hδ hδη hη he hh hsize hw hst hrr hpert
  let P := (n:ℝ)+1
  have hp : 0 < P := by unfold P; positivity
  have hc0 : 0 < pref := by unfold pref; positivity
  have hz : 0 < pref * (1-tail n k δ) := by exact mul_pos hc0 (by linarith)
  apply le_of_mul_le_mul_left _ hz
  have heq : √(2*P) * √P = √2 * P := by rw [Real.sqrt_mul (by norm_num), mul_assoc,
    Real.mul_self_sqrt hp.le]
  let W := (gaussPi (n+1)).real (Wset i l d a r)
  let H := (gaussPi (n+1)).real (Wset i l d a r ∩ bad i (1-h) ε)
  change pref * (1-tail n k δ) * H ≤ pref * (1-tail n k δ) * (u * W)
  calc
    _ = √(2*P) * (pref * (√(2*P))⁻¹ * (1-tail n k δ) * H) := by field_simp
    _ ≤ √(2*P) * (√P * loss n k δ * W) := mul_le_mul_of_nonneg_left w (by positivity)
    _ = √2 * P * loss n k δ * W := by rw [← heq]; ring
    _ ≤ u * pref * (1-tail n k δ) * W := mul_le_mul_of_nonneg_right hloss measureReal_nonneg
    _ = _ := by ring

/-- The parameter cost of the new maximum-coordinate test is polynomial.
Only a logarithmic lower bound on the gap times dimension is needed. -/
theorem gibbs_cost {dimB : ℕ → ℕ} (htop : Tendsto dimB atTop atTop) {δ u : ℝ} (hd : 0 < δ) (hu : 0 < u)
    {k : ℕ → ℝ} (hg : ∀ C : ℝ, ∀ᶠ j : ℕ in atTop, C * log (dimB j) ≤ k j * dimB j) :
    ∀ᶠ j : ℕ in atTop, tail (dimB j) (k j) δ < 1 ∧
      √2 * ((dimB j:ℝ)+1) * loss (dimB j) (k j) δ ≤ u * pref * (1-tail (dimB j) (k j) δ) := by
  have hn : Tendsto (fun j : ℕ => (dimB j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp htop
  have h1 := ((tendsto_mul_exp_neg (show 0 < δ^2/16 by positivity)).comp hn).const_mul 2
  have h2 := (tendsto_mul_exp_log.comp hn).const_mul 2
  let C := (1 - 2 * (1/4:ℝ)) ^ (-(1/2:ℝ))
  have h3 := (tendsto_mul_exp_log.comp hn).const_mul C
  have hsum := (h1.add h2).add h3
  simp only [mul_zero,add_zero,Function.comp_def] at hsum
  have ht : Tendsto (fun j : ℕ => (dimB j:ℝ) * tail (dimB j) (k j) δ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun j => by unfold tail; positivity) ?_
    filter_upwards [hg (96/δ^2), hg (16/δ), hn.eventually (eventually_gt_atTop 0)] with j ha hb hj
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at ha hb
    have e : exp (-(k j * δ^2 * dimB j / (16*2))) ≤ exp (-(3*log (dimB j))) := by
      rw [exp_le_exp]; linarith
    have e' : dimB j * exp (-(1/4) * (k j * (δ * dimB j))) ≤ exp (-(3*log (dimB j))) := by
      conv_lhs => lhs; rw [← exp_log hj]
      rw [← Real.exp_add, exp_le_exp]; linarith
    unfold tail
    rw [mul_add,mul_add]
    apply add_le_add
    · apply add_le_add
      · exact le_of_eq (by ring_nf)
      · nlinarith only [mul_le_mul_of_nonneg_left e hj.le]
    · change _ ≤ C * _
      have hC : 0 ≤ C := by unfold C; positivity
      have hh := mul_le_mul_of_nonneg_left e' (mul_nonneg hj.le hC)
      unfold C at *
      linarith only [hh]
  have ht' : Tendsto (fun j : ℕ => tail (dimB j) (k j) δ) atTop (𝓝 0) := by
    have h := ht.mul (tendsto_inv_atTop_zero.comp hn)
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    simp only [Function.comp_def]; field_simp
  have hp := ht.add ht'
  rw [zero_add] at hp
  have hx : 0 < (1-log 2)/2 := by linarith [Real.log_two_lt_d9]
  have hn1 : Tendsto (fun j : ℕ => (dimB j:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) hn
  have ht2 := (tendsto_mul_exp_neg hx).comp hn1
  have hl := ((hp.const_mul (exp 2)).add (ht2.const_mul (exp (-(log 2/2))))).const_mul (√2)
  simp only [mul_zero,add_zero,Function.comp_def] at hl
  have hc : 0 < pref := by unfold pref; positivity
  have hv := ((tendsto_const_nhds (x := (1:ℝ))).sub ht').const_mul (u*pref)
  rw [sub_zero,mul_one] at hv
  filter_upwards [(tendsto_order.mp ht').2 1 zero_lt_one,
    hl.eventually_lt hv (by positivity)] with j htj hj
  refine ⟨htj, le_trans (le_of_eq ?_) hj.le⟩
  unfold loss
  rw [show -(((dimB j:ℝ)+1)/2) + (dimB j:ℝ)/2*log 2 = -(log 2/2) + -((1-log 2)/2*(dimB j+1)) by ring,
    Real.exp_add]
  ring


/-- Spectral data in a shrinking energy band. k is a common lower bound for
the tilted precisions. h is the limiting bulk mass. -/
structure Band (dimB : ℕ → ℕ) where
  growth : Tendsto dimB atTop atTop
  o : ∀ n : ℕ, Fin (dimB n+1)
  d : ∀ n : ℕ, Fin (dimB n) → ℝ
  l : ℕ → ℝ
  a : ℕ → ℝ
  b : ℕ → ℝ
  c : ℕ → ℝ
  k : ℕ → ℝ
  h : ℝ
  condensed : h < 1
  gap : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C * log (dimB n) ≤ k n * dimB n
  endpoints : ∀ᶠ n : ℕ in atTop, 0 < a n ∧ l n < a n ∧ a n < b n ∧
    (∀ j, l n < d n j) ∧ 0 < k n ∧ 3 ≤ ((b n-l n)/(a n-l n)-1)*((dimB n:ℝ)/2)
  uniform : ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc (b n) (c n),
    (∀ j, k n ≤ kap (d n) (l n) r j) ∧ |(∑ j, (kap (d n) (l n) r j)⁻¹) / dimB n - h| ≤ η ∧
      |(r-l n)/(a n-l n)-1| ≤ η

def Band.test {dimB : ℕ → ℕ} (s : Band dimB) (n : ℕ) (f : ℝ → ℝ) (B : Set (Fin (dimB n+1) → ℝ)) :=
  ∫ y, B.indicator (f ∘ ray (s.o n) (s.l n) (s.d n)) y ∂gaussPi (dimB n+1)

def Band.inside {dimB : ℕ → ℕ} (s : Band dimB) (n : ℕ) :=
  ray (s.o n) (s.l n) (s.d n) ⁻¹' Icc (s.b n) (s.c n)

set_option maxHeartbeats 600000 in
/-- Uniform in the one-site weighting, including a mixture over the competitors.
M is the inverse normalisation. The only probabilistic input is energy localisation. -/
theorem gibbs_condensation {dimB : ℕ → ℕ} (s : Band dimB) (f : ℕ → ℝ → ℝ) (M : ℕ → ℝ)
    (hc : ∀ j, Continuous (f j)) (hf : ∀ j, Antitone (f j))
    (hb : ∀ j x, f j x ∈ Icc (0:ℝ) 1) (hm : ∀ j, 0 ≤ M j)
    (hnorm : ∀ j, M j * s.test j (f j) Set.univ = 1)
    (hq : Tendsto (fun j => M j * s.test j (f j) (s.inside j)ᶜ) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun j => M j * s.test j (f j) (bad (s.o j) (1-s.h) ε)) atTop (𝓝 0) := by
  let e := min ε ((1-s.h)/2)
  have he0 : 0 < e := lt_min he (by linarith [s.condensed])
  have he1 : e < 1-s.h := (min_le_right ..).trans_lt (by linarith [s.condensed])
  obtain ⟨η,hη,hη',hpert⟩ := pure_dev (h0 := s.h) he0
  let δ := min η (e/2)
  have hd : 0 < δ := lt_min hη (by positivity)
  have hnn (j : ℕ) (B : Set (Fin (dimB j+1) → ℝ)) : 0 ≤ s.test j (f j) B :=
    integral_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => (hb j _).1) _)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall fun j => hx.trans_le (mul_nonneg (hm j) (hnn j _))
  intro x hx
  have hn : Tendsto (fun j : ℕ => (dimB j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp s.growth
  filter_upwards [s.endpoints,s.uniform η hη,gibbs_cost s.growth hd (half_pos hx) s.gap,
    hn.eventually (eventually_ge_atTop 4),hn.eventually (eventually_ge_atTop (2/(1-s.h-e))),
    (tendsto_order.mp hq).2 (x/2) (half_pos hx)] with j hj hu ht hj4 hje htail
  obtain ⟨ha,hl,hab,hjD,hk,hw⟩ := hj
  rw [div_le_iff₀ (by linarith : 0 < 1-s.h-e)] at hje
  have hwin : s.test j (f j) (s.inside j ∩ bad (s.o j) (1-s.h) e) ≤
      x/2 * s.test j (f j) Set.univ := by
    unfold Band.test
    rw [Set.indicator_univ]
    exact gibbs_window ha hl hab hjD (by linarith) hk hd (min_le_left ..) hη'
      (by linarith [show δ ≤ e/2 from min_le_right ..]) he1 (by linarith) hw hu hpert
      (half_pos hx).le ht.1 ht.2 (hc j) (hf j) (hb j)
  let F := f j ∘ ray (s.o j) (s.l j) (s.d j)
  have hF : Integrable F (gaussPi (dimB j+1)) := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((hc j).measurable.comp (by unfold ray; fun_prop)).aestronglyMeasurable
    · have h : F y ∈ Icc (0:ℝ) 1 := hb _ _
      rw [norm_eq_abs,abs_of_nonneg h.1]; exact h.2
  have hi : MeasurableSet (s.inside j) := by unfold Band.inside ray; exact (by fun_prop : Measurable _) measurableSet_Icc
  have hsplit : s.test j (f j) (bad (s.o j) (1-s.h) ε) ≤
      s.test j (f j) (s.inside j ∩ bad (s.o j) (1-s.h) e) + s.test j (f j) (s.inside j)ᶜ := by
    have h1 := hF.indicator (hi.inter (bad_meas (s.o j) (1-s.h) e))
    have h2 := hF.indicator hi.compl
    unfold Band.test
    rw [← integral_add h1 h2]
    apply integral_mono (hF.indicator (bad_meas ..)) (h1.add h2)
    intro y
    have hp : 0 ≤ F y := (hb j _).1
    have hsub : bad (s.o j) (1-s.h) ε ⊆ bad (s.o j) (1-s.h) e := by
      rintro z (h|⟨k,h⟩)
      · left; simp only [Dset, Set.mem_ofPred_eq] at h ⊢; exact lt_of_le_of_lt (min_le_left ..) h
      · exact Or.inr ⟨k,lt_of_le_of_lt (min_le_left ..) h⟩
    rw [Pi.add_apply]
    by_cases h : y ∈ s.inside j
    · rw [indicator_of_notMem (Set.notMem_compl_iff.mpr h),add_zero]
      by_cases hy : y ∈ bad (s.o j) (1-s.h) ε
      · rw [indicator_of_mem hy,indicator_of_mem (show y ∈ s.inside j ∩ bad (s.o j) (1-s.h) e from ⟨h,hsub hy⟩)]
      · rw [indicator_of_notMem hy]; exact Set.indicator_nonneg (fun _ _ => (hb j _).1) _
    · rw [indicator_of_mem (Set.mem_compl h),indicator_of_notMem
        (show y ∉ s.inside j ∩ bad (s.o j) (1-s.h) e from fun hy => h hy.1),zero_add]
      by_cases hy : y ∈ bad (s.o j) (1-s.h) ε
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]; exact hp
  have h1 := mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hwin le_rfl)) (hm j)
  rw [mul_add,mul_left_comm (M j),hnorm j,mul_one] at h1
  exact h1.trans_lt (by linarith)

end GaussianComparison.Limit.Replica
