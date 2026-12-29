/- Paper III. Conditional collision law and joint sign-averaged overlaps. -/
import GaussianComparison.Limit.Replica
open MeasureTheory ProbabilityTheory Real Filter Topology Finset
noncomputable section
namespace GaussianComparison.Limit.Replica

-- The first coordinate includes the other words and the entire Gaussian bulk.
-- The finite measure ν includes the multiplicity M of the marked word.
variable {Ω : Type} [MeasurableSpace Ω]
def law (ν : Measure Ω) := ν.prod (gaussianReal 0 1)

structure Site (Ω : Type) [MeasurableSpace Ω] where
  ν : Measure Ω
  finite : IsFiniteMeasure ν
  l : Ω → ℝ
  D : Ω → ℝ
  S : Ω → ℝ
  Z : Ω → ℝ
  b : ℝ
  valid : ∀ᵐ t ∂ν, 0 < l t ∧ 0 ≤ D t ∧ 0 < S t ∧ 0 ≤ Z t

attribute [instance] Site.finite

def Site.w (s : Site Ω) (y : Ω × ℝ) :=
  weight s.b (s.Z y.1) (energy (s.l y.1) (s.D y.1) (s.S y.1) y.2)

def Site.v (s : Site Ω) (y : Ω × ℝ) :=
  score (s.l y.1) (s.D y.1) (s.S y.1) y.2

def Site.pd (s : Site Ω) := ∫ y, s.w y * s.w y ∂law s.ν

def Site.err (s : Site Ω) (v : ℝ) := ∫ y, |s.v y - v| * s.w y ∂law s.ν

def Site.bottom (s : Site Ω) := ∫ y, y.2 * (y.2 * s.w y) ∂law s.ν

structure Regular (s : Site Ω) : Prop where
  norm : (∫ y, s.w y ∂law s.ν) = 1
  iw : Integrable s.w (law s.ν)
  iv : Integrable (fun y => s.v y * s.w y) (law s.ν)
  iz : Integrable (fun y => y.2 * (y.2 * s.w y)) (law s.ν)

private theorem w_unit (s : Site Ω) : ∀ᵐ y ∂law s.ν, 0 ≤ s.w y ∧ s.w y ≤ 1 := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae s.valid] with y hy
  have hz : 0 ≤ s.Z y.1 := hy.2.2.2
  unfold Site.w weight
  exact ⟨by positivity, div_le_self zero_le_one (by simp; positivity)⟩

set_option maxHeartbeats 600000 in
/-- Exact error estimate for the collision probability from one-point tests.
No limiting value of the collision or off-diagonal probability is assumed. -/
theorem collision_bound (s : Site Ω) (hs : Regular s) (v : ℝ) :
    |s.bottom - 1 - s.b * (v * (1-s.pd))| ≤ |s.b| * s.err v := by
  let μ := law s.ν
  let g := fun y => s.w y - s.w y * s.w y
  have hi : Integrable (fun y => s.w y * s.w y) μ :=
    hs.iw.bdd_mul hs.iw.aestronglyMeasurable (c := 1) (by
      filter_upwards [w_unit s] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg hy.1]; exact hy.2)
  have hg : Integrable g μ := hs.iw.sub hi
  have hg1 : (∫ y, g y ∂μ) = 1-s.pd := by
    unfold g
    rw [integral_sub hs.iw hi,hs.norm]; rfl
  have hv : Integrable (fun y => s.v y * g y) μ := by
    have hh := hs.iv.bdd_mul hs.iw.aestronglyMeasurable (c := 1) (by
      filter_upwards [w_unit s] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg hy.1]; exact hy.2)
    exact (hs.iv.sub hh).congr (ae_of_all _ fun y => by simp only [Pi.sub_apply,g]; ring)
  have hx : s.bottom = 1 + s.b * ∫ y, s.v y * g y ∂μ := by
    rw [← hs.norm, ← integral_const_mul, ← integral_add hs.iw (hv.const_mul _)]
    unfold Site.bottom law
    rw [integral_prod _ hs.iz, integral_prod (fun y => s.w y + s.b * (s.v y * g y)) (hs.iw.add (hv.const_mul s.b))]
    apply integral_congr_ae
    filter_upwards [s.valid] with t ht
    refine (stein_weight ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 s.b).trans ?_
    apply integral_congr_ae
    exact ae_of_all _ fun z => by simp only [g,Site.v,Site.w]; ring
  have herr : Integrable (fun y => |s.v y - v| * s.w y) μ := by
    refine (hs.iv.sub (hs.iw.const_mul v)).abs.congr ?_
    filter_upwards [w_unit s] with y hy
    simp only [Pi.sub_apply, ← sub_mul,abs_mul,abs_of_nonneg hy.1]
  rw [hx,add_sub_cancel_left, ← mul_sub, abs_mul, ← hg1, ← integral_const_mul,
    ← integral_sub hv (hg.const_mul v)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_integral_le_integral_abs ..).trans (integral_mono_ae
    (hv.sub (hg.const_mul v)).abs herr ?_)
  filter_upwards [w_unit s] with y hy
  have h0 : 0 ≤ g y := sub_nonneg.mpr (mul_le_of_le_one_left hy.1 hy.2)
  simp only [← sub_mul,abs_mul,abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_self_nonneg _)) (abs_nonneg _)

/-- Conditional on the spectrum. b/p tends to λα, and the score test tends
to m(s−l)/√s = m/(ακ). -/
theorem collision {T : ℕ → Type} [∀ j, MeasurableSpace (T j)] (s : ∀ j, Site (T j))
    (hr : ∀ j, Regular (s j)) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {α m κ β : ℝ} (ha : 0 < α) (hm : 0 < m) (hk : 0 < κ) (hb : κ < β)
    (hb' : Tendsto (fun j => (s j).b / p j) atTop (𝓝 (β * α)))
    (hz : Tendsto (fun j => (s j).bottom / p j) atTop (𝓝 m))
    (hv : Tendsto (fun j => (s j).err (m / (α * κ))) atTop (𝓝 0)) :
    Tendsto (fun j => (s j).pd) atTop (𝓝 (1 - κ / β)) := by
  let v := m / (α * κ)
  have hβ : 0 < β := hk.trans hb
  have he : Tendsto (fun j => ((s j).bottom - 1 - (s j).b * (v * (1-(s j).pd))) / p j)
      atTop (𝓝 0) := by
    have hu := hb'.abs.mul hv
    rw [mul_zero] at hu
    apply squeeze_zero_norm' _ hu
    filter_upwards [hp.eventually (eventually_gt_atTop 0)] with j hj
    rw [Real.norm_eq_abs,abs_div,abs_div]
    conv_rhs => rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (collision_bound _ (hr j) v) (abs_nonneg _)
  have h := (hz.sub (tendsto_inv_atTop_zero.comp hp)).sub he
  rw [sub_zero,sub_zero] at h
  have hdiv := h.div (hb'.mul_const v) (by unfold v; positivity)
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hdiv
  rw [show m / (β * α * v) = κ / β by unfold v; field_simp] at ht
  refine ht.congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0),
    hb'.eventually (lt_mem_nhds (by positivity : 0 < β * α))] with j hj hj'
  have hn : (s j).b ≠ 0 := by intro h0; rw [h0,zero_div] at hj'; exact lt_irrefl _ hj'
  simp only [Function.comp_def,Pi.div_apply]
  unfold v
  field_simp
  ring

theorem collision_vanish {κ : ℝ} (hk : 0 < κ) :
    Tendsto (fun β => 1 - κ/β) (𝓝[>] κ) (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := κ)).div (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 κ) (𝓝 κ)) hk.ne')
  rw [div_self hk.ne',sub_self] at h
  exact h.mono_left nhdsWithin_le_nhds

variable {d : ℕ}

def spin (σ : Fin d → Bool) (k : Fin d) : ℝ := if σ k then 1 else -1

private theorem spin_orth (i j : Fin d) (h : i ≠ j) :
    ∑ σ : Fin d → Bool, spin σ i * spin σ j = 0 := by
  let f := fun σ : Fin d → Bool => Function.update σ i (!σ i)
  have hf : Function.Involutive f := by
    intro σ
    ext k
    by_cases hk : k = i
    · simp [f,hk]
    · simp [f,hk]
  let e : Equiv.Perm (Fin d → Bool) := ⟨f,f,hf,hf⟩
  have he := Equiv.sum_comp e (fun σ => spin σ i * spin σ j)
  have hneg : ∀ σ, spin (e σ) i * spin (e σ) j = -(spin σ i * spin σ j) := by
    intro σ
    change spin (f σ) i * spin (f σ) j = _
    cases hi : σ i <;> cases hj : σ j <;> simp [spin,f,h.symm,hi,hj]
  simp only [hneg,sum_neg_distrib] at he
  linarith

theorem spin_sq (v : Fin d → ℝ) :
    ∑ σ : Fin d → Bool, (∑ k, spin σ k * v k)^2 =
      (Fintype.card (Fin d → Bool):ℝ) * ∑ k, v k ^ 2 := by
  simp only [pow_two, sum_mul_sum]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, sum_eq_single i]
  · have h : ∀ σ, spin σ i * v i * (spin σ i * v i) = v i * v i := by
      intro σ; unfold spin; split <;> ring
    simp [h]
  · intro j _ hj
    simp_rw [show ∀ σ, spin σ i * v i * (spin σ j * v j) =
      spin σ i * spin σ j * (v i * v j) from fun σ => by ring]
    rw [← sum_mul,spin_orth i j hj.symm,zero_mul]
  · simp

/-- Entries of a and b are squared coordinates. The same signs multiply both
the left and right overlaps, including the reference root. -/
def coeff (o : Fin d) (m : ℝ) (a b : Fin d → ℝ) (k : Fin d) :=
  √(a k) * √(b k) - if k = o then m else 0

def mse (o : Fin d) (m : ℝ) (a b : Fin d → ℝ) :=
  (∑ σ : Fin d → Bool, (∑ k, spin σ k * coeff o m a b k)^2) /
    Fintype.card (Fin d → Bool)

private theorem root_sq {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) : (√a * √b - m)^2 ≤ |a-m| + |b-m| := by
  have hp := Real.sqrt_nonneg a
  have hq := Real.sqrt_nonneg b
  have ht : √a * √b ≤ 1 := (mul_le_of_le_one_left hq (sqrt_le_one.mpr ha1)).trans (sqrt_le_one.mpr hb1)
  have h0 := mul_nonneg hp hq
  have h : |√a * √b - m| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sq_abs, pow_two]
  refine (mul_le_of_le_one_left (abs_nonneg _) h).trans (abs_le.mpr ?_)
  have ha' := abs_le.mp (le_refl |a-m|)
  have hb' := abs_le.mp (le_refl |b-m|)
  rcases le_total (√a) (√b) with hle|hle
  · have h1 := mul_le_mul_of_nonneg_left hle hp
    have h2 := mul_le_mul_of_nonneg_right hle hq
    rw [← pow_two, Real.sq_sqrt ha] at h1
    rw [← pow_two, Real.sq_sqrt hb] at h2
    constructor <;> linarith [abs_nonneg (a-m),abs_nonneg (b-m)]
  · have h1 := mul_le_mul_of_nonneg_left hle hq
    have h2 := mul_le_mul_of_nonneg_right hle hp
    rw [← pow_two, Real.sq_sqrt hb,mul_comm (√b)] at h1
    rw [← pow_two, Real.sq_sqrt ha,mul_comm (√b)] at h2
    constructor <;> linarith [abs_nonneg (a-m),abs_nonneg (b-m)]

theorem pair_mse (o : Fin d) {m t : ℝ} {a b : Fin d → ℝ}
    (hm : m ∈ Set.Icc (0:ℝ) 1) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (ha1 : ∑ k, a k = 1) (hb1 : ∑ k, b k = 1) (ht : 0 ≤ t) (hpeak : ∀ k, k ≠ o → a k ≤ t) :
    mse o m a b ≤ |a o - m| + |b o - m| + t := by
  unfold mse
  rw [spin_sq, mul_div_cancel_left₀ _ (by positivity), ← add_sum_erase _ _ (mem_univ o)]
  apply add_le_add
  · simp only [coeff, ↓reduceIte]
    exact root_sq (ha o) (hb o)
      ((single_le_sum (fun k _ => ha k) (mem_univ o)).trans ha1.le)
      ((single_le_sum (fun k _ => hb k) (mem_univ o)).trans hb1.le) hm.1 hm.2
  calc
    _ ≤ ∑ k ∈ univ.erase o, t * b k := by
      apply sum_le_sum
      intro k hk
      have h := (mem_erase.mp hk).1
      simp [coeff, h, mul_pow, Real.sq_sqrt (ha k), Real.sq_sqrt (hb k)]
      exact mul_le_mul_of_nonneg_right (hpeak k h) (hb k)
    _ ≤ ∑ k, t * b k := sum_le_sum_of_subset_of_nonneg (erase_subset ..)
      (fun k _ _ => mul_nonneg ht (hb k))
    _ = t := by rw [← mul_sum,hb1,mul_one]

/-- The diagonal is omitted. Pair selection can bias the energies, but its
two submarginals are dominated by the single-sample distribution. -/
theorem offdiag {I : Type} [Fintype I] [DecidableEq I] {w e : I → ℝ} {D : I → I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (he : ∀ i, 0 ≤ e i)
    (hd : ∀ i j, i ≠ j → D i j ≤ e i + e j) :
    (∑ i, ∑ j, w i * w j * (if i = j then 0 else D i j)) ≤ 2 * ∑ i, w i * e i := by
  calc
    _ ≤ ∑ i, ∑ j, (w i * e i * w j + w i * (w j * e j)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [show w i * e i * w j + w i * (w j * e j) = w i * w j * (e i + e j) by ring]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
      split
      · exact add_nonneg (he _) (he _)
      · exact hd i j ‹_›
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hs,mul_one,one_mul]; ring

/-- Passing to the distinct-pair conditional law is legitimate because
the limiting distinct-pair probability is strictly positive. -/
theorem distinct_limit {p d e : ℕ → ℝ} {κ β : ℝ} (hk : 0 < κ) (hb : κ < β)
    (hp : Tendsto p atTop (𝓝 (1 - κ/β))) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ j, 0 ≤ d j ∧ d j ≤ 2 * e j) :
    Tendsto (fun j => d j / (1 - p j)) atTop (𝓝 0) := by
  have ht := he.const_mul 2
  rw [mul_zero] at ht
  have hd := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => (h j).1) (fun j => (h j).2)
  have hq := (tendsto_const_nhds (x := (1:ℝ))).sub hp
  rw [sub_sub_cancel] at hq
  have hβ : 0 < β := hk.trans hb
  have hlim := hd.div hq (by positivity)
  rw [zero_div] at hlim
  exact hlim

def endpoint (A B T κ β p c : ℝ) :=
  κ/β * (p*(1-A)*(1-B) + (1-p)*(A*B+c)) + (1-κ/β)*(1-p)*(T+c)

/-- The last level disappears at the freezing temperature. -/
theorem endpoint_limit (A B T : ℝ) {κ : ℝ} (hk : 0 < κ) :
    Tendsto (fun β => β * endpoint A B T κ β (1-κ/β) (A*B))
      (𝓝[>] κ) (𝓝 (2*κ*A*B)) := by
  let f := fun β => β * endpoint A B T κ β (1-κ/β) (A*B)
  have hc : ContinuousAt f κ := by unfold f endpoint; fun_prop (disch := positivity)
  have hv : f κ = 2*κ*A*B := by unfold f endpoint; rw [div_self hk.ne']; ring
  exact hv ▸ (hc.tendsto.mono_left nhdsWithin_le_nhds : Tendsto f (𝓝[>] κ) (𝓝 (f κ)))

/-- Joint off-diagonal squared error for both overlaps. -/
theorem joint_mse (o : Fin d) {I : Type} [Fintype I] [DecidableEq I]
    {w t u : I → ℝ} {a b : I → Fin d → ℝ} {A B : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hA : A ∈ Set.Icc (0:ℝ) 1) (hB : B ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i k, 0 ≤ a i k) (hb : ∀ i k, 0 ≤ b i k)
    (ha1 : ∀ i, ∑ k, a i k = 1) (hb1 : ∀ i, ∑ k, b i k = 1)
    (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, 0 ≤ u i)
    (hat : ∀ i k, k ≠ o → a i k ≤ t i) (hbu : ∀ i k, k ≠ o → b i k ≤ u i) :
    (∑ i, ∑ j, w i * w j * (if i = j then 0 else
        mse o A (a i) (a j) + mse o B (b i) (b j))) ≤
      2 * ∑ i, w i * (|a i o - A| + |b i o - B| + t i + u i) := by
  refine offdiag hw hs (fun i => by have := ht i; have := hu i; positivity) ?_
  intro i j _
  linarith [pair_mse o hA (ha i) (ha j) (ha1 i) (ha1 j) (ht i) (hat i),
    pair_mse o hB (hb i) (hb j) (hb1 i) (hb1 j) (hu i) (hbu i), ht j, hu j]

end GaussianComparison.Limit.Replica
