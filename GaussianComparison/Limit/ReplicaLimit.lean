/- Paper III. Conditional spectral limit for Gibbs-selected pairs.
The interfaces below give finite-dimensional changes of coordinates, not
assumptions on the limiting collision probability or the pair law. -/
import GaussianComparison.Limit.ReplicaSelection

open Real MeasureTheory Filter Topology Set
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Limit.Replica

/-- The selected sample is recorded by (lowest eigenvalue, Rayleigh quotient,
squared root coordinate, largest squared bulk coordinate). -/
abbrev Record := Fin 4 → ℝ

def point (l q m : ℝ) : Record := ![l,q,m,0]

structure Selection {dimB : ℕ → ℕ} (s : Band dimB) (l q : ℝ) where
  f : ℕ → ℝ → ℝ
  M : ℕ → ℝ
  μ : ℕ → Measure Record
  prob : ∀ j, IsProbabilityMeasure (μ j)
  hc : ∀ j, Continuous (f j)
  hf : ∀ j, Antitone (f j)
  hb : ∀ j x, f j x ∈ Icc (0:ℝ) 1
  hm : ∀ j, 0 ≤ M j
  norm : ∀ j, M j * s.test j (f j) Set.univ = 1
  localisation : Tendsto (fun j => M j * s.test j (f j) (s.inside j)ᶜ) atTop (𝓝 0)
  bottom : Tendsto s.l atTop (𝓝 l)
  lower : Tendsto s.b atTop (𝓝 q)
  upper : Tendsto s.c atTop (𝓝 q)
  spec : ∀ᶠ j in atTop, ∀ᵐ z ∂μ j, z 0 = s.l j ∧ 0 ≤ z 3
  qlaw : ∀ j, (μ j).real {z | z 1 ∉ Icc (s.b j) (s.c j)} =
    M j * s.test j (f j) (s.inside j)ᶜ
  angular : ∀ j ε, 0 < ε →
    (μ j).real {z | ε < |z 2 - (1-s.h)| ∨ ε < z 3} =
      M j * s.test j (f j) (bad (s.o j) (1-s.h) ε)

attribute [instance] Selection.prob

variable {dimB : ℕ → ℕ} {s : Band dimB} {l q : ℝ}

theorem selected_record (S : Selection s l q) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun j => (S.μ j).real {z | ε < dist z (point l q (1-s.h))}) atTop (𝓝 0) := by
  have ha := gibbs_condensation s S.f S.M S.hc S.hf S.hb S.hm S.norm S.localisation he
  have ht := S.localisation.add ha
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [S.spec, Metric.tendsto_nhds.mp S.bottom ε he,
    Metric.tendsto_nhds.mp S.lower ε he,Metric.tendsto_nhds.mp S.upper ε he] with j hj h0 h1 h2
  rw [← S.qlaw j,← S.angular j ε he]
  refine le_trans ?_ (measureReal_union_le ..)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hj] with z hz
  intro hd
  by_contra hn
  simp only [Set.mem_union,Set.mem_ofPred_eq, not_or, not_not, not_lt,Set.mem_Icc] at hn
  apply not_le_of_gt hd
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg he.le).mpr
  rw [Real.dist_eq] at h0 h1 h2
  intro k
  fin_cases k <;> simp [point, hz.1]
  · exact h0.le
  · rw [abs_le]
    constructor <;> linarith [(abs_lt.mp h1).1,(abs_lt.mp h2).2]
  · exact hn.2.1
  · rw [abs_of_nonneg hz.2]; exact hn.2.2

/-- Bounded tests need only be continuous at the limiting record. -/
theorem selected_test (S : Selection s l q) {g : Record → ℝ} (hg : Measurable g)
    (hc : ContinuousAt g (point l q (1-s.h))) {C : ℝ}
    (hb : ∀ᶠ j in atTop, ∀ᵐ z ∂S.μ j, |g z| ≤ C) :
    Tendsto (fun j => ∫ z, g z ∂S.μ j) atTop (𝓝 (g (point l q (1-s.h)))) := by
  let p := point l q (1-s.h)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos he)
  let B := {z | δ/2 < dist z p}
  have hm : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  let K := |C| + |g p|
  have ht := (selected_record S (half_pos hd)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [hb,(tendsto_order.mp ht).2 (ε/2) (half_pos he)] with j hj htj
  have hi : Integrable g (S.μ j) := (integrable_const C).mono' hg.aestronglyMeasurable hj
  have hk : Integrable (B.indicator (fun _ => K)) (S.μ j) :=
    (integrable_const K).indicator hm
  rw [Real.dist_eq, show g (point l q (1-s.h)) = ∫ _ : Record, g p ∂S.μ j by simp [p],
    ← integral_sub hi (integrable_const _)]
  refine (abs_integral_le_integral_abs ..).trans_lt ?_
  calc
    _ ≤ ∫ z, ε/2 + B.indicator (fun _ => K) z ∂S.μ j := by
      refine integral_mono_ae (hi.sub (integrable_const _)).abs ((integrable_const _).add hk) ?_
      filter_upwards [hj] with z hz
      by_cases h : z ∈ B
      · rw [indicator_of_mem h]
        exact (abs_sub ..).trans (by unfold K; linarith [le_abs_self C])
      · rw [indicator_of_notMem h,add_zero]
        rw [← Real.dist_eq]
        exact (hδ ((le_of_not_gt h).trans_lt (half_lt_self hd))).le
    _ < ε := by
      rw [integral_add (integrable_const _) hk,integral_indicator hm,setIntegral_const,integral_const]
      change K * (S.μ j).real B < ε/2 at htj
      simp only [probReal_univ,smul_eq_mul]
      linarith

def excess (z : Record) := z 2 * (z 1 - z 0) / √(z 1)
def defect (A B U : ℝ) (z : Record) :=
  |z 0 * z 2 / z 1 - A| + |z 2 - B| + U * z 3 / z 1 + z 3

/-- Uniform spectral bounds imply boundedness of any continuous test
on the compact set of admissible records. -/
theorem compact_test (S : Selection s l q) {L U : ℝ} (hL : 0 < L)
    (bounds : ∀ᶠ j in atTop, ∀ᵐ z ∂S.μ j, z ∈ Icc ![L,L,0,0] ![U,U,1,1])
    (hq : 0 < q) {g : Record → ℝ} (hg : Measurable g)
    (hc : ∀ z, 0 < z 1 → ContinuousAt g z) :
    Tendsto (fun j => ∫ z, g z ∂S.μ j) atTop (𝓝 (g (point l q (1-s.h)))) := by
  let K : Set Record := Icc ![L,L,0,0] ![U,U,1,1]
  have h : ContinuousOn g K := fun z hz => (hc z (hL.trans_le (hz.1 1))).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn h).isBounded.exists_norm_le
  apply selected_test S hg (hc _ hq) (C := C)
  filter_upwards [bounds] with j hj
  filter_upwards [hj] with z hz
  exact hC _ ⟨z,hz,rfl⟩

set_option maxHeartbeats 600000 in
/-- Joint limit in disintegrated spectral coordinates. D is the unnormalised
off-diagonal joint squared error. The last three inputs are the finite
radial identity, the score change of variables, and the bound of joint_mse. -/
theorem prop_jointrep (S : Selection s l q) {T : ℕ → Type} [∀ j, MeasurableSpace (T j)]
    (site : ∀ j, Site (T j)) (reg : ∀ j, Regular (site j))
    {L U α κ β : ℝ} (hL : 0 < L) (hq : 0 < q)
    (bounds : ∀ᶠ j in atTop, ∀ᵐ z ∂S.μ j, z ∈ Icc ![L,L,0,0] ![U,U,1,1])
    (ha : 0 < α) (hk : 0 < κ) (hb : κ < β)
    (scale : (q-l) / √q = 1/(α*κ))
    (temp : Tendsto (fun j => (site j).b / ((j:ℝ)+1)) atTop (𝓝 (β * α)))
    (radial : ∀ᶠ j in atTop, (site j).bottom / ((j:ℝ)+1) = ∫ z, z 2 ∂S.μ j)
    (scoreLaw : ∀ᶠ j in atTop, ∀ v, (site j).err v = ∫ z, |excess z - v| ∂S.μ j)
    {D : ℕ → ℝ} (pair : ∀ j, 0 ≤ D j ∧ D j ≤
      2 * ∫ z, defect (l*(1-s.h)/q) (1-s.h) U z ∂S.μ j) :
    Tendsto (fun j => (site j).pd) atTop (𝓝 (1 - κ/β)) ∧
    Tendsto (fun j => D j / (1 - (site j).pd)) atTop (𝓝 0) := by
  have hn : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hbot := compact_test S hL bounds hq (g := fun z => z 2) (by fun_prop) (by intros; exact (continuous_apply _).continuousAt)
  let v := (1-s.h)/(α*κ)
  have he := compact_test S hL bounds hq (g := fun z => |excess z - v|)
    (by unfold excess; fun_prop) (by intro z hz; unfold excess; fun_prop (disch := positivity))
  have hv : excess (point l q (1-s.h)) = v := by
    change (1-s.h)*(q-l) / √q = v
    rw [mul_div_assoc,scale]; unfold v; ring
  rw [hv,sub_self,abs_zero] at he
  have hp := collision site reg hn ha (sub_pos.mpr s.condensed) hk hb temp
    (hbot.congr' (by filter_upwards [radial] with j hj; exact hj.symm)) (he.congr' (by filter_upwards [scoreLaw] with j hj; exact (hj v).symm))
  have hd := compact_test S hL bounds hq (g := defect (l*(1-s.h)/q) (1-s.h) U)
    (by unfold defect; fun_prop) (by
      intro z hz
      have hc (i : Fin 4) : ContinuousAt (fun w : Record => w i) z := (continuous_apply i).continuousAt
      exact ((((((hc 0).mul (hc 2)).div (hc 1) hz.ne').sub continuousAt_const).abs.add
         ((hc 2).sub continuousAt_const).abs).add
           ((continuousAt_const.mul (hc 3)).div (hc 1) hz.ne')).add (hc 3))
  simp [defect,point] at hd
  exact ⟨hp, distinct_limit hk hb hp hd pair⟩


/-- Conditional pair law after disintegration on the fair root sign.
Each test value lies on one of two copies of the residual probability space.
The sign is shared by the left and right overlaps. -/
theorem signed_tests {Ω : Type} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ j, IsProbabilityMeasure (μ j)] {A B : ℝ} (X Y : ℕ → Ω → ℝ)
    (F : ℝ → ℝ → ℝ) (hf : ∀ a b c d, |F a b - F c d| ≤ |a-c| + |b-d|)
    (hi : ∀ j, Integrable (fun z => (F (X j z) (Y j z) + F (-X j z) (-Y j z))/2) (μ j))
    (hi2 : ∀ j, Integrable (fun z => (X j z - A)^2 + (Y j z - B)^2) (μ j))
    (hd : Tendsto (fun j => ∫ z, (X j z - A)^2 + (Y j z - B)^2 ∂μ j) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z, (F (X j z) (Y j z) + F (-X j z) (-Y j z))/2 ∂μ j)
      atTop (𝓝 ((F A B + F (-A) (-B))/2)) := by
  let c := (F A B + F (-A) (-B))/2
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(tendsto_order.mp hd).2 (ε^2/2) (by positivity)] with j hj
  rw [Real.dist_eq, show (F A B + F (-A) (-B))/2 = ∫ _ : Ω, c ∂μ j by simp [c],
    ← integral_sub (hi j) (integrable_const _)]
  refine (abs_integral_le_integral_abs ..).trans_lt ?_
  calc
    _ ≤ ∫ z, ε/2 + ε⁻¹ * ((X j z - A)^2 + (Y j z - B)^2) ∂μ j := by
      refine integral_mono ((hi j).sub (integrable_const _)).abs
        ((integrable_const _).add ((hi2 j).const_mul _)) ?_
      intro z
      have h := hf (-X j z) (-Y j z) (-A) (-B)
      rw [show -X j z - -A = -(X j z-A) by ring, show -Y j z - -B = -(Y j z-B) by ring, abs_neg, abs_neg] at h
      have h1 := hf (X j z) (Y j z) A B
      have h2 : |X j z-A| + |Y j z-B| ≤ ε/2 + ε⁻¹ * ((X j z-A)^2+(Y j z-B)^2) := by
        rw [← sub_le_iff_le_add',← div_eq_inv_mul,le_div_iff₀ he]
        nlinarith [sq_nonneg (|X j z-A| - ε/2),sq_nonneg (|Y j z-B| - ε/2),
          sq_abs (X j z-A),sq_abs (Y j z-B)]
      unfold c
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp h1).1,(abs_le.mp h1).2]
    _ < ε := by
      rw [integral_add (integrable_const _) ((hi2 j).const_mul _),integral_const_mul,
        integral_const,probReal_univ,one_smul,← div_eq_inv_mul,← lt_sub_iff_add_lt',div_lt_iff₀ he]
      linarith


/-- Construct the band hypotheses from a gap lower bound g, convergence of
the mean inverse spacing, and a buffer whose width times dimension diverges.
Here n counts only the bulk coordinates. -/
def spectralBand (htop : Tendsto dimB atTop atTop) (o : ∀ n : ℕ, Fin (dimB n+1)) (d : ∀ n : ℕ, Fin (dimB n) → ℝ)
    (a b c L g : ℕ → ℝ) {G : ℝ} (hl : 0 < l) (hlq : l < q) (hc : (q-l)*G < 1)
    (ha : Tendsto a atTop (𝓝 q)) (hb : Tendsto b atTop (𝓝 q)) (hc' : Tendsto c atTop (𝓝 q))
    (hL : Tendsto L atTop (𝓝 l))
    (hw : Tendsto (fun n => (b n - a n) * dimB n) atTop atTop)
    (hg : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C * log (dimB n) ≤ g n * dimB n)
    (hgap : ∀ᶠ n in atTop, 0 < g n ∧ ∀ j, g n ≤ d n j - L n)
    (hst : Tendsto (fun n => (∑ j, 1/(d n j-L n))/dimB n) atTop (𝓝 G)) : Band dimB where
  growth := htop
  o := o
  d := d
  l := L
  a := a
  b := b
  c := c
  k := fun n => g n / (2*(q-l))
  h := (q-l)*G
  condensed := hc
  gap := by
    intro C
    filter_upwards [hg (2*(q-l)*C)] with n hn
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 2*(q-l))]
    linarith
  endpoints := by
    filter_upwards [ha.eventually (lt_mem_nhds (hl.trans hlq)), hL.eventually_lt ha hlq,
      (ha.sub hL).eventually (gt_mem_nhds (show q-l < 2*(q-l) by linarith)),
      hw.eventually (eventually_ge_atTop (12*(q-l))),hgap] with n han hla hhi hw' hgn
    have hab : a n < b n := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Nat.cast_nonneg (α := ℝ) (dimB n))]
    have hx : 0 < a n - L n := by linarith
    refine ⟨han,hla,hab,fun j => by linarith [hgn.1,hgn.2 j],div_pos hgn.1 (by linarith),?_⟩
    rw [div_sub_one hx.ne',div_mul_eq_mul_div,le_div_iff₀ hx]
    linarith
  uniform := by
    intro η hη
    have hx : q-l ≠ 0 := by linarith
    have h1 := (hb.sub hL).mul hst
    have h2 := (hc'.sub hL).mul hst
    have h3 := (hc'.sub hL).div (ha.sub hL) hx
    rw [div_self hx] at h3
    filter_upwards [hgap,hL.eventually_lt ha hlq,hL.eventually_lt hb hlq,
      (hc'.sub hL).eventually (gt_mem_nhds (show q-l < 2*(q-l) by linarith)),
      Metric.tendsto_nhds.mp h1 η hη, Metric.tendsto_nhds.mp h2 η hη,
      Metric.tendsto_nhds.mp h3 η hη, hw.eventually (eventually_gt_atTop 0)]
      with n hg' hla hlb hhi hmin hmax hrmax hw'
    intro r hr
    have hp : 0 < r-L n := by linarith [hr.1]
    have hn : (0:ℝ) ≤ dimB n := Nat.cast_nonneg _
    have hab : a n < b n := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hn]
    rw [Real.dist_eq] at hmin hmax hrmax
    constructor
    · intro j
      exact div_le_div₀ (by linarith [hg'.1,hg'.2 j]) (hg'.2 j) hp (by linarith [hr.2])
    constructor
    · let V := (∑ j, 1/(d n j-L n))/(dimB n:ℝ)
      have hV : 0 ≤ V := div_nonneg (Finset.sum_nonneg fun j _ =>
        div_nonneg zero_le_one (hg'.1.le.trans (hg'.2 j))) hn
      have he : (∑ j, (kap (d n) (L n) r j)⁻¹)/(dimB n:ℝ) = (r-L n)*V := by
        unfold V
        rw [← mul_div_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by simp [kap,div_eq_mul_inv]
      rw [he,abs_le]
      constructor
      · exact (abs_lt.mp hmin).1.le.trans (sub_le_sub
          (mul_le_mul_of_nonneg_right (sub_le_sub hr.1 le_rfl) hV) le_rfl)
      · exact (sub_le_sub (mul_le_mul_of_nonneg_right (sub_le_sub hr.2 le_rfl) hV) le_rfl).trans
          (abs_lt.mp hmax).2.le
    · have hpos : 0 < a n - L n := by linarith
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le,le_div_iff₀ hpos]
        nlinarith [hr.1]
      · exact (sub_le_sub (div_le_div_of_nonneg_right (sub_le_sub hr.2 le_rfl) hpos.le)
          le_rfl).trans (abs_lt.mp hrmax).2.le


/-- Distinct auxiliary blocks. u bounds the leaf selection law w. far marks
atypical root cosines. cross bounds the excess transverse overlap on distinct
pairs. The diagonal is charged in full. -/
theorem auxiliary_limit {I : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (w u far : ∀ j, I j → ℝ) (cross : ∀ j, I j → I j → ℝ)
    {t ε : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (he : Tendsto ε atTop (𝓝 0))
    (hw : ∀ n i, 0 ≤ w n i) (hs : ∀ n, ∑ i, w n i = 1)
    (hu : ∀ n i, w n i ≤ u n i) (hf : ∀ n i, 0 ≤ far n i)
    (ha : ∀ n i j, 0 ≤ cross n i j)
    (hnear : ∀ n i, w n i ≤ t n + far n i)
    (h1 : Tendsto (fun n => ∑ i, u n i * far n i) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∑ i, ∑ j, u n i*u n j * cross n i j) atTop (𝓝 0))
    (D : ∀ n, I n → I n → ℝ) (hD : ∀ n i j, 0 ≤ D n i j)
    (hpoint : ∀ n i j, D n i j ≤ ε n + far n i + far n j + cross n i j) :
    Tendsto (fun n => (∑ i, w n i * w n i) + ∑ i, ∑ j, w n i * w n j * D n i j)
      atTop (𝓝 0) := by
  have H := ((ht.add h1).add (((he.add h1).add h1).add h2))
  simp only [zero_add] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H ?_ ?_
  · intro n
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hw n i) (hw n j)) (hD n i j))
  intro n
  have hfar (i : I n) := mul_le_mul_of_nonneg_right (hu n i) (hf n i)
  apply add_le_add
  · calc
      _ ≤ ∑ i, (w n i * t n + u n i * far n i) := by
        apply Finset.sum_le_sum
        intro i _
        exact (mul_le_mul_of_nonneg_left (hnear n i) (hw n i)).trans
          (by rw [mul_add]; exact add_le_add le_rfl (hfar i))
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul]
  calc
    _ ≤ ∑ i, ∑ j, (w n i * (w n j * ε n) + u n i * far n i * w n j +
        w n i * (u n j * far n j) + u n i * u n j * cross n i j) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (hpoint n i j) (mul_nonneg (hw n i) (hw n j))).trans ?_
      simp only [mul_add]
      apply add_le_add
      · apply add_le_add
        · apply add_le_add
          · exact le_of_eq (by ring)
          · simpa only [mul_assoc,mul_comm,mul_left_comm] using
              mul_le_mul_of_nonneg_right (hfar i) (hw n j)
        · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hfar j) (hw n i)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hu n i) (hu n j) (hw n j) ((hw n i).trans (hu n i))) (ha n i j)
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul,mul_one]

end GaussianComparison.Limit.Replica
