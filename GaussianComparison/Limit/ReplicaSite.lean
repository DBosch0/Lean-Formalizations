/- Paper III. Realization of the Stein site by the spherical code ensemble. -/
import GaussianComparison.Limit.ReplicaRecord
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
open scoped ENNReal
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank
variable {n p m : ℕ}

attribute [local instance] code_prob

abbrev Env (p m : ℕ) := (Fin m → Mat (p+1) 1) × (Fin p → ℝ)

structure Frame (p n m : ℕ) where
  hp : 0 < p
  X : Mat n (p+1)
  o : Fin (p+1)
  l : ℝ
  d : Fin p → ℝ
  β : ℝ
  hb : 0 ≤ β
  hl : 0 < l
  hd : ∀ i, l ≤ d i

namespace Frame
variable (a : Frame p n m)
def gap (z : Fin p → ℝ) := ∑ i, (a.d i-a.l)*z i ^ 2

def site : Site (Env p m) where
  ν := ENNReal.ofReal ((m:ℝ)+1) • ((codeMeas (p+1) m).prod (gaussPi p))
  finite := ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  l := fun _ => a.l
  D := fun x => a.gap x.2
  S := fun x => rad x.2
  Z := fun x => part a.β a.X x.1
  b := a.β*n
  valid := by
    apply Measure.ae_smul_measure
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (rad_pos a.hp)] with t ht
    exact ⟨a.hl,sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (a.hd i)) (sq_nonneg _),ht,part_nn ..⟩

def cut (x : (Fin m → Mat (p+1) 1) × (Fin (p+1) → ℝ)) : Env p m × ℝ :=
  ((x.1,blk a.o x.2),x.2 a.o)

private theorem transport (F : Env p m × ℝ → ℝ) :
    (∫ t, F t ∂law a.site.ν) =
    ((m:ℝ)+1) * ∫ x, F (a.cut x) ∂(codeMeas (p+1) m).prod (gaussPi (p+1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p+1) => ℝ) a.o
  let g := e.trans MeasurableEquiv.prodComm
  let h := ((MeasurableEquiv.refl (Fin m → Mat (p+1) 1)).prodCongr g).trans
    MeasurableEquiv.prodAssoc.symm
  have mg : MeasurePreserving g (gaussPi (p+1)) ((gaussPi p).prod (gaussianReal 0 1)) :=
    Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (p+1) => gaussianReal (0:ℝ) 1) a.o)
  have mh : MeasurePreserving h ((codeMeas (p+1) m).prod (gaussPi (p+1)))
      (((codeMeas (p+1) m).prod (gaussPi p)).prod (gaussianReal 0 1)) :=
    (measurePreserving_prodAssoc ..).symm.comp ((MeasurePreserving.id _).prod mg)
  change (∫ t, F t ∂(ENNReal.ofReal ((m:ℝ)+1) • ((codeMeas (p+1) m).prod (gaussPi p))).prod
    (gaussianReal 0 1)) = _
  rw [Measure.prod_smul_left, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← mh.integral_comp' F]
  rfl

private theorem ray_gap (y : Fin (p+1) → ℝ) (hy : 0 < rad y) :
    ray a.o a.l a.d y = a.l + a.gap (blk a.o y) / (y a.o ^ 2 + rad (blk a.o y)) := by
  unfold ray gap rad
  unfold rad at hy
  rw [Fin.sum_univ_succAbove _ a.o] at hy
  rw [Fin.sum_univ_succAbove _ a.o,Fin.sum_univ_succAbove (fun i => y i ^ 2) a.o]
  simp only [dfull,ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,blk,
    sub_mul,sum_sub_distrib,← mul_sum]
  field_simp
  ring

private theorem test {F : Env p m × ℝ → ℝ} {g : (Fin (p+1) → ℝ) → ℝ}
    (hg : Integrable g (gaussPi (p+1))) (k : ℕ)
    (he : ∀ C y, 0 < rad y → F (a.cut (C,y)) =
      weight (a.β*n) (part a.β a.X C) (√(ray a.o a.l a.d y)) ^ k * g y) :
    (∫ t, F t ∂law a.site.ν) =
    ((m:ℝ)+1) * ∫ y, mix m a.β a.X k (ray a.o a.l a.d y) * g y ∂gaussPi (p+1) := by
  let μ := (codeMeas (p+1) m).prod (gaussPi (p+1))
  let W := fun x : (Fin m → Mat (p+1) 1) × (Fin (p+1) → ℝ) =>
    weight (a.β*n) (part a.β a.X x.1) (√(ray a.o a.l a.d x.2)) ^ k
  have hw : Measurable W := by
    have := part_meas (m := m) a.β a.X
    unfold W weight ray
    fun_prop
  have hi : Integrable (fun x => W x * g x.2) μ := by
    refine (hg.comp_snd (μ := codeMeas (p+1) m)).bdd_mul hw.aestronglyMeasurable (c := 1) ?_
    filter_upwards with x
    have hz := part_nn a.β a.X x.1
    unfold W weight
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (div_le_self zero_le_one (by simp; positivity))
  rw [a.transport F]
  congr 1
  refine (integral_congr_ae (g := fun x => W x * g x.2) ?_).trans ?_
  · filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (rad_pos (Nat.succ_pos p))]
      with x hx using he x.1 x.2 hx
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_mul_const]
  rfl

theorem moment (k : ℕ) :
    (∫ t, a.site.w t ^ k ∂law a.site.ν) =
    ((m:ℝ)+1) * ∫ y, mix m a.β a.X k (ray a.o a.l a.d y) ∂gaussPi (p+1) := by
  simpa only [mul_one] using a.test (F := fun t => a.site.w t ^ k)
    (integrable_const (1:ℝ)) k (by
      intro C y hy
      rw [a.ray_gap y hy,mul_one]
      rfl)

def distribution := selected a.o a.l a.d ((m:ℝ)+1) (mix m a.β a.X 1)

theorem diagonal :
    a.site.pd = ((m:ℝ)+1) * ∫ y, mix m a.β a.X 2 (ray a.o a.l a.d y) ∂gaussPi (p+1) := by
  simpa only [Site.pd,pow_two] using a.moment 2

theorem bottom :
    a.site.bottom / ((p:ℝ)+1) = ∫ z, z 2 ∂a.distribution := by
  have hf := mix_properties m a.hb a.X 1
  let f := mix m a.β a.X 1
  let F := fun y => f (ray a.o a.l a.d y) * coord a.o y
  have hF : Measurable F := by
    have hh : Measurable f := hf.1.measurable
    unfold F ray coord rad
    fun_prop
  have hu : ∀ y, F y ∈ Icc (0:ℝ) 1 := fun y =>
    ⟨mul_nonneg (hf.2.2 _).1 (coord_unit _ _).1,
      (mul_le_of_le_one_left (coord_unit _ _).1 (hf.2.2 _).2).trans (coord_unit _ _).2⟩
  have hs : ∀ c : ℝ, 0 < c → ∀ y, F (fun i => c * y i) = F y := by
    intro c hc y
    have hr : ray a.o a.l a.d (fun i => c * y i) = ray a.o a.l a.d y := by
      unfold ray
      simp only [mul_pow, mul_left_comm (dfull _ _ _ _) (c^2),← mul_sum,
        mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
    unfold F coord rad
    rw [hr]
    simp only [mul_pow,← mul_sum,mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
  have hg : Integrable (fun y => y a.o ^ 2) (gaussPi (p+1)) := by
    refine (rad_int _).mono' (((measurable_pi_apply a.o).pow_const 2).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (mem_univ _)
  have he := a.test (F := fun t => t.2 * (t.2 * a.site.w t)) hg 1 (by
    intro C y hy
    rw [a.ray_gap y hy,pow_one]
    change y a.o * (y a.o * a.site.w (a.cut (C,y))) = a.site.w (a.cut (C,y)) * y a.o ^ 2
    ring)
  have hi : (∫ y, f (ray a.o a.l a.d y) * y a.o ^ 2 ∂gaussPi (p+1)) =
      (p+1:ℕ) * ∫ y, F y ∂gaussPi (p+1) := by
    rw [← radial_mean hF hu hs]
    apply integral_congr_ae
    filter_upwards [rad_pos (Nat.succ_pos p)] with y hy
    unfold F coord
    field_simp
  unfold Site.bottom distribution
  rw [he,hi,selected_int _ _ _ (by positivity) hf.1.measurable (fun x => (hf.2.2 x).1)
    (measurable_pi_apply 2)]
  change ((m:ℝ)+1) * (↑(p+1:ℕ) * ∫ y, F y ∂gaussPi (p+1)) / ((p:ℝ)+1) =
    ((m:ℝ)+1) * ∫ y, F y ∂gaussPi (p+1)
  push_cast
  field_simp

theorem score_law {U : ℝ} (hd : ∀ i, dfull a.o a.l a.d i ∈ Icc a.l U) (v : ℝ) :
    a.site.err v = ∫ z, |excess z - v| ∂a.distribution := by
  let g := fun z : Record => |excess z - v|
  have hg : Measurable g := by unfold g excess; fun_prop
  have hf := mix_properties m a.hb a.X 1
  have hi : Integrable (fun y => g (record a.o a.l a.d y)) (gaussPi (p+1)) := by
    refine (integrable_const (1 * (U-a.l) / √a.l + |v|)).mono'
      (hg.comp (record_meas ..)).aestronglyMeasurable ?_
    filter_upwards [rad_pos (Nat.succ_pos p)] with y hy
    have hq := ray_bounds hd hy
    have hc := coord_unit a.o y
    change ‖|coord a.o y * (ray a.o a.l a.d y - a.l) / √(ray a.o a.l a.d y) - v|‖ ≤ _
    rw [Real.norm_eq_abs,abs_abs]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hc.1 (sub_nonneg.mpr hq.1)) (sqrt_nonneg _))]
    exact div_le_div₀ (mul_nonneg zero_le_one (sub_nonneg.mpr (hq.1.trans hq.2)))
      (mul_le_mul hc.2 (sub_le_sub hq.2 le_rfl) (sub_nonneg.mpr hq.1) zero_le_one) (sqrt_pos.mpr a.hl)
      (sqrt_le_sqrt hq.1)
  unfold Site.err distribution
  rw [selected_int _ _ _ (by positivity) hf.1.measurable (fun x => (hf.2.2 x).1) hg]
  apply a.test hi 1
  intro C y hy
  rw [pow_one,mul_comm]
  have hr : rad y = y a.o ^ 2 + rad (blk a.o y) := Fin.sum_univ_succAbove _ a.o
  change a.site.w (a.cut (C,y)) * |a.site.v (a.cut (C,y)) - v| =
    _ * |coord a.o y * (ray a.o a.l a.d y - a.l) / √(ray a.o a.l a.d y) - v|
  unfold coord
  rw [hr,a.ray_gap y hy,add_sub_cancel_left]
  rfl

theorem regular (hnorm : ((m:ℝ)+1) * (∫ y, mix m a.β a.X 1
    (ray a.o a.l a.d y) ∂gaussPi (p+1)) = 1) : Regular a.site := by
  have hw : (∫ t, a.site.w t ∂law a.site.ν) = 1 := by simpa using (a.moment 1).trans hnorm
  have hi : Integrable a.site.w (law a.site.ν) :=
    Integrable.of_integral_ne_zero (hw ▸ by norm_num : (∫ t, a.site.w t ∂law a.site.ν) ≠ 0)
  have hw1 (t : Env p m × ℝ) : ‖a.site.w t‖ ≤ 1 := by
    change ‖weight _ (part a.β a.X t.1.1) _‖ ≤ _
    have := part_nn a.β a.X t.1.1
    unfold weight
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_self zero_le_one (by simp; positivity)
  refine ⟨hw,hi,?_,?_⟩
  · obtain ⟨U,hU⟩ := (Set.finite_range (fun i => a.d i - a.l)).bddAbove
    have hu : 0 ≤ U := (sub_nonneg.mpr (a.hd ⟨0,a.hp⟩)).trans (hU ⟨_,rfl⟩)
    refine hi.bdd_mul ?_ (c := U / √a.l) ?_
    · change AEStronglyMeasurable (fun t : Env p m × ℝ =>
        score a.l (a.gap t.1.2) (rad t.1.2) t.2) _
      unfold score mass energy rad gap
      apply Measurable.aestronglyMeasurable
      fun_prop
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae a.site.valid] with t ht
    have hS : 0 < rad t.1.2 := ht.2.2.1
    have hD : 0 ≤ a.gap t.1.2 := ht.2.1
    have hl := a.hl
    have hT : 0 < t.2 ^ 2 + rad t.1.2 := by positivity
    have hq : a.gap t.1.2 / (t.2 ^ 2 + rad t.1.2) ≤ U := by
      rw [div_le_iff₀ hT]
      refine le_trans (b := U * rad t.1.2) ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sq_nonneg _)) hu)
      unfold gap rad
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hU ⟨i,rfl⟩) (sq_nonneg _)
    change ‖score a.l (a.gap t.1.2) (rad t.1.2) t.2‖ ≤ _
    unfold score mass energy
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_div₀ hu ((mul_le_of_le_one_left (by positivity)
      ((div_le_iff₀ hT).mpr (by linarith))).trans hq) (sqrt_pos.mpr hl)
      (sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
  · have h := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    have h2 : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
    refine (h2.comp_snd (μ := a.site.ν)).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact measurable_snd.aestronglyMeasurable.mul
        (measurable_snd.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    rw [← mul_assoc,← pow_two,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (hw1 t)

end Frame

/-- A fixed matrix and a positive least eigenvalue give the actual Stein site. -/
def matrixFrame (m : ℕ) {α β : ℝ} (hb : 0 ≤ β) (hp : 0 < p) (X : Mat n (p+1))
    (o : Fin (p+1)) (hl : 0 < dW α X o) (hd : ∀ i, dW α X o ≤ dW α X i) : Frame p n m :=
  ⟨hp,X,o,dW α X o,fun i => dW α X (o.succAbove i),β,hb,hl,fun i => hd (o.succAbove i)⟩

theorem matrix_regular (m : ℕ) {α β : ℝ} (hb : 0 ≤ β) (hp : 0 < p)
    (hn : 0 < n) (ha : 0 < α) (hsize : α * (↑(p+1 : ℕ):ℝ) = n)
    (X : Mat n (p+1)) (o : Fin (p+1)) (hl : 0 < dW α X o) (hd : ∀ i, dW α X o ≤ dW α X i) :
    Regular (matrixFrame m hb hp X o hl hd).site :=
  Frame.regular _ (mix_normalised m hb hn ha hsize X o)

theorem ensemble_diagonal {γ β α : ℝ} (hb : 0 ≤ β) (hp : 0 < p) (hn : 0 < n) (ha : 0 < α)
    (hsize : α * (↑(p+1 : ℕ):ℝ) = n) (hM : Mcode γ (p+1) = m+1)
    (o : Mat n (p+1) → Fin (p+1)) (h : ∀ᵐ X ∂Xlaw n (p+1),
      0 < dW α X (o X) ∧ ∀ i, dW α X (o X) ≤ dW α X i) :
    (orig0 γ β n (p+1) fun _ _ i j => if i = j then 1 else 0) =
    ∫ X, if hh : 0 < dW α X (o X) ∧ ∀ i, dW α X (o X) ≤ dW α X i then
      (matrixFrame m hb hp X (o X) hh.1 hh.2).site.pd else 0 ∂Xlaw n (p+1) := by
  rw [orig_spectral hb hn ha hsize hM o]
  apply integral_congr_ae
  filter_upwards [h] with X hx
  rw [dite_eq_left hx,Frame.diagonal]
  rfl
end GaussianComparison.Limit.Replica
