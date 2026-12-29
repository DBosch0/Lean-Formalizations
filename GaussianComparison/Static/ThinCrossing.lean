import GaussianComparison.Static.RandomCrossing

/-! Pairwise slices of a Gaussian field. The ambient covariance may be singular. -/
open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nontrivial IR] {N : ℕ}
local notation "X" => IL × IR
local notation "MatG" => Matrix (IL × IR) (Fin (N+1)) ℝ

private lemma no_atom {n : ℕ} (a : Fin n → ℝ) (ha : a ≠ 0) (c : ℝ) :
    ∀ᵐ g ∂gaussPi n, a ⬝ᵥ g ≠ c := by
  have hp : 0 < a ⬝ᵥ a := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  have hv : (a ⬝ᵥ a).toNNReal ≠ 0 := by simpa using hp
  have he : (gaussPi n) ((fun g => a ⬝ᵥ g) ⁻¹' {c}) = 0 := by
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton c),law_linform,
      gaussianReal_apply _ hv, Measure.restrict_singleton, Real.volume_singleton, zero_smul]
    simp
  exact compl_mem_ae_iff.mpr he

private def slopeG (M : MatG) (i : Fin (N+1)) (x y : X) := M y i - M x i
private def baseG (M : MatG) (i : Fin (N+1)) (f : X → ℝ) (g : Fin N → ℝ) (x : X) :=
  (fun j => M x (i.succAbove j)) ⬝ᵥ g + f x
private def hitG (M : MatG) (i : Fin (N+1)) (x y : X) (f : X → ℝ) (g : Fin N → ℝ) (v : ℝ) :=
  (v + (baseG M i f g x - baseG M i f g y)) / slopeG M i x y
private def fieldG (M : MatG) (i : Fin (N+1)) (f : X → ℝ) (g : Fin N → ℝ) (u : ℝ) (x : X) :=
  M x i * u + baseG M i f g x

private lemma gapG (M : MatG) (i : Fin (N+1)) (x y : X) (f : X → ℝ) (g : Fin N → ℝ)
    (v : ℝ) (hd : slopeG M i x y ≠ 0) :
    let H := fieldG M i f g (hitG M i x y f g v)
    H y - H x = v := by
  simp only [fieldG,hitG]
  unfold slopeG at *
  field_simp
  ring

private lemma slice_regular (M : MatG) (hM : Function.Injective M)
    (hn : ∀ a b, M a ⬝ᵥ M a = M b ⬝ᵥ M b) (i : Fin (N+1)) (x y : X)
    (hd : slopeG M i x y ≠ 0) (f : X → ℝ) :
    ∀ᵐ g ∂gaussPi N, ∀ z, z ≠ x → z ≠ y →
      fieldG M i f g (hitG M i x y f g 0) z ≠ fieldG M i f g (hitG M i x y f g 0) x := by
  refine ae_all_iff.mpr fun z => ?_
  by_cases hx : z = x
  · simp [hx]
  by_cases hy : z = y
  · simp [hy]
  let r := (M z i - M x i) / slopeG M i x y
  let a := fun j : Fin (N+1) => M z j - M x j - r * (M y j - M x j)
  have ha : (fun j => a (i.succAbove j)) ≠ 0 := by
    intro he
    have e : M z - M x = r • (M y - M x) := by
      funext j
      change M z j - M x j = r * (M y j - M x j)
      cases j using Fin.succAboveCases i with
      | x => exact (div_mul_cancel₀ _ hd).symm
      | p j => exact sub_eq_zero.mp (congrFun he j)
    have hzy : M z = M x + r • (M y - M x) := by rw [← e]; abel
    have hq := hn z x
    rw [hzy] at hq
    have hne : 0 < (M y - M x) ⬝ᵥ (M y - M x) :=
      sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hd⟩
    have hz : r * (r - 1) * ((M y - M x) ⬝ᵥ (M y - M x)) = 0 := by
      simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        sub_dotProduct,dotProduct_sub,hn y x,dotProduct_comm (M y) (M x)] at hq ⊢
      linear_combination hq
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne.ne') with h|h
    · exact hx (hM (by simpa [h] using hzy))
    · exact hy (hM (by rw [sub_eq_zero.mp h,one_smul] at hzy; rw [hzy]; abel))
  filter_upwards [no_atom _ ha (f x - f z - r * (f x - f y))] with g hg
  intro _ _ he
  apply hg
  have ea : (fun j => a (i.succAbove j)) ⬝ᵥ g =
      baseG M i f g z - f z - (baseG M i f g x - f x) -
      r * (baseG M i f g y - f y - (baseG M i f g x - f x)) := by
    simp only [baseG,add_sub_cancel_right,dotProduct,a,sub_mul,mul_assoc,← sum_sub_distrib,mul_sum]
  rw [ea]
  simp only [fieldG,hitG,zero_add] at he
  unfold r
  field_simp at he ⊢
  linarith


private def gate (x y : X) : Set (X → ℝ) :=
  {H | (∀ L, L ≠ x.1 → H (L, x.2) < H x) ∧
       (∀ L, L ≠ y.1 → H (L, y.2) < H y) ∧
       (∀ R, R ≠ x.2 → R ≠ y.2 → ∃ L, H y < H (L, R))}

private lemma gate_meas (x y : X) : MeasurableSet (gate x y) := by
  simp only [gate,Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists]
  repeat' first | apply MeasurableSet.inter | (apply MeasurableSet.iInter; intro)
                | (apply MeasurableSet.iUnion; intro) | exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

private lemma gate_stable {ι : Type} {l : Filter ι} (x y : X) (hxy : x.2 ≠ y.2)
    {F : ι → X → ℝ} {H : X → ℝ} (hF : Tendsto F l (𝓝 H))
    (he : H y = H x) (hreg : ∀ z, z ≠ x → z ≠ y → H z ≠ H x) :
    ∀ᶠ j in l, F j ∈ gate x y ↔ H ∈ gate x y := by
  have cmp (a b : X) (h : H a ≠ H b) : ∀ᶠ j in l, F j a < F j b ↔ H a < H b := by
    rcases lt_or_gt_of_ne h with h|h
    · exact (Tendsto.eventually_lt (tendsto_pi_nhds.mp hF a)
        (tendsto_pi_nhds.mp hF b) h).mono fun _ hj => iff_of_true hj h
    · exact (Tendsto.eventually_lt (tendsto_pi_nhds.mp hF b)
        (tendsto_pi_nhds.mp hF a) h).mono fun _ hj => iff_of_false hj.not_gt h.not_gt
  have ev : ∀ᶠ j in l, ∀ a b, H a ≠ H b → (F j a < F j b ↔ H a < H b) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun h => cmp a b h
  filter_upwards [ev] with j hj
  simp only [gate,Set.mem_ofPred_eq]
  refine and_congr (forall_congr' fun a => imp_congr_ctx Iff.rfl fun ha => hj _ _ ?_)
    (and_congr (forall_congr' fun a => imp_congr_ctx Iff.rfl fun ha => hj _ _ ?_)
      (forall_congr' fun b => imp_congr_ctx Iff.rfl fun hb => imp_congr_ctx Iff.rfl fun hb' =>
        exists_congr fun a => hj _ _ ?_))
  · exact hreg _ (fun h => ha (congrArg Prod.fst h)) (fun h => hxy (congrArg Prod.snd (show (a,x.2) = y from h) : (a,x.2).2 = y.2))
  · rw [he]
    exact hreg _ (fun h => hxy ((congrArg Prod.snd (show (a,y.2) = x from h) : (a,y.2).2 = x.2).symm)) (fun h => ha (congrArg Prod.fst h))
  · rw [he]
    exact (hreg _ (fun h => hb (congrArg (fun z : IL × IR => z.2) h)) (fun h => hb' (congrArg (fun z : IL × IR => z.2) h))).symm

private def sliceG (M : MatG) (i : Fin (N+1)) (x y : X) (f : X → ℝ) (g : Fin N → ℝ)
    (h s : ℝ) : ℝ :=
  let u := hitG M i x y f g (h*s)
  |(slopeG M i x y)⁻¹| * (gaussianPDFReal 0 1 u *
    (gate x y).indicator (fun _ => (1:ℝ)) (fieldG M i f g u))

private lemma scalar_slice (M : MatG) (i : Fin (N+1)) (x y : X) (f : X → ℝ) (g : Fin N → ℝ)
    {h : ℝ} (hh : 0 < h) (hd : slopeG M i x y ≠ 0) :
    h⁻¹ * (∫ u, (openTie x y h).indicator (fun _ => (1:ℝ)) (fieldG M i f g u) ∂gaussianReal 0 1)
      = ∫ s in Set.Ioo (0:ℝ) 1, sliceG M i x y f g h s := by
  classical
  let d := slopeG M i x y
  let G := fun u => gaussianPDFReal 0 1 u * (openTie x y h).indicator (fun _ => (1:ℝ)) (fieldG M i f g u)
  have he : (∫ s, G (hitG M i x y f g (h*s))) = |(h/d)⁻¹| * ∫ u, G u := by
    let c := (baseG M i f g x - baseG M i f g y)/d
    simp_rw [show ∀ s, hitG M i x y f g (h*s) = h/d*s+c by intro s; unfold hitG c d; ring]
    rw [Measure.integral_comp_mul_left (fun u => G (u+c)) (h/d),integral_add_right_eq_self,smul_eq_mul]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  change h⁻¹ * (∫ u, G u) = _
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
  have hid : (Set.Ioo (0:ℝ) 1).indicator (sliceG M i x y f g h) =
      fun s => |d⁻¹| * G (hitG M i x y f g (h*s)) := by
    funext s
    let H := fieldG M i f g (hitG M i x y f g (h*s))
    have hg : H y - H x = h*s := gapG _ _ _ _ _ _ _ hd
    have e : H ∈ openTie x y h ↔ s ∈ Set.Ioo (0:ℝ) 1 ∧ H ∈ gate x y := by
      have e1 : H x < H y ↔ 0 < s := by rw [← sub_pos, hg, mul_pos_iff_of_pos_left hh]
      have e2 : H y < H x + h ↔ s < 1 := by
        rw [add_comm, ← sub_lt_iff_lt_add, hg, mul_lt_iff_lt_one_right hh]
      simp only [openTie,gate,Set.mem_ofPred_eq,Set.mem_Ioo,e1,e2]
      tauto
    change _ = _ * (_ * (openTie x y h).indicator _ H)
    unfold sliceG
    simp only [Set.indicator, H] at e ⊢
    simp only [e]
    by_cases hh1 : s ∈ Set.Ioo (0:ℝ) 1 <;> simp [hh1, d]
  rw [hid,MeasureTheory.integral_const_mul,he]
  have hd' : d ≠ 0 := hd
  rw [inv_div,abs_div,abs_of_pos hh,abs_inv]
  field_simp


private lemma split_pair (M : MatG) (i : Fin (N+1)) (x y : X) (f : X → ℝ)
    {h : ℝ} (hh : 0 < h) (hd : slopeG M i x y ≠ 0) :
    h⁻¹ * (∫ g, (openTie x y h).indicator (fun _ => (1:ℝ)) (M *ᵥ g + f) ∂gaussPi (N+1))
      = ∫ g, ∫ s in Set.Ioo (0:ℝ) 1, sliceG M i x y f g h s ∂volume ∂gaussPi N := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) i
  have he : MeasurePreserving e (gaussPi (N+1)) ((gaussianReal 0 1).prod (gaussPi N)) :=
    measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) i
  let G := fun g => (openTie x y h).indicator (fun _ => (1:ℝ)) (M *ᵥ g + f)
  have hg : Integrable G (gaussPi (N+1)) := by
    refine Integrable.of_bound (((measurable_const.indicator (isOpen_openTie x y h).measurableSet).comp
      (show Measurable (fun g => M *ᵥ g + f) by fun_prop)).aestronglyMeasurable) 1 ?_
    exact ae_of_all _ fun g => by simp [G, Set.indicator]; split <;> simp
  rw [← he.symm.integral_comp' G,integral_prod_symm (fun z => G (e.symm z)) ((he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hg),
      ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only
  rw [← scalar_slice M i x y f g hh hd]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hu : M *ᵥ (e.symm (u,g)) + f = fieldG M i f g u := by
    change M *ᵥ (i.insertNth u g) + f = _
    funext a
    simp only [Pi.add_apply,fieldG,baseG,mulVec,dotProduct]
    rw [Fin.sum_univ_succAbove _ i]
    simp [add_assoc]
  simp only [G,hu]

private lemma slice_bound (M : MatG) (i : Fin (N+1)) (x y : X) (f : X → ℝ)
    (g : Fin N → ℝ) (h s : ℝ) :
    ‖sliceG M i x y f g h s‖ ≤ |(slopeG M i x y)⁻¹| * (√(2*π))⁻¹ := by
  have hp (u : ℝ) : |gaussianPDFReal 0 1 u| ≤ (√(2*π))⁻¹ := by
    rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal_def]
    simp only [NNReal.coe_one,mul_one,sub_zero]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  simp only [sliceG,Real.norm_eq_abs,abs_mul,abs_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold Set.indicator
  split
  · simpa using hp (hitG M i x y f g (h*s))
  · simp

variable (μ : Measure (IL × IR → ℝ)) [IsProbabilityMeasure μ]
private def sliceLaw (μ : Measure (IL × IR → ℝ)) (n : ℕ) : Measure ((X → ℝ) × (Fin n → ℝ) × ℝ) := μ.prod ((gaussPi n).prod ((volume : Measure ℝ).restrict (Set.Ioo (0:ℝ) 1)))
private def sliceFun (M : MatG) (i : Fin (N+1)) (x y : X) (h : ℝ)
    (z : (X → ℝ) × (Fin N → ℝ) × ℝ) := sliceG M i x y z.1 z.2.1 h z.2.2

private lemma slice_int (M : MatG) (i : Fin (N+1)) (x y : X) (h : ℝ) :
    Integrable (sliceFun M i x y h) (sliceLaw μ N) := by
  unfold sliceLaw
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0:ℝ) 1)) := by
    exact isFiniteMeasure_restrict.mpr (by simp)
  refine Integrable.of_bound ?_ _ (ae_of_all _ fun z => slice_bound M i x y z.1 z.2.1 h z.2.2)
  let u := fun z : (X → ℝ) × (Fin N → ℝ) × ℝ => hitG M i x y z.1 z.2.1 (h*z.2.2)
  have hc : Continuous u := by unfold u hitG baseG; fun_prop
  have hc' : Continuous (fun z => fieldG M i z.1 z.2.1 (u z)) := by
    apply continuous_pi
    intro a
    unfold fieldG baseG
    fun_prop
  have hp : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  exact (((hp.comp hc).measurable.mul ((measurable_const.indicator (gate_meas x y)).comp hc'.measurable)).const_mul _).aestronglyMeasurable

private lemma pair_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {M : ι → MatG} {M₀ : MatG} (hm : Tendsto M l (𝓝 M₀))
    (hin : Function.Injective M₀) (hn : ∀ a b, M₀ a ⬝ᵥ M₀ a = M₀ b ⬝ᵥ M₀ b)
    {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) (x y : X) (hxy : x.2 ≠ y.2)
    (i : Fin (N+1)) (hd : slopeG M₀ i x y ≠ 0) :
    Tendsto (fun j => ∫ f, (h j)⁻¹ * ∫ g, (openTie x y (h j)).indicator (fun _ => (1:ℝ))
      (M j *ᵥ g + f) ∂gaussPi (N+1) ∂μ) l (𝓝 (∫ z, sliceFun M₀ i x y 0 z ∂sliceLaw μ N)) := by
  have hd' : Tendsto (fun j => slopeG (M j) i x y) l (𝓝 (slopeG M₀ i x y)) :=
    (show Continuous (fun m : MatG => slopeG m i x y) by unfold slopeG; fun_prop).continuousAt.tendsto.comp hm
  have hdn := hd'.eventually (isOpen_ne.mem_nhds hd)
  have hc := (hd'.inv₀ hd).abs
  have hf : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hi : IsFiniteMeasure (sliceLaw μ N) := by unfold sliceLaw; infer_instance
  have he : ∀ᶠ j in l, (∫ z, sliceFun (M j) i x y (h j) z ∂sliceLaw μ N) =
      ∫ f, (h j)⁻¹ * ∫ g, (openTie x y (h j)).indicator (fun _ => (1:ℝ))
        (M j *ᵥ g + f) ∂gaussPi (N+1) ∂μ := by
    filter_upwards [hdn,hh.eventually eventually_mem_nhdsWithin] with j hj hj'
    have hI := slice_int μ (M j) i x y (h j)
    unfold sliceLaw at *
    rw [integral_prod _ hI]
    refine integral_congr_ae ?_
    filter_upwards [hI.prod_right_ae] with f hif
    rw [integral_prod _ hif,split_pair _ i _ _ _ hj' hj]
    rfl
  refine Tendsto.congr' he ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => (|(slopeG M₀ i x y)⁻¹| + 1) * (√(2*π))⁻¹)
    (Eventually.of_forall fun j => (slice_int μ (M j) i x y (h j)).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one _))] with j hj
    exact ae_of_all _ fun z => (slice_bound _ _ _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right hj.le (by positivity))
  · let reg := fun z : (X → ℝ) × (Fin N → ℝ) × ℝ =>
      let H := fieldG M₀ i z.1 z.2.1 (hitG M₀ i x y z.1 z.2.1 0)
      ∀ a, a ≠ x → a ≠ y → H a ≠ H x
    have hr : ∀ᵐ z ∂sliceLaw μ N, reg z := by
      have ms : MeasurableSet {z | reg z} := by
        simp only [reg,Set.ofPred_forall]
        repeat' (apply MeasurableSet.iInter; intro)
        refine (show MeasurableSet {w : (X → ℝ) × (Fin N → ℝ) × ℝ | fieldG M₀ i w.1 w.2.1 (hitG M₀ i x y w.1 w.2.1 0) _ = fieldG M₀ i w.1 w.2.1 (hitG M₀ i x y w.1 w.2.1 0) x} from measurableSet_eq_fun ?_ ?_).compl
        all_goals unfold fieldG hitG baseG; fun_prop
      refine (Measure.ae_prod_iff_ae_ae ms).mpr (ae_of_all _ fun f => ?_)
      exact (Measure.quasiMeasurePreserving_fst.ae (slice_regular M₀ hin hn i x y hd f))
    filter_upwards [hr] with z hz
    let u := fun j => hitG (M j) i x y z.1 z.2.1 (h j*z.2.2)
    let v := hitG M₀ i x y z.1 z.2.1 0
    have hb (a : X) : Tendsto (fun j => baseG (M j) i z.1 z.2.1 a) l
        (𝓝 (baseG M₀ i z.1 z.2.1 a)) :=
      (show Continuous (fun m : MatG => baseG m i z.1 z.2.1 a) by unfold baseG; fun_prop).continuousAt.tendsto.comp hm
    have hu : Tendsto u l (𝓝 v) := by
      have ht := ((tendsto_nhds_of_tendsto_nhdsWithin hh).mul_const z.2.2)
      rw [zero_mul] at ht
      exact (ht.add ((hb x).sub (hb y))).div hd' hd
    have ht : Tendsto (fun j => fieldG (M j) i z.1 z.2.1 (u j)) l (𝓝 (fieldG M₀ i z.1 z.2.1 v)) :=
      tendsto_pi_nhds.mpr fun a => ((show Tendsto (fun j => M j a i) l (𝓝 (M₀ a i)) from
        (show Continuous (fun m : MatG => m a i) by fun_prop).continuousAt.tendsto.comp hm).mul hu).add (hb a)
    have ev := gate_stable x y hxy ht (sub_eq_zero.mp (gapG M₀ i x y z.1 z.2.1 0 hd)) hz
    have hp := (show Continuous (gaussianPDFReal 0 1) by unfold gaussianPDFReal; fun_prop).continuousAt.tendsto.comp hu

    have hg : Tendsto (fun j => (gate x y).indicator (fun _ => (1:ℝ)) (fieldG (M j) i z.1 z.2.1 (u j))) l
        (𝓝 ((gate x y).indicator (fun _ => (1:ℝ)) (fieldG M₀ i z.1 z.2.1 v))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev] with j hj
      by_cases hmem : fieldG M₀ i z.1 z.2.1 v ∈ gate x y
      · simp [Set.indicator_of_mem hmem, Set.indicator_of_mem (hj.mpr hmem)]
      · simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hj.mp hmem)]
    simp only [sliceFun,sliceG,zero_mul]
    exact hc.mul (hp.mul hg)

variable (P : (IL × IR) → (IL × IR) → ℝ)

lemma thin_sum (A B : MatG) (t h : ℝ)
    (hin : Function.Injective (√t • A + √(1-t) • B)) :
    let M := √t • A + √(1-t) • B
    (∫ f, tieRatio f P A B t h ∂μ) =
      ∑ x : X, ∑ y : X, if x.2 ≠ y.2 then P x y *
        (∫ f, h⁻¹ * ∫ g, (openTie x y h).indicator (fun _ => (1:ℝ))
          (M *ᵥ g + f) ∂gaussPi (N+1) ∂μ) else 0 := by
  intro M
  let W := fun (x y : X) (f : X → ℝ) (g : Fin (N+1) → ℝ) =>
    (openTie x y h).indicator (fun _ => (1:ℝ)) (M *ᵥ g + f)
  let Z := fun (x y : X) f g => if x.2 ≠ y.2 then P x y * W x y f g else 0
  have hw (x y : X) (f : X → ℝ) (g : Fin (N+1) → ℝ) : ‖Z x y f g‖ ≤ |P x y| := by
    unfold Z W Set.indicator
    split_ifs <;> simp
  have hm (x y : X) : Measurable (Function.uncurry (Z x y)) := by
    unfold Function.uncurry Z W
    split_ifs
    · exact measurable_const.mul ((measurable_const.indicator (isOpen_openTie x y h).measurableSet).comp
        (show Measurable fun z : (X → ℝ) × (Fin (N+1) → ℝ) => M *ᵥ z.2 + z.1 by fun_prop))
    exact measurable_const
  have hi (x y : X) (f : X → ℝ) : Integrable (Z x y f) (gaussPi (N+1)) :=
    Integrable.of_bound ((hm x y).comp measurable_prodMk_left).aestronglyMeasurable _ (ae_of_all _ (hw x y f))
  have hj (x y : X) : Integrable (fun f => ∫ g, Z x y f g ∂gaussPi (N+1)) μ :=
    (show Integrable (Function.uncurry (Z x y)) (μ.prod (gaussPi (N+1))) from
      Integrable.of_bound (hm x y).aestronglyMeasurable _ (ae_of_all _ fun z => hw x y z.1 z.2)).integral_prod_left
  have he (f : X → ℝ) : tieRatio f P A B t h =
      h⁻¹ * ∑ x, ∑ y, ∫ g, Z x y f g ∂gaussPi (N+1) := by
    have hn : ∀ᵐ g ∂gaussPi (N+1), ∀ a b, a ≠ b → (M *ᵥ g + f) a ≠ (M *ᵥ g + f) b := by
      refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
      by_cases hab : a = b
      · simp [hab]
      filter_upwards [no_atom (M a - M b) (sub_ne_zero.mpr (hin.ne hab)) (f b - f a)] with g hg
      intro _ e
      apply hg
      rw [sub_dotProduct]
      simp only [Pi.add_apply, mulVec] at e
      linarith
    have hs (x : X) := integral_finsetSum univ (fun y _ => hi x y f)
    simp_rw [← hs]
    rw [← integral_finsetSum univ (fun x _ => integrable_finsetSum _ fun y _ => hi x y f)]
    unfold tieRatio
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hn] with g hnotie
    have ht : Ht A B f t g = M *ᵥ g + f := by simp [Ht,M,add_mulVec,smul_mulVec]
    simp only [ht,Z,W]
    set H := M *ᵥ g + f
    have hRne12 : (xstar1 H).2 ≠ (xstar2 H).2 := (R2star_ne H).symm
    rw [Finset.sum_eq_single (xstar1 H) (fun x₁ _ hx₁ => Finset.sum_eq_zero fun x₂ _ => by
          split_ifs with hR
          · rw [Set.indicator_of_notMem (fun hm => hx₁ ((openTie_iff_of_notie hnotie hR).1 hm).1.symm), mul_zero]
          · rfl) (by simp)]
    rw [Finset.sum_eq_single (xstar2 H) (fun x₂ _ hx₂ => by
          split_ifs with hR
          · rw [Set.indicator_of_notMem (fun hm => hx₂ ((openTie_iff_of_notie hnotie hR).1 hm).2.1.symm), mul_zero]
          · rfl) (by simp)]
    rw [ite_eq_left hRne12]
    by_cases hsp : spacing H < h
    · rw [Set.indicator_of_mem hsp, Set.indicator_of_mem ((openTie_iff_of_notie hnotie hRne12).2 ⟨rfl, rfl, hsp⟩)]
    · rw [Set.indicator_of_notMem hsp, Set.indicator_of_notMem (fun hm => hsp ((openTie_iff_of_notie hnotie hRne12).1 hm).2.2)]
  simp_rw [he]
  rw [MeasureTheory.integral_const_mul,integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hj x y),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hj x y),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : x.2 ≠ y.2
  · simp only [Z,ite_eq_left hx,W,MeasureTheory.integral_const_mul]
    ring
  · simp only [Z,ite_eq_right hx,integral_zero,mul_zero]

/-- Right density of the weighted spacing measure, including singular fields. -/
def thinDensity (A B : MatG) (t : ℝ) :=
  (𝓝[>] (0:ℝ)).limUnder (fun h => ∫ f, tieRatio f P A B t h ∂μ)

theorem joint_tie_limit (A B C D : MatG) (t : ℝ)
    (hin : ∀ r : ℝ, Function.Injective (√t • (A + r • C) + √(1-t) • (B + r • D)))
    (hn : let M := √t • A + √(1-t) • B
          ∀ a b, M a ⬝ᵥ M a = M b ⬝ᵥ M b) :
    Tendsto (fun z : ℝ × ℝ => ∫ f, tieRatio f P (A + z.1 • C) (B + z.1 • D) t z.2 ∂μ)
      (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 (thinDensity μ P A B t)) := by
  let M := fun r : ℝ => √t • (A + r • C) + √(1-t) • (B + r • D)
  let L := 𝓝 (0:ℝ) ×ˢ 𝓝[>] (0:ℝ)
  have he : M 0 = √t • A + √(1-t) • B := by simp [M]
  rw [← he] at hn
  have ht : Tendsto (fun z : ℝ × ℝ => M z.1) L (𝓝 (M 0)) :=
    (show Continuous M by unfold M; fun_prop).continuousAt.tendsto.comp tendsto_fst
  let U := fun (x y : X) (z : ℝ × ℝ) => if x.2 ≠ y.2 then P x y *
        (∫ f, z.2⁻¹ * ∫ g, (openTie x y z.2).indicator (fun _ => (1:ℝ))
          (M z.1 *ᵥ g + f) ∂gaussPi (N+1) ∂μ) else 0
  have hu (x y : X) : ∃ v, Tendsto (U x y) L (𝓝 v) := by
    by_cases h : x.2 ≠ y.2
    · have hne : M 0 y ≠ M 0 x := (hin 0).ne (fun e => h (congrArg Prod.snd e.symm))
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      simp only [U,ite_eq_left h]
      exact ⟨_,(pair_limit μ ht (hin 0) hn tendsto_snd x y h i (sub_ne_zero.mpr hi)).const_mul _⟩
    · simp only [U,ite_eq_right h]
      exact ⟨0,tendsto_const_nhds⟩
  choose v hv using hu
  have hh : Tendsto (fun z : ℝ × ℝ => ∫ f, tieRatio f P (A + z.1 • C) (B + z.1 • D) t z.2 ∂μ)
      L (𝓝 (∑ x, ∑ y, v x y)) := by
    simp_rw [fun r h => thin_sum μ P _ _ t h (hin r)]
    exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => hv x y
  have h0 := hh.comp (show Tendsto (fun h : ℝ => ((0:ℝ),h)) (𝓝[>] 0) L from
    tendsto_const_nhds.prodMk tendsto_id)
  simp only [Function.comp_def,zero_smul,add_zero] at h0
  rwa [thinDensity,h0.limUnder_eq]

theorem thin_tie_limit (A B : MatG) (t : ℝ)
    (hin : Function.Injective (√t • A + √(1-t) • B))
    (hn : let M := √t • A + √(1-t) • B
          ∀ a b, M a ⬝ᵥ M a = M b ⬝ᵥ M b) :
    Tendsto (fun h => ∫ f, tieRatio f P A B t h ∂μ) (𝓝[>] 0) (𝓝 (thinDensity μ P A B t)) := by
  have h := joint_tie_limit μ P A B 0 0 t (by simpa) hn
  simpa [Function.comp_def] using h.comp (show Tendsto (fun h : ℝ => ((0:ℝ),h)) (𝓝[>] 0)
    (𝓝 0 ×ˢ 𝓝[>] 0) from tendsto_const_nhds.prodMk tendsto_id)

lemma iterated_tie_limit {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {v : ℝ}
    (h : Tendsto F (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝 v))
    (hg : ∀ r > 0, Tendsto (fun u => F (r,u)) (𝓝[>] 0) (𝓝 (g r))) :
    Tendsto g (𝓝[>] 0) (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨U,hu,V,hv,hUV⟩ := tendsto_prod_iff.mp h _ (Metric.ball_mem_nhds v (half_pos hε))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu,eventually_mem_nhdsWithin] with r hr hr0
  refine lt_of_le_of_lt (le_of_tendsto ((hg r hr0).dist tendsto_const_nhds) ?_) (half_lt_self hε)
  exact Eventually.mono hv fun u hu => (Metric.mem_ball.mp (hUV r u hr hu)).le

end GaussianComparison.Static
