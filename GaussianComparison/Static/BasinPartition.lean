import GaussianComparison.Static.BasinShell
import GaussianComparison.Static.RandomBounds
import GaussianComparison.Static.MGordon


/-! Paper II. Construct the basin laws from a measurable labelling of the outer points. -/
open MeasureTheory Real Finset Matrix
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static.Basins
set_option maxHeartbeats 450000

variable {I S ι k : Type} [Fintype I] [DecidableEq I] [Fintype S] [Fintype ι] [Fintype k]

/-- Covariance of the vectorised left matrix. -/
def cov (L : S → Matrix ι k ℝ) (w : S → ℝ) : Matrix (ι × k) (ι × k) ℝ :=
  Matrix.of fun i j => ∑ s, w s * (L s - wmean w L) i.1 i.2 * (L s - wmean w L) j.1 j.2

theorem cov_bound (L : S → Matrix ι k ℝ) (w : S → ℝ) (M : Matrix ι k ℝ) :
    ∑ s, w s * frob M (L s - wmean w L)^2 ≤ opn (cov L w) * frob M M := by
  let v : ι × k → ℝ := fun x => M x.1 x.2
  have h := (le_abs_self _).trans (abs_dot_mulVec_le (cov L w) v v)
  rw [mul_assoc, Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · unfold dotProduct mulVec
    simp only [dotProduct, cov, of_apply, Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      arg 2; ext j; rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [v, Fintype.sum_prod_type, sq, frob, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  · simp [frob, v, sq, Fintype.sum_prod_type]

private lemma cov_cont (L : S → Matrix ι k ℝ) : Continuous fun w => opn (cov L w) := by
  classical
  have hc : Continuous (cov L) := by
    unfold cov wmean
    fun_prop
  let T := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι × k) (n := ι × k)).toLinearMap
  exact ((LinearMap.continuous_of_finiteDimensional T).comp hc).norm

private lemma rot_cont (n : ℝ) (L : S → Matrix ι k ℝ) : Continuous (rotVar n L) := by
  unfold rotVar trCov Arot skewPart frob wmean
  fun_prop

variable [Nontrivial I]
private lemma others (i : I) : (univ.erase i).Nonempty := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨j,by simp [hj]⟩

/-- The largest winning margin is the first spacing, including ties. -/
def spacing (b : I → ℝ) := univ.sup' univ_nonempty fun i =>
  (univ.erase i).inf' (others i) fun j => b j - b i

theorem spacing_spec (b : I → ℝ) : 0 ≤ spacing b ∧
    ∃ i, (∀ j, i ≠ j → spacing b ≤ b j - b i) ∧ ∃ j, i ≠ j ∧ spacing b = b j - b i := by
  constructor
  · obtain ⟨i,hi,h⟩ := exists_min_image univ b univ_nonempty
    refine le_trans ?_ (le_sup' (s := univ) (f := fun i =>
      (univ.erase i).inf' (others i) fun j => b j - b i) hi)
    exact le_inf' _ _ fun j _ => sub_nonneg.mpr (h j (mem_univ _))
  · obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i =>
      (univ.erase i).inf' (others i) fun j => b j - b i)
    obtain ⟨j,hj,he⟩ := exists_mem_eq_inf' (others i) fun j => b j - b i
    unfold spacing
    rw [hi]
    exact ⟨i,fun j h => inf'_le _ (by simp [Ne.symm h]), j, (mem_erase.mp hj).1.symm, he⟩

private lemma spacing_cont : Continuous (spacing (I := I)) :=
  Continuous.finset_sup'_apply univ_nonempty fun i _ =>
    Continuous.finset_inf'_apply (others i) fun j _ => (continuous_apply j).sub (continuous_apply i)

variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nonempty IR]
local notation "X" => IL × IR

def mass (β m : ℝ) (H : X → ℝ) (r : IR → I) (i : I) :=
  ∑ x : X, if r x.2 = i then wt β m H x else 0

def conditional (β m : ℝ) (H : X → ℝ) (r : IR → I) (i : I) (x : X) :=
  (if r x.2 = i then wt β m H x else 0) / mass β m H r i

def energy (β m : ℝ) (H : X → ℝ) (r : IR → I) (i : I) :=
  -log (∑ R, if r R = i then exp (-m * lz β H R) else 0) / (β*m)

section
omit [Nontrivial I] [Fintype I] in
private lemma mass_pos (β m : ℝ) (H : X → ℝ) {r : IR → I} (hr : Function.Surjective r) (i : I) :
    0 < mass β m H r i := by
  obtain ⟨R,hR⟩ := hr i
  obtain ⟨L⟩ := ‹Nonempty IL›
  refine sum_pos' (fun x _ => ite_nonneg (wt_nonneg _ _ _ _) le_rfl) ⟨(L,R),mem_univ _,?_⟩
  simp only [hR, ite_true, wt]
  exact mul_pos (pw_pos _ _ _ _) (om_pos _ _ _ _)

omit [Nontrivial I] [Fintype I] in
theorem mass_eq (β m : ℝ) (H : X → ℝ) (r : IR → I) (i : I) :
    mass β m H r i = (∑ R, if r R = i then exp (-m * lz β H R) else 0) /
      ∑ R, exp (-m * lz β H R) := by
  rw [mass, Fintype.sum_prod_type, sum_comm, Finset.sum_div]
  refine sum_congr rfl fun R _ => ?_
  by_cases h : r R = i
  · simp only [h, ite_true, wt, ← Finset.mul_sum, om_sum, mul_one, pw_eq]
  · simp [h]

omit [Nontrivial I] [Fintype I] in
private lemma ratio {β m : ℝ} (hb : 0 < β) (hm : 0 < m) (H : X → ℝ)
    {r : IR → I} (hr : Function.Surjective r) (i j : I) :
    mass β m H r i = mass β m H r j * exp (-(β*m*(energy β m H r i - energy β m H r j))) := by
  let Z := fun i => ∑ R, if r R = i then exp (-m * lz β H R) else 0
  have h (i) : 0 < Z i := by
    have e := mass_pos β m H hr i
    rw [mass_eq] at e
    simpa only [zero_mul] using (lt_div_iff₀ (osum_pos β m H)).mp e
  rw [mass_eq, mass_eq, show -(β*m*(energy β m H r i - energy β m H r j)) =
    log (Z i) - log (Z j) by unfold energy Z; field_simp; ring, exp_sub, exp_log (h i), exp_log (h j)]
  change Z i / _ = Z j / _ * (Z i / Z j)
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (h j).ne']
end


variable {Ω κ : Type} [MeasurableSpace Ω] [Fintype κ]

omit [DecidableEq I] [Nontrivial I] in
private lemma integrable_weights {P : Measure Ω} [IsProbabilityMeasure P]
    {q : Ω → I → ℝ} {v : Ω → I → S → ℝ}
    (mq : Measurable q) (mv : Measurable v)
    (hq : ∀ x i, 0 ≤ q x i) (sq : ∀ x, ∑ i, q x i = 1)
    (hv : ∀ x i s, 0 ≤ v x i s) (sv : ∀ x i, ∑ s, v x i s = 1)
    {F : (S → ℝ) → ℝ} (hF : Continuous F) :
    Integrable (within q fun x i => F (v x i)) P := by
  let T := fun y : (I → ℝ) × (I → S → ℝ) => ∑ i, y.1 i ^ 2 * F (y.2 i)
  have ht : Continuous T := by unfold T; fun_prop
  have hc := (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : I → S → ℝ)) (b := 1))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn ht.continuousOn
  refine Integrable.of_bound (ht.measurable.comp (mq.prodMk mv)).aestronglyMeasurable C
    (ae_of_all _ fun x => hC (q x,v x) ?_)
  exact ⟨⟨hq x,fun i => (single_le_sum (f := q x) (fun j _ => hq x j) (mem_univ i)).trans_eq (sq x)⟩,
    ⟨hv x,fun i s => (single_le_sum (f := v x i) (fun j _ => hv x i j) (mem_univ s)).trans_eq (sv x i)⟩⟩

/-- A measurable partition supplies all normalisations, covariance bounds,
integrability and spacing properties used by the mixture estimate. -/
theorem partition_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {n p β m c A B D : ℝ} {QL QR : Matrix k k ℝ}
    (L : X → Matrix ι k ℝ) (R : X → Matrix κ k ℝ)
    (hL : ∀ s, OnShell n QL (L s)) (hR : ∀ s, OnShell p QR (R s))
    (hl : QLᵀ = QL) (hr : QRᵀ = QR)
    (hb : 0 < β) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (hbound : ∀ s t, |bracket n p QL QR (L s) (L t) (R s) (R t)| ≤ B)
    {H : Ω → X → ℝ} (hH : Measurable H)
    (r : Ω → IR → I) (hrm : ∀ R i, MeasurableSet {x | r x R = i})
    (hsur : ∀ x, Function.Surjective (r x)) :
    let βs := β * min 1 m
    let q := fun x => mass β m (H x) (r x)
    let v := fun x => conditional β m (H x) (r x)
    let g := fun x => spacing (energy β m (H x) (r x))
    (∀ z : ℝ, 0 < z → P.real {x | g x < z} ≤ D*z/√n) →
    (∫ x, within q (fun y i => pair (v y i) (v y i)
      (fun s t => fourth n L s t + fourth p R s t)) x ∂P) ≤ A/βs^2 →
    (∫ x, within q (fun y i => √(rotVar n L (v y i) * rotVar p R (v y i))) x ∂P) ≤ c/(β*m) →
    (∫ x, within q (fun y i => opn (cov L (v y i)) * ∑ s, v y i s *
      frob (R s - wmean (v y i) R) (R s - wmean (v y i) R)) x ∂P) ≤ c^2*Fintype.card k*p/(βs*β*m) →
    |β*n*m/2 * ∫ x, avgPair β m (H x)
      (fun s t => bracket n p QL QR (L s) (L t) (R s) (R t)) ∂P| ≤
      β*n*m*A/(16*βs^2) + (c*√(n/p) + c^2*Fintype.card k*(Fintype.card k+1)/(4*βs)) +
        Fintype.card I * B * D * √n := by
  intro βs q v g hgap hu hV hT
  have hw (s : X) : Measurable fun x => wt β m (H x) s :=
    (contDiff_wt β m s).continuous.measurable.comp hH
  have mq : Measurable q := Measurable.of_eval fun i =>
    Finset.measurable_fun_sum _ fun s _ => Measurable.ite (hrm s.2 i) (hw s) measurable_const
  have mv : Measurable v := Measurable.of_eval fun i => Measurable.of_eval fun s =>
    (Measurable.ite (hrm s.2 i) (hw s) measurable_const).div ((measurable_pi_apply i).comp mq)
  have hq (x i) : 0 < q x i := mass_pos _ _ _ (hsur x) _
  have sq (x) : ∑ i, q x i = 1 := by
    unfold q mass
    rw [sum_comm]
    simp [wt_sum]
  have hv (x i s) : 0 ≤ v x i s :=
    div_nonneg (ite_nonneg (wt_nonneg _ _ _ _) le_rfl) (hq x i).le
  have sv (x i) : ∑ s, v x i s = 1 := by
    unfold v conditional
    rw [← Finset.sum_div]
    exact div_self (hq x i).ne'
  have hmix (x s) : wt β m (H x) s = ∑ i, q x i * v x i s := by
    unfold v conditional
    change _ = ∑ i, q x i * (_ / q x i)
    simp_rw [mul_div_cancel₀ _ (hq x _).ne']
    simp
  have hg : Measurable g := by
    refine spacing_cont.measurable.comp (Measurable.of_eval fun i =>
      Measurable.div (Measurable.neg (Measurable.log (Finset.measurable_fun_sum _ fun R _ =>
      Measurable.ite (hrm R i) ?_ measurable_const))) measurable_const)
    unfold lz
    fun_prop
  obtain ⟨s⟩ := (inferInstance : Nonempty (X))
  have hB := (abs_nonneg _).trans (hbound s s)
  refine shell_basin_gap (P := P) (c := c) (A := A) (D := D) L R hL hR hl hr hb hm hn hp
    (show 0 < βs by unfold βs; positivity) hB hbound (fun x => wt β m (H x)) q
    (fun x => energy β m (H x) (r x)) v g hmix (fun x i => (hq x i).le) sq hv sv
    (fun x => ratio hb hm _ (hsur x)) ?_ hg (fun x => (spacing_spec _).1) hgap
    (fun x i => opn (cov L (v x i))) (fun _ _ => norm_nonneg _) (fun _ _ => cov_bound _ _)
    (integrable_weights (P := P) (F := fun w => pair w w (fun s t => fourth n L s t + fourth p R s t)) mq mv (fun x i => (hq x i).le) sq hv sv ?_)
    (integrable_weights (P := P) (F := fun w => √(rotVar n L w * rotVar p R w)) mq mv (fun x i => (hq x i).le) sq hv sv ?_)
    (integrable_weights (P := P) (F := fun w => opn (cov L w) * ∑ s, w s * frob (R s - wmean w R) (R s - wmean w R)) mq mv (fun x i => (hq x i).le) sq hv sv ?_)
    (integrable_weights (P := P) (F := fun w => pair w w (fun s t => piSkew n p (L s) (L t) (R s) (R t))) mq mv (fun x i => (hq x i).le) sq hv sv ?_) hu hV hT
  · intro x
    obtain ⟨i,h,_⟩ := (spacing_spec (energy β m (H x) (r x))).2
    exact ⟨i,fun j hj => h j hj.symm⟩
  · exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
      ((continuous_apply s).mul (continuous_apply t)).mul continuous_const
  · exact ((rot_cont n L).mul (rot_cont p R)).sqrt
  · refine (cov_cont L).mul ?_
    have hwc : Continuous fun w => wmean w R := by unfold wmean; fun_prop
    unfold frob
    fun_prop
  · exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
      ((continuous_apply s).mul (continuous_apply t)).mul continuous_const

variable {N : ℕ}
local notation "γ" => gaussPi (N+1)
local notation "Z" => ℝ × ((X → ℝ) × (Fin (N+1) → ℝ))

/-- The conditional theorem on the actual expected Gibbs free energies.
The second conclusion adds the finite-set entropy cost for the min-max values. -/
theorem partition_gap {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] (hf : Integrable id μ)
    {A B : Matrix (X) (Fin (N+1)) ℝ}
    {n p β m c U K D : ℝ} {QL QR : Matrix k k ℝ}
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ}
    (hL : ∀ s, OnShell n QL (Lc s)) (hR : ∀ s, OnShell p QR (Rc s))
    (hl : QLᵀ = QL) (hr : QRᵀ = QR)
    (hb : 0 < β) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (h : GaussRep A B n p QL QR Lc Rc)
    (hbound : ∀ s t, |Pi2 n p QL QR Lc Rc s t| ≤ K)
    (r : Z → IR → I) (hrm : ∀ R i, MeasurableSet {x | r x R = i})
    (hsur : ∀ x, Function.Surjective (r x)) :
    let P := (volume.restrict (Set.Ioc (0:ℝ) 1)).prod (μ.prod γ)
    let H := fun x : Z => Ht A B x.2.1 x.1 x.2.2
    let L := fun s : X => Lc s.1
    let R := fun s : X => Rc s.2
    let βs := β * min 1 m
    let q := fun x => mass β m (H x) (r x)
    let v := fun x => conditional β m (H x) (r x)
    let g := fun x => spacing (energy β m (H x) (r x))
    let E := fun C : Matrix (X) (Fin (N+1)) ℝ => ∫ f, ∫ y, Fnest β m (C *ᵥ y + f) ∂γ ∂μ
    let V := fun C : Matrix (X) (Fin (N+1)) ℝ => ∫ f, ∫ y, Vmm (C *ᵥ y + f) ∂γ ∂μ
    let cost := β*n*m*U/(16*βs^2) + (c*√(n/p) + c^2*Fintype.card k*(Fintype.card k+1)/(4*βs)) +
        Fintype.card I * K * D * √n
    (∀ z : ℝ, 0 < z → P.real {x | g x < z} ≤ D*z/√n) →
    (∫ x, within q (fun y i => pair (v y i) (v y i)
      (fun s t => fourth n L s t + fourth p R s t)) x ∂P) ≤ U/βs^2 →
    (∫ x, within q (fun y i => √(rotVar n L (v y i) * rotVar p R (v y i))) x ∂P) ≤ c/(β*m) →
    (∫ x, within q (fun y i => opn (cov L (v y i)) * ∑ s, v y i s *
      frob (R s - wmean (v y i) R) (R s - wmean (v y i) R)) x ∂P) ≤ c^2*Fintype.card k*p/(βs*β*m) →
    |E A - E B| ≤ cost ∧ |V A - V B| ≤ cost + epsBM IL IR β m := by
  intro P H L R βs q v g E V cost hgap hu hV hT
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  have hH : Continuous H := (((continuous_fst.sqrt.smul ((contMV A).comp continuous_snd.snd)).add
    ((continuous_const.sub continuous_fst).sqrt.smul ((contMV B).comp continuous_snd.snd))).add continuous_snd.fst)
  let W := Pi2 n p QL QR Lc Rc
  let Y := fun x : Z => avgPair β m (H x) W
  have hi : Integrable Y P := Integrable.of_bound ((continuous_avgPair β m W).comp hH).aestronglyMeasurable
    _ (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_avgPair_le _ _ _ _)
  have fe : (∫ x, Y x ∂P) = ∫ t in (0:ℝ)..1, ∫ f, landscapePair A B W β m f t ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_prod Y hi]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have ht : Integrable (fun z => Y (t,z)) (μ.prod γ) :=
      Integrable.of_bound (((continuous_avgPair β m W).comp hH).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable _
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_avgPair_le _ _ _ _)
    exact integral_prod _ ht
  have hg : |β*n*m/2 * ∫ x, Y x ∂P| ≤ cost :=
    partition_bound (P := P) (c := c) (A := U) (D := D) L R (fun s => hL s.1) (fun s => hR s.2)
      hl hr hb hm hn hp hbound hH.measurable r hrm hsur hgap hu hV hT
  rw [fe] at hg
  obtain ⟨h₁,h₂⟩ := random_rsb A B hf W hb hm h.indep n _ (shell_D hn.ne' hp.ne' h)
    (Pi2_shared hp.ne' hR)
  constructor
  · unfold E; rw [h₁]; exact hg
  · apply abs_le.mpr
    rw [abs_le] at h₂ hg
    unfold V
    constructor <;> linarith

end GaussianComparison.Static.Basins
