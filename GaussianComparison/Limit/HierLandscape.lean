import GaussianComparison.Limit.HierTree
import GaussianComparison.Limit.HierAvg

/-! Independent landscapes with finite first moments. -/
noncomputable section
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static
namespace GaussianComparison.Limit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {M n p r : ℕ} [NeZero M]
  {Lf : I → Mat n 1} {Rf : Fin M → Mat p 1}
  {f : Ω → Mat n 1 → Fin M → ℝ} {β lam : ℝ} {A B κ : ℕ → ℝ}

private lemma averageRem {V T : Ω → ℝ} {D c e : ℝ} {g : Ω → ℝ → ℝ}
    (hi : Integrable V μ) (ht : Measurable T) (hg : Measurable (Function.uncurry g))
    (hb : ∃ C, ∀ w t, |g w t| ≤ C)
    (h : ∀ w, ∃ d, |d| ≤ e ∧ V w = T w + D + c * (∫ t in (0:ℝ)..1, g w t) + d) :
    ∃ d, |d| ≤ e ∧ (∫ w, V w ∂μ) = (∫ w, T w ∂μ) + D +
      c * (∫ t in (0:ℝ)..1, ∫ w, g w t ∂μ) + d := by
  obtain ⟨C,hC⟩ := hb
  have ig : Integrable (Function.uncurry g) (μ.prod (volume.restrict (Set.Ioc (0:ℝ) 1))) :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hC z.1 z.2)
  let G := fun w => c * ∫ t in Set.Ioc (0:ℝ) 1, g w t
  have iG : Integrable G μ := ig.integral_prod_left.const_mul c
  let R := fun w => V w - G w - D - T w
  have br : ∀ w, |R w| ≤ e := by
    intro w
    obtain ⟨d,hd,he⟩ := h w
    rw [intervalIntegral.integral_of_le zero_le_one] at he
    rwa [show R w = d by unfold R G; rw [he]; ring]
  have ir : Integrable R μ := Integrable.of_bound
    (((hi.1.sub iG.1).sub aestronglyMeasurable_const).sub ht.aestronglyMeasurable)
    e (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact br w)
  have it : Integrable T μ := by
    convert (((hi.sub iG).sub (integrable_const D)).sub ir) using 1
    ext w; simp [R]
  refine ⟨∫ w, R w ∂μ, ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := e) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; exact br w)).trans (by simp)
  · rw [intervalIntegral.integral_of_le zero_le_one, ← integral_integral_swap ig, ← integral_const_mul]
    change _ = _ + D + (∫ w, G w ∂μ) + _
    unfold R
    rw [integral_sub (show Integrable (fun w => V w - G w - D) μ from (hi.sub iG).sub (integrable_const D)) it, integral_sub (show Integrable (fun w => V w - G w) μ from hi.sub iG) (integrable_const D),
      integral_sub hi iG, integral_const, probReal_univ, one_smul]
    ring

private lemma landscapeEV (Rf : Fin M → Mat p 1)
    (hm : ∀ i j, Measurable fun w => f w (Lf i) j)
    (hi : ∀ i j, Integrable (fun w => f w (Lf i) j) μ) :
    Integrable (fun w => EV1h Lf Rf (f w)) μ := by
  let H := fun (q : Ω × Matrix (Fin n) (Fin p) ℝ) (x : I × Fin M) =>
    uX Lf Rf q.2 x + f q.1 (Lf x.1) x.2
  have mh : Measurable H := Measurable.of_eval fun x =>
    ((continuous_uX (Lf := Lf) (Rf := Rf) x).measurable.comp measurable_snd).add ((hm x.1 x.2).comp measurable_fst)
  have iv : Integrable (fun q => Vmm (H q)) (μ.prod (Xlaw n p)) := by
    have i1 : Integrable (fun w => ∑ x : I × Fin M, |f w (Lf x.1) x.2|) μ :=
      integrable_finsetSum _ fun x _ => (hi _ _).abs
    have i2 := integrable_sum_abs_uX (Lf := Lf) (Rf := Rf)
    refine (((i1.comp_fst (Xlaw n p)).add (i2.comp_snd μ)).add (integrable_const |Vmm (0 : I × Fin M → ℝ)|)).mono'
      (continuous_Vmm.measurable.comp mh).aestronglyMeasurable ?_
    refine ae_of_all _ fun q => ?_
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have h := abs_Vmm_sub_le (H q) 0
    simp only [Pi.zero_apply, sub_zero] at h
    apply sub_le_iff_le_add.mp
    refine (abs_sub_abs_le_abs_sub _ _).trans (h.trans ?_)
    rw [← sum_add_distrib]
    exact sum_le_sum fun x _ => (abs_add_le _ _).trans_eq (add_comm _ _)
  exact iv.integral_prod_left

private lemma landscapeT (Rf : Fin M → Mat p 1) (hm : ∀ i j, Measurable fun w => f w (Lf i) j) :
    Measurable fun w => PshT0 r (Set.range Lf) Rf (f w) A B κ := by
  have ml : Measurable (Function.uncurry fun w => leafV0 (r := r) (Set.range Lf) Rf (f w) A B) := by
    change Measurable (fun z : Ω × HPath n p r => leafV0 (Set.range Lf) Rf (f z.1) A B z.2)
    simp only [leafV0_eq]
    apply Measurable.comp continuous_Vmm.measurable
    refine Measurable.of_eval fun x => ?_
    exact (measurable_const.add ((hm x.1 x.2).comp measurable_fst)).add
      (((continuous_apply x).comp (continuous_Lin _)).measurable.comp measurable_snd)
  exact ((HierCode.measurable_Trec κ ml r).stronglyMeasurable.integral_prod_right'
    (ν := pathGauss n p r)).measurable

omit [Fintype I] [DecidableEq I] [Nonempty I] [NeZero M] in
private lemma measField (NL : I → Mat n 1)
    (hm : ∀ i j, Measurable fun w => f w (NL i) j)
    {c : Ω → Fin M → Mat p 1} (hc : Measurable c) {P : Ω → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)}
    (h1 : ∀ l, Measurable fun ω => (P ω).1 l) (h2 : ∀ l, Measurable fun ω => (P ω).2.1 l)
    (h3 : ∀ l, Measurable fun ω => (P ω).2.2 l) {t : Ω → ℝ} (ht : Measurable t) (x : I × Fin M) :
    Measurable fun q : (Ω × Matrix (Fin n) (Fin p) ℝ) × HPath n p r =>
      Ufield (r := r) NL (c q.1.1) (f q.1.1) (t q.1.1) (P q.1.1).1 (P q.1.1).2.1 (P q.1.1).2.2 q.1.2 q.2 x := by
  have hent : ∀ (i : Fin M) (j : Fin p) (q : Fin 1),
      Measurable fun x : (Ω × Matrix (Fin n) (Fin p) ℝ) × HPath n p r => c x.1.1 i j q := fun i j q =>
    (measurable_mat_entry j q).comp ((measurable_pi_apply i).comp (hc.comp (measurable_fst.comp measurable_fst)))
  have hX : ∀ (i : Fin n) (j : Fin p), Measurable fun x : (Ω × Matrix (Fin n) (Fin p) ℝ) × HPath n p r => x.1.2 i j :=
    fun i j => (measurable_mat_entry i j).comp (measurable_snd.comp measurable_fst)
  have hξ : ∀ l e, Measurable fun x : (Ω × Matrix (Fin n) (Fin p) ℝ) × HPath n p r => x.2 l e := fun l e =>
    (measurable_pi_apply e).comp ((measurable_pi_apply l).comp measurable_snd)
  have hΩ : Measurable fun x : (Ω × Matrix (Fin n) (Fin p) ℝ) × HPath n p r => x.1.1 := measurable_fst.comp measurable_fst
  have hpv : ∀ {g : Ω → ℕ → ℝ}, (∀ l, Measurable fun ω => g ω l) → ∀ l, Measurable fun ω => g ω l - prevV (g ω) l :=
    fun hg l => by
      unfold prevV
      by_cases hl : l = 0
      · simp only [hl, ite_true]; exact (hg 0).sub measurable_const
      · simp only [hl, ite_false]; exact (hg l).sub (hg _)
  simp only [Ufield, frob, Matrix.mul_apply, zPath, gPath, hPath, Matrix.sum_apply, Matrix.smul_apply, Xof,
    Matrix.of_apply, smul_eq_mul]
  refine ((((Measurable.mul (ht.comp hΩ).sqrt ?_).add ?_).add (Measurable.const_mul ?_ _)).add ?_).add ((hm x.1 x.2).comp hΩ)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun q _ =>
      (Finset.measurable_sum _ fun k _ => (hX i k).mul (hent _ k q)).const_mul _
  · exact Finset.measurable_sum _ fun l _ => ((((hpv h3 l).comp hΩ).const_mul _).sqrt).mul (hξ l _)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun q _ =>
      (Finset.measurable_sum _ fun (l : Fin (r + 1)) _ => (((hpv h1 l).comp hΩ).sqrt).mul (hξ l _)).mul (hent _ i q)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun q _ =>
      (Finset.measurable_sum _ fun (l : Fin (r + 1)) _ => (((hpv h2 l).comp hΩ).sqrt).mul (hξ l _)).mul_const _


private lemma measPair (Rf : Fin M → Mat p 1) (hm : ∀ i j, Measurable fun w => f w (Lf i) j)
    {P : ℝ → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)}
    (h1 : ∀ l, Measurable fun t => (P t).1 l) (h2 : ∀ l, Measurable fun t => (P t).2.1 l)
    (h3 : ∀ l, Measurable fun t => (P t).2.2 l)
    {F : ℝ → ℕ → I × Fin M → I × Fin M → ℝ} (hF : ∀ j x y, Measurable fun t => F t j x y) :
    Measurable (Function.uncurry fun w t => hierPair (r := r) Lf Rf (f w) κ β lam P t (F t)) := by
  let U := fun (q : (Ω × ℝ) × Matrix (Fin n) (Fin p) ℝ) (ξ : HPath n p r) =>
    Ufield Lf Rf (f q.1.1) q.1.2 (P q.1.2).1 (P q.1.2).2.1 (P q.1.2).2.2 q.2 ξ
  have hu : ∀ x, Measurable fun z : ((Ω × ℝ) × Matrix (Fin n) (Fin p) ℝ) × HPath n p r => U z.1 z.2 x :=
    measField (Ω := Ω × ℝ) (r := r) Lf (f := fun z => f z.1) (fun i j => (hm i j).comp measurable_fst)
      (c := fun _ => Rf) measurable_const (P := fun z => P z.2)
      (fun l => (h1 l).comp measurable_snd) (fun l => (h2 l).comp measurable_snd)
      (fun l => (h3 l).comp measurable_snd) (t := Prod.snd) measurable_snd
  have h : Measurable fun z : (Ω × ℝ) × Matrix (Fin n) (Fin p) ℝ => cascPair κ lam (fun ξ => Fnest β (lam / β) (U z ξ))
      (fun ξ => wt β (lam / β) (U z ξ)) (F z.1.2) := by
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_cascTerm β (lam / β) κ (U := U) hu (F := fun z => F z.1.2 j)
        (fun x y => (hF j x y).comp measurable_fst.snd) j).const_mul _
  exact (h.stronglyMeasurable.integral_prod_right' (ν := Xlaw n p)).measurable

omit [MeasurableSpace Ω] in
private lemma pairBound (Lf : I → Mat n 1) (Rf : Fin M → Mat p 1) (f : Ω → Mat n 1 → Fin M → ℝ)
    (P : ℝ → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (hβ : 0 < β) (hl : 0 < lam)
    (hk : ∀ i, 1 ≤ i → i ≤ r → 0 < κ i)
    {F : ℝ → ℕ → I × Fin M → I × Fin M → ℝ} (D : ℕ → I × Fin M → I × Fin M → ℝ)
    (hd : ∀ t j x y, |F t j x y| ≤ D j x y) :
    ∃ C, ∀ w t, |hierPair (r := r) Lf Rf (f w) κ β lam P t (F t)| ≤ C := by
  let C := ∑ j ∈ range (r+1), |zetaC r κ lam (j+1) - zetaC r κ lam j| * ∑ x, ∑ y, D j x y
  refine ⟨C, fun w t => ?_⟩
  unfold hierPair
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun X => ?_)).trans (by simp)
  simp only [Ufield_eqS, Real.norm_eq_abs]
  exact (abs_cascPair_le hβ.ne' (div_pos hl hβ).ne' hk _ _ _).trans (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => hd t j x y) (abs_nonneg _))

/-- The hierarchy identity with the independent landscape averaged inside the time integral. -/
theorem thm_hierid_random {q : ℝ} (hs : HierSetting Lf Rf q)
    (hm : ∀ i j, Measurable fun w => f w (Lf i) j)
    (hi : ∀ i j, Integrable (fun w => f w (Lf i) j) μ)
    (hp : CascParams r A B κ) (hβ : 0 < β) (hl : κ r < lam) :
    ∃ d, |d| ≤ 2 * (log (Fintype.card I) / β + log M / lam) ∧
      (∫ w, EV1h Lf Rf (f w) ∂μ) = (∫ w, Psh r (Set.range Lf) Rf (f w) A B κ ∂μ) +
        lam * n / 2 * (∫ t in (0:ℝ)..1, ∫ w, hierTreePair Lf Rf (f w) hp β hl
          (linProf A B) t (hierBracket Lf Rf A B) ∂μ) + d := by
  simp_rw [hierTreePair_eq _ _ _ hp hβ hl]
  refine averageRem (D := 0) (T := fun w => Psh r (Set.range Lf) Rf (f w) A B κ)
    (g := fun w t => hierPair (r := r) Lf Rf (f w) κ β lam (linProf A B) t (hierBracket Lf Rf A B))
    (landscapeEV Rf hm hi) ((landscapeT Rf hm).add_const _) ?_ ?_ ?_ |>.imp fun d h => by simpa using h
  · exact measPair Rf hm (P := linProf A B) (fun _ => (measurable_const.sub measurable_id).mul_const _)
      (fun _ => (measurable_const.sub measurable_id).mul_const _) (fun _ => (measurable_id.mul_const _).mul_const _)
      (F := fun _ => hierBracket Lf Rf A B) (fun _ _ _ => measurable_const)
  · exact pairBound Lf Rf f _ hβ ((hp.kappa_pos r hp.hr le_rfl).trans hl) hp.kappa_pos
      (F := fun _ => hierBracket Lf Rf A B) (fun j x y => |hierBracket Lf Rf A B j x y|) (fun _ _ _ _ => le_rfl)
  · intro w
    simpa using thm_hierid hs (f w) hp hβ hl

private lemma primitiveM {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable fun t => ∫ s in t..1, g s := by
  simp_rw [intervalIntegral.integral_symm (a := (1:ℝ))]
  exact (intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 1).neg.measurable

/-- The rates at time zero witness admissibility. Only κ is used to set the tree levels. -/
theorem initialParams {a b : ℝ → ℕ → ℝ} (ha : AdRates r a b) (hr : 1 ≤ r)
    (hk : 0 < κ 1 ∧ ∀ l, 1 ≤ l → l < r → κ l < κ (l+1)) : CascParams r (a 0) (b 0) κ :=
  ⟨hr, (ha.nonneg 0 0).1, fun l h => (ha.mono 0 l h).1, (ha.nonneg 0 0).2,
    fun l h => (ha.mono 0 l h).2, ha.Br1 0, hk.1, hk.2⟩

theorem prop_hierad_random {q : ℝ} (hs : HierSetting Lf Rf q)
    (hm : ∀ i j, Measurable fun w => f w (Lf i) j)
    (hi : ∀ i j, Integrable (fun w => f w (Lf i) j) μ)
    {a b : ℝ → ℕ → ℝ} (ha : AdRates r a b) (hr : 1 ≤ r)
    (hk : 0 < κ 1 ∧ ∀ l, 1 ≤ l → l < r → κ l < κ (l+1)) (hβ : 0 < β) (hl : κ r < lam) :
    let a₀ := (adProf a b 0).1
    let b₀ := (adProf a b 0).2.1
    let c₁ := (adProf a b 1).2.2
    ∃ d, |d| ≤ 2 * (log (Fintype.card I) / β + log M / lam) ∧
      (∫ w, EV1h Lf Rf (f w) ∂μ) = (∫ w, PshT0 r (Set.range Lf) Rf (f w) a₀ b₀ κ ∂μ) +
        (n : ℝ) / 2 * (∑ l ∈ Icc 1 r, κ l * (c₁ l - c₁ (l-1))) +
        lam * n / 2 * (∫ t in (0:ℝ)..1, ∫ w, hierTreePair Lf Rf (f w) (initialParams ha hr hk)
          β hl (adProf a b) t (brA Lf Rf a b t) ∂μ) + d := by
  intro a₀ b₀ c₁
  have hp := initialParams ha hr hk
  simp_rw [hierTreePair_eq _ _ _ _ hβ hl]
  refine averageRem (g := fun w t => hierPair (r := r) Lf Rf (f w) κ β lam (adProf a b) t (brA Lf Rf a b t))
    (landscapeEV Rf hm hi) (landscapeT Rf hm) ?_ ?_ (fun w => (prop_hierad hs (f w) ha hr hk hβ hl).1)
  · refine measPair Rf hm (P := adProf a b) (fun l => primitiveM (ha.cont l).1)
      (fun l => primitiveM (ha.cont l).2) (fun l => ?_) (F := brA Lf Rf a b) (fun l x y => ?_)
    · exact (intervalIntegral.continuous_primitive
        (fun s t => ((ha.cont l).1.mul (ha.cont l).2).intervalIntegrable s t) 0).measurable
    · exact (measurable_const.sub (ha.cont l).1.measurable).mul (measurable_const.sub (ha.cont l).2.measurable)
  · obtain ⟨C,hC⟩ := ha.bdd
    refine pairBound Lf Rf f _ hβ ((hp.kappa_pos r hr le_rfl).trans hl) hp.kappa_pos
      (F := brA Lf Rf a b) (fun _ x y => (|frob (Lf x.1) (Lf y.1) / n| + C) *
        (|frob (Rf x.2) (Rf y.2) / p| + C)) ?_
    intro t j x y
    rw [brA, abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (hC t j).1))
      ((abs_sub _ _).trans (add_le_add le_rfl (hC t j).2)) (abs_nonneg _)
      (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hC t j).1))

/-- The sign need only hold after averaging over landscapes. -/
theorem cor_hierub_random {q : ℝ} (hs : HierSetting Lf Rf q)
    (hm : ∀ i j, Measurable fun w => f w (Lf i) j)
    (hi : ∀ i j, Integrable (fun w => f w (Lf i) j) μ)
    (hp : CascParams r A B κ) (hβ : 0 < β) (hl : κ r < lam)
    (hsign : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1),
      (∫ w, hierTreePair Lf Rf (f w) hp β hl (linProf A B) t (hierBracket Lf Rf A B) ∂μ) ≤ 0) :
    (∫ w, EV1h Lf Rf (f w) ∂μ) ≤ (∫ w, Psh r (Set.range Lf) Rf (f w) A B κ ∂μ) +
      2 * (log (Fintype.card I) / β + log M / lam) := by
  obtain ⟨d,hd,he⟩ := thm_hierid_random hs hm hi hp hβ hl
  have hl0 := (hp.kappa_pos r hp.hr le_rfl).trans hl
  rw [he, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact add_le_add (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (integral_nonpos_of_ae hsign))) ((le_abs_self d).trans hd)

/-- Endpoint for an independent landscape. Only measurability is needed for bounded replica tests. -/
theorem prop_hierend_random {q : ℝ} (hs : HierSetting Lf Rf q)
    (hm : ∀ i j, Measurable fun w => f w (Lf i) j)
    (hp : CascParams r A B κ) (hβ : 0 < β) (hl : κ r < lam) :
    (∫ w, hierTreePair Lf Rf (f w) hp β hl (linProf A B) 1 (hierBracket Lf Rf A B) ∂μ) =
      ∑ j ∈ range (r+1), (zetaC r κ lam (j+1) - zetaC r κ lam j) *
        ∫ w, ∫ X, avgPair β (lam / β) (fun x : I × Fin M =>
          frob (Lf x.1) (X * Rf x.2) + f w (Lf x.1) x.2) (hierBracket Lf Rf A B j) ∂Xlaw n p ∂μ := by
  simp_rw [hierTreePair_eq _ _ _ hp hβ hl, prop_hierend hs _ hp hβ hl]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  intro j _
  apply Integrable.const_mul
  have hprob : IsProbabilityMeasure (Xlaw n p) := by
    rw [Xlaw]
    have hcont : Continuous (fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x) := by
      change Continuous (fun x : Fin n × Fin p → ℝ => fun i j' => (√(p : ℝ))⁻¹ * x (i, j'))
      exact continuous_pi fun i => continuous_pi fun j' => continuous_const.mul (continuous_apply (i, j'))
    exact (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 inferInstance
  let D := hierBracket Lf Rf A B j
  obtain ⟨C,hC⟩ := (Set.finite_range (fun z : (I × Fin M) × (I × Fin M) => |D z.1 z.2|)).bddAbove
  refine Integrable.integral_prod_left (f := fun z : Ω × Mat n p => avgPair β (lam / β)
    (fun x : I × Fin M => frob (Lf x.1) (z.2 * Rf x.2) + f z.1 (Lf x.1) x.2) D) ?_
  refine Integrable.of_bound ?_ C (ae_of_all _ fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    apply (continuous_avgPair β (lam / β) D).measurable.comp
    refine measurable_pi_lambda fun x => Measurable.add ?_ ((hm x.1 x.2).comp measurable_fst)
    change Measurable (fun z : Ω × Mat n p => ∑ i, ∑ a, Lf x.1 i a * (z.2 * Rf x.2) i a)
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun a _ => ?_
    change Measurable (fun z : Ω × Mat n p => Lf x.1 i a * ∑ j, z.2 i j * Rf x.2 j a)
    refine measurable_const.mul ?_
    change Measurable (fun z : Ω × Mat n p => ∑ j, z.2 i j * Rf x.2 j a)
    refine Finset.measurable_fun_sum _ fun b _ => ?_
    exact (((measurable_pi_apply b).comp ((measurable_pi_apply i).comp measurable_snd))).mul_const _
  · rw [Real.norm_eq_abs]
    exact abs_avgPair_le_of _ _ (P := D) (fun x y => hC ⟨(x,y), rfl⟩) _

end GaussianComparison.Limit
