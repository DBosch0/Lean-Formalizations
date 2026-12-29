import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import GaussianComparison.Limit.Transport

open Real MeasureTheory Filter Topology Set
noncomputable section
namespace GaussianComparison.Limit

private abbrev unitI := Icc (0 : ℝ) 1
private abbrev strip (Q : ℝ) := unitI ×ˢ Icc 0 Q
private def Chord (Q : ℝ) (F w c : ℝ × ℝ → ℝ) :=
  ∀ x ∈ strip Q, ∀ y ∈ strip Q, ∃ z ∈ strip Q,
    z.1 ∈ uIcc x.1 y.1 ∧ z.2 ∈ uIcc x.2 y.2 ∧
    F y - F x = -w z * (y.2 - x.2 + c z * (y.1 - x.1))

variable {Q : ℝ} {F w c : ℝ × ℝ → ℝ}

private lemma between_limit {l : Filter ℝ} {a : ℝ} {f g : ℝ → ℝ}
    (h : Tendsto f l (𝓝 a)) (hg : ∀ᶠ t in l, g t ∈ uIcc a (f t)) :
    Tendsto g l (𝓝 a) := by
  have H := (tendsto_const_nhds (x := a)).uIcc h
  exact fun s hs => (hg.and (H (eventually_smallSets_subset.mpr hs))).mono fun t ht => ht.2 ht.1

private lemma mid_limit (H : Chord Q F w c)
    {l : Filter ℝ} {x : ℝ × ℝ} (hx : x ∈ strip Q) {y : ℝ → ℝ × ℝ}
    (hy : Tendsto y l (𝓝[strip Q] x)) :
    ∃ z : ℝ → ℝ × ℝ, Tendsto z l (𝓝[strip Q] x) ∧
      ∀ᶠ t in l, F (y t) - F x =
        -w (z t) * ((y t).2 - x.2 + c (z t) * ((y t).1 - x.1)) := by
  choose! z hz using fun t (ht : y t ∈ strip Q) => H x hx _ ht
  have he := (tendsto_nhdsWithin_iff.mp hy).2.mono hz
  have hf := (tendsto_nhdsWithin_iff.mp hy).1
  refine ⟨z, tendsto_nhdsWithin_iff.mpr ⟨?_, he.mono fun _ h => h.1⟩, he.mono fun _ h => h.2.2.2⟩
  exact (between_limit (continuous_fst.tendsto _ |>.comp hf) (he.mono fun _ h => h.2.1)).prodMk_nhds
    (between_limit (continuous_snd.tendsto _ |>.comp hf) (he.mono fun _ h => h.2.2.1))

private lemma chord_cont (H : Chord Q F w c) (hw : ContinuousOn w (strip Q))
    (hc : ContinuousOn c (strip Q)) {s : Set ℝ} {y : ℝ → ℝ × ℝ}
    (hy : ContinuousOn y s) (hm : MapsTo y s (strip Q)) : ContinuousOn (F ∘ y) s := by
  intro t ht
  have ht' := (hy t ht).tendsto
  obtain ⟨z,hz,he⟩ := mid_limit H (hm ht) (hy.continuousWithinAt ht |>.tendsto_nhdsWithin hm)
  have hl := (((hw _ (hm ht)).tendsto.comp hz).neg.mul
    (((continuous_snd.tendsto _ |>.comp ht').sub_const (y t).2).add (((hc _ (hm ht)).tendsto.comp hz).mul
      ((continuous_fst.tendsto _ |>.comp ht').sub_const (y t).1)))).add_const (F (y t))
  simp only [sub_self, mul_zero, add_zero, zero_add] at hl
  exact hl.congr' (he.mono fun i hi => (sub_eq_iff_eq_add.mp hi).symm)


private lemma level_iff (H : Chord Q F w c) (hw : ContinuousOn w (strip Q))
    (hc : ContinuousOn c (strip Q)) (hp : ∀ x ∈ strip Q, 0 < w x)
    (hq : 0 ≤ Q) (hb : ∀ x ∈ strip Q, c x ≤ Q) :
    (∀ t ∈ unitI, F (1,0) ≤ F (t,0)) ↔
      ∃ a : ℝ → ℝ, MapsTo a unitI (Icc 0 Q) ∧ ContinuousOn a unitI ∧ a 1 = 0 ∧
        ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt a (-c (t,a t)) t := by
  have h1 : (1:ℝ) ∈ unitI := ⟨zero_le_one, le_rfl⟩
  have h0 : (0:ℝ) ∈ Icc 0 Q := ⟨le_rfl,hq⟩
  constructor
  · intro h
    have root : ∀ t ∈ unitI, ∃ a ∈ Icc 0 Q, F (t,a) = F (1,0) := by
      intro t ht
      obtain ⟨z,hz,_,_,e⟩ := H (t,Q) ⟨ht,hq,le_rfl⟩ (1,0) ⟨h1,h0⟩
      have hh : F (t,Q) ≤ F (1,0) := by
        apply sub_nonneg.mp
        rw [e]
        refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp _ hz).le) ?_
        dsimp
        nlinarith [mul_nonneg (sub_nonneg.mpr (hb _ hz)) (sub_nonneg.mpr ht.2), ht.1]
      exact intermediate_value_Icc' hq (chord_cont H hw hc
        (continuousOn_const.prodMk continuousOn_id) (fun _ ha => ⟨ht,ha⟩)) ⟨hh,h t ht⟩
    choose! a ha he using root
    have step : ∀ t ∈ unitI, ∀ s ∈ unitI, ∃ z ∈ strip Q,
        a s - a t = -c z * (s-t) := by
      intro t ht s hs
      obtain ⟨z,hz,_,_,e⟩ := H (t,a t) ⟨ht,ha t ht⟩ (s,a s) ⟨hs,ha s hs⟩
      rw [he s hs, he t ht, sub_self] at e
      exact ⟨z,hz,by linarith [(mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr (hp z hz).ne')]⟩
    obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
    have ac : ContinuousOn a unitI := by
      intro t ht
      rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
      have hlim : Tendsto (fun s => K * dist s t) (𝓝[unitI] t) (𝓝 0) := by
        simpa using ((show Tendsto (fun s : ℝ => s) (𝓝[unitI] t) (𝓝 t) from nhdsWithin_le_nhds).dist (tendsto_const_nhds (x := t))).const_mul K
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with s hs
      obtain ⟨z,hz,e⟩ := step t ht s hs
      rw [Real.dist_eq, e, abs_mul, abs_neg, Real.dist_eq]
      exact mul_le_mul_of_nonneg_right (by simpa using hK z hz) (abs_nonneg _)
    have a1 : a 1 = 0 := by
      obtain ⟨z,hz,_,_,e⟩ := H (1,0) ⟨h1,h0⟩ (1,a 1) ⟨h1,ha _ h1⟩
      rw [he 1 h1, sub_self] at e
      simpa using (mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr (hp z hz).ne')
    refine ⟨a,ha,ac,a1,fun t ht => ?_⟩
    have ht' := Ioo_subset_Icc_self ht
    have hy : Tendsto (fun s => (s,a s)) (𝓝 t) (𝓝[strip Q] (t,a t)) := by
      rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)]
      exact (continuousOn_id.prodMk ac _ ht').tendsto_nhdsWithin fun s hs => ⟨hs,ha s hs⟩
    obtain ⟨z,hz,ee⟩ := mid_limit H ⟨ht',ha t ht'⟩ hy
    refine hasDerivAt_iff_tendsto_slope.mpr
      ((((hc _ ⟨ht',ha t ht'⟩).tendsto.comp hz).neg.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [ee.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (tendsto_nhdsWithin_iff.mp hz).2.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with s es hst hs hsi
    rw [he s hsi, he t ht', sub_self] at es
    rw [slope_def_field, eq_div_iff (sub_ne_zero.mpr hst)]
    change -c (z s) * _ = _
    linarith [(mul_eq_zero.mp es.symm).resolve_left (neg_ne_zero.mpr (hp _ hs).ne')]
  · rintro ⟨a,ha,ac,a1,hd⟩ t ht
    let y := fun s => (s,a s)
    have ym : MapsTo y unitI (strip Q) := fun s hs => ⟨hs,ha hs⟩
    have yc : ContinuousOn y unitI := continuousOn_id.prodMk ac
    have hdF : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt (F ∘ y) 0 r := by
      intro r hr
      have hr' := Ioo_subset_Icc_self hr
      have hy := (yc _ hr').tendsto_nhdsWithin ym
      rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hr.1 hr.2)] at hy
      obtain ⟨z,hz,e⟩ := mid_limit H (ym hr') hy
      have hl := (((hw _ (ym hr')).tendsto.comp hz).neg.mono_left nhdsWithin_le_nhds).mul
        ((hasDerivAt_iff_tendsto_slope.mp (hd r hr)).add
        (((hc _ (ym hr')).tendsto.comp hz).mono_left nhdsWithin_le_nhds))
      change Tendsto _ _ (𝓝 (-w (y r) * (-c (y r) + c (y r)))) at hl
      rw [neg_add_cancel, mul_zero] at hl
      refine hasDerivAt_iff_tendsto_slope.mpr (hl.congr' ?_)
      filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s es hs
      simp only [slope_def_field, Function.comp_apply, es, y]
      field_simp [sub_ne_zero.mpr (show s ≠ r from hs)]
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
      ((chord_cont H hw hc yc ym).mono (Icc_subset_Icc_left ht.1))
      (fun r hr => hdF r ⟨ht.1.trans_lt hr.1,hr.2⟩) (intervalIntegrable_const (c := (0:ℝ)))
    simp only [intervalIntegral.integral_zero, Function.comp_apply,y,a1] at eq
    obtain ⟨z,hz,_,_,e⟩ := H (t,0) ⟨ht,h0⟩ _ (ym ht)
    change F (t,a t) - F (t,0) = _ at e
    simp only [y, sub_self, mul_zero, add_zero, sub_zero] at e
    linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp z hz).le) (ha ht).1]


private lemma avg_point {g : ℝ → ℝ} (h : ContinuousOn g unitI) :
    ∃ t ∈ unitI, (∫ u in (0:ℝ)..1, g u) = g t := by
  obtain ⟨a,ha,la⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) h
  obtain ⟨b,hb,lb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) h
  have hi : IntervalIntegrable g volume 0 1 := h.intervalIntegrable_of_Icc zero_le_one
  have l := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (c := g a)) hi
    (fun t ht => la ht)
  have r := intervalIntegral.integral_mono_on zero_le_one hi (intervalIntegrable_const (c := g b))
    (fun t ht => lb ht)
  simp at l r
  obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value ha hb h ⟨l,r⟩
  exact ⟨t,ht,he.symm⟩

open GaussianComparison.Static Matrix
variable {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nonempty IR] {n p : ℕ} {Lf : IL → Mat n 1} {Rf : IR → Mat p 1} {qL qR : ℝ}
  (h : Scalar Lf Rf qL qR) (f : IL × IR → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)

include h hβ hm
set_option maxHeartbeats 1400000 in
private lemma scalar_chord :
    Chord qL (fun z => Ft Lf Rf (sc qR) f β m z.1 (sc z.2))
      (fun z => wta Lf Rf qR f β m z.1 z.2) (fun z => cta Lf Rf qR f β m z.1 z.2) := by
  obtain ⟨ps,_,den,pc,cc,_⟩ := scalar_strip h f hβ hm
  obtain ⟨hG_cd, hG1, hG2, hd2_eq⟩ := Fnest_shift_props f hβ hm
  set G : (IL × IR → ℝ) → ℝ := fun ζ => Fnest β m (ζ + f)
  have hpair_int : ∀ (C : Matrix (IL × IR) (IL × IR) ℝ) (hC : C.PosSemidef)
      (P : IL × IR → IL × IR → ℝ),
      (1 / 2) * ∑ x, ∑ y, P x y * ∫ ζ, d2 G ζ x y ∂gaussCov C =
        ∫ ζ, (1 / 2) * ∑ x, ∑ y, P x y * dw β m (ζ + f) x y ∂gaussCov C := fun C hC P => by
    have : IsProbabilityMeasure (gaussCov C) := by
      rw [gaussCov_eq_map_psdFactor hC]
      have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hC *ᵥ g) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hint_dw : ∀ x y, Integrable (fun ζ => dw β m (ζ + f) x y) (gaussCov C) := fun x y => by
      have hcont : Continuous (fun ζ => dw β m (ζ + f) x y) := by
        simp_rw [← hd2_eq]; exact d2_continuous hG_cd x y
      exact (integrable_const (|β| * (1 + |m|))).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact abs_dw_le β m (ζ + f) x y)
    simp_rw [hd2_eq, integral_const_mul]
    congr 1
    rw [integral_finsetSum Finset.univ fun x _ =>
      integrable_finsetSum Finset.univ fun y _ => (hint_dw x y).const_mul (P x y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum Finset.univ fun y _ => (hint_dw x y).const_mul (P x y)]
    exact Finset.sum_congr rfl fun y _ => (integral_const_mul (P x y) _).symm
  have hovR_same : ∀ x y : IL × IR, x.2 = y.2 → ovR Rf x y = sc qR := fun x y hxy => by
    rw [ovR, cg, hxy, h.shells.hR y.2, smul_smul, inv_mul_cancel₀ (Nat.cast_pos.2 h.shells.hp).ne', one_smul]
  intro x hx y hy
  let C := fun z : ℝ × ℝ => CtA Lf Rf (sc qR) z.1 (sc z.2)
  have cp : ∀ z ∈ strip qL, (C z).PosSemidef := fun z hz =>
    CtA_posSemidef h.shells hz.1 (ps _ hz.2.1)
  let Z := fun u : ℝ => u • y + (1-u) • x
  have zm : MapsTo Z unitI (strip qL) := fun u hu =>
    ((convex_Icc (0:ℝ) 1).prod (convex_Icc 0 qL)) hy hx hu.1 (sub_nonneg.mpr hu.2) (by ring)
  let g := fun z : ℝ × ℝ => -wta Lf Rf qR f β m z.1 z.2 *
    (y.2 - x.2 + cta Lf Rf qR f β m z.1 z.2 * (y.1 - x.1))
  have gc : ContinuousOn g (strip qL) :=
    (continuousOn_const.mul (pc _)).neg.mul (continuousOn_const.add (cc.mul continuousOn_const))
  obtain ⟨u,hu,eu⟩ := avg_point (gc.comp (show ContinuousOn Z unitI by unfold Z; fun_prop) zm)
  have bet : ∀ a b : ℝ, u * b + (1-u)*a ∈ uIcc a b := by
    intro a b
    rw [mem_uIcc]
    rcases le_total a b with h'|h'
    · left; constructor <;> nlinarith [hu.1,hu.2]
    · right; constructor <;> nlinarith [hu.1,hu.2]
  refine ⟨Z u,zm hu,bet _ _,bet _ _,?_⟩
  change (∫ ζ, G ζ ∂gaussCov (C y)) - (∫ ζ, G ζ ∂gaussCov (C x)) = (g ∘ Z) u
  rw [gaussCov_interp_sub G hG_cd ⟨1,hG1⟩ hG2 (cp x hx) (cp y hy), ← eu, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hv
  let z := Z v
  have hz := zm hv
  have cz : v • C y + (1-v) • C x = C z := by
    ext i j
    simp [C,CtA,frob,sc,z,Z]
    ring
  rw [cz]
  let D := fun i j : IL × IR => qR - ovR Rf i j 0 0
  let B := fun i j : IL × IR => ovL Lf i j 0 0 * D i j
  let L := fun i j => ∫ ζ, d2 G ζ i j ∂gaussCov (C z)
  have calcP : ∀ P : IL × IR → IL × IR → ℝ, (∀ i j, i.2 = j.2 → P i j = 0) →
      1/2 * ∑ i, ∑ j, ((n:ℝ) * P i j) * L i j =
      β * m * n / 2 * pairE Lf Rf (sc qR) f β m z.1 (sc z.2) P := by
    intro P hP
    unfold L
    rw [hpair_int _ (cp z hz) (fun i j => (n:ℝ)*P i j), pairE, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    have e := collect_shell β m (ζ + f) n 0 P hP
    simp only [sub_zero] at e
    dsimp only; rw [e]; ring
  have hD : ∀ i j, i.2 = j.2 → D i j = 0 := fun i j e => by simp [D,hovR_same i j e,sc]
  have hB := calcP B (fun i j e => by simp [B,hD i j e])
  have hd := calcP D hD
  have diff : ∀ i j, (C y - C x) i j =
      (y.2-x.2) * ((n:ℝ)*(ovR Rf i j 0 0)) - (y.1-x.1) * ((n:ℝ)*B i j) := by
    intro i j
    simp [C,CtA,frob,sc,B,D]
    ring
  change (1:ℝ)/2 * ∑ i, ∑ j, (C y - C x) i j * L i j = g z
  have hr : 1/2 * ∑ i, ∑ j, ((n:ℝ) * ovR Rf i j 0 0) * L i j =
      -(β * m * n / 2 * pairE Lf Rf (sc qR) f β m z.1 (sc z.2) D) := by
    unfold L
    rw [hpair_int _ (cp z hz) (fun i j => (n:ℝ)*ovR Rf i j 0 0), pairE, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    dsimp only
    have e := collect_shell β m (ζ + f) (-(n:ℝ)) (-(n:ℝ)*qR) D hD
    have eq : ∀ i j, -(n:ℝ)*D i j - -(n:ℝ)*qR = (n:ℝ)*ovR Rf i j 0 0 := by intros; unfold D; ring
    simp_rw [eq] at e
    rw [e]; ring
  simp_rw [diff,sub_mul _ ((y.1-x.1)*_) _,mul_assoc (y.2-x.2),mul_assoc (y.1-x.1),Finset.sum_sub_distrib,
    ← Finset.mul_sum (a := y.2-x.2), ← Finset.mul_sum (a := y.1-x.1)]
  rw [mul_sub, mul_left_comm (1/2:ℝ),hr,mul_left_comm (1/2:ℝ),hB]
  have hn := den z.1 hz.1 z.2 hz.2.1
  dsimp only [g,wta,cta,B,D]
  field_simp [hn.ne']
  ring


/-- Exact boundary criterion for a scalar characteristic in the closed strip. -/
theorem characteristic_iff :
    (∀ t ∈ Icc (0:ℝ) 1, Ft Lf Rf (sc qR) f β m 1 (sc 0) ≤ Ft Lf Rf (sc qR) f β m t (sc 0)) ↔
      ∃ a : ℝ → ℝ, MapsTo a (Icc 0 1) (Icc 0 qL) ∧ ContinuousOn a (Icc 0 1) ∧ a 1 = 0 ∧
        ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt a (-cta Lf Rf qR f β m t (a t)) t := by
  obtain ⟨_,hq,den,pc,cc,hb⟩ := scalar_strip h f hβ hm
  refine level_iff (scalar_chord h f hβ hm) (continuousOn_const.mul (pc _)) cc ?_ hq.le
    (fun z hz => hb _ hz.1 _ hz.2)
  intro z hz
  have hn := h.shells.hn
  exact mul_pos (by positivity) (den _ hz.1 _ hz.2.1)

/-- The boundary differences equal the weighted tail integrals, including at the endpoints. -/
theorem boundary_tail (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Ft Lf Rf (sc qR) f β m t (sc 0) - Ft Lf Rf (sc qR) f β m 1 (sc 0) =
      ∫ s in t..1, wta Lf Rf qR f β m s 0 * cta Lf Rf qR f β m s 0 := by
  obtain ⟨_,hq,_,pc,cc,_⟩ := scalar_strip h f hβ hm
  let y := fun s : ℝ => (s,(0:ℝ))
  have ym : MapsTo y unitI (strip qL) := fun _ hs => ⟨hs,le_rfl,hq.le⟩
  have yc : ContinuousOn y unitI := continuousOn_id.prodMk continuousOn_const
  have wc : ContinuousOn (fun z : ℝ × ℝ => wta Lf Rf qR f β m z.1 z.2) (strip qL) :=
    continuousOn_const.mul (pc _)
  have H := scalar_chord h f hβ hm
  have ss : Icc t 1 ⊆ unitI := Icc_subset_Icc_left ht.1
  rw [← neg_sub, neg_eq_iff_eq_neg, ← intervalIntegral.integral_neg]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => Ft Lf Rf (sc qR) f β m s (sc 0))
    ht.2 ((chord_cont H wc cc yc ym).mono ss) ?_
    (((((wc.mul cc).comp yc ym).mono ss).neg).intervalIntegrable_of_Icc ht.2)
  intro s hs
  have hi : s ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans_lt hs.1,hs.2⟩
  have hsi := Ioo_subset_Icc_self hi
  have hy := (yc _ hsi).tendsto_nhdsWithin ym
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hi.1 hi.2)] at hy
  obtain ⟨z,hz,e⟩ := mid_limit H (ym hsi) hy
  refine hasDerivAt_iff_tendsto_slope.mpr
    (((((wc.mul cc) _ (ym hsi)).tendsto.comp hz).neg.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r er hr
  simp only [y,sub_self,zero_add] at er
  simp only [slope_def_field,er,Function.comp_apply,Pi.mul_apply]
  field_simp [sub_ne_zero.mpr (show r ≠ s from hr)]

/-- All conclusions of the scalar characteristic theorem under the exact boundary test. -/
theorem char_boundary
    (test : ∀ t ∈ Icc (0:ℝ) 1, Ft Lf Rf (sc qR) f β m 1 (sc 0) ≤ Ft Lf Rf (sc qR) f β m t (sc 0)) :
    ∃ a : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc 0 qL) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, a t = ∫ s in t..1, cta Lf Rf qR f β m s (a s)) ∧
      Ft Lf Rf (sc qR) f β m 1 (sc 0) = Ft Lf Rf (sc qR) f β m 0 (sc (a 0)) ∧
      |EV1f Lf Rf (sc qR) f - EV0f Lf Rf (sc qR) f (sc (a 0))| ≤ epsBM IL IR β m ∧
      EV0f Lf Rf (sc qR) f (sc qL) ≤ EV0f Lf Rf (sc qR) f (sc (a 0)) ∧
      EV0f Lf Rf (sc qR) f (sc (a 0)) ≤ EV0f Lf Rf (sc qR) f (sc 0) := by
  obtain ⟨a,ma,ac,a1,hd⟩ := (characteristic_iff h f hβ hm).mp test
  obtain ⟨_,_,_,_,cc,_⟩ := scalar_strip h f hβ hm
  let b := fun t => a (max 0 (min 1 t))
  have bc : Continuous b := ac.comp_continuous (by fun_prop)
    (fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have ba : EqOn b a unitI := fun t ht => by simp [b,min_eq_right ht.2,max_eq_right ht.1]
  have bm : ∀ t ∈ unitI, b t ∈ Icc 0 qL := fun t ht => ba ht |>.symm ▸ ma ht
  have eq : ∀ t ∈ unitI, b t = ∫ s in t..1, cta Lf Rf qR f β m s (b s) := by
    intro t ht
    have hc := cc.comp (continuousOn_id.prodMk bc.continuousOn : ContinuousOn (fun s => (s,b s)) unitI)
      (fun s hs => ⟨hs,bm s hs⟩)
    have ss : Icc t 1 ⊆ unitI := Icc_subset_Icc_left ht.1
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := a)
      (f' := fun s => -cta Lf Rf qR f β m s (b s)) ht.2 (ac.mono ss)
      (fun s hs => by rw [ba (ss (Ioo_subset_Icc_self hs))]; exact hd s ⟨ht.1.trans_lt hs.1,hs.2⟩)
      ((hc.mono ss).neg.intervalIntegrable_of_Icc ht.2)
    rw [intervalIntegral.integral_neg,a1,zero_sub,neg_inj] at e
    exact (ba ht).trans e.symm
  obtain ⟨heq, _, hmono⟩ := char_of_solution h f hβ hm b bc bm eq
  refine ⟨b,bm,eq,heq,?_,hmono⟩
  -- Use opposite sides of the soft bounds at the two equal free energies.
  have hbounds : ∀ (t : ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ), t ∈ Icc (0 : ℝ) 1 → A.PosSemidef →
      (∫ ζ, Vmm (ζ + f) ∂gaussCov (CtA Lf Rf (sc qR) t A)) - log (Fintype.card IR) / (β * m) ≤
        Ft Lf Rf (sc qR) f β m t A ∧
      Ft Lf Rf (sc qR) f β m t A ≤
        (∫ ζ, Vmm (ζ + f) ∂gaussCov (CtA Lf Rf (sc qR) t A)) + log (Fintype.card IL) / β := by
    intro t A ht hA
    have hC := CtA_posSemidef h.shells ht hA
    have : IsProbabilityMeasure (gaussCov (CtA Lf Rf (sc qR) t A)) := by
      rw [gaussCov_eq_map_psdFactor hC]
      have hcont_f : Continuous (fun g : IL × IR → ℝ => psdFactor hC *ᵥ g) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
      exact ⟨by rw [Measure.map_apply_of_aemeasurable hcont_f.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hV := integrable_Vmm_gaussCov f hC
    have hFc : Continuous (fun ζ : IL × IR → ℝ => Fnest β m (ζ + f)) :=
      (Fnest_shift_props f hβ hm).1.continuous
    have hint_F : Integrable (fun ζ => Fnest β m (ζ + f)) (gaussCov (CtA Lf Rf (sc qR) t A)) := by
      have hdom : Integrable (fun ζ => |Vmm (ζ + f)| +
          (|log (Fintype.card IL) / β| + |log (Fintype.card IR) / (β * m)|))
          (gaussCov (CtA Lf Rf (sc qR) t A)) := hV.abs.add (integrable_const _)
      refine hdom.mono' hFc.aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
      have hb := Fnest_bounds (IL := IL) (IR := IR) hβ hm (ζ + f)
      rw [Real.norm_eq_abs, abs_le]
      have h1 := hb.1; have h2 := hb.2
      have h3 := le_abs_self (Vmm (ζ + f)); have h4 := neg_le_abs (Vmm (ζ + f))
      have h5 := le_abs_self (log (Fintype.card IL) / β); have h6 := neg_le_abs (log (Fintype.card IL) / β)
      have h7 := le_abs_self (log (Fintype.card IR) / (β * m)); have h8 := neg_le_abs (log (Fintype.card IR) / (β * m))
      constructor <;> linarith
    constructor
    · have hm1 : ∫ ζ, (Vmm (ζ + f) - log (Fintype.card IR) / (β * m)) ∂gaussCov (CtA Lf Rf (sc qR) t A) ≤
          ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (CtA Lf Rf (sc qR) t A) :=
        integral_mono (hV.sub (integrable_const _)) hint_F fun ζ => (Fnest_bounds hβ hm (ζ + f)).1
      rwa [integral_sub hV (integrable_const _), integral_const, probReal_univ, one_smul] at hm1
    · have hm2 : ∫ ζ, Fnest β m (ζ + f) ∂gaussCov (CtA Lf Rf (sc qR) t A) ≤
          ∫ ζ, (Vmm (ζ + f) + log (Fintype.card IL) / β) ∂gaussCov (CtA Lf Rf (sc qR) t A) :=
        integral_mono hint_F (hV.add (integrable_const _)) fun ζ => (Fnest_bounds hβ hm (ζ + f)).2
      rwa [integral_add hV (integrable_const _), integral_const, probReal_univ, one_smul] at hm2
  have hb1 := hbounds 1 0 ⟨zero_le_one, le_rfl⟩ Matrix.PosSemidef.zero
  have hb0 := hbounds 0 (sc (b 0)) ⟨le_rfl, zero_le_one⟩
    ((scalar_strip h f hβ hm).1 _ (bm 0 ⟨le_rfl,zero_le_one⟩).1)
  rw [show sc (0 : ℝ) = 0 by simp [sc]] at heq
  rw [abs_le, epsBM]
  change EV1f Lf Rf (sc qR) f - log (Fintype.card IR) / (β * m) ≤ Ft Lf Rf (sc qR) f β m 1 0 ∧
    Ft Lf Rf (sc qR) f β m 1 0 ≤ EV1f Lf Rf (sc qR) f + log (Fintype.card IL) / β at hb1
  change EV0f Lf Rf (sc qR) f (sc (b 0)) - log (Fintype.card IR) / (β * m) ≤ Ft Lf Rf (sc qR) f β m 0 (sc (b 0)) ∧
    Ft Lf Rf (sc qR) f β m 0 (sc (b 0)) ≤ EV0f Lf Rf (sc qR) f (sc (b 0)) + log (Fintype.card IL) / β at hb0
  constructor <;> linarith

/-- The boundary test with the almost-everywhere ODE of Paper III.
Continuity of the speed upgrades any such solution on the open interval. -/
theorem characteristic_ac_iff :
    (∀ t ∈ Icc (0:ℝ) 1, Ft Lf Rf (sc qR) f β m 1 (sc 0) ≤ Ft Lf Rf (sc qR) f β m t (sc 0)) ↔
      ∃ a : ℝ → ℝ, MapsTo a (Icc 0 1) (Icc 0 qL) ∧ AbsolutelyContinuousOnInterval a 0 1 ∧
        a 1 = 0 ∧ ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → HasDerivAt a (-cta Lf Rf qR f β m t (a t)) t := by
  obtain ⟨_,_,_,_,cc,_⟩ := scalar_strip h f hβ hm
  rw [characteristic_iff h f hβ hm]
  constructor
  · rintro ⟨a,ma,ac,a1,hd⟩
    refine ⟨a,ma,?_,a1,ae_of_all _ hd⟩
    let g := fun t => -cta Lf Rf qR f β m t (a t)
    have gc : ContinuousOn g unitI :=
      (cc.comp (continuousOn_id.prodMk ac) (fun _ ht => ⟨ht,ma ht⟩)).neg
    apply ((gc.intervalIntegrable_of_Icc zero_le_one).absolutelyContinuousOnInterval_intervalIntegral
      (right_mem_uIcc (a := (0:ℝ)) (b := 1))).congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have ss : Icc t 1 ⊆ unitI := Icc_subset_Icc_left ht.1
    change (∫ v in (1:ℝ)..t, g v) = a t
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := a) ht.2 (ac.mono ss) (fun s hs => hd s ⟨ht.1.trans_lt hs.1,hs.2⟩)
      ((gc.mono ss).intervalIntegrable_of_Icc ht.2), a1, zero_sub, neg_neg]
  · rintro ⟨a,ma,ha,a1,hd⟩
    have ac := ha.continuousOn
    rw [uIcc_of_le zero_le_one] at ac
    refine ⟨a,ma,ac,a1,?_⟩
    let g := fun t => -cta Lf Rf qR f β m t (a t)
    have gc : ContinuousOn g unitI :=
      (cc.comp (continuousOn_id.prodMk ac) (fun _ ht => ⟨ht,ma ht⟩)).neg
    have eq : EqOn (fun t => ∫ s in (1:ℝ)..t, g s) a unitI := by
      intro t ht
      have hsub : uIcc 1 t ⊆ uIcc (0:ℝ) 1 := by
        rw [uIcc_comm, uIcc_of_le ht.2, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_left ht.1
      have e := (ha.mono hsub).integral_deriv_eq_sub
      rw [a1, sub_zero] at e
      refine Eq.trans (intervalIntegral.integral_congr_ae ?_) e
      filter_upwards [hd, Measure.ae_ne (volume : Measure ℝ) 1] with s hs hne hst
      rw [uIoc_comm, uIoc_of_le ht.2] at hst
      exact (hs ⟨ht.1.trans_lt hst.1,lt_of_le_of_ne hst.2 hne⟩).deriv.symm
    intro t ht
    have hn : unitI ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hi : IntervalIntegrable g volume 1 t := ((gc.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le).symm
    refine (intervalIntegral.integral_hasDerivAt_right hi
      ⟨unitI, hn, gc.aestronglyMeasurable measurableSet_Icc⟩ (gc.continuousAt hn)).congr_of_eventuallyEq ?_
    filter_upwards [hn] with s hs using (eq hs).symm

end GaussianComparison.Limit
