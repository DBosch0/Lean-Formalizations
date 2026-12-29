import GaussianComparison.Attention.Amp

/-! A Borel minimizer for the two-coordinate proximal objective. -/
open Set MeasureTheory
noncomputable section
namespace GaussianComparison.Attention
private abbrev Vec₂ := Fin 2 → ℝ

/-- Minimize on a fixed compact set of displacements, resolving ties lexicographically.
The second projection includes the first coordinate as an extra parameter. -/
private theorem lex_min {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (D : Set Vec₂) (hd : IsCompact D) (hne : D.Nonempty)
    (F : X → Vec₂ → ℝ) (hc : Continuous (Function.uncurry F)) :
    ∃ v : X → Vec₂, Measurable v ∧ ∀ x, v x ∈ D ∧ IsMinOn (F x) D (v x) := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hd
  let G := {p : X × D | ∀ y ∈ D, F p.1 p.2 ≤ F p.1 y}
  have hg : IsClosed G := by
    unfold G
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
        (hc.comp (continuous_fst.prodMk continuous_const))
  have hf (x : X) : IsCompact {d : D | (x,d) ∈ G} :=
    (hg.preimage (continuous_const.prodMk continuous_id)).isCompact
  have hn (x : X) : {d : D | (x,d) ∈ G}.Nonempty := by
    obtain ⟨v,hv,hm⟩ := hd.exists_isMinOn hne (f := F x)
      (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨⟨v,hv⟩,fun _ hy => hm hy⟩
  have coord (i : Fin 2) : Continuous fun d : D => d.val i :=
    (continuous_apply i).comp continuous_subtypeVal
  choose a ha hamin using fun x => (hf x).exists_isMinOn (hn x) (coord 0).continuousOn
  have ma : Measurable fun x => (a x).val 0 := by
    apply measurable_of_Iic
    intro t
    have eq : (fun x => (a x).val 0) ⁻¹' Iic t =
        Prod.fst '' (G ∩ {p : X × D | p.2.val 0 ≤ t}) := by
      ext x
      constructor
      · exact fun h => ⟨(x,a x),⟨ha x,h⟩,rfl⟩
      · rintro ⟨⟨x,d⟩,⟨hd,h⟩,rfl⟩
        change d.val 0 ≤ t at h
        exact le_trans (hamin x (a := d) hd) h
    rw [eq]
    exact (isClosedMap_fst_of_compactSpace _ (hg.inter
      (isClosed_le ((coord 0).comp continuous_snd) continuous_const))).measurableSet
  let B := fun x => {d : D | (x,d) ∈ G} ∩ {d : D | d.val 0 = (a x).val 0}
  have hb (x : X) : IsCompact (B x) := (hf x).inter_right (isClosed_eq (coord 0) continuous_const)
  choose b hbm hbmin using fun x => (hb x).exists_isMinOn ⟨a x,ha x,rfl⟩ (coord 1).continuousOn
  have mb : Measurable fun x => (b x).val 1 := by
    apply measurable_of_Iic
    intro t
    let H := {p : (X × ℝ) × D | (p.1.1,p.2) ∈ G ∧ p.2.val 0 = p.1.2 ∧ p.2.val 1 ≤ t}
    have hH : IsClosed H := (hg.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
      ((isClosed_eq ((coord 0).comp continuous_snd) (continuous_snd.comp continuous_fst)).inter
      (isClosed_le ((coord 1).comp continuous_snd) continuous_const))
    have eq : (fun x => (b x).val 1) ⁻¹' Iic t =
        (fun x => (x,(a x).val 0)) ⁻¹' (Prod.fst '' H) := by
      ext x
      constructor
      · exact fun h => ⟨((x,_),b x),⟨(hbm x).1,(hbm x).2,h⟩,rfl⟩
      · rintro ⟨⟨q,d⟩,h,hq⟩
        change q = _ at hq
        subst q
        exact le_trans (hbmin x (a := d) ⟨h.1,h.2.1⟩) h.2.2
    rw [eq]
    exact (measurable_id.prodMk ma) (isClosedMap_fst_of_compactSpace _ hH).measurableSet
  refine ⟨fun x => (b x).val, measurable_pi_iff.mpr ?_, fun x => ⟨(b x).property, ?_⟩⟩
  · intro i
    fin_cases i
    · exact (show (fun x => (b x).val 0) = _ from funext fun x => (hbm x).2).symm ▸ ma
    · exact mb
  · exact fun _ hy => (hbm x).1 _ hy

theorem proxSel_exists (P : Params) : ∃ hhat, ProxSel P hhat := by
  have ex (Λ : ℝ) : ∃ f : Vec₂ × Vec₂ → Vec₂, Measurable f ∧
      (0 < Λ → ∀ w hs, IsMinOn (proxObj P Λ w hs) univ (f (w,hs))) := by
    by_cases h : 0 < Λ
    · let R := Real.sqrt (2 * P.σ ^ 2 / Λ)
      have hr : 0 ≤ R := Real.sqrt_nonneg _
      let D := Metric.closedBall (0 : Vec₂) R
      have hz : (0 : Vec₂) ∈ D := Metric.mem_closedBall_self hr
      let F := fun x : Vec₂ × Vec₂ => fun v : Vec₂ => proxObj P Λ x.1 x.2 (x.1 + v)
      have hc : Continuous (Function.uncurry F) := by
        unfold F Function.uncurry proxObj
        exact ((continuous_gLoss P).comp (show Continuous fun p : (Vec₂ × Vec₂) × Vec₂ =>
          (p.1.1 + p.2,p.1.2) by fun_prop)).add (by fun_prop)
      obtain ⟨v,mv,hv⟩ := lex_min D (isCompact_closedBall _ _) ⟨0,hz⟩ F hc
      refine ⟨fun x => x.1 + v x, measurable_fst.add mv, fun _ w hs y _ => ?_⟩
      by_cases hy : y - w ∈ D
      · simpa [F] using (hv (w,hs)).2 hy
      · have ht := (hv (w,hs)).2 hz
        change F (w,hs) (v (w,hs)) ≤ F (w,hs) 0 at ht
        simp only [F, add_zero, proxObj, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero, mul_zero] at ht
        refine ht.trans ((gLoss_le P w hs).trans ?_)
        refine le_trans ?_ (le_add_of_nonneg_left (gLoss_nonneg P y hs))
        by_contra! hlt
        apply hy
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
        intro i
        rw [Pi.sub_apply, Real.norm_eq_abs]
        apply Real.le_sqrt_of_sq_le
        rw [sq_abs]
        exact (Finset.single_le_sum (f := fun l => (y l - w l)^2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)).trans ((le_div_iff₀' h).mpr hlt.le)
    · exact ⟨fun _ => 0, measurable_const, fun h' => (h h').elim⟩
  choose f mf hf using ex
  exact ⟨fun Λ w hs => f Λ (w,hs), mf, hf⟩
end GaussianComparison.Attention
