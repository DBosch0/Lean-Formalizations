import GaussianComparison.Limit.RankExtended

open Real MeasureTheory Set Filter Topology Matrix
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit

-- A fixed near-optimal tilt at r gives a feasible tilt at x after division
-- by 1 + 2t(x-r). The cost changes by just half the logarithm of this factor.
private lemma nearby_rate {α r ε : ℝ} (ha : 1 < α) (hr : r ∈ Ioo (wm α) (wp α))
    (he : 0 < ε) : ∀ᶠ x in 𝓝 r, Iq α r - ε < Iq α x := by
  obtain ⟨t,ht,hv⟩ := exists_t_near_Iq α r (half_pos he) (Tset_nonempty hr)
  let d := fun x => 1 + 2*t*(x-r)
  have hd : d r = 1 := by simp [d]
  have hc : ContinuousAt d r := by unfold d; fun_prop
  have hl : Tendsto (fun x => log (d x)) (𝓝 r) (𝓝 (log (d r))) := hc.log (by rw [hd]; norm_num)
  rw [hd, Real.log_one] at hl
  by_cases h1 : r = 1
  · subst r
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    linarith [Iq_one_le ha,Iq_nonneg ha hx]
  have side : ∀ᶠ x in 𝓝 r, x ≤ 1 ↔ r ≤ 1 := by
    rcases lt_or_gt_of_ne h1 with h|h
    · filter_upwards [gt_mem_nhds h] with x hx using iff_of_true hx.le h.le
    · filter_upwards [lt_mem_nhds h] with x hx using iff_of_false (not_le.mpr hx) (not_le.mpr h)
  filter_upwards [Ioo_mem_nhds hr.1 hr.2, hc.tendsto.eventually (lt_mem_nhds (show 0 < d r by rw [hd]; norm_num)),
    hl.eventually (gt_mem_nhds he),side] with x hx hp hlog hs
  have hpos := Tset_pos hr ht
  have eq (w : ℝ) : 1 + 2*(t/d x)*(w-x) = (1+2*t*(w-r))/d x := by
    field_simp
    unfold d
    ring
  have ht' : t/d x ∈ Tset α x := by
    unfold Tset at ht ⊢
    by_cases hr1 : r ≤ 1
    · rw [ite_eq_left hr1] at ht
      rw [ite_eq_left (hs.mpr hr1)]
      refine ⟨div_nonneg ht.1 hp.le, ?_⟩
      have h := div_pos (hpos (wm α) ⟨le_rfl,hr.1.le.trans hr.2.le⟩) hp
      rw [← eq] at h
      rw [lt_div_iff₀ (by linarith [hx.1] : 0 < 2*(x-wm α))]
      linarith
    · rw [ite_eq_right hr1] at ht
      rw [ite_eq_right (fun h => hr1 (hs.mp h))]
      refine ⟨?_,div_nonpos_of_nonpos_of_nonneg ht.2 hp.le⟩
      have h := div_pos (hpos (wp α) ⟨hr.1.le.trans hr.2.le,le_rfl⟩) hp
      rw [← eq] at h
      rw [neg_lt,lt_div_iff₀ (by linarith [hx.2] : 0 < 2*(wp α-x))]
      linarith
  have := isProbabilityMeasure_mpLaw' ha
  refine lt_of_lt_of_le ?_ (Lt_le_Iq ha hx ht')
  have e : (∫ w, log (1 + 2*(t/d x)*(w-x)) ∂mpLaw' α) =
      (∫ w, log (1+2*t*(w-r)) ∂mpLaw' α) - log (d x) := by
    have hi := integrable_log_tilt ha hpos
    have H := integral_sub hi (integrable_const (μ := mpLaw' α) (log (d x)))
    rw [integral_const,probReal_univ,one_smul] at H
    refine Eq.trans (integral_congr_ae ?_) H
    filter_upwards [ae_mem_Ioo_mpLaw' (by linarith : 0 < α)] with w hw
    rw [eq,Real.log_div (hpos w (Ioo_subset_Icc_self hw)).ne' hp.ne']
  unfold Lt
  rw [e]
  change log (d x) < ε at hlog
  linarith

private lemma transfer {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (μ j)] {E F : ∀ j, Set (Ω j)}
    (h : ProbTo1 μ E) (he : ∀ᶠ j in atTop, E j ⊆ F j) : ProbTo1 μ F := by
  unfold ProbTo1 at *
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (he.mono fun _ hj => measureReal_mono hj) (Eventually.of_forall fun _ => measureReal_le_one)

theorem qradial_ratio {α r ε : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) (hr : r ∈ Ioo (wm α) (wp α))
    (hε : 0 < ε) :
    let q := fun j (X : Matrix (Fin (n j)) (Fin (p j)) ℝ) (S : Set ℝ) =>
      (unitUnif (p j)).real {u | quadF (Wprime ((n j : ℝ) / p j) X) u ∈ S}
    (r ≤ 1 → ProbTo1 (fun j => Xlaw (n j) (p j))
      fun j => {X | q j X (Iic r) ≤ exp (-(p j) * (Iq α r - ε))}) ∧
    (1 ≤ r → ProbTo1 (fun j => Xlaw (n j) (p j))
      fun j => {X | q j X (Ici r) ≤ exp (-(p j) * (Iq α r - ε))}) ∧
    ProbTo1 (fun j => Xlaw (n j) (p j))
      fun j => {X | exp (-(p j) * (Iq α r + ε)) ≤ q j X (Icc (r - ε) (r + ε))} := by
  intro q
  have ha : 0 < α := by linarith
  let c := fun j => ((n j : ℝ) / p j) / α
  have hc : Tendsto c atTop (𝓝 1) := by
    have h := hs.ratio.div_const α
    rw [div_self ha.ne'] at h
    exact h
  have cp (j) : 0 < c j := div_pos (div_pos (by exact_mod_cast (hs.pos j).1)
    (by exact_mod_cast (hs.pos j).2)) ha
  have eq (j) (X : Mat (n j) (p j)) (u : Mat (p j) 1) :
      quadF (Wprime α X) u = c j * quadF (Wprime ((n j : ℝ) / p j) X) u := by
    have hn : (0:ℝ) < n j := by exact_mod_cast (hs.pos j).1
    have hp : (0:ℝ) < p j := by exact_mod_cast (hs.pos j).2
    simp only [quadF,Wprime,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,c]
    field_simp
  have cut (x : ℝ) : Tendsto (fun j => c j * x) atTop (𝓝 x) := by simpa using hc.mul_const x
  have budget (j) {x : ℝ} (h : Iq α r - ε/2 < Iq α x) :
      exp (-(p j) * (Iq α x - ε/2)) ≤ exp (-(p j) * (Iq α r - ε)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (by simp))
  have tr (j) (X : Mat (n j) (p j)) (S) (h : r = 1) :
      q j X S ≤ exp (-(p j) * (Iq α r - ε)) := by
    have := isProbabilityMeasure_unitUnif (p j)
    exact measureReal_le_one.trans (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos
      (by simp) (by rw [h]; linarith [Iq_one_le hα])))
  have near : ∀ᶠ x in 𝓝 r, Iq α r - ε/2 < Iq α x ∧ x ∈ Ioo (wm α) (wp α) := (nearby_rate hα hr (half_pos hε)).and (Ioo_mem_nhds hr.1 hr.2)
  refine ⟨fun hl => ?_,fun hu => ?_,?_⟩
  · rcases hl.eq_or_lt with h|h
    · exact probTo1_mono' (fun j X _ => tr j X _ h) (qradial_a_low hα hs hr hl hε)
    obtain ⟨x,⟨⟨hx,hm⟩,hx1⟩,hrx⟩ := (((near.and (gt_mem_nhds h)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi r))).exists
    refine transfer (qradial_a_low hα hs hm hx1.le (half_pos hε)) ?_
    filter_upwards [(cut r).eventually (gt_mem_nhds hrx)] with j hj X hX
    have := isProbabilityMeasure_unitUnif (p j)
    refine le_trans (measureReal_mono ?_) (le_trans hX (budget j hx))
    intro u hu
    change quadF (Wprime α X) u ≤ x
    rw [eq]
    exact (mul_le_mul_of_nonneg_left hu (cp j).le).trans hj.le
  · rcases hu.eq_or_lt with h|h
    · exact probTo1_mono' (fun j X _ => tr j X _ h.symm) (qradial_a_high hα hs hr hu hε)
    obtain ⟨x,⟨⟨hx,hm⟩,hx1⟩,hxr⟩ := (((near.and (lt_mem_nhds h)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio r))).exists
    refine transfer (qradial_a_high hα hs hm hx1.le (half_pos hε)) ?_
    filter_upwards [(cut r).eventually (lt_mem_nhds hxr)] with j hj X hX
    have := isProbabilityMeasure_unitUnif (p j)
    refine le_trans (measureReal_mono ?_) (le_trans hX (budget j hx))
    intro u hv
    change x ≤ quadF (Wprime α X) u
    rw [eq]
    exact hj.le.trans (mul_le_mul_of_nonneg_left hv (cp j).le)
  · refine transfer (qradial_b hα hs hr (half_pos hε)) ?_
    filter_upwards [(cut (r-ε)).eventually (gt_mem_nhds (show r-ε < r-ε/2 by linarith)),
      (cut (r+ε)).eventually (lt_mem_nhds (show r+ε/2 < r+ε by linarith))] with j hl hu X hX
    have := isProbabilityMeasure_unitUnif (p j)
    refine le_trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by simp))) (le_trans hX (measureReal_mono ?_))
    · linarith
    intro u hv
    change quadF (Wprime α X) u ∈ Icc _ _ at hv
    rw [eq] at hv
    exact ⟨le_of_mul_le_mul_left (hl.le.trans hv.1) (cp j),
      le_of_mul_le_mul_left (hv.2.trans hu.le) (cp j)⟩

end GaussianComparison.Limit
