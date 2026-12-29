import GaussianComparison.Cascade.FixedLawLimit

/-! The reference law has full support. For an interior type it suffices to
approximate the unoptimised finite-grid pressure at each fixed field. The
uniform upper bound below corresponds to keeping one spin in a partition sum. -/
open Finset Filter Topology
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw
variable {m k : ℕ} {V : Fin m → Fin k → ℝ} {μ ν : Field m}

/-- Absolute, rather than relative, coordinates for the optimising fields
would be unbounded because of the symmetry under common shifts. -/
theorem field_limit (hV : FinSet V μ) (hU : UnitV V) (hν : IntType ν)
    {q : ℝ → KM k} (hq : q ∈ QP k)
    (P : ℕ → Field m → ℝ) (f : ℕ → Field m)
    (hmax : ∀ n g, P n g + ∑ i, ν i * g i ≤ P n (f n) + ∑ i, ν i * f n i)
    (hn : ∀ n i, f n i ≤ 0)
    (hb : ∃ C, ∀ n, P n (f n) ≤ C)
    (hlip : ∀ n g g', |P n g - P n g'| ≤ ‖g-g'‖)
    (hlim : ∀ g, Tendsto (fun n => P n g) atTop (𝓝 (psiF V μ g q))) :
    Tendsto (fun n => P n (f n) + ∑ i, ν i * f n i) atTop (𝓝 (gnu V μ ν q)) := by
  obtain ⟨C,hC⟩ := hb
  have : Nonempty (Fin m) := ⟨⟨0,hV.ne⟩⟩
  obtain ⟨i₀,hi⟩ := Finite.exists_min ν
  have hc := hν.2 i₀
  let R := max 0 ((C - psiF V μ 0 q + 1) / ν i₀)
  have hev : ∀ᶠ n in atTop, f n ∈ Metric.closedBall (0 : Field m) R := by
    filter_upwards [(hlim 0).eventually (lt_mem_nhds (show psiF V μ 0 q - 1 < psiF V μ 0 q by linarith))] with n h
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2 fun i => ?_
    have h1 := hmax n 0
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero] at h1
    rw [← add_sum_erase _ _ (mem_univ i)] at h1
    have h2 : ∑ j ∈ univ.erase i, ν j * f n j ≤ 0 :=
      sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hν.2 j).le (hn n j)
    refine le_trans ?_ (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_of_nonpos (hn n i), le_div_iff₀ hc]
    linarith [hC n, mul_le_mul_of_nonpos_right (hi i) (hn n i)]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨g, -, φ, hφ, hg⟩ := (isCompact_closedBall (0 : Field m) R).tendsto_subseq'
    (hns.eventually hev).frequently
  refine ⟨φ, ?_⟩
  have ht := hns.comp hφ.tendsto_atTop
  have hdiff : Tendsto (fun j => P (ns (φ j)) (f (ns (φ j))) - P (ns (φ j)) g) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hg)
    rw [Real.norm_eq_abs]
    exact hlip _ _ _
  have hv : Tendsto (fun j => P (ns (φ j)) (f (ns (φ j))) + ∑ i, ν i * f (ns (φ j)) i)
      atTop (𝓝 (valF V μ ν q g)) := by
    refine Tendsto.add ?_ (tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hg i).const_mul _)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hdiff.add ((hlim g).comp ht)
  have he : gnu V μ ν q = valF V μ ν q g := by
    refine le_antisymm (gnu_le fun g' => ?_) (le_gnu hV hU hν.1 hq _)
    exact le_of_tendsto_of_tendsto (((hlim g').comp ht).add_const _) hv
      (Eventually.of_forall fun j => hmax _ g')
  rw [he]
  exact hv

/-- A finite-depth sufficient condition using only pointwise convergence
at fixed fields. It makes no regularity assumption on the limiting optimiser. -/
theorem of_pointwise (hV : FinSet V μ) (hU : UnitV V)
    (h : ∀ {r : ℕ} {a b : Grid k}, PDT r a → PDT r b → ∀ {ν}, IntType ν →
      ∃ A : ℕ → Approx ν, (∀ n, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ f, SecondTest (A n).P t f) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (∀ n g g', |(A n).P t g - (A n).P t g'| ≤ ‖g-g'‖) ∧
          (∃ C : ℝ, ∀ n, ∃ f, (∀ i, f i ≤ 0) ∧ (A n).P t f ≤ C ∧
            (A n).value t = (A n).P t f + ∑ i, ν i * f i) ∧
          ∀ g, Tendsto (fun n => (A n).P t g) atTop (𝓝 (psiStep V μ g r (line a b t)))) :
    HypCtype V μ := by
  apply of_approximations hV hU
  intro r a b ha hb ν hν
  obtain ⟨A,hA,hlim⟩ := h ha hb hν
  refine ⟨A,hA,fun t ht => ?_⟩
  obtain ⟨hlip,⟨C,hC⟩,hP⟩ := hlim t ht
  choose f hn hbnd he using hC
  have hm : MonoT r (line a b t) := (ha.segment hb ht.1 ht.2).mono
  have hmax (n : ℕ) (g : Field m) := (A n).upper t ht g
  simp_rw [he] at hmax ⊢
  apply field_limit hV hU hν (stp_QP hm) (fun n => (A n).P t) f hmax hn ⟨C,hbnd⟩ hlip
  intro g
  rw [psiF_stp hV hU g hm]
  exact hP g

end GaussianComparison.Cascade.FixedLaw
