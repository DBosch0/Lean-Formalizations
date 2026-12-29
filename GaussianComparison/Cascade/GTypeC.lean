/-
Paper V, `lem:gtype` (c): the supremum in `g_ν(q)` is attained at a field `f*`, unique up to a constant; `g_ν` has the
directional derivative `∫₀¹⟨q' − q, ∂ψ_{f*}(q)⟩`; and `∂g_ν(q)` is continuous in `(ν,q)`, even in `L¹`.

* Existence and compactness: with `max f = 0`, `ψ_f(q) + ν·f ≤ C + ‖q‖_{L¹} − (min ν)|min f|` (`val_coer`).
* Uniqueness: `psiF_strict` and `lem_gtype_b`.
* Continuity of the gradient (`grad_cont`): `∂ψ_f(q)` is the only path with the first-order expansion `IsGrad`, whose error is
  quadratic with a uniform constant. The expansion passes to the limit in `(f,q)`, and Helly's theorem gives compactness. No
  continuity of the level averages in `f` is needed.
* Danskin: the lower bound uses `f*`, the upper bound the maximisers at `q + θ(q'−q)`, which converge to `f*`.
-/
import GaussianComparison.Cascade.GTypeStrict
import GaussianComparison.Cascade.TypeAllC

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}

/-! ### Dependence on the field -/

section Field

variable (hV : FinSet V μ) (hU : UnitV V) {q : ℝ → KM k} (hq : q ∈ QP k)
include hV hU hq

/-- `ψ_f` is `1`-Lipschitz in `f` for the sup norm. -/
lemma psiF_lip_f (f f' : Fin m → ℝ) : |psiF V μ f q - psiF V μ f' q| ≤ ‖f - f'‖ := by
  have one : ∀ f f' : Fin m → ℝ, psiF V μ f q - psiF V μ f' q ≤ ‖f - f'‖ := fun f f' => by
    have h1 := (psiF_bracket hV hU hq f (f' - f) (c := ‖f - f'‖) fun x => by
      rw [Pi.sub_apply, abs_sub_comm]; exact abs_comp_le f f' x).1
    have h2 := (psiF_bracket hV hU hq f' (f - f') (c := ‖f - f'‖) fun x => abs_comp_le f f' x).1
    rw [add_sub_cancel] at h2
    have hν := nuStar_mem hV hU hq f'
    have h3 : -‖f - f'‖ ≤ ∑ x, (f - f') x * nuStar V μ f' q x := by
      have : ∑ x, -‖f - f'‖ * nuStar V μ f' q x = -‖f - f'‖ := by rw [← Finset.mul_sum, hν.2, mul_one]
      rw [← this]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (abs_le.1 (abs_comp_le f f' x)).1 (hν.1 x)
    linarith
  have h1 := one f f'
  have h2 := one f' f
  rw [norm_sub_rev] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- `ψ_{f+c} = ψ_f − c`. -/
lemma psiF_add_const (f : Fin m → ℝ) (c : ℝ) : psiF V μ (fun x => f x + c) q = psiF V μ f q - c := by
  have hν := nuStar_mem hV hU hq f
  have hν' := nuStar_mem hV hU hq fun x => f x + c
  have h1 := (psiF_bracket hV hU hq f (fun _ => c) (c := |c|) fun _ => le_rfl).1
  have h2 := (psiF_bracket hV hU hq (fun x => f x + c) (fun _ => -c) (c := |c|) fun _ => by rw [abs_neg]).1
  have e1 : (f + fun _ => c) = fun x => f x + c := rfl
  have e2 : ((fun x => f x + c) + fun _ => -c) = f := by funext x; simp
  rw [← Finset.mul_sum, hν.2, mul_one, e1] at h1
  rw [← Finset.mul_sum, hν'.2, mul_one, e2] at h2
  linarith

/-- **Coercivity.** If `f ≤ 0` with equality at some point, `ψ_f(q) ≤ C + ‖q‖_{L¹}`. -/
lemma psiF_le_of_max (f : Fin m → ℝ) {x₀ : Fin m} (h0 : f x₀ = 0) : psiF V μ f q ≤ ∑ x, -log (μ x) + L1d q 0 := by
  have h1 := (lem_functionals_a_psi hV hU f).2.2 q hq 0 zero_mem_QP
  rw [psiF_zero hV hU] at h1
  have h2 : log (μ x₀) ≤ log (∑ x, μ x * exp (f x)) := by
    refine Real.log_le_log (hV.pos x₀) ?_
    have := Finset.single_le_sum (f := fun x => μ x * exp (f x)) (fun x _ => (mul_pos (hV.pos x) (exp_pos _)).le) (mem_univ x₀)
    simpa [h0] using this
  have h3 : -log (μ x₀) ≤ ∑ x, -log (μ x) := Finset.single_le_sum (f := fun x => -log (μ x)) (fun x _ => by
    have : μ x ≤ 1 := by
      rw [← hV.sum]; exact Finset.single_le_sum (f := μ) (fun y _ => (hV.pos y).le) (mem_univ x)
    have := Real.log_nonpos (hV.pos x).le this
    linarith) (mem_univ x₀)
  have := (abs_le.1 h1).2
  linarith

lemma psiF_zero_ge : -L1d q 0 ≤ psiF V μ (fun _ => 0) q := by
  have h1 := (lem_functionals_a_psi hV hU fun _ => 0).2.2 q hq 0 zero_mem_QP
  rw [psiF_zero hV hU] at h1
  simp only [exp_zero, mul_one, hV.sum, Real.log_one, neg_zero, sub_zero] at h1
  exact (abs_le.1 h1).1

end Field

/-! ### Maximisers -/

/-- The value `ψ_f(q) + ν·f`. -/
def valF (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) (q : ℝ → KM k) (f : Fin m → ℝ) : ℝ := psiF V μ f q + ∑ x, ν x * f x

/-- `f` normalised to have maximum `0`. -/
def nrm (f : Fin m → ℝ) : Fin m → ℝ := fun x => f x + -(⨆ y, f y)

lemma nrm_le [Nonempty (Fin m)] (f : Fin m → ℝ) (x : Fin m) : nrm f x ≤ 0 := by
  have := le_ciSup (Set.finite_range f).bddAbove x
  simp only [nrm]; linarith

lemma nrm_max [Nonempty (Fin m)] (f : Fin m → ℝ) : ∃ x, nrm f x = 0 := by
  obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := f)
  exact ⟨x, by simp only [nrm]; linarith⟩

/-- The bound for normalised maximisers. -/
def Kf (μ : Fin m → ℝ) (c M : ℝ) : ℝ := (∑ x, -log (μ x) + 2 * M) / c

section Max

variable (hV : FinSet V μ) (hU : UnitV V)
include hV hU

lemma valF_nrm {q : ℝ → KM k} (hq : q ∈ QP k) {ν : Fin m → ℝ} (hν : ∑ x, ν x = 1) (f : Fin m → ℝ) :
    valF V μ ν q (nrm f) = valF V μ ν q f := by
  unfold valF nrm
  rw [psiF_add_const hV hU hq]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hν]; ring

/-- A normalised field whose value is at least the value at `0` is bounded. -/
lemma nrm_bdd {q : ℝ → KM k} (hq : q ∈ QP k) {ν : Fin m → ℝ} {c M : ℝ} (hc : 0 < c) (hν : ∀ x, c ≤ ν x)
    (hM : L1d q 0 ≤ M) {f : Fin m → ℝ} (hf : ∀ x, f x ≤ 0) {x₀ : Fin m} (h0 : f x₀ = 0)
    (hv : valF V μ ν q (fun _ => 0) ≤ valF V μ ν q f) (x : Fin m) : |f x| ≤ Kf μ c M := by
  have h1 := psiF_le_of_max hV hU hq f h0
  have h2 := psiF_zero_ge hV hU hq
  have h3 : ∑ y, ν y * f y ≤ c * f x := by
    calc ∑ y, ν y * f y ≤ ν x * f x := by
          rw [← Finset.add_sum_erase _ _ (mem_univ x)]
          have : ∑ y ∈ univ.erase x, ν y * f y ≤ 0 := Finset.sum_nonpos fun y _ =>
            mul_nonpos_of_nonneg_of_nonpos (hc.le.trans (hν y)) (hf y)
          linarith
      _ ≤ c * f x := mul_le_mul_of_nonpos_right (hν x) (hf x)
  simp only [valF, mul_zero, Finset.sum_const_zero, add_zero] at hv
  rw [abs_of_nonpos (hf x), Kf, le_div_iff₀ hc]
  nlinarith

lemma isFstar_iff {q : ℝ → KM k} {ν : Fin m → ℝ} {f : Fin m → ℝ} : IsFstar V μ ν q f ↔ ∀ f', valF V μ ν q f' ≤ valF V μ ν q f :=
  ⟨fun h f' => h (Set.mem_univ f'), fun h f' _ => h f'⟩

lemma gnu_eq_val {q : ℝ → KM k} (hq : q ∈ QP k) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {f : Fin m → ℝ}
    (hf : IsFstar V μ ν q f) : gnu V μ ν q = valF V μ ν q f :=
  le_antisymm (gnu_le fun f' => (isFstar_iff hV hU).1 hf f') (le_gnu hV hU hν hq f)

lemma continuous_valF {q : ℝ → KM k} (hq : q ∈ QP k) (ν : Fin m → ℝ) : Continuous (valF V μ ν q) := by
  have h1 : Continuous fun f => psiF V μ f q := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f f' => ?_)
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact psiF_lip_f hV hU hq f f'
  exact h1.add (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))

/-- The supremum is attained. -/
lemma exists_Fstar {q : ℝ → KM k} (hq : q ∈ QP k) {ν : Fin m → ℝ} (hν : IntType ν) : ∃ f, IsFstar V μ ν q f := by
  have : Nonempty (Fin m) := ⟨⟨0, hV.ne⟩⟩
  obtain ⟨x₁, hx₁⟩ := Finite.exists_min ν
  have hc := hν.2 x₁
  set K := max 0 (Kf μ (ν x₁) (L1d q 0))
  have hcpt : IsCompact (Metric.closedBall (0 : Fin m → ℝ) K) := isCompact_closedBall _ _
  obtain ⟨f, hf, hmax⟩ := hcpt.exists_isMaxOn ⟨0, Metric.mem_closedBall_self (le_max_left _ _)⟩ (continuous_valF hV hU hq ν).continuousOn
  refine ⟨f, (isFstar_iff hV hU).2 fun f' => ?_⟩
  have h0 : valF V μ ν q (fun _ => 0) ≤ valF V μ ν q f := hmax (Metric.mem_closedBall_self (le_max_left _ _))
  by_cases h : valF V μ ν q (fun _ => 0) ≤ valF V μ ν q f'
  · rw [← valF_nrm hV hU hq hν.1.2 f'] at h ⊢
    obtain ⟨x₀, hx₀⟩ := nrm_max f'
    refine hmax (Metric.mem_closedBall.2 ?_)
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2 fun x =>
      (nrm_bdd hV hU hq hc hx₁ le_rfl (nrm_le f') hx₀ h x).trans (le_max_right _ _)
  · exact (not_le.1 h).le.trans h0

/-- The maximiser is unique up to a constant. -/
lemma Fstar_unique {q : ℝ → KM k} (hq : q ∈ QP k) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {f f' : Fin m → ℝ}
    (hf : IsFstar V μ ν q f) (hf' : IsFstar V μ ν q f') : ∃ c, ∀ x, f' x = f x + c := by
  by_contra hcon
  have : Nonempty (Fin m) := ⟨⟨0, hV.ne⟩⟩
  set x₀ : Fin m := ⟨0, hV.ne⟩
  obtain ⟨x, hx⟩ : ∃ x, (f' - f) x ≠ (f' - f) x₀ := by
    by_contra h
    push Not at h
    exact hcon ⟨(f' - f) x₀, fun x => by have := h x; simp only [Pi.sub_apply] at this ⊢; linarith⟩
  have h1 := psiF_strict hV hU hq f (f' - f) hx
  rw [add_sub_cancel] at h1
  have h2 := gnu_eq_val hV hU hq hν hf
  have h3 : ν = nuStar V μ f q := (((lem_gtype_b hV hU f hq).2 ν hν).2).1 (by rw [h2, valF]; ring)
  have h4 := (isFstar_iff hV hU).1 hf' f
  rw [← h3] at h1
  simp only [valF] at h4
  have e : ∑ x, (f' - f) x * ν x = ∑ x, ν x * f' x - ∑ x, ν x * f x := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by simp only [Pi.sub_apply]; ring
  linarith

lemma nrm_unique {q : ℝ → KM k} (hq : q ∈ QP k) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) {f f' : Fin m → ℝ}
    (hf : IsFstar V μ ν q f) (hf' : IsFstar V μ ν q f') : nrm f' = nrm f := by
  obtain ⟨c, hc⟩ := Fstar_unique hV hU hq hν hf hf'
  have : Nonempty (Fin m) := ⟨⟨0, hV.ne⟩⟩
  have e : f' = fun x => f x + c := funext hc
  have h : (⨆ y, f' y) = (⨆ y, f y) + c := by rw [e]; exact (ciSup_add (Set.finite_range f).bddAbove c).symm
  funext x
  simp only [nrm]; rw [h, hc x]; ring

/-- **Normalised maximisers depend continuously on `(ν,q)`.** -/
lemma nrm_tendsto {q : ℝ → KM k} (hq : q ∈ QP k) {ν : Fin m → ℝ} (hν : IntType ν) {νs : ℕ → Fin m → ℝ} {qs : ℕ → ℝ → KM k}
    (hνs : ∀ j, νs j ∈ stdSimplex ℝ (Fin m)) (hqs : ∀ j, qs j ∈ QP k) (h1 : Tendsto νs atTop (𝓝 ν))
    (h2 : Tendsto (fun j => L1d (qs j) q) atTop (𝓝 0)) {fs : ℕ → Fin m → ℝ} (hfs : ∀ᶠ j in atTop, IsFstar V μ (νs j) (qs j) (fs j))
    {f : Fin m → ℝ} (hf : IsFstar V μ ν q f) : Tendsto (fun j => nrm (fs j)) atTop (𝓝 (nrm f)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hV.ne⟩⟩
  obtain ⟨x₁, hx₁⟩ := Finite.exists_min ν
  have hc := hν.2 x₁
  obtain ⟨T, hT⟩ := QP.wpath hq
  obtain ⟨T0, hT0⟩ := QP.wpath (zero_mem_QP (k := k))
  set M := L1d q 0 + 1
  -- eventually bounded
  have hev : ∀ᶠ j in atTop, nrm (fs j) ∈ Metric.closedBall (0 : Fin m → ℝ) (max 0 (Kf μ (ν x₁ / 2) M)) := by
    have e1 : ∀ᶠ j in atTop, ∀ x, ν x₁ / 2 ≤ νs j x := eventually_all.2 fun x => by
      have := (tendsto_pi_nhds.1 h1 x).eventually (lt_mem_nhds (show ν x₁ / 2 < ν x by linarith [hx₁ x]))
      exact this.mono fun j hj => hj.le
    have e2 := h2.eventually (gt_mem_nhds one_pos)
    filter_upwards [e1, e2, hfs] with j hj1 hj2 hj3
    obtain ⟨Tj, hTj⟩ := QP.wpath (hqs j)
    have hM : L1d (qs j) 0 ≤ M := (hTj.L1d_tri hT hT0).trans (by linarith)
    obtain ⟨x₀, hx₀⟩ := nrm_max (fs j)
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2 fun x => ?_
    refine (nrm_bdd hV hU (hqs j) (half_pos hc) hj1 hM (nrm_le (fs j)) hx₀ ?_ x).trans (le_max_right _ _)
    rw [valF_nrm hV hU (hqs j) (hνs j).2]
    exact (isFstar_iff hV hU).1 hj3 _
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨g, -, φ, hφ, hg⟩ := (isCompact_closedBall (0 : Fin m → ℝ) (max 0 (Kf μ (ν x₁ / 2) M))).tendsto_subseq'
    (hns.eventually hev).frequently
  refine ⟨φ, ?_⟩
  have hns' := hns.comp hφ.tendsto_atTop
  -- the limit is a normalised maximiser
  have hval : Tendsto (fun j => valF V μ (νs (ns (φ j))) (qs (ns (φ j))) (nrm (fs (ns (φ j))))) atTop (𝓝 (valF V μ ν q g)) := by
    refine Tendsto.add ?_ (tendsto_finsetSum _ fun x _ => ((tendsto_pi_nhds.1 (h1.comp hns')) x).mul (tendsto_pi_nhds.1 hg x))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ j, ‖psiF V μ (nrm (fs (ns (φ j)))) (qs (ns (φ j))) - psiF V μ g q‖ ≤
        L1d (qs (ns (φ j))) q + ‖nrm (fs (ns (φ j))) - g‖ := fun j => by
      have a1 := (lem_functionals_a_psi hV hU (nrm (fs (ns (φ j))))).2.2 _ (hqs (ns (φ j))) q hq
      have a2 := psiF_lip_f hV hU hq (nrm (fs (ns (φ j)))) g
      rw [Real.norm_eq_abs]
      exact (abs_sub_le _ (psiF V μ (nrm (fs (ns (φ j)))) q) _).trans (add_le_add a1 a2)
    refine squeeze_zero (fun j => norm_nonneg _) hb ?_
    simpa using (h2.comp hns').add (tendsto_iff_norm_sub_tendsto_zero.1 hg)
  have hgn := (lem_gtype_a hV hU).2 _ ν _ q (fun j => hνs (ns (φ j))) (fun j => hqs (ns (φ j))) hq (h1.comp hns') (h2.comp hns')
  have hev2 : ∀ᶠ j in atTop, gnu V μ (νs (ns (φ j))) (qs (ns (φ j))) = valF V μ (νs (ns (φ j))) (qs (ns (φ j))) (nrm (fs (ns (φ j)))) := by
    filter_upwards [hns'.eventually hfs] with j hj
    rw [valF_nrm hV hU (hqs _) (hνs _).2]; exact gnu_eq_val hV hU (hqs _) (hνs _) hj
  have hgm : IsFstar V μ ν q g := by
    have h3 := tendsto_nhds_unique (hgn.congr' hev2) hval
    exact (isFstar_iff hV hU).2 fun f' => by rw [← h3]; exact le_gnu hV hU hν.1 hq f'
  have hgmax : nrm g = g := by
    have : (⨆ y, g y) = 0 := by
      have hc1 : Continuous fun f : Fin m → ℝ => ⨆ y, f y := by
        have : (fun f : Fin m → ℝ => ⨆ y, f y) = fun f => univ.sup' univ_nonempty f := funext fun f => by
          rw [Finset.sup'_univ_eq_ciSup]
        rw [this]
        exact Continuous.finset_sup'_apply _ fun y _ => continuous_apply y
      have h4 := (hc1.tendsto g).comp hg
      have h5 : ∀ j, (⨆ y, nrm (fs (ns (φ j))) y) = 0 := fun j => by
        obtain ⟨x₀, hx₀⟩ := nrm_max (fs (ns (φ j)))
        exact le_antisymm (ciSup_le (nrm_le _)) (hx₀ ▸ le_ciSup (Set.finite_range _).bddAbove x₀)
      exact tendsto_nhds_unique h4 (by simp only [Function.comp_def, h5]; exact tendsto_const_nhds)
    funext x; simp [nrm, this]
  rw [nrm_unique hV hU hq hν.1 hgm hf, hgmax]
  exact hg

end Max

/-! ### The gradient is determined by its expansion, and is continuous -/

lemma QP_add' {q q' : ℝ → KM k} (hq : q ∈ QP k) (hq' : q' ∈ QP k) : q + q' ∈ QP k := by
  refine ⟨fun s hs => (hq.1 s hs).add (hq'.1 s hs), fun s hs t ht hst => ?_, fun s hs => (hq.2.2.1 s hs).add (hq'.2.2.1 s hs), ?_⟩
  · have := (hq.2.1 s hs t ht hst).add (hq'.2.1 s hs t ht hst)
    have e : (q + q') t - (q + q') s = q t - q s + (q' t - q' s) := by simp only [Pi.add_apply]; abel
    rw [e]; exact this
  · obtain ⟨M, hM⟩ := hq.2.2.2
    obtain ⟨M', hM'⟩ := hq'.2.2.2
    refine ⟨M + M', fun s hs => ?_⟩
    have e : (M + M') • (1 : KM k) - (q + q') s = M • (1 : KM k) - q s + (M' • (1 : KM k) - q' s) := by
      simp only [Pi.add_apply, add_smul]; abel
    rw [e]; exact (hM s hs).add (hM' s hs)

/-- Two paths with the same pairings against `𝒬` agree in `L¹`. -/
lemma L1d_zero_of_ip {D D' : ℝ → KM k} (hD : D ∈ QP k) (hD' : D' ∈ QP k) (h : ∀ Δ ∈ QP k, ipP Δ D = ipP Δ D') : L1d D D' = 0 := by
  obtain ⟨T, hT⟩ := QP.wpath hD
  obtain ⟨T', hT'⟩ := QP.wpath hD'
  have i1 := QP_frob_ii hD hD
  have i2 := QP_frob_ii hD hD'
  have i3 := QP_frob_ii hD' hD
  have i4 := QP_frob_ii hD' hD'
  have e : ∀ s, nF (D s - D' s) ^ 2 = frob (D s) (D s) - frob (D s) (D' s) - (frob (D' s) (D s) - frob (D' s) (D' s)) := fun s => by
    rw [nF_sq']
    simp only [frob, Matrix.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsq : ∫ s in (0 : ℝ)..1, nF (D s - D' s) ^ 2 = 0 := by
    simp_rw [e]
    rw [intervalIntegral.integral_sub (i1.sub i2) (i3.sub i4), intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_sub i3 i4]
    have a := h D hD
    have b := h D' hD'
    unfold ipP at a b
    rw [a, b]; ring
  have hsqi : IntervalIntegrable (fun s => nF (D s - D' s) ^ 2) volume 0 1 := by
    simp_rw [e]; exact (i1.sub i2).sub (i3.sub i4)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (L1d_nn _ _)
  rw [zero_add]
  have hb : L1d D D' ≤ ∫ s in (0 : ℝ)..1, (ε + ε⁻¹ * nF (D s - D' s) ^ 2) := by
    refine integral_le_of_Ioo (fun s => nF_nn _) (intervalIntegrable_const.add (hsqi.const_mul _)) fun s _ => ?_
    have h1 : 0 ≤ ε⁻¹ * (nF (D s - D' s) - ε) ^ 2 := by positivity
    have h2 : ε⁻¹ * (nF (D s - D' s) - ε) ^ 2 = ε⁻¹ * nF (D s - D' s) ^ 2 - 2 * nF (D s - D' s) + ε := by field_simp; ring
    have := nF_nn (D s - D' s)
    linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const (hsqi.const_mul _), intervalIntegral.integral_const_mul, hsq] at hb
  simpa using hb

/-- A path that is a first-order term with quadratic error is unique. -/
lemma slope_unique {x y F : ℝ} {G : ℝ → ℝ} {C C' : ℝ} (hx : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |G θ - F - θ * x| ≤ C * θ ^ 2)
    (hy : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |G θ - F - θ * y| ≤ C' * θ ^ 2) : x = y := by
  have hθ : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, |x - y| ≤ (C + C') * θ := fun θ hθ => by
    have h1 := hx θ ⟨hθ.1.le, hθ.2⟩
    have h2 := hy θ ⟨hθ.1.le, hθ.2⟩
    have h3 : θ * |x - y| ≤ θ * ((C + C') * θ) := by
      have e : θ * (x - y) = (G θ - F - θ * y) - (G θ - F - θ * x) := by ring
      calc θ * |x - y| = |θ * (x - y)| := by rw [abs_mul, abs_of_pos hθ.1]
        _ ≤ C' * θ ^ 2 + C * θ ^ 2 := by rw [e]; exact (abs_sub _ _).trans (add_le_add h2 h1)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hθ.1
  have hlim : Tendsto (fun θ : ℝ => (C + C') * θ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun θ : ℝ => (C + C') * θ) (𝓝 0) (𝓝 ((C + C') * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0 : |x - y| ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with θ h using hθ θ h)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

section Grad

variable (hV : FinSet V μ) (hU : UnitV V)
include hV hU

/-- The expansion of `ψ_f` at `q` in a direction `Δ ∈ 𝒬`. -/
lemma psiF_expand_add (f : Fin m → ℝ) {q Δ : ℝ → KM k} (hq : q ∈ QP k) (hΔ : Δ ∈ QP k) {B : ℝ}
    (hB : ∀ s ∈ Set.Ico (0 : ℝ) 1, nF (Δ s) ≤ B) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    |psiF V μ f (q + θ • Δ) - psiF V μ f q - θ * ipP Δ (dpsiF V μ f q)| ≤ cD k * B ^ 2 * θ ^ 2 := by
  have e : q + Δ - q = Δ := add_sub_cancel_left q Δ
  have := psiF_expand hV hU f hq (QP_add' hq hΔ) (isDPsi_dpsiF hV hU f hq) (B := B) (fun s hs => by
    have : (q + Δ) s - q s = Δ s := by simp
    rw [this]; exact hB s hs) hθ
  rwa [e] at this

lemma dpsiF_QP (f : Fin m → ℝ) {q : ℝ → KM k} (hq : q ∈ QP k) : dpsiF V μ f q ∈ QP k := (isDPsi_dpsiF hV hU f hq).1.1

lemma dpsiF_wpath (f : Fin m → ℝ) {q : ℝ → KM k} (hq : q ∈ QP k) : WPath (dpsiF V μ f q) k := by
  have h := (isDPsi_dpsiF hV hU f hq).1
  refine ⟨h.1.1, h.1.2.1, fun s hs => ?_⟩
  have := trK_nonneg (h.2 s hs)
  rw [trK_sub] at this
  have e : trK (1 : KM k) = k := by simp [trK, Matrix.one_apply_eq]
  linarith

/-- **Continuity of `∂ψ_f(q)` in `(f,q)`, in `L¹`.** -/
theorem grad_cont {f : Fin m → ℝ} {q : ℝ → KM k} (hq : q ∈ QP k) {fs : ℕ → Fin m → ℝ} {qs : ℕ → ℝ → KM k}
    (hqs : ∀ j, qs j ∈ QP k) (h1 : Tendsto fs atTop (𝓝 f)) (h2 : Tendsto (fun j => L1d (qs j) q) atTop (𝓝 0)) :
    Tendsto (fun j => L1d (dpsiF V μ (fs j) (qs j)) (dpsiF V μ f q)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hW := fun j => dpsiF_wpath hV hU (fs (ns j)) (hqs (ns j))
  have hWD := dpsiF_wpath hV hU f hq
  obtain ⟨φ, hφ, D, hD, hDW, hlim, -⟩ := helly_QP hW
  have hns' := hns.comp hφ.tendsto_atTop
  refine ⟨φ, ?_⟩
  have hz : L1d D (dpsiF V μ f q) = 0 := by
    refine L1d_zero_of_ip hD (dpsiF_QP hV hU f hq) fun Δ hΔ => ?_
    obtain ⟨TΔ, hTΔ⟩ := QP.wpath hΔ
    have hB : ∀ s ∈ Set.Ico (0 : ℝ) 1, nF (Δ s) ≤ k * TΔ := fun s hs =>
      (nF_le_tr (hTΔ.psd s hs)).trans (mul_le_mul_of_nonneg_left (hTΔ.tr s hs) (Nat.cast_nonneg _))
    refine slope_unique (F := psiF V μ f q) (G := fun θ => psiF V μ f (q + θ • Δ)) (C := cD k * (k * TΔ) ^ 2)
      (fun θ hθ => ?_) fun θ hθ => psiF_expand_add hV hU f hq hΔ hB hθ
    -- convergence of `ψ`
    have hc : ∀ {p : ℝ → KM k} {ps : ℕ → ℝ → KM k}, p ∈ QP k → (∀ j, ps j ∈ QP k) →
        (∀ j, L1d (ps j) p = L1d (qs (ns (φ j))) q) →
        Tendsto (fun j => psiF V μ (fs (ns (φ j))) (ps j)) atTop (𝓝 (psiF V μ f p)) := fun {p ps} hp hps he => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun j => L1d (qs (ns (φ j))) q + ‖fs (ns (φ j)) - f‖) (fun j => norm_nonneg _) (fun j => ?_) ?_
      · have a1 := (lem_functionals_a_psi hV hU (fs (ns (φ j)))).2.2 _ (hps j) p hp
        have a2 := psiF_lip_f hV hU hp (fs (ns (φ j))) f
        rw [he] at a1
        exact (abs_sub_le _ (psiF V μ (fs (ns (φ j))) p) _).trans (add_le_add a1 a2)
      · simpa using (h2.comp hns').add (tendsto_iff_norm_sub_tendsto_zero.1 (h1.comp hns'))
    have hθΔ : θ • Δ ∈ QP k := by
      have := QP_lin (zero_mem_QP (k := k)) hΔ hθ
      simpa using this
    have t1 := hc (QP_add' hq hθΔ) (fun j => QP_add' (hqs (ns (φ j))) hθΔ) fun j => by
      unfold L1d
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp
    have t2 := hc hq (fun j => hqs (ns (φ j))) fun j => rfl
    have t3 : Tendsto (fun j => ipP Δ (dpsiF V μ (fs (ns (φ j))) (qs (ns (φ j))))) atTop (𝓝 (ipP Δ D)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun j => k * TΔ * L1d (dpsiF V μ (fs (ns (φ j))) (qs (ns (φ j)))) D) (fun j => norm_nonneg _)
        (fun j => ?_) (by simpa using hlim.const_mul (k * TΔ))
      have := ipP_sub_le hTΔ hTΔ (hW (φ j)) hDW
      have e : L1d Δ Δ = 0 := by simp [L1d, nF, frob]
      rw [e, mul_zero, zero_add] at this
      exact this
    refine le_of_tendsto ((t1.sub t2).sub (t3.const_mul θ)).abs (Eventually.of_forall fun j => ?_)
    exact psiF_expand_add hV hU (fs (ns (φ j))) (hqs (ns (φ j))) hΔ hB hθ
  refine squeeze_zero (fun j => L1d_nn _ _) (fun j => ?_) hlim
  have := (hW (φ j)).L1d_tri hDW hWD
  rw [hz, add_zero] at this
  exact this

lemma dpsiF_nrm (f : Fin m → ℝ) {q : ℝ → KM k} (hq : q ∈ QP k) : L1d (dpsiF V μ (nrm f) q) (dpsiF V μ f q) = 0 := by
  refine L1d_zero_of_ip (dpsiF_QP hV hU _ hq) (dpsiF_QP hV hU _ hq) fun Δ hΔ => ?_
  obtain ⟨TΔ, hTΔ⟩ := QP.wpath hΔ
  have hB : ∀ s ∈ Set.Ico (0 : ℝ) 1, nF (Δ s) ≤ k * TΔ := fun s hs =>
    (nF_le_tr (hTΔ.psd s hs)).trans (mul_le_mul_of_nonneg_left (hTΔ.tr s hs) (Nat.cast_nonneg _))
  refine slope_unique (F := psiF V μ f q) (G := fun θ => psiF V μ f (q + θ • Δ)) (C := cD k * (k * TΔ) ^ 2)
    (fun θ hθ => ?_) fun θ hθ => psiF_expand_add hV hU f hq hΔ hB hθ
  have hθΔ : θ • Δ ∈ QP k := by
    have := QP_lin (zero_mem_QP (k := k)) hΔ hθ
    simpa using this
  have h := psiF_expand_add hV hU (nrm f) hq hΔ hB hθ
  unfold nrm at h ⊢
  rw [psiF_add_const hV hU hq, psiF_add_const hV hU (QP_add' hq hθΔ)] at h
  convert h using 2; ring

lemma dgnu_isFstar {q : ℝ → KM k} (hq : q ∈ QP k) {ν : Fin m → ℝ} (hν : IntType ν) :
    IsFstar V μ ν q (Classical.epsilon (IsFstar V μ ν q)) := Classical.epsilon_spec (exists_Fstar hV hU hq hν)

/-- Gradients at maximisers converge in `L¹`. -/
theorem grad_max_tendsto {q : ℝ → KM k} (hq : q ∈ QP k) {ν : Fin m → ℝ} (hν : IntType ν) {νs : ℕ → Fin m → ℝ} {qs : ℕ → ℝ → KM k}
    (hνs : ∀ j, νs j ∈ stdSimplex ℝ (Fin m)) (hqs : ∀ j, qs j ∈ QP k) (h1 : Tendsto νs atTop (𝓝 ν))
    (h2 : Tendsto (fun j => L1d (qs j) q) atTop (𝓝 0)) {fs : ℕ → Fin m → ℝ} (hfs : ∀ᶠ j in atTop, IsFstar V μ (νs j) (qs j) (fs j))
    {ps : ℕ → ℝ → KM k} (hps : ∀ j, ps j ∈ QP k) (h3 : Tendsto (fun j => L1d (ps j) q) atTop (𝓝 0)) :
    Tendsto (fun j => L1d (dpsiF V μ (fs j) (ps j)) (dgnu V μ ν q)) atTop (𝓝 0) := by
  have hF := dgnu_isFstar hV hU hq hν
  have h := grad_cont hV hU hq hps (nrm_tendsto hV hU hq hν hνs hqs h1 h2 hfs hF) h3
  refine squeeze_zero (fun j => L1d_nn _ _) (fun j => ?_) h
  have w1 := dpsiF_wpath hV hU (fs j) (hps j)
  have w2 := dpsiF_wpath hV hU (nrm (fs j)) (hps j)
  have w3 := dpsiF_wpath hV hU (nrm (Classical.epsilon (IsFstar V μ ν q))) hq
  have w4 := dpsiF_wpath hV hU (Classical.epsilon (IsFstar V μ ν q)) hq
  have t1 := w1.L1d_tri w2 w4
  have t2 := w2.L1d_tri w3 w4
  have e1 : L1d (dpsiF V μ (fs j) (ps j)) (dpsiF V μ (nrm (fs j)) (ps j)) = 0 := by
    rw [← dpsiF_nrm hV hU (fs j) (hps j)]
    unfold L1d; exact intervalIntegral.integral_congr fun s _ => nF_sub_comm _ _
  rw [dpsiF_nrm hV hU _ hq] at t2
  unfold dgnu
  linarith

/-- **`lem:gtype` (c), continuity in `L¹`**: `∂g_{ν_j}(q_j) → ∂g_ν(q)` in `L¹`; no bound on `q_j` is needed. -/
theorem dgnu_tendsto_L1 {q : ℝ → KM k} (hq : q ∈ QP k) {ν : Fin m → ℝ} (hν : IntType ν) {νs : ℕ → Fin m → ℝ} {qs : ℕ → ℝ → KM k}
    (hνs : ∀ j, νs j ∈ stdSimplex ℝ (Fin m)) (hqs : ∀ j, qs j ∈ QP k) (h1 : Tendsto νs atTop (𝓝 ν))
    (h2 : Tendsto (fun j => L1d (qs j) q) atTop (𝓝 0)) :
    Tendsto (fun j => L1d (dgnu V μ (νs j) (qs j)) (dgnu V μ ν q)) atTop (𝓝 0) := by
  refine grad_max_tendsto hV hU hq hν hνs hqs h1 h2 (fs := fun j => Classical.epsilon (IsFstar V μ (νs j) (qs j))) ?_ hqs h2
  have e1 : ∀ᶠ j in atTop, ∀ x, 0 < νs j x := eventually_all.2 fun x =>
    (tendsto_pi_nhds.1 h1 x).eventually (lt_mem_nhds (hν.2 x))
  filter_upwards [e1] with j hj using dgnu_isFstar hV hU (hqs j) ⟨hνs j, hj⟩

/-- **Danskin.** -/
theorem gnu_hasDeriv {q q' : ℝ → KM k} (hq : q ∈ QP k) (hq' : q' ∈ QP k) {ν : Fin m → ℝ} (hν : IntType ν) :
    HasDerivWithinAt (fun θ : ℝ => gnu V μ ν (q + θ • (q' - q))) (ipP (q' - q) (dgnu V μ ν q)) (Set.Ici 0) 0 := by
  obtain ⟨B, hB⟩ := nF_diff_bdd hq hq'
  set C := cD k * B ^ 2
  have hF := dgnu_isFstar hV hU hq hν
  set F := Classical.epsilon (IsFstar V μ ν q)
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  refine tendsto_of_seq_tendsto fun θs hθs => ?_
  have hθ0 : Tendsto θs atTop (𝓝 0) := hθs.mono_right nhdsWithin_le_nhds
  have hev : ∀ᶠ j in atTop, θs j ∈ Set.Ioc (0 : ℝ) 1 := hθs.eventually (Ioc_mem_nhdsGT one_pos)
  -- clamp the sequence
  set ts : ℕ → ℝ := fun j => max 0 (min 1 (θs j))
  have hts : ∀ j, ts j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hteq : ∀ᶠ j in atTop, ts j = θs j := hev.mono fun j hj => by simp only [ts]; rw [min_eq_right hj.2, max_eq_right hj.1.le]
  have ht0 : Tendsto ts atTop (𝓝 0) := hθ0.congr' (hteq.mono fun j hj => hj.symm)
  have hqt := fun j => QP_lin hq hq' (hts j)
  have hL : Tendsto (fun j => L1d (q + ts j • (q' - q)) q) atTop (𝓝 0) := by
    have e : ∀ j, L1d (q + ts j • (q' - q)) q = ts j * L1d q' q := fun j => by
      unfold L1d
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [nF_smul' (hts j).1]
    simp_rw [e]; simpa using ht0.mul_const (L1d q' q)
  set fs : ℕ → Fin m → ℝ := fun j => Classical.epsilon (IsFstar V μ ν (q + ts j • (q' - q)))
  have hfs : ∀ j, IsFstar V μ ν (q + ts j • (q' - q)) (fs j) := fun j => dgnu_isFstar hV hU (hqt j) hν
  have hzero : Tendsto (fun _ : ℕ => L1d q q) atTop (𝓝 0) := by
    have : L1d q q = 0 := by simp [L1d, nF, frob]
    rw [this]; exact tendsto_const_nhds
  have hG := grad_max_tendsto hV hU hq hν (fun _ => hν.1) hqt tendsto_const_nhds hL (Eventually.of_forall hfs)
    (fun _ => hq) hzero
  have w := dpsiF_wpath hV hU F hq
  have hip : Tendsto (fun j => ipP (q' - q) (dpsiF V μ (fs j) q)) atTop (𝓝 (ipP (q' - q) (dgnu V μ ν q))) := by
    obtain ⟨T, hT⟩ := QP.wpath hq
    obtain ⟨T', hT'⟩ := QP.wpath hq'
    have hz : ∀ p : ℝ → KM k, L1d p p = 0 := fun p => by simp [L1d, nF, frob]
    have conv : ∀ {p : ℝ → KM k} {Tp : ℝ}, WPath p Tp → Tendsto (fun j => ipP p (dpsiF V μ (fs j) q)) atTop (𝓝 (ipP p (dgnu V μ ν q))) :=
      fun {p Tp} hp => by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (g := fun j => k * Tp * L1d (dpsiF V μ (fs j) q) (dgnu V μ ν q)) (fun j => norm_nonneg _)
          (fun j => ?_) (by simpa using hG.const_mul (k * Tp))
        have := ipP_sub_le hp hp (dpsiF_wpath hV hU (fs j) hq) w
        rwa [hz, mul_zero, zero_add] at this
    have split : ∀ {D : ℝ → KM k}, D ∈ QP k → ipP (q' - q) D = ipP q' D - ipP q D := fun {D} hD => by
      unfold ipP
      rw [← intervalIntegral.integral_sub (QP_frob_ii hq' hD) (QP_frob_ii hq hD)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [frob, Pi.sub_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib, sub_mul]
    simp_rw [split (dpsiF_QP hV hU (fs _) hq)]
    have e0 : ipP (q' - q) (dgnu V μ ν q) = _ := split (dpsiF_QP hV hU F hq)
    rw [e0]
    exact (conv hT').sub (conv hT)
  have g0 := gnu_eq_val hV hU hq hν.1 hF
  have lo : Tendsto (fun j => ipP (q' - q) (dgnu V μ ν q) - C * ts j) atTop (𝓝 (ipP (q' - q) (dgnu V μ ν q))) := by
    simpa using (tendsto_const_nhds (x := ipP (q' - q) (dgnu V μ ν q))).sub (ht0.const_mul C)
  have hi : Tendsto (fun j => ipP (q' - q) (dpsiF V μ (fs j) q) + C * ts j) atTop (𝓝 (ipP (q' - q) (dgnu V μ ν q))) := by
    simpa using hip.add (ht0.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [hteq, hev] with j hj hj'
    have h1 := le_gnu hV hU hν.1 (hqt j) F
    have h2 := (abs_le.1 (psiF_expand hV hU F hq hq' (isDPsi_dpsiF hV hU F hq) hB (hts j))).1
    simp only [Function.comp, slope_def_field, sub_zero, zero_smul, add_zero]
    rw [hj] at h1 h2 ⊢
    rw [le_div_iff₀ hj'.1, g0, valF]
    unfold dgnu
    show (ipP (q' - q) (dpsiF V μ F q) - C * θs j) * θs j ≤ _
    simp only [C]
    linarith
  · filter_upwards [hteq, hev] with j hj hj'
    have h1 := gnu_eq_val hV hU (hqt j) hν.1 (hfs j)
    have h2 := (abs_le.1 (psiF_expand hV hU (fs j) hq hq' (isDPsi_dpsiF hV hU (fs j) hq) hB (hts j))).2
    have h3 := le_gnu hV hU hν.1 hq (fs j)
    simp only [Function.comp, slope_def_field, sub_zero, zero_smul, add_zero]
    rw [valF] at h1
    rw [hj] at h1 h2 ⊢
    rw [div_le_iff₀ hj'.1, h1]
    simp only [C]
    linarith

end Grad

/-- `L¹` convergence of bounded paths gives weak convergence against `L²`. -/
lemma ipP_tendsto_L2 {T : ℝ} {D : ℝ → KM k} {Ds : ℕ → ℝ → KM k} (hD : D ∈ QP k) (hDs : ∀ j, Ds j ∈ QP k) (hW : WPath D T)
    (hWs : ∀ j, WPath (Ds j) T) (hlim : Tendsto (fun j => L1d (Ds j) D) atTop (𝓝 0)) {h : ℝ → KM k}
    (hh : ∀ a b, MemLp (fun s => h s a b) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Tendsto (fun j => ipP h (Ds j)) atTop (𝓝 (ipP h D)) := by
  have hsq : IntervalIntegrable (fun s => nF (h s) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, ← integrableOn_Icc_iff_integrableOn_Ioc]
    simp only [nF_sq', frob]
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
    simpa only [← pow_two] using (hh a b).integrable_sq
  have hii : ∀ {E : ℝ → KM k}, E ∈ QP k → IntervalIntegrable (fun s => frob (h s) (E s)) volume 0 1 := fun {E} hE => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, ← integrableOn_Icc_iff_integrableOn_Ioc,
      integrableOn_Icc_iff_integrableOn_Ico]
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
    obtain ⟨hm, C, hC⟩ := QP_entry hE a b
    have hi : IntegrableOn (fun s => h s a b) (Set.Ico (0 : ℝ) 1) := by
      rw [← integrableOn_Icc_iff_integrableOn_Ico]; exact (hh a b).integrable one_le_two
    exact hi.mul_bdd hm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall hC))
  set H := ∫ s in (0 : ℝ)..1, nF (h s) ^ 2
  have hH : 0 ≤ H := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hT : 0 ≤ T := (trK_nonneg (hW.psd 0 ⟨le_rfl, one_pos⟩)).trans (hW.tr 0 ⟨le_rfl, one_pos⟩)
  have key : ∀ ε > 0, ∀ j, |ipP h (Ds j) - ipP h D| ≤ ε * H + ε⁻¹ * (k * (T + T)) * L1d (Ds j) D := fun ε hε j => by
    unfold ipP
    rw [← intervalIntegral.integral_sub (hii (hDs j)) (hii hD)]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have i2 := (hWs j).nF_intg hW
    unfold L1d
    simp only [H]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hsq.const_mul _) (i2.const_mul _)]
    refine integral_le_of_Ioo (fun s => abs_nonneg _) ((hsq.const_mul _).add (i2.const_mul _)) fun s hs => ?_
    have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have e : frob (h s) (Ds j s) - frob (h s) (D s) = frob (h s) (Ds j s - D s) := by
      simp only [frob, Matrix.sub_apply, ← Finset.sum_sub_distrib, mul_sub]
    rw [e]
    refine (abs_frob_le _ _).trans ?_
    set x := nF (h s)
    set y := nF (Ds j s - D s)
    have hy : y ≤ k * (T + T) := (nF_sub_le_tr ((hWs j).psd s hs') (hW.psd s hs')).trans
      (mul_le_mul_of_nonneg_left (add_le_add ((hWs j).tr s hs') (hW.tr s hs')) (Nat.cast_nonneg _))
    have hy0 : 0 ≤ y := nF_nn _
    have h1 : 0 ≤ ε⁻¹ * (ε * x - y) ^ 2 := by positivity
    have h2 : ε⁻¹ * (ε * x - y) ^ 2 = ε * x ^ 2 - 2 * (x * y) + ε⁻¹ * y ^ 2 := by field_simp; ring
    have h3 : ε⁻¹ * y ^ 2 ≤ ε⁻¹ * (k * (T + T)) * y := by
      rw [mul_assoc, pow_two]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy hy0) (inv_nonneg.2 hε.le)
    have h4 : 0 ≤ x * y := mul_nonneg (nF_nn _) hy0
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * (H + 1)) := by positivity
  have ht : Tendsto (fun j => (ε / (2 * (H + 1)))⁻¹ * (k * (T + T)) * L1d (Ds j) D) atTop (𝓝 0) := by
    simpa using hlim.const_mul ((ε / (2 * (H + 1)))⁻¹ * (k * (T + T)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun j hj => ?_⟩
  rw [Real.dist_eq]
  have h1 : ε / (2 * (H + 1)) * H ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith [key _ hδ j, hN j hj]

/-- **`lem:gtype` (c)**: for `ν` in the relative interior the supremum in `g_ν(q)` is attained, uniquely up to an additive
constant; `g_ν` has the directional derivative `∫₀¹⟨q' − q, ∂g_ν(q)⟩`; and `∂g_ν(q)` is weakly continuous in `(ν,q)` (indeed
continuous in `L¹`, `dgnu_tendsto_L1`). -/
theorem lem_gtype_c {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {ν : Fin m → ℝ}
    (hν : IntType ν) {q : ℝ → KM k} (hq : q ∈ QP k) :
    (∃ f, IsFstar V μ ν q f) ∧
    (∀ f f' : Fin m → ℝ, IsFstar V μ ν q f → IsFstar V μ ν q f' → ∃ c, ∀ x, f' x = f x + c) ∧
    (∀ q' ∈ QP k, HasDerivWithinAt (fun θ : ℝ => gnu V μ ν (q + θ • (q' - q)))
      (ipP (q' - q) (dgnu V μ ν q)) (Set.Ici 0) 0) ∧
    ∀ (νs : ℕ → Fin m → ℝ) (qs : ℕ → ℝ → KM k), (∀ j, νs j ∈ stdSimplex ℝ (Fin m)) → (∀ j, qs j ∈ QP k) →
      Tendsto νs atTop (𝓝 ν) → Tendsto (fun j => L1d (qs j) q) atTop (𝓝 0) →
      Tendsto (fun j => L1d (dgnu V μ (νs j) (qs j)) (dgnu V μ ν q)) atTop (𝓝 0) ∧
      ∀ h : ℝ → KM k, (∀ a b, MemLp (fun s => h s a b) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) →
        Tendsto (fun j => ipP h (dgnu V μ (νs j) (qs j))) atTop (𝓝 (ipP h (dgnu V μ ν q))) := by
  refine ⟨exists_Fstar hV hU hq hν, fun f f' hf hf' => Fstar_unique hV hU hq hν.1 hf hf', fun q' hq' => gnu_hasDeriv hV hU hq hq' hν,
    fun νs qs hνs hqs h1 h2 => ?_⟩
  have h3 := dgnu_tendsto_L1 hV hU hq hν hνs hqs h1 h2
  exact ⟨h3, fun h hh => ipP_tendsto_L2 (dpsiF_QP hV hU _ hq) (fun j => dpsiF_QP hV hU _ (hqs j)) (dpsiF_wpath hV hU _ hq)
    (fun j => dpsiF_wpath hV hU _ (hqs j)) h3 hh⟩

end GaussianComparison.Cascade
