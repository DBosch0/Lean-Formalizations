import GaussianComparison.Attention.ShortcutSpectral

/-! Paper VII, Theorem 6.4. Measurability through polynomial approximation,
including atoms on the spectral threshold. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology MeasureTheory
noncomputable section

private def ramp (s : ℝ) (n : ℕ) (x : ℝ) :=
  max 0 (min 1 (1 + n * (x-s)))

theorem cutoff_polynomials (s : ℝ) : ∃ p : ℕ → Polynomial ℝ, ∀ x : ℝ,
    Tendsto (fun n => (p n).eval x) atTop (𝓝 (if s ≤ x then (1:ℝ) else 0)) := by
  have h (n : ℕ) := exists_polynomial_near_of_continuousOn (-(n:ℝ)) n (ramp s n)
    (by unfold ramp; fun_prop) (1/(n+1:ℝ)) (by positivity)
  choose p hp using h
  refine ⟨p,fun x => Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  have hc : ∀ᶠ n : ℕ in atTop, ramp s n x = (if s ≤ x then (1:ℝ) else 0) := by
    by_cases hx : s ≤ x
    · exact Eventually.of_forall fun n => by
        have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hx)
        simp [ramp, hx, min_eq_left (show 1 ≤ 1+(n:ℝ)*(x-s) by linarith)]
    · have ha := sub_pos.mpr (not_le.mp hx)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(s-x)))]
        with n hn
      have hi := (div_le_iff₀ ha).mp hn
      rw [ite_eq_right hx,ramp,max_eq_left (min_le_of_right_le (by linarith))]
  filter_upwards [hc,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|),
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds he)]
    with n hn hx hε
  rw [Real.dist_eq,← hn]
  exact (hp n x (abs_le.mp hx)).trans hε

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : E →ₗ[ℝ] E}

theorem spectral_limit (h : M.IsSymmetric) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) (x : E) :
    Tendsto (fun n => spectralMap h (f n) x) atTop (𝓝 (spectralMap h g x)) := by
  have he (k : ℝ → ℝ) : spectralMap h k x =
      ∑ i, (h.eigenvectorBasis rfl).repr x i •
        (k (h.eigenvalues rfl i) • h.eigenvectorBasis rfl i) := by
    conv_lhs => rw [← (h.eigenvectorBasis rfl).sum_repr x,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,spectral_eigen h k (a := h.eigenvalues rfl i) (by simp)]
  simp_rw [he]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul
    ((hf _).smul tendsto_const_nhds)


variable [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
  {L : Ω → E →ₗ[ℝ] E}

theorem random_linear_eval (hl : ∀ x, Measurable (fun ω => L ω x))
    {v : Ω → E} (hv : Measurable v) : Measurable fun ω => L ω (v ω) := by
  let b := stdOrthonormalBasis ℝ E
  have he (ω : Ω) : L ω (v ω) = ∑ i, b.repr (v ω) i • L ω (b i) := by
    conv_lhs => rw [← b.sum_repr (v ω),map_sum]
    simp only [map_smul]
  simp_rw [he]
  apply Finset.measurable_fun_sum
  intro i _
  have hc : Continuous (fun x => b.repr x i) := by fun_prop
  exact (hc.measurable.comp hv).smul (hl _)

theorem measurable_spectral_polynomial (hl : ∀ x, Measurable (fun ω => L ω x))
    (h : ∀ ω, (L ω).IsSymmetric) (p : Polynomial ℝ) {v : Ω → E} (hv : Measurable v) :
    Measurable (fun ω => spectralMap (h ω) (fun t => p.eval t) (v ω)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    convert (measurable_const (a := a)).smul hv using 1
    funext ω
    apply ((h ω).eigenvectorBasis rfl).repr.injective
    apply PiLp.ext
    intro i
    simp [spectral_coord]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext ω
    apply ((h ω).eigenvectorBasis rfl).repr.injective
    apply PiLp.ext
    intro i
    simp [spectral_coord,add_mul]
  | monomial n a ih =>
    convert random_linear_eval hl ih using 1
    funext ω
    apply ((h ω).eigenvectorBasis rfl).repr.injective
    apply PiLp.ext
    intro i
    rw [(h ω).eigenvectorBasis_apply_self_apply]
    simp [spectral_coord,pow_succ]
    ring

theorem measurable_high (hl : ∀ x, Measurable (fun ω => L ω x))
    (h : ∀ ω, (L ω).IsSymmetric) (s : ℝ) {v : Ω → E} (hv : Measurable v) :
    Measurable (fun ω => highPart (h ω) s (v ω)) := by
  obtain ⟨p,hp⟩ := cutoff_polynomials s
  apply measurable_of_tendsto_metrizable
    (fun n => measurable_spectral_polynomial hl h (p n) hv)
  apply tendsto_pi_nhds.mpr
  intro ω
  exact spectral_limit (h ω) (f := fun n t => (p n).eval t) hp (v ω)

end
end GaussianComparison.Attention.Shortcut
