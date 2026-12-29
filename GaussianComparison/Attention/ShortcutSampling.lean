import GaussianComparison.Attention.ShortcutGrowing

/-! A single finite family of sample averages controls all masks in Theorem 3.2. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology Real MeasureTheory ProbabilityTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {ι : Type*} [Fintype ι]

abbrev sampleLaw (μ : Measure Ω) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

def average (f : Ω → ℝ) (X : Fin n → Ω) := (∑ i, f (X i)) / (n:ℝ)

theorem average_variance {f : Ω → ℝ} (hf : MemLp f 2 μ) (hn : 0 < n) :
    Integrable (fun X => (average f X - ∫ a, f a ∂μ)^2) (sampleLaw μ n) ∧
    (∫ X, (average f X - ∫ a, f a ∂μ)^2 ∂sampleLaw μ n) = Var[f; μ] / n := by
  let S := fun X : Fin n → Ω => ∑ i, f (X i)
  have h (i : Fin n) : MemLp (fun X : Fin n → Ω => f (X i)) 2 (sampleLaw μ n) :=
    hf.comp_measurePreserving (measurePreserving_eval _ i)
  have hs : MemLp S 2 (sampleLaw μ n) :=
    memLp_finsetSum Finset.univ (f := fun (i : Fin n) (X : Fin n → Ω) => f (X i)) (fun i _ => h i)
  have he (i : Fin n) : (∫ X, f (X i) ∂sampleLaw μ n) = ∫ a, f a ∂μ := by
    have hp := measurePreserving_eval (fun _ : Fin n => μ) i
    conv_rhs => rw [← hp.map_eq]
    rw [integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)]
  have hm : (∫ X, S X ∂sampleLaw μ n) = (n:ℝ)*(∫ a, f a ∂μ) := by
    unfold S
    rw [integral_finsetSum _ (f := fun (i : Fin n) (X : Fin n → Ω) => f (X i)) (fun i _ => (h i).integrable (by norm_num))]
    simp [he]
  have hv : Var[S; sampleLaw μ n] = (n:ℝ)*Var[f; μ] := by
    have hh := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) (fun _ => hf)
    rw [show S = ∑ i : Fin n, fun X : Fin n → Ω => f (X i) by ext; simp [S]]
    simpa using hh
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have eq (X : Fin n → Ω) : (average f X - ∫ a, f a ∂μ)^2 =
      (S X - ∫ Y, S Y ∂sampleLaw μ n)^2 / (n:ℝ)^2 := by
    rw [hm,average,← div_pow]
    unfold S
    field_simp
  simp_rw [eq]
  refine ⟨((hs.sub (memLp_const _)).integrable_sq.div_const _),?_⟩
  rw [integral_div,← variance_eq_integral hs.aemeasurable,hv]
  field_simp


def closeAverages (μ : Measure Ω) (F : ι → Ω → ℝ) (t : ℝ) (X : Fin n → Ω) :=
  ∀ i, |average (F i) X - ∫ a, F i a ∂μ| ≤ t

theorem average_tail {F : ι → Ω → ℝ} (hf : ∀ i, MemLp (F i) 2 μ)
    (hn : 0 < n) {t : ℝ} (ht : 0 < t) {A : Set (Fin n → Ω)}
    (ha : ∀ X ∈ A, ¬closeAverages μ F t X) :
    (sampleLaw μ n).real A ≤ (∑ i, Var[F i; μ]) / ((n:ℝ)*t^2) := by
  let d := fun i (X : Fin n → Ω) => (average (F i) X - ∫ a, F i a ∂μ)^2
  let B := fun X => ∑ i, d i X
  have hi (i) : Integrable (d i) (sampleLaw μ n) := (average_variance (hf i) hn).1
  have hb : Integrable B (sampleLaw μ n) :=
    integrable_finsetSum _ (f := d) (fun i _ => hi i)
  have h0 : 0 ≤ᵐ[sampleLaw μ n] B := ae_of_all _ fun X =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (∫ X, B X ∂sampleLaw μ n) = (∑ i, Var[F i; μ]) / n := by
    unfold B
    rw [integral_finsetSum _ (f := d) (fun i _ => hi i),Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (average_variance (hf i) hn).2
  have hs : A ⊆ {X | t^2 ≤ B X} := by
    intro X hX
    obtain ⟨i,h⟩ := not_forall.mp (ha X hX)
    have h1 : t^2 ≤ d i X := by
      unfold d
      rw [← sq_abs (average _ _ - _)]
      exact pow_le_pow_left₀ ht.le (le_of_not_ge h) 2
    exact h1.trans (Finset.single_le_sum (f := fun i => d i X) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _))
  have hm := mul_meas_ge_le_integral_of_nonneg h0 hb (t^2)
  rw [he] at hm
  apply (measureReal_mono hs).trans
  rw [← div_div,le_div_iff₀ (by positivity),mul_comm]
  exact hm


theorem sampling_exponent (r : ℝ) (hn : exp (5*r) ≤ (n:ℝ)) :
    exp (0.004*r) ≤ (n:ℝ)*tolerance r^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  unfold tolerance
  simp only [← exp_natCast_mul,← exp_add]
  exact le_of_eq (by congr 1; norm_num; ring)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def orderedThrough (y : E → ℝ) (D : E → Bool → E) (w : E) (r : ℝ) :=
  ∀ T : ℕ, (T:ℝ) ≤ r → ∀ s : List Bool, s.length = T → s ≠ sortedGates s →
    |y (s.foldl D (exp (-r) • w))| <
      |y ((sortedGates s).foldl D (exp (-r) • w))|

/-- The coefficient test is simultaneous over gates and the sample is fixed across the fold. -/
theorem sampling_order {F : ι → Ω → ℝ} (hf : ∀ i, MemLp (F i) 2 μ)
    (W J R c k : ℝ) (hw : 1 ≤ W) (hr : 0 < R) (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ r : ℝ in atTop, ∀ (n : ℕ), exp (5*r) ≤ (n:ℝ) →
    ∀ (G : Growing E) (D : (Fin n → Ω) → E → Bool → E) (w : E),
    ‖w‖ ≤ W → c ≤ G.y w → k ≤ G.K*G.y w*(G.m w)^2 →
    (∀ X, closeAverages μ F (tolerance r) X → LocalControl G (D X) (tolerance r) J R) →
    (sampleLaw μ n).real {X | ¬orderedThrough G.y (D X) w r} ≤
      (∑ i, Var[F i; μ]) * exp (-(0.004*r)) := by
  filter_upwards [uniform_growing (E := E) W J R c k hw hr hc hk] with r h
  intro n hn G D w hw' hc' hk' hD
  have hn' : 0 < n := by exact_mod_cast (exp_pos _).trans_le hn
  have ht : 0 < tolerance r := by unfold tolerance; positivity
  have hbad (X : Fin n → Ω) (hx : ¬orderedThrough G.y (D X) w r) :
      ¬closeAverages μ F (tolerance r) X :=
    fun hf' => hx (h G (D X) _ w hw' hc' hk' (hD X hf') le_rfl)
  apply (average_tail hf hn' ht (A := {X | ¬orderedThrough G.y (D X) w r}) hbad).trans
  rw [exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Finset.sum_nonneg (fun i _ => variance_nonneg _ _))
    (exp_pos _) (sampling_exponent r hn)


theorem sampling_order_epsilon {F : ι → Ω → ℝ} (hf : ∀ i, MemLp (F i) 2 μ)
    (W J R c k : ℝ) (hw : 1 ≤ W) (hr : 0 < R) (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (n : ℕ), (1/ε)^5 ≤ (n:ℝ) →
    ∀ (G : Growing E) (D : (Fin n → Ω) → E → Bool → E) (w : E),
    ‖w‖ ≤ W → c ≤ G.y w → k ≤ G.K*G.y w*(G.m w)^2 →
    (∀ X, closeAverages μ F (ε^(2.498:ℝ)) X → LocalControl G (D X) (ε^(2.498:ℝ)) J R) →
    (sampleLaw μ n).real {X | ¬(∀ T : ℕ, (T:ℝ) ≤ log (1/ε) →
      ∀ s : List Bool, s.length = T → s ≠ sortedGates s →
        |G.y (s.foldl (D X) (ε • w))| <
        |G.y ((sortedGates s).foldl (D X) (ε • w))|)} ≤
      (∑ i, Var[F i; μ]) * ε^(0.004:ℝ) := by
  have ht : Tendsto (fun ε : ℝ => log (1/ε)) (𝓝[>] 0) atTop := by
    simpa [Function.comp_def,one_div] using tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  filter_upwards [ht.eventually (sampling_order (E := E) hf W J R c k hw hr hc hk),
    self_mem_nhdsWithin] with ε h he
  change 0 < ε at he
  have h1 : exp (5*log (1/ε)) = (1/ε)^5 := by
    simpa only [Nat.cast_ofNat,exp_log (by positivity : 0 < 1/ε)] using exp_natCast_mul 5 (log (1/ε))
  have h2 : exp (-log (1/ε)) = ε := by rw [one_div,log_inv,neg_neg,exp_log he]
  have h3 : tolerance (log (1/ε)) = ε^(2.498:ℝ) := by
    rw [tolerance,← exp_natCast_mul,← exp_add,rpow_def_of_pos he,one_div,log_inv]
    congr 1
    norm_num
    ring
  have h4 : exp (-(0.004*log (1/ε))) = ε^(0.004:ℝ) := by
    rw [rpow_def_of_pos he,one_div,log_inv]
    congr 1
    ring
  simp only [h1,h3,h4,orderedThrough,h2] at h
  exact h

end
end GaussianComparison.Attention.Shortcut
