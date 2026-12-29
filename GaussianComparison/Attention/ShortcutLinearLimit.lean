import GaussianComparison.Attention.ShortcutExactTransfer

/-! Theorem 6.2. A diagonal argument identifies the zero-scale limit with
the exact finite-sample linearization, with no uniform derivative assumption. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

theorem diagonal_zero {A : ℕ → Type} [∀ d, MeasurableSpace (A d)]
    (P : ∀ d, Measure (A d)) [∀ d, IsProbabilityMeasure (P d)]
    {X : Type} [PseudoMetricSpace X] {x : X}
    (f : ∀ d, ℝ → A d → X) (h : ∀ d, A d → X)
    (hm : ∀ d r, AEStronglyMeasurable (f d r) (P d))
    (hz : ∀ d y, Tendsto (fun a => f d a y) (𝓝[>] 0) (𝓝 (h d y)))
    (hall : ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) → (∀ d, 0 < a d) →
      Tendsto (fun w : Σ d, A d => f w.1 (a w.1) w.2) (probable P) (𝓝 x)) :
    Tendsto (fun w : Σ d, A d => h w.1 w.2) (probable P) (𝓝 x) := by
  let s := fun j : ℕ => 1/((j:ℝ)+1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (j) : 0 < s j := by unfold s; positivity
  have hsr : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall hp⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have haux (d : ℕ) : ∃ j ≥ d, (P d).real
      {y | ε/2 ≤ dist (f d (s j) y) (h d y)} < s d := by
    have ht : TendstoInMeasure (P d) (fun j => f d (s j)) atTop (h d) :=
      tendstoInMeasure_of_tendsto_ae (fun j => hm d _) (ae_of_all _ fun y => (hz d y).comp hsr)
    exact ((eventually_ge_atTop d).and
      ((tendstoInMeasure_iff_measureReal_dist.mp ht _ (half_pos he)).eventually
        (gt_mem_nhds (hp d)))).exists
  choose j hj hj' using haux
  have ht := hall (s ∘ j) (hs.comp (tendsto_atTop_mono hj tendsto_id)) (fun d => hp _)
  have hd : ∀ᶠ w in probable P, dist (f w.1 (s (j w.1)) w.2) (h w.1 w.2) < ε/2 := by
    rw [probable_event]
    simp only [not_lt]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => measureReal_nonneg) (fun d => (hj' d).le)
  filter_upwards [hd,Metric.tendsto_nhds.mp ht _ (half_pos he)] with w hw hw'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (by rw [dist_comm]; exact hw) hw').trans_eq
    (add_halves ε))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def linearIter (X : Fin n → Example E) (u w : E) (p : ℝ) (g : ℕ → ℝ) : ℕ → E
  | 0 => w
  | k+1 => linearStep X p (g k • u) (linearIter X u w p g k)

theorem exactIter_zero (X : Fin n → Example E) (u : E) (p : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    exactIter X u 0 p g k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [exactIter,ih,update_zero]

theorem iter_deriv (X : Fin n → Example E) (u w : E) (p : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    HasDerivAt (fun a : ℝ => exactIter X u (a • w) p g k) (linearIter X u w p g k) 0 := by
  induction k with
  | zero => simpa [linearIter,exactIter] using (hasDerivAt_id (0:ℝ)).smul_const w
  | succ k ih =>
    have h : HasFDerivAt (update X p (g k • u)) (linearStep X p (g k • u))
        (exactIter X u ((0:ℝ) • w) p g k) := by
      rw [zero_smul,exactIter_zero]
      exact update_deriv _ _ _
    exact h.comp_hasDerivAt (f := fun a : ℝ => exactIter X u (a • w) p g k) 0 ih

theorem iter_slope (X : Fin n → Example E) (u w : E) (p : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun a : ℝ => a⁻¹ • exactIter X u (a • w) p g k) (𝓝[>] 0)
      (𝓝 (linearIter X u w p g k)) := by
  apply Tendsto.mono_left _ (nhdsGT_le_nhdsNE _)
  simpa [exactIter_zero] using (iter_deriv X u w p g k).tendsto_slope_zero


def signedOverlaps (u v x : E) := (⟪u,x⟫_ℝ,⟪v,x⟫_ℝ,‖x‖)

theorem scaled_linear (X : Fin n → Example E) (u v w : E) (p : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun a => scaledValues u v (exactIter X u (a • w) p g k) a) (𝓝[>] 0)
      (𝓝 (signedOverlaps u v (linearIter X u w p g k))) := by
  have hc : Continuous (signedOverlaps u v) := by unfold signedOverlaps; fun_prop
  apply (hc.continuousAt.tendsto.comp (iter_slope X u w p g k)).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h : 0 < a := ha
  simp [signedOverlaps,scaledValues,real_inner_smul_right,norm_smul,
    abs_of_pos h,div_eq_mul_inv,mul_comm]

theorem exact_design_cont (u v w : E) (d p : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    Continuous (fun X : TrainingPairs E n => exactIter (sampleDesign v d X) u w p g k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have h := (analytic_design_grad (n := n) v (g k • u) d p).continuous.comp
      (continuous_id.prodMk ih)
    exact ih.sub (continuous_const.smul h)

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {u v w : ∀ d, F d} {r : ℕ → ℝ} {ρ : ℝ} {g : ℕ → ℝ}


theorem linear_overlap_limit (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    (a b : ℝ) (ha : a ≠ 0) {l q α : ℝ} {c p : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 l))
    (hp : Tendsto p atTop (𝓝 q)) (hα : 0 < α) (hn : Tendsto N atTop atTop)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (g : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun x : Σ d, TrainingPairs (F d) (N d) =>
      signedOverlaps (e x.1 0) (e x.1 1)
        (linearIter (sampleDesign (e x.1 1) x.1 x.2) (e x.1 0)
          (synthesize (e x.1) ![a,b,c x.1]) (p x.1) g k))
      (trainingFilter F N) (𝓝 (limitRun a b l 0 (1-2*q) α ha hα g k).values) := by
  let f := fun d (s : ℝ) (X : TrainingPairs (F d) (N d)) =>
    scaledValues (e d 0) (e d 1)
      (exactIter (sampleDesign (e d 1) d X) (e d 0)
        (s • synthesize (e d) ![a,b,c d]) (p d) g k) s
  refine diagonal_zero (fun d => sampleLaw (tokenLaw (F d)) (N d)) f
    (fun d X => signedOverlaps (e d 0) (e d 1)
      (linearIter (sampleDesign (e d 1) d X) (e d 0)
        (synthesize (e d) ![a,b,c d]) (p d) g k)) ?_ ?_ ?_
  · intro d s
    have h := exact_design_cont (n := N d) (e d 0) (e d 1)
      (s • synthesize (e d) ![a,b,c d]) d (p d) g k
    have h' : Continuous (f d s) := by unfold f scaledValues; fun_prop
    exact h'.aestronglyMeasurable
  · exact fun d X => scaled_linear _ _ _ _ _ _ _
  · intro s hs hs'
    exact exact_overlap_limit hd e he a b ha hc hs (Eventually.of_forall hs') hp hα hn hN g k

end
end GaussianComparison.Attention.Shortcut
