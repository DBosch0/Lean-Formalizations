import GaussianComparison.Attention.ShortcutScaledModulus

/-! Theorem 6.2. Fixed-horizon transfer to exact empirical Gram weights. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def exactIter (X : Fin n → Example E) (u w : E) (p : ℝ) (g : ℕ → ℝ) : ℕ → E
  | 0 => w
  | k+1 => update X p (g k • u) (exactIter X u w p g k)

theorem shift_stack {X : Fin n → Example E} {B : ℝ} (hb : 0 ≤ B) (hx : DesignBound X B)
    {u : E} (hu : ‖u‖ = 1) (g : ℝ) :
    StackControl X (g • u) (√(2*B+4*g^2)) := by
  intro w
  have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (g • u) w) 2
  rw [sq_abs,norm_smul,Real.norm_eq_abs,hu,mul_one,mul_pow,sq_abs] at ht
  have hi (i : Fin n) :
      fieldSize (X i) (g • u) w ^ 2 ≤ 2*pairEnergy (X i) w + 4*g^2*‖w‖^2 := by
    simp only [field_sq,pairFieldsSq,pairEnergy,inner_add_left,inner_sub_left]
    linarith only [ht,sq_nonneg (⟪(X i).x,w⟫_ℝ-⟪g • u,w⟫_ℝ),
      sq_nonneg (⟪(X i).y,w⟫_ℝ+⟪g • u,w⟫_ℝ),sq_nonneg ⟪(X i).p,w⟫_ℝ]
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,sq_sqrt (by positivity)]
  linarith only [hx w]

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {u v w : ∀ d, F d} {r : ℕ → ℝ} {ρ : ℝ} {g : ℕ → ℝ}


abbrev trainingFilter (F : ℕ → Type) [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)] (N : ℕ → ℕ) :=
  probable (fun d => sampleLaw (tokenLaw (F d)) (N d))

theorem training_stack (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hu : ∀ᶠ d in atTop, ‖u d‖ = 1) (v : ∀ d, F d)
    {α : ℝ} (ha : 0 < α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (g : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in trainingFilter F N,
      StackControl (sampleDesign (v x.1) x.1 x.2) (g • u x.1) C := by
  let B := 3/2*(√α+1)^2/α+1
  have hb : 3/2*(√α+1)^2 < α*B := by unfold B; field_simp; linarith
  have h : ∀ᶠ x in trainingFilter F N, DesignBound (sampleDesign (v x.1) x.1 x.2) B :=
    (probable_event _).mpr (design_probability v hd ha hN hb)
  refine ⟨_,sqrt_nonneg (2*B+4*g^2),?_⟩
  have ht : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [h,ht.eventually hu] with x hx hx'
  exact shift_stack (by unfold B; positivity) hx hx' g

theorem training_gram (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    {α : ℝ} (ha : 0 < α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ x in trainingFilter F N, ∀ i, |gramWeight x.1 (x.2 i)-1/2| ≤ δ/2 := by
  have hn : ∀ᶠ d in atTop, (N d:ℝ) ≤ (α+1)*d := by
    filter_upwards [hN.eventually (gt_mem_nhds (show α < α+1 by linarith)),
      eventually_gt_atTop 0] with d h hd'
    exact ((div_lt_iff₀ (by positivity : (0:ℝ) < d)).mp h).le
  rw [trainingFilter,probable_event]
  simpa only [not_forall,not_le] using gram_probability hd (by linarith : 0 < α+1) hn hδ hδ'


variable {p : ℕ → ℝ} {q r₀ α : ℝ}

theorem training_transfer (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hu : ∀ᶠ d in atTop, ‖u d‖ = 1)
    (ha : 0 < α) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hn : Tendsto N atTop atTop) (hr : Tendsto r atTop (𝓝 r₀))
    (hrp : ∀ᶠ d in atTop, 0 < r d) (hp : Tendsto p atTop (𝓝 q))
    (hb : ∀ t : ℕ, ∃ K : ℝ, ∀ᶠ x in trainingFilter F N,
      ‖matrixIter (colMap x.2) (u x.1) (v x.1) (w x.1) (r x.1) (1-2*q) g t‖ ≤ K)
    (hm : ∀ t : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in trainingFilter F N,
      matrixMoment (u x.1) (v x.1) (w x.1) (r x.1) (1-2*q) g t (colMap x.2) ≤ M^2)
    (t : ℕ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in trainingFilter F N,
      ‖exactIter (sampleDesign (v x.1) x.1 x.2) (u x.1) (r x.1 • w x.1) (p x.1) g t -
        r x.1 • matrixIter (colMap x.2) (u x.1) (v x.1) (w x.1) (r x.1) (1-2*q) g t‖ ≤ ε*r x.1 := by
  have ht : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  induction t with
  | zero =>
    intro ε he
    filter_upwards [ht.eventually hrp] with x hx
    simp only [exactIter,matrixIter,sub_self,norm_zero]
    exact mul_nonneg he.le hx.le
  | succ t ih =>
    intro ε he
    obtain ⟨K,hK⟩ := hb t
    obtain ⟨M,hM,hY⟩ := hm t
    obtain ⟨C,hC,hD⟩ := training_stack hd hu v ha hN (g t)
    obtain ⟨δ,hδ,hδ',hsmall⟩ := transfer_small C M (r₀+1) K q he
    have hcont : Continuous (fun a => transferError C M (r₀+1) K a δ) := by
      unfold transferError
      fun_prop
    have hs := (hcont.continuousAt.tendsto.comp hp).eventually (gt_mem_nhds hsmall)
    have hR := hr.eventually (ge_mem_nhds (show r₀ < r₀+1 by linarith))
    have hG := training_gram hd ha hN hδ (by linarith)
    filter_upwards [ih (δ^2) (by positivity),hK,hY,hD,hG,ht.eventually hrp,
      ht.eventually hR,ht.eventually hs,ht.eventually (Metric.tendsto_nhds.mp hp δ hδ),
      ht.eventually (hn.eventually (eventually_gt_atTop 0))]
      with x hx hk hy hD' hg hr' hR' hs' hp' hn'
    have hn₀ : 0 < N x.1 := hn'
    have : NeZero (N x.1) := ⟨hn₀.ne'⟩
    have hp₀ : |p x.1-q| ≤ δ := by rw [← Real.dist_eq]; exact hp'.le
    have hK' : ‖r x.1 • matrixIter (colMap x.2) (u x.1) (v x.1) (w x.1) (r x.1) (1-2*q) g t‖
        ≤ K*r x.1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr',mul_comm]
      exact mul_le_mul_of_nonneg_right hk hr'.le
    rw [exactIter,matrixIter,← flat_scaled_update]
    exact (transfer_step hC hM.le hδ hδ' hr' hR' hK' hp₀ hg hD'
      (sixth_of_matrix hn₀ _ t hy) hx).trans (mul_le_mul_of_nonneg_right hs'.le hr'.le)


def scaledValues (u v x : E) (a : ℝ) := (⟪u,x⟫_ℝ/a,⟪v,x⟫_ℝ/a,‖x‖/a)

theorem scaledValues_dist {u v x y : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {a ε : ℝ} (ha : 0 < a) (hx : ‖x-a • y‖ ≤ ε*a) :
    dist (scaledValues u v x a) (⟪u,y⟫_ℝ,⟪v,y⟫_ℝ,‖y‖) ≤ ε := by
  have h (z : E) (hz : ‖z‖ = 1) : |⟪z,x⟫_ℝ/a - ⟪z,y⟫_ℝ| ≤ ε := by
    rw [div_sub' ha.ne',abs_div,abs_of_pos ha,div_le_iff₀ ha]
    have h₁ := abs_real_inner_le_norm z (x-a • y)
    rw [hz,one_mul,inner_sub_right,real_inner_smul_right] at h₁
    exact h₁.trans hx
  simp only [scaledValues,Prod.dist_eq,max_le_iff,Real.dist_eq]
  refine ⟨h _ hu,h _ hv,?_⟩
  rw [div_sub' ha.ne',abs_div,abs_of_pos ha,div_le_iff₀ ha]
  have h₁ := abs_norm_sub_norm_le x (a • y)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha] at h₁
  exact h₁.trans hx

private theorem normCap {I : Type} {L : Filter I} {f : I → ℝ} {m : ℝ} (h : Tendsto f L (𝓝 m)) :
    ∃ K : ℝ, ∀ᶠ x in L, f x ≤ K := ⟨m+1,h.eventually (ge_mem_nhds (lt_add_one m))⟩

theorem exact_overlap_limit (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    (a b : ℝ) (ha : a ≠ 0) {l : ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 l))
    (hr : Tendsto r atTop (𝓝 r₀)) (hrp : ∀ᶠ d in atTop, 0 < r d)
    (hp : Tendsto p atTop (𝓝 q)) (hα : 0 < α) (hn : Tendsto N atTop atTop)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (g : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun x : Σ d, TrainingPairs (F d) (N d) =>
      scaledValues (e x.1 0) (e x.1 1)
        (exactIter (sampleDesign (e x.1 1) x.1 x.2) (e x.1 0)
          (r x.1 • synthesize (e x.1) ![a,b,c x.1]) (p x.1) g k) (r x.1))
      (trainingFilter F N) (𝓝 (limitRun a b l r₀ (1-2*q) α ha hα g k).values) := by
  let V := fun t => (limitRun a b l r₀ (1-2*q) α ha hα g t).values
  let Y := fun (t : ℕ) (x : Σ d, TrainingPairs (F d) (N d)) =>
    matrixIter (colMap x.2) (e x.1 0) (e x.1 1) (synthesize (e x.1) ![a,b,c x.1])
      (r x.1) (1-2*q) g t
  have hl := gaussian_matrix_limit hd e he a b ha hc hr hα hn hN (1-2*q) g
  have hb (t : ℕ) : ∃ K : ℝ, ∀ᶠ x in trainingFilter F N, ‖Y t x‖ ≤ K := by
    have ht : Tendsto (fun x => ‖Y t x‖) (trainingFilter F N) (𝓝 (V t).2.2) :=
      (hl t).snd_nhds.snd_nhds
    exact normCap ht
  have hm := gaussian_matrix_sixth hd e he a b ha hc hr hα hn hN (1-2*q) g
  have ht := training_transfer (u := fun d => e d 0) (v := fun d => e d 1)
    (w := fun d => synthesize (e d) ![a,b,c d]) (g := g) hd (he.mono fun _ h => h.1 _)
    hα hN hn hr hrp hp hb hm k
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hi.eventually he,hi.eventually hrp,ht _ (half_pos hε),
    Metric.tendsto_nhds.mp (hl k) _ (half_pos hε)] with x hx hx' hd' hh
  have h₁ := scaledValues_dist (hx.1 0) (hx.1 1) hx' hd'
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt h₁ hh).trans_eq
    (add_halves ε))

end
end GaussianComparison.Attention.Shortcut
