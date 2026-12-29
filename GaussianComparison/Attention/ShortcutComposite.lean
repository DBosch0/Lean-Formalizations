import GaussianComparison.Attention.ShortcutPanel

/-! Paper VII, Appendix A. Composite quadrature and the tensor product error. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real
noncomputable section

def panelEdge (h : ℝ) (i : ℕ) := -4+(i:ℝ)*(4*h)
def panelCentre (h : ℝ) (i : ℕ) := panelEdge h i+2*h
def panelSum (n : ℕ) (h : ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range n, 4*h*booleMean h (fun t => f (panelCentre h i+t))

structure TeacherGrid (n : ℕ) (h : ℝ) : Prop where
  step : 0 ≤ h
  small : h ≤ 1/384
  length : (n:ℝ)*(4*h) = 8

variable {n : ℕ} {h : ℝ}

theorem TeacherGrid.centre (g : TeacherGrid n h) {i : ℕ} (hi : i < n)
    {t : ℝ} (ht : t ∈ Set.Icc (-2*h) (2*h)) : |panelCentre h i+t| ≤ 4 := by
  have he : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hi
  unfold panelCentre panelEdge
  rw [abs_le]
  have hp := g.step
  constructor
  · linarith [ht.1,show 0 ≤ (i:ℝ)*(4*h) by positivity]
  · linarith [ht.2,g.length,mul_le_mul_of_nonneg_right he hp]

theorem TeacherGrid.sum_mono (g : TeacherGrid n h) {f p : ℝ → ℝ}
    (hf : ∀ t, |t| ≤ 4 → f t ≤ p t) : panelSum n h f ≤ panelSum n h p := by
  unfold panelSum
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (boole_mono g.step (fun _ ht =>
    hf _ (g.centre (Finset.mem_range.mp hi) ht))) (by linarith [g.step])

theorem TeacherGrid.sum_const (g : TeacherGrid n h) (c : ℝ) :
    panelSum n h (fun _ => c) = 8*c := by
  have he : booleMean h (fun _ => c) = c := by unfold booleMean; ring
  simp only [panelSum,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,g.length]

theorem panelSum_sub (n : ℕ) (h : ℝ) (f p : ℝ → ℝ) :
    panelSum n h (fun t => f t-p t) = panelSum n h f - panelSum n h p := by
  unfold panelSum booleMean
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem TeacherGrid.sum_distance (g : TeacherGrid n h) {f p : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t, |t| ≤ 4 → |f t-p t| ≤ C) :
    |panelSum n h f-panelSum n h p| ≤ 8*C := by
  have hu := g.sum_mono (f := fun t => f t-p t) (p := fun _ => C)
    (fun t ht => (abs_le.mp (hf t ht)).2)
  have hl := g.sum_mono (f := fun _ => -C) (p := fun t => f t-p t)
    (fun t ht => (abs_le.mp (hf t ht)).1)
  rw [panelSum_sub,g.sum_const] at hu hl
  rw [abs_le]
  exact ⟨by linarith,hu⟩

def panelRate (h : ℝ) := (11*8^6)*(416/21)*h^6

theorem TeacherIndex.line_continuous (k : TeacherIndex) (flip : Bool) (b : ℝ) :
    Continuous (k.line flip b) := by
  have h₁ := k.continuous_integrand.comp (show Continuous (fun t : ℝ => (t,b)) by fun_prop)
  have h₂ := k.continuous_integrand.comp (show Continuous (fun t : ℝ => (b,t)) by fun_prop)
  change Continuous (fun t => k.line flip b t)
  cases flip
  · simpa [line,Function.comp_def] using h₁
  · simpa [line,Function.comp_def] using h₂

theorem TeacherGrid.line_error (g : TeacherGrid n h) (k : TeacherIndex) (flip : Bool)
    {b : ℝ} (hb : |b| ≤ 4) :
    |(∫ x in (-4:ℝ)..4, k.line flip b x)-panelSum n h (k.line flip b)| ≤
      8*panelRate h := by
  have hi := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (n := n) (a := panelEdge h)
    (fun _ _ => (k.line_continuous flip b).intervalIntegrable _ _)
  rw [show panelEdge h 0 = -4 by simp [panelEdge],
    show panelEdge h n = 4 by unfold panelEdge; rw [g.length]; norm_num] at hi
  rw [← hi,panelSum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : 8*panelRate h = ∑ _i ∈ Finset.range n, 4*h*panelRate h := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,g.length]
  rw [he]
  apply Finset.sum_le_sum
  intro i hit
  have hc := g.centre (Finset.mem_range.mp hit) (t := 0) ⟨by linarith [g.step],by linarith [g.step]⟩
  rw [add_zero] at hc
  have hp := k.panel_bound flip hc hb g.step g.small
  rw [show panelCentre h i-2*h = panelEdge h i by unfold panelCentre; ring,
    show panelCentre h i+2*h = panelEdge h (i+1) by unfold panelCentre panelEdge; push_cast; ring] at hp
  exact hp.trans (le_of_eq (by unfold panelRate; ring))


theorem panelSum_continuous (n : ℕ) (h : ℝ) {f : ℝ → ℝ → ℝ}
    (hc : ∀ y, Continuous (fun x => f x y)) :
    Continuous (fun x => panelSum n h (f x)) := by
  unfold panelSum booleMean
  fun_prop

theorem integral_panelSum (n : ℕ) (h : ℝ) {f : ℝ → ℝ → ℝ}
    (hc : ∀ y, Continuous (fun x => f x y)) :
    (∫ x in (-4:ℝ)..4, panelSum n h (f x)) =
      panelSum n h (fun y => ∫ x in (-4:ℝ)..4, f x y) := by
  let G := fun i (x : ℝ) => 4*h*booleMean h (fun t => f x (panelCentre h i+t))
  have hg (i : ℕ) : Continuous (G i) := by unfold G booleMean; fun_prop
  unfold panelSum
  rw [intervalIntegral.integral_finsetSum (f := G) (fun i _ => (hg i).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold G booleMean
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
      intervalIntegral.integral_add]

theorem TeacherIndex.box_fubini (k : TeacherIndex) :
    teacherBoxIntegral k.realFn =
      (∫ x in (-4:ℝ)..4, ∫ y in (-4:ℝ)..4, k.integrand x y) ∧
    IntervalIntegrable (fun x => ∫ y in (-4:ℝ)..4, k.integrand x y) volume (-4) 4 := by
  let I := Set.Icc (-4:ℝ) 4
  let F := fun p : Fields => k.integrand p.1 p.2
  have h : IntegrableOn F (I ×ˢ I) (volume.prod volume) :=
    k.continuous_integrand.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hab : (-4:ℝ) ≤ 4 := by norm_num
  constructor
  · change (∫ p in I ×ˢ I, F p ∂volume) = _
    rw [Measure.volume_eq_prod, setIntegral_prod F h]
    simp only [F,I,intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    unfold IntegrableOn at h
    rw [← Measure.prod_restrict] at h
    have ht := h.integral_prod_left
    simp only [I,F,integral_Icc_eq_integral_Ioc] at ht
    simp only [intervalIntegral.integral_of_le hab]
    exact ht


def tensorRule (n : ℕ) (h : ℝ) (k : TeacherIndex) :=
  panelSum n h (fun y => panelSum n h (fun x => k.integrand x y))

theorem TeacherGrid.tensor_error (g : TeacherGrid n h) (k : TeacherIndex) :
    |teacherBoxIntegral k.realFn - tensorRule n h k| ≤ 128*panelRate h := by
  have hc (y : ℝ) : Continuous (fun x => k.integrand x y) := k.line_continuous false y
  obtain ⟨he,hi⟩ := k.box_fubini
  let f := fun x => ∫ y in (-4:ℝ)..4, k.integrand x y
  let p := fun x => panelSum n h (k.integrand x)
  have hp : Continuous p := panelSum_continuous n h hc
  have h₁ : |(∫ x in (-4:ℝ)..4, f x)-(∫ x in (-4:ℝ)..4, p x)| ≤ 64*panelRate h := by
    rw [← intervalIntegral.integral_sub hi (hp.intervalIntegrable _ _),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8*panelRate h) ?_).trans
      (le_of_eq (by norm_num; ring))
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (-4:ℝ) ≤ 4)] at hx
    rw [Real.norm_eq_abs]
    exact g.line_error k true (abs_le.mpr ⟨hx.1.le,hx.2⟩)
  have h₂ : |(∫ x in (-4:ℝ)..4, p x)-tensorRule n h k| ≤ 8*(8*panelRate h) := by
    unfold p tensorRule
    rw [integral_panelSum n h hc]
    exact g.sum_distance (fun y hy => g.line_error k false hy)
  rw [he]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

def teacherRule := tensorRule 768 (1/384)

theorem teacher_rule_error (k : TeacherIndex) :
    |teacherBoxIntegral k.realFn - teacherRule k| ≤ 0.0000023 := by
  have hg : TeacherGrid 768 (1/384) := by constructor <;> norm_num
  exact (hg.tensor_error k).trans (by unfold panelRate; norm_num)

def TeacherIndex.mean (k : TeacherIndex) :=
  match k with
  | .tau => Shortcut.tau teacherLaw
  | .beta => Shortcut.beta teacherLaw
  | .energy => energyMean
  | .third => thirdMean

private theorem combine_error {a b c : ℝ} (h : |a-b| < 10^(-11 : ℤ)) (hh : |b-c| ≤ 0.0000023) :
    |a-c| < 0.00000231 := by
  norm_num at h
  linarith [abs_sub_le a b c]

attribute [local irreducible] teacherRule
theorem teacher_rule_total (k : TeacherIndex) :
    |k.mean - teacherRule k| < 0.00000231 := by
  have ht : |k.mean - teacherBoxIntegral k.realFn| < 10^(-11 : ℤ) := by
    cases k
    · exact teacher_truncation.1
    · exact teacher_truncation.2
    · exact block_truncation.1
    · exact block_truncation.2
  exact @combine_error k.mean (teacherBoxIntegral k.realFn) (teacherRule k) ht (teacher_rule_error k)

end
end GaussianComparison.Attention.Shortcut
