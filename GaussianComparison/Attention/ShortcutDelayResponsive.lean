import GaussianComparison.Attention.ShortcutDelaySeries
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : TrainingPairs E n} {u v w : E} {R d : ℝ}

def responsiveRow (d C R : ℝ) (v u w : E) (a : E × E) :=
  let x := sumField w a
  let y := diffField u w a
  let z := readPair v a
  |x|+|y| ≤ C*R ∧ ∃ g, exp (-(C*R^2)) ≤
    |sumScoreD g (gramWeight d a) (teacherDiag z) (teacherDiag z.swap) y x|

def Responsive (X : TrainingPairs E n) (v u : E) (d C ζ : ℝ) :=
  ∀ R : ℝ, 1 ≤ R → ∀ w, ‖w‖ ≤ R → ManyIn {a | responsiveRow d C R v u w a} ζ X

def ResponsePlan.rate (P : ResponsePlan) := 4*P.Z+4

theorem ResponsePlan.rate_bounds (P : ResponsePlan) :
    1 ≤ P.rate ∧ 4*P.B ≤ P.rate ∧ 0 ≤ P.Z := by
  unfold rate
  have h := P.width
  have h' := P.exponent
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem ResponsePlan.actual (P : ResponsePlan) (hr : 1 ≤ R)
    {T : ℝ} (ht : R ≤ T) (ht' : T ≤ 2*R) {a : E × E}
    (hk : 0.4 ≤ gramWeight d a) (h : Responds v u w (P.B*T) (exp (-(P.Z*T^2))) a) :
    responsiveRow d P.rate R v u w a := by
  obtain ⟨⟨hx,hy⟩,hh⟩ := h
  obtain ⟨g,hg⟩ := not_forall.mp hh
  obtain ⟨_,hb,hz⟩ := P.rate_bounds
  have hR : 0 < R := by linarith
  refine ⟨?_,g,?_⟩
  · linarith only [hx,hy,mul_le_mul_of_nonneg_left ht' (show 0 ≤ P.B by linarith [P.width]),
      mul_le_mul_of_nonneg_right hb hR.le]
  have he : exp (-(P.rate*R^2)) ≤ 0.4*exp (-(P.Z*T^2)) := by
    have hi : exp (-4) ≤ 0.4 := by
      rw [exp_neg,inv_le_comm₀ (by positivity) (by norm_num)]
      linarith [add_one_le_exp 4]
    apply le_trans _ (mul_le_mul_of_nonneg_right hi (exp_pos _).le)
    rw [← exp_add,exp_le_exp,rate]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hR.le.trans ht) ht' 2) hz,
      one_le_pow₀ hr (n := 2)]
  have hi := mul_le_mul hk (le_of_not_ge hg) (exp_pos _).le (by linarith)
  apply he.trans
  apply hi.trans
  simp only [sumScoreD,one_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ gramWeight d a)]
  exact le_rfl

theorem ResponsePlan.all_radii (P : ResponsePlan) (h : P.ready v X) (hc : CleanArray d X)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫_ℝ = 0)
    (hn : P.nets v (fun a => ⟪u,a⟫_ℝ) X) : Responsive X v u d P.rate P.ζ := by
  intro R hr w hw
  let i := ⌊R⌋₊
  have h₁ : R ≤ (i:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have h₂ : (i:ℝ)+1 ≤ 2*R := by
    have hi : (i:ℝ) ≤ R := Nat.floor_le (by linarith)
    linarith
  obtain ⟨I,hI,hi⟩ := P.responds h hu hv ho (hr.trans h₁) (hw.trans h₁) (hn i)
  refine ⟨I,hI,fun j hj => P.actual hr h₁ h₂ ?_ (hi j hj)⟩
  exact ((hc.rough v hu).bounded j).2.2.1


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {V U : ∀ d, F d} {α : ℝ}

theorem gaussian_responsive (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (ha : 3.9 ≤ α) (hu : α ≤ 4) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hv : ∀ᶠ d in atTop, ‖V d‖ = 1 ∧ ‖U d‖ ≤ 1 ∧ ⟪U d,V d⟫_ℝ = 0) :
    ∃ C ζ : ℝ, 1 ≤ C ∧ 0 < ζ ∧ ∀ᶠ s in trainingFilter F N,
      ∀ u, u = 0 ∨ u = U s.1 → Responsive s.2 (V s.1) u s.1 C ζ := by
  obtain ⟨P⟩ := response_plan
  refine ⟨P.rate,P.ζ,P.rate_bounds.1,P.positive,?_⟩
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have hn := positive_sample_limit (by linarith : 0 < α) hN
  have hV := hv.mono fun d h => h.1
  filter_upwards [hi.eventually hv,gaussian_clean hd ha hu hN,teacher_exceptions hV hn P.mass,
    teacher_fraction hV hn asym_open asym_nonempty,
    teacher_fraction hV hn (axis_open P.A) (axis_nonempty P.A),
    P.gaussian_nets V (fun _ a => ⟪(0 : _),a⟫_ℝ) hd ha hN,
    P.gaussian_nets V (fun d a => ⟪U d,a⟫_ℝ) hd ha hN] with s h hc h₁ h₂ h₃ h₄ h₅
  have hr : P.ready (V s.1) s.2 := ⟨hc.field,h₁,h₂,h₃⟩
  rintro u (rfl|rfl)
  · exact P.all_radii hr hc (by simp) h.1 (by simp) h₄
  · exact P.all_radii hr hc h.2.1 h.1 h.2.2 h₅

end
end GaussianComparison.Attention.Shortcut
