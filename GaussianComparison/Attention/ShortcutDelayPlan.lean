import GaussianComparison.Attention.ShortcutDelayCaps
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section

def patchMass (S : Set (ℝ × ℝ)) := (pairLaw (1/4)).real S/2

structure ResponsePlan where
  M : ℝ
  A : ℝ
  σ : ℝ
  B : ℝ
  Z : ℝ
  ζ : ℝ
  box : 1 ≤ M
  mass : 0.995 < (pairLaw (1/4)).real {z | teacherBox M z}
  axis : 12 ≤ A
  small : 20*12^2 ≤ patchMass asymPatch*0.000001^2*A^2
  angle : 0 < σ
  upper : σ ≤ 0.25
  close : 80*σ^2 ≤ patchMass (axisPatch A)
  width : 200 ≤ B
  large : A+2 ≤ B
  exponent : 1000*B^2 ≤ Z
  cost : 100*flatCost σ M ≤ Z
  positive : 0 < ζ
  rare : ζ ≤ 0.238
  first : ζ ≤ patchMass asymPatch/2
  second : ζ ≤ patchMass (axisPatch A)/2

theorem response_plan : Nonempty ResponsePlan := by
  obtain ⟨M,hM,hm⟩ := teacher_mass
  have hp : 0 < patchMass asymPatch := half_pos (teacher_open asym_open asym_nonempty)
  let A := max 12 (√(20*12^2/(patchMass asymPatch*0.000001^2)))
  have ha : 12 ≤ A := le_max_left _ _
  have he : 20*12^2 ≤ patchMass asymPatch*0.000001^2*A^2 := by
    rw [mul_comm _ (A^2),← div_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_iff.mp (show √(20*12^2/(patchMass asymPatch*0.000001^2)) ≤ A
      from le_max_right _ _)).2
  have hq : 0 < patchMass (axisPatch A) := half_pos (teacher_open (axis_open A) (axis_nonempty A))
  let σ := min 0.25 (√(patchMass (axisPatch A)/80))
  have hs : 0 < σ := by unfold σ; positivity
  have hh : 80*σ^2 ≤ patchMass (axisPatch A) := by
    have hi := pow_le_pow_left₀ hs.le (show σ ≤ √(patchMass (axisPatch A)/80) from min_le_right _ _) 2
    rw [sq_sqrt (by positivity)] at hi
    linarith
  let B := max 200 (A+2)
  let Z := max (1000*B^2) (100*flatCost σ M)
  let ζ := min 0.238 (min (patchMass asymPatch/2) (patchMass (axisPatch A)/2))
  exact ⟨⟨M,A,σ,B,Z,ζ,hM,hm,ha,he,hs,min_le_left _ _,hh,le_max_left _ _,le_max_right _ _,
    le_max_left _ _,le_max_right _ _,by unfold ζ; positivity,min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : TrainingPairs E n} {u v w : E} {R : ℝ}

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem ManyIn.weaken {S T : Set (E × E)} {a b : ℝ}
    (h : ManyIn S a X) (hb : b ≤ a) (hs : S ⊆ T) : ManyIn T b X := by
  obtain ⟨I,hi,hI⟩ := h
  exact ⟨I,(mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)).trans hi,fun i h => hs (hI i h)⟩

def ResponsePlan.ready (P : ResponsePlan) (v : E) (X : TrainingPairs E n) :=
  FieldBound X 1.14 ∧ (¬ ManyIn {a | ¬teacherBox P.M (readPair v a)} 0.01 X) ∧
    ManyIn {a | readPair v a ∈ asymPatch} (patchMass asymPatch) X ∧
    ManyIn {a | readPair v a ∈ axisPatch P.A} (patchMass (axisPatch P.A)) X

theorem ResponsePlan.responds (P : ResponsePlan) (h : P.ready v X)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫_ℝ = 0)
    (hr : 1 ≤ R) (hw : ‖w‖ ≤ R)
    (hn : NearResponsive v (fun a => ⟪u,a⟫_ℝ) P.σ P.M (P.B*R) (P.Z*R^2) X) :
    ManyIn {a | Responds v u w (P.B*R) (exp (-(P.Z*R^2))) a} P.ζ X := by
  have he := mul_le_mul_of_nonneg_right P.width (by linarith : 0 ≤ R)
  have hb : 1 ≤ P.B*R := by linarith
  have hz : 1000*(P.B*R)^2 ≤ P.Z*R^2 := by
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right P.exponent (sq_nonneg _)
  by_cases hs : P.A*‖w‖ < 12
  · have hp : 0 < P.A := by linarith [P.axis]
    have hi : 20*‖w‖^2 ≤ patchMass asymPatch*0.000001^2 := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < P.A^2)
      linarith only [P.small,pow_le_pow_left₀ (by positivity) hs.le 2]
    exact (h.1.small_many hu hb hz hi h.2.2.1).weaken P.first (Set.Subset.refl _)
  by_cases hd : SeparatedDir v w P.σ
  · exact (hn.many h.1 hu hw hd hr he hz h.2.1).weaken P.rare (Set.Subset.refl _)
  have hi := mul_le_mul P.large hw (norm_nonneg _) (by linarith [P.width])
  exact (h.1.cap_many hu hv ho P.angle P.upper hd P.axis (le_of_not_gt hs) hi hb hz
    P.close h.2.2.2).weaken P.second (Set.Subset.refl _)

end
end GaussianComparison.Attention.Shortcut
