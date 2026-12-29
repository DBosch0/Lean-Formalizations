import GaussianComparison.Attention.ShortcutThreeResponse

/-! Paper VII, Theorem 6.3. Symmetries of the limiting Gaussian axes. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module
noncomputable section

abbrev zLaw := pairLaw (1/4)
def contrast (_ : FieldPair) : FieldPair := (1,-1)
def rawG (k : ℕ) := blockMoment zLaw id contrast contrast k
def rawC (k : ℕ) := blockMoment zLaw id id id k
def rawU (k : ℕ) := blockMoment fourLaw Prod.fst Prod.snd Prod.snd k

theorem z_mom : PairMom zLaw id := by
  have h := IsGaussian.memLp_id teacherLaw
  exact ⟨⟨by fun_prop,fun p hp => (h p hp).comp_measurePreserving measurePreserving_fst⟩,
    ⟨by fun_prop,fun p hp => (h p hp).comp_measurePreserving measurePreserving_snd⟩⟩

theorem contrast_mom : PairMom zLaw contrast := pair_constant _ _

theorem contrast_teacher (k : ℕ) : blockMoment zLaw id contrast id k = 0 := by
  have h : MeasurePreserving (fun x : ℝ => -x) teacherLaw teacherLaw :=
    ⟨by fun_prop,by rw [teacherLaw,gaussianReal_map_neg,neg_zero]⟩
  have he (z : FieldPair) : probePower id contrast k (-z) = probePower id contrast k z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [probePower,probe,ih,id_eq,blockMul,teacherField,teacherLogit,Prod.swap,
        Prod.fst_neg,Prod.snd_neg,show ∀ u v : ℝ, (-u)*(-u - -v) = u*(u-v) by intros; ring]
  let F := fun z : FieldPair => pairDot (probePower id contrast k z) z
  have hm : MeasurePreserving (fun z : FieldPair => -z) zLaw zLaw := h.prod h
  have ht := transferReal (g := F) hm
    ((contrast_mom.power continuous_id k).dot z_mom).aestronglyMeasurable
  have hn (z : FieldPair) : F (-z) = - F z := by
    unfold F
    rw [he]
    simp [pairDot,add_comm]
  simp only [hn,integral_neg] at ht
  change (∫ z, F z ∂zLaw) = 0
  linarith

theorem noise_law {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : Ω → FieldPair} (hq : MeasurePreserving q μ zLaw) (k : ℕ) :
    blockMoment (addPair μ) (oldPair q) Prod.snd Prod.snd k = rawU k := by
  let F := Prod.map q (id : FieldPair → FieldPair)
  have h : MeasurePreserving F (addPair μ) fourLaw := hq.prod (MeasurePreserving.id _)
  have he (w : Ω × FieldPair) : probePower (oldPair q) Prod.snd k w =
      probePower Prod.fst Prod.snd k (F w) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [probePower,probe,ih]; rfl
  unfold blockMoment starDot
  simp only [he]
  exact transferReal h (((fresh_mom zLaw).power (q := Prod.fst) continuous_fst k).dot
    (fresh_mom zLaw)).aestronglyMeasurable


def shiftedPos (g : ℝ) : Quad × FieldPair → FieldPair :=
  Prod.snd + g • oldPair (oldPair contrast)

theorem shifted_mom (g : ℝ) : PairMom (addPair fourLaw) (shiftedPos g) :=
  (fresh_mom fourLaw).plus (contrast_mom.lift.lift.scale g)

theorem shifted_old {x : Quad → FieldPair} (hx : PairMom fourLaw x) (g : ℝ) (k : ℕ) :
    blockMoment (addPair fourLaw) (oldPair Prod.fst) (oldPair x) (shiftedPos g) k =
      g * blockMoment fourLaw Prod.fst x (oldPair contrast) k := by
  unfold shiftedPos
  rw [moment_add (μ := addPair fourLaw) (z := g • oldPair (oldPair contrast)) (q := oldPair Prod.fst) (x := oldPair x)
      (continuous_fst.comp continuous_fst) hx.lift (fresh_mom fourLaw)
      (contrast_mom.lift.lift.scale g),fresh_probe hx continuous_fst,moment_scale,moment_old,zero_add]

theorem shifted_self (f g : ℝ) (k : ℕ) :
    blockMoment (addPair fourLaw) (oldPair Prod.fst) (shiftedPos f) (shiftedPos g) k =
      rawU k+f*g*rawG k := by
  have hq : Continuous (oldPair (Prod.fst : Quad → FieldPair)) := continuous_fst.comp continuous_fst
  have h1 : blockMoment (addPair fourLaw) (oldPair Prod.fst) Prod.snd (shiftedPos g) k = rawU k := by
    unfold shiftedPos
    rw [moment_add (μ := addPair fourLaw) (z := g • oldPair (oldPair contrast)) hq (fresh_mom fourLaw) (fresh_mom fourLaw)
        (contrast_mom.lift.lift.scale g),moment_scale,
        blockMoment_swap _ _ Prod.snd (oldPair _),fresh_probe (μ := fourLaw) (x := oldPair contrast) contrast_mom.lift continuous_fst,
        mul_zero,add_zero]
    exact noise_law measurePreserving_fst k
  rw [blockMoment_swap,show shiftedPos f = Prod.snd + f • oldPair (oldPair contrast) from rfl]
  rw [moment_add (z := f • oldPair (oldPair contrast)) hq (shifted_mom g) (fresh_mom fourLaw) (contrast_mom.lift.lift.scale f),
      blockMoment_swap _ _ _ Prod.snd,h1,moment_scale,blockMoment_swap _ _ _ (oldPair _),
      shifted_old (x := oldPair contrast) contrast_mom.lift]
  change _ + f * (g * blockMoment (addPair zLaw) (oldPair id) (oldPair contrast) (oldPair contrast) k) = _
  rw [moment_old,← mul_assoc]
  rfl

theorem shifted_teacher (g : ℝ) (k : ℕ) :
    blockMoment (addPair fourLaw) (oldPair Prod.fst) (oldPair Prod.fst) (shiftedPos g) k = 0 := by
  rw [shifted_old (x := Prod.fst) z_mom.lift]
  change g * blockMoment (addPair zLaw) (oldPair id) (oldPair id) (oldPair contrast) k = 0
  rw [moment_old,blockMoment_swap,contrast_teacher,mul_zero]

theorem shifted_residual (g : ℝ) (k : ℕ) :
    blockMoment (addPair fourLaw) (oldPair Prod.fst) (oldPair Prod.snd) (shiftedPos g) k = 0 := by
  rw [shifted_old (fresh_mom zLaw),blockMoment_swap]
  exact mul_eq_zero_of_right _ (fresh_probe contrast_mom continuous_id k)

variable {m : ℝ} (c l : ℝ) (hm : m ≠ 0)

theorem start_pos (g : ℝ) : (startLimit m c l hm).axis g 0 = shiftedPos g := by
  funext w
  simp [LimitState.axis,startLimit,LimitState.columns,shiftedPos,oldPair,contrast]

theorem start_sem (g : ℝ) : (startLimit m c l hm).axis g 1 = oldPair Prod.fst := by
  funext w
  simp [LimitState.axis,startLimit,LimitState.columns,oldPair,liftScores]

theorem start_res (g : ℝ) : (startLimit m c l hm).axis g 2 = oldPair Prod.snd := by
  funext w
  simp [LimitState.axis,startLimit,LimitState.columns,oldPair]
  rfl

theorem isolated_pos : IsolatedAxis (startLimit m c l hm) 0
    (fun x g k => rawU k+x*g*rawG k) := by
  intro x g k j _ _
  rw [start_pos]
  fin_cases j
  · change blockMoment _ _ _ ((startLimit m c l hm).axis g 0) k = _
    rw [start_pos]
    exact shifted_self x g k
  · change blockMoment _ _ _ ((startLimit m c l hm).axis g 1) k = 0
    rw [start_sem,blockMoment_swap]
    exact shifted_teacher x k
  · change blockMoment _ _ _ ((startLimit m c l hm).axis g 2) k = 0
    rw [start_res,blockMoment_swap]
    exact shifted_residual x k

theorem isolated_sem : IsolatedAxis (startLimit m c l hm) 1 (fun _ _ k => rawC k) := by
  intro x g k j _ _
  rw [start_sem]
  fin_cases j
  · change blockMoment _ _ _ ((startLimit m c l hm).axis g 0) k = 0
    rw [start_pos]
    exact shifted_teacher g k
  · change blockMoment (addPair fourLaw) (oldPair Prod.fst) _ ((startLimit m c l hm).axis g 1) k = rawC k
    rw [start_sem,moment_old]
    exact moment_old zLaw id id id k
  · change blockMoment (addPair fourLaw) (oldPair Prod.fst) _ ((startLimit m c l hm).axis g 2) k = 0
    rw [start_res,moment_old]
    exact fresh_probe z_mom continuous_id k

theorem start_noise {a : ℝ} (ha : 0 < a) (f ρ : ℝ) (k : ℕ) :
    ((startLimit m c l hm).advance 0 f ρ a ha).noiseMoment k = rawU k := by
  have h : MeasurePreserving (fun w : Quad × FieldPair => w.1.1) (addPair fourLaw) zLaw :=
    measurePreserving_fst.comp measurePreserving_fst
  exact noise_law h k
end
end GaussianComparison.Attention.Shortcut
