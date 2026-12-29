import GaussianComparison.Static.Crossing

/-! The density at zero and the limiting conditional expectation in the crossing formula. -/
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static
variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nontrivial IR] {N : ℕ} {A B : Matrix (IL × IR) (Fin (N+1)) ℝ}

omit [Fintype IL] [Fintype IR] [Nonempty IL] [Nontrivial IR] in
private lemma tie_nonempty (x y : IL × IR) (h : x.2 ≠ y.2) (hne : x ≠ y) :
    (tieSet x y hne).Nonempty := by
  let z := fun a : {a : IL × IR // a ≠ y} =>
    if a.val = x then (0 : ℝ) else if a.val.2 = x.2 ∨ a.val.2 = y.2 then -1 else 1
  refine ⟨z, ?_, ?_, ?_⟩
  · intro l hl _
    have ne : (l,x.2) ≠ x := fun e => hl (congrArg Prod.fst e)
    simp [z,ne]
  · intro l hl
    have ne : (l,y.2) ≠ x := fun e => h (congrArg Prod.snd e).symm
    simp [z,ne]
  · intro r hr hr'
    refine ⟨x.1, ?_⟩
    have ne : (x.1,r) ≠ x := fun e => hr (congrArg Prod.snd e)
    simp [z, hr,hr',ne]

private lemma pair_pos (f : IL × IR → ℝ) (nd : NonDegen A B) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (x₁ x₂ : IL × IR) (hr : x₁.2 ≠ x₂.2) (hx : x₁ ≠ x₂) :
    0 < crossingPair ((√t • A + √(1-t) • B) * (√t • A + √(1-t) • B)ᵀ) f x₁ x₂ hx := by
  have ht₀ := ht.1.le
  have ht₁ := ht.2.le
  have hpd : ∀ s ∈ Set.Icc t t, ((√s • A + √(1-s) • B) * (√s • A + √(1-s) • B)ᵀ).PosDef :=
    fun s hs => nd s ⟨ht.1.trans_le hs.1,hs.2.trans_lt ht.2⟩
  obtain ⟨C0, hC0, c0, hc0, henv⟩ := gaussDens_envelope A B f ht₀ ht₁ le_rfl hpd
  let Sigt : ℝ → Matrix (IL × IR) (IL × IR) ℝ := fun t => (√t • A + √(1 - t) • B) * (√t • A + √(1 - t) • B)ᵀ
  let envY : ∀ (x₂ : IL × IR), ({x : IL × IR // x ≠ x₂} → ℝ) → ℝ := fun x₂ y =>
    C0 * Real.exp (-c0 * ∑ z : {x : IL × IR // x ≠ x₂}, (y z - f z.1) ^ 2)
  have henvY_int : ∀ x₂, Integrable (envY x₂) volume := fun x₂ =>
    (integrable_exp_neg_sq_pi hc0 (fun z : {x : IL × IR // x ≠ x₂} => f z.1)).const_mul C0
  have hdens_le : ∀ s ∈ Set.Icc t t, ∀ x₂ y u, gaussDens (Sigt s) f (ins x₂ y u) ≤ envY x₂ y :=
    fun t htI x₂ y u => by
      refine (henv t htI (ins x₂ y u)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0.le
      have hsum_le : ∑ z : {x : IL × IR // x ≠ x₂}, (y z - f z.1) ^ 2 ≤
          ∑ x : IL × IR, (ins x₂ y u x - f x) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₂)]
        have hsub : ∑ z : {x : IL × IR // x ≠ x₂}, (y z - f z.1) ^ 2 =
            ∑ x ∈ Finset.univ.erase x₂, (ins x₂ y u x - f x) ^ 2 := by
          refine Finset.sum_bij (fun z _ => z.1) (fun z _ => Finset.mem_erase.2 ⟨z.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_erase.1 hx).1⟩, Finset.mem_univ _, rfl⟩)
            (fun z _ => by simp [ins, z.2])
        rw [hsub]; linarith [sq_nonneg (ins x₂ y u x₂ - f x₂)]
      nlinarith
  let D := fun y : {x : IL × IR // x ≠ x₂} → ℝ => gaussDens (Sigt t) f (ins x₂ y (y ⟨x₁,hx⟩))
  have hd : Continuous D := by
    refine (continuous_gaussDens _ _).comp (continuous_pi fun i => ?_)
    by_cases h : i = x₂ <;> simp only [ins, h, ↓reduceDIte] <;> fun_prop
  have hp (y) : 0 < D y := by
    have : 0 < (Sigt t).det := (nd t ht).det_pos
    unfold D gaussDens
    positivity
  have hi : Integrable D volume :=
    (henvY_int x₂).mono' hd.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_pos (hp y)]
      exact hdens_le t ⟨le_rfl,le_rfl⟩ _ _ _)
  have ho := isOpen_tieSet x₁ x₂ hx
  exact (integral_pos_iff_support_of_nonneg
    (Set.indicator_nonneg (fun y _ => (hp y).le)) (hi.indicator ho.measurableSet)).mpr
    ((ho.measure_pos volume (tie_nonempty _ _ hr hx)).trans_le
      (measure_mono fun y hy => by
        rw [Function.mem_support,Set.indicator_of_mem hy]
        exact (hp y).ne'))

theorem spacing_density_pos (f : IL × IR → ℝ) (nd : NonDegen A B) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < crossingJ (fun _ _ => 1) A B f t := by
  unfold crossingJ
  apply Finset.sum_pos
  · intro x _
    apply Finset.sum_pos'
    · intro y _
      split_ifs with h
      · exact mul_nonneg zero_le_one (pair_pos f nd ht _ _ h _).le
      · exact le_rfl
    · obtain ⟨r,hr⟩ := exists_ne x.2
      refine ⟨(x.1,r),mem_univ _,?_⟩
      rw [dite_eq_left (show x.2 ≠ (x.1,r).2 from hr.symm),one_mul]
      exact pair_pos f nd ht _ _ hr.symm _
  · exact univ_nonempty

/-- At a positive density the quotient has a genuine right limit. -/
theorem conditional_tie (f : IL × IR → ℝ) (P : IL × IR → IL × IR → ℝ)
    (nd : NonDegen A B) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    let d := crossingJ (fun _ _ => 1) A B f t
    let j := crossingJ P A B f t
    0 < d ∧ Tendsto (tieRatio f (fun _ _ => 1) A B t) (𝓝[>] 0) (𝓝 d) ∧
    Tendsto (fun h => tieRatio f P A B t h / tieRatio f (fun _ _ => 1) A B t h)
      (𝓝[>] 0) (𝓝 (j / d)) ∧ j = d * (j / d) := by
  have hd := spacing_density_pos f nd ht
  have hlim := tendsto_tieRatio (fun _ _ => 1) A B f ht.1.le ht.2.le (nd t ht)
  exact ⟨hd,hlim,(tendsto_tieRatio P A B f ht.1.le ht.2.le (nd t ht)).div hlim hd.ne',
    (mul_div_cancel₀ _ hd.ne').symm⟩
end GaussianComparison.Static
