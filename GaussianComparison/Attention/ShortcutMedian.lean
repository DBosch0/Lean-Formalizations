import GaussianComparison.Attention.ShortcutProbability
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory Filter Topology Set
noncomputable section

variable {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]

def middleValue (f : A → ℝ) := sInf {a : ℝ | 1/2 < μ.real {x | f x < a}}

private theorem majority (S : ℕ → Set A) (hs : Monotone S)
    (h : 1/2 < μ.real (⋃ n, S n)) : ∃ n, 1/2 < μ.real (S n) := by
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact (ht.eventually (lt_mem_nhds h)).exists

private theorem above_half (f : A → ℝ) : ∃ a, 1/2 < μ.real {x | f x < a} := by
  obtain ⟨n,hn⟩ := majority μ (fun n => {x | f x < (n:ℝ)})
    (fun i j h x hx => lt_of_lt_of_le (show f x < (i:ℝ) from hx) (Nat.cast_le.mpr h)) (by
      rw [show (⋃ n : ℕ, {x | f x < (n:ℝ)}) = univ by
        exact eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_gt (f x))]
      simp; norm_num)
  exact ⟨n,hn⟩

private theorem below_cut (f : A → ℝ) (a : ℝ) (h : 1/2 < μ.real {x | f x < a}) :
    ∃ b < a, 1/2 < μ.real {x | f x < b} := by
  let t := fun n : ℕ => a-1/((n:ℝ)+1)
  have ht : Monotone t := fun _ _ h => sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (by gcongr)) _
  obtain ⟨n,hn⟩ := majority μ (fun n => {x | f x < t n})
    (fun _ _ h _ hx => lt_of_lt_of_le hx (ht h)) (by
      refine h.trans_le (measureReal_mono ?_)
      intro x hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show f x < a from hx))
      exact mem_iUnion.mpr ⟨n,show f x < a-1/((n:ℝ)+1) by linarith⟩)
  exact ⟨t n,sub_lt_self _ (by positivity),hn⟩

theorem middleValue_halves {f : A → ℝ} (hf : Measurable f) :
    1/2 ≤ μ.real {x | f x ≤ middleValue μ f} ∧
    1/2 ≤ μ.real {x | middleValue μ f ≤ f x} := by
  let S := {a : ℝ | 1/2 < μ.real {x | f x < a}}
  have hs : S.Nonempty := above_half μ f
  have hb (a : ℝ) (h : 1/2 < μ.real {x | -f x < -a}) : a ∈ lowerBounds S := by
    intro b hB
    by_contra! hlt
    have he := measureReal_mono (μ := μ) (show {x | -f x < -a} ⊆ {x | f x < b}ᶜ from
      fun x hx hy => (not_lt_of_ge (hlt.trans (neg_lt_neg_iff.mp hx)).le) hy)
    rw [measureReal_compl (measurableSet_lt hf measurable_const),probReal_univ] at he
    change 1/2 < μ.real {x | f x < b} at hB
    linarith
  obtain ⟨a,ha⟩ := above_half μ (fun x => -f x)
  have hbb : BddBelow S := ⟨-a,hb _ (by simpa using ha)⟩
  constructor
  · by_contra! h
    have he : 1/2 < μ.real {x | -f x < -middleValue μ f} := by
      rw [show {x | -f x < -middleValue μ f} = {x | f x ≤ middleValue μ f}ᶜ by
        ext; simp,measureReal_compl (measurableSet_le hf measurable_const),probReal_univ]
      linarith
    obtain ⟨b,hb',hh⟩ := below_cut μ _ _ he
    have hl : -b ≤ middleValue μ f := le_csInf hs (hb _ (by simpa using hh))
    linarith
  · by_contra! h
    have he : 1/2 < μ.real {x | f x < middleValue μ f} := by
      rw [show {x | f x < middleValue μ f} = {x | middleValue μ f ≤ f x}ᶜ by
        ext; simp,measureReal_compl (measurableSet_le measurable_const hf),probReal_univ]
      linarith
    obtain ⟨b,hb',hh⟩ := below_cut μ _ _ he
    exact hb'.not_ge (csInf_le hbb hh)


theorem median_tail {f : A → ℝ} (hf : Measurable f) {δ K c : ℝ} (hd : δ ≤ 1/4)
    (h : ∀ z : ℝ, 0 ≤ z → μ.real {x | z*K ≤ |f x-c|} ≤ δ+2*exp (-z^2/2))
    {z : ℝ} (hz : 0 ≤ z) :
    μ.real {x | (z+4)*K ≤ |f x-middleValue μ f|} ≤ δ+2*exp (-z^2/2) := by
  have ht : μ.real {x | 4*K ≤ |f x-c|} < 1/2 := by
    refine (h 4 (by norm_num)).trans_lt ?_
    rw [show -(4:ℝ)^2/2 = -8 by norm_num,exp_neg]
    have he : (exp 8)⁻¹ ≤ 1/9 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 8])
    linarith
  obtain ⟨ha,hb⟩ := middleValue_halves μ hf
  have hm : |middleValue μ f-c| < 4*K := by
    apply abs_lt.mpr
    constructor
    · by_contra! he
      refine ht.not_ge (ha.trans (measureReal_mono ?_))
      intro x hx
      change f x ≤ middleValue μ f at hx
      exact (show 4*K ≤ -(f x-c) by linarith).trans (neg_le_abs _)
    · by_contra! he
      refine ht.not_ge (hb.trans (measureReal_mono ?_))
      intro x hx
      change middleValue μ f ≤ f x at hx
      exact (show 4*K ≤ f x-c by linarith).trans (le_abs_self _)
  refine (measureReal_mono ?_).trans (h z hz)
  intro x hx
  change (z+4)*K ≤ |f x-middleValue μ f| at hx
  change z*K ≤ |f x-c|
  rw [abs_sub_comm (middleValue μ f)] at hm
  linarith [abs_sub_le (f x) c (middleValue μ f)]

end
end GaussianComparison.Attention.Shortcut
