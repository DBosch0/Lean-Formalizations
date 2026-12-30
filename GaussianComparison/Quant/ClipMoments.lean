import Mathlib

namespace GaussianComparison.Quant.ClipMoments
open MeasureTheory ProbabilityTheory Real
noncomputable section
def law := (gaussianReal 0 1).prod (gaussianReal 0 1)
instance : IsProbabilityMeasure law := by unfold law; infer_instance

def loss (rd : ℝ → ℝ) (v t c : ℝ) (x : ℝ × ℝ) :=
  c*(rd (x.1 + √v*x.2) - x.1 - t*x.2)^2

def envelope (B V C : ℝ) (x : ℝ × ℝ) :=
  3*C*(B^2 + x.1^2 + V*x.2^2)

theorem dominate {rd : ℝ → ℝ} {B V C t c : ℝ} (hb : ∀ y, |rd y| ≤ B)
    (ht : t^2 ≤ V) (hc : |c| ≤ C) (v : ℝ) (x : ℝ × ℝ) :
    |loss rd v t c x| ≤ envelope B V C x := by
  unfold loss envelope
  rw [abs_mul,abs_pow, sq_abs,mul_assoc 3,mul_left_comm 3 C]
  refine mul_le_mul hc ?_ (sq_nonneg _) ((abs_nonneg _).trans hc)
  set y := rd (x.1 + √v*x.2)
  have hy : y^2 ≤ B^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg x.2),sq_nonneg (y+x.1),
    sq_nonneg (y+t*x.2),sq_nonneg (x.1-t*x.2)]

theorem square (B V C : ℝ) : MemLp (envelope B V C) 2 law := by
  have h : MemLp id 4 (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ:=0) (v:=1) 4)
  have hf : MemLp Prod.fst 4 law := h.comp_measurePreserving measurePreserving_fst
  have hs : MemLp Prod.snd 4 law := h.comp_measurePreserving measurePreserving_snd
  have : ENNReal.HolderTriple 4 4 2 := by
    constructor
    apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness) |>.mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have h1 : MemLp (Prod.fst * Prod.fst) 2 law := hf.mul hf
  have h2 : MemLp (Prod.snd * Prod.snd) 2 law := hs.mul hs
  unfold envelope
  simp only [pow_two]
  exact (((memLp_const (B*B)).add h1).add (h2.const_mul V)).const_mul (3*C)

def centre (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) := f x - ∫ z, f z ∂law

theorem moments {rd : ℝ → ℝ} (hr : Measurable rd) {B V C t c : ℝ}
    (hb : ∀ y, |rd y| ≤ B) (ht : t^2 ≤ V) (hc : |c| ≤ C) (v : ℝ) :
    let f := loss rd v t c
    Integrable f law ∧ Integrable (centre f) law ∧
    (∫ x, centre f x ∂law) = 0 ∧ Integrable (fun x => centre f x ^ 2) law ∧
    (∫ x, centre f x ^ 2 ∂law) ≤ ∫ x, envelope B V C x ^ 2 ∂law := by
  intro f
  have he := square B V C
  have hm : Measurable f := by unfold f loss; fun_prop
  have hf : MemLp f 2 law := he.mono hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      exact (dominate hb ht hc v x).trans (le_abs_self _))
  let a := ∫ x, f x ∂law
  have hi := hf.integrable (by norm_num)
  have hz : MemLp (centre f) 2 law := hf.sub (memLp_const a)
  refine ⟨hi,hz.integrable (by norm_num),?_,hz.integrable_sq,?_⟩
  · unfold centre
    rw [integral_sub hi (integrable_const _)]
    simp
  have hq : (∫ x, f x^2 ∂law) ≤ ∫ x, envelope B V C x^2 ∂law := by
    apply integral_mono hf.integrable_sq he.integrable_sq
    intro x
    change f x ^ 2 ≤ _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (dominate hb ht hc v x) _
  have hx : (fun x => centre f x ^ 2) = fun x => f x ^ 2 - (2*a)*f x + a^2 := by
    ext x; unfold centre a; ring
  have hiq : Integrable (fun x => f x ^ 2 - 2*a*f x) law := hf.integrable_sq.sub (hi.const_mul _)
  rw [hx,integral_add hiq (integrable_const _)]
  simp only [integral_sub hf.integrable_sq (hi.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold a
  nlinarith [sq_nonneg (∫ x, f x ∂law)]

end
end GaussianComparison.Quant.ClipMoments
