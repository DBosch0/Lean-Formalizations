import GaussianComparison.AMP.Stability
import GaussianComparison.AMP.Empirical

/-! Transfer from the ideal Gaussian rows to iterates close in mean square. -/
open MeasureTheory Filter Topology Matrix Finset
open scoped ENNReal NNReal
open GaussianComparison.Attention.Explore
noncomputable section
namespace GaussianComparison.AMP
variable {d : ℕ} {A : ℕ → Type} [∀ i, MeasurableSpace (A i)]
  {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)]
  {n : ℕ → ℕ} {s : ℕ → ℝ} {a : ℝ} {z : ∀ i, A i → Fin (n i) → Vec d}

private lemma dot_limit {X : Type} {l : Filter X} {I : X → Type} [∀ x, Fintype (I x)]
    {u v w : ∀ x, I x → ℝ} (h : Near l u v)
    {b c : ℝ} (hw : Tendsto (fun x => w x ⬝ᵥ w x) l (𝓝 b))
    (hv : Tendsto (fun x => v x ⬝ᵥ w x) l (𝓝 c)) :
    Tendsto (fun x => u x ⬝ᵥ w x) l (𝓝 c) := by
  have he := Z0.dot h (hw.eventually (ge_mem_nhds (lt_add_one b)))
  simpa only [sub_dotProduct, sub_add_cancel, zero_add] using he.add hv

private lemma unscale (hs : Sample μ n s a z) (ha : 0 < a)
    {f : ∀ x : Σ i, A i, Vec (n x.1)} {c : ℝ}
    (h : Tendsto (fun x => s x.1 ^ 2 * ∑ i, f x i) (complete μ) (𝓝 (a*c))) :
    Tendsto (fun x => (n x.1 : ℝ)⁻¹ * ∑ i, f x i) (complete μ) (𝓝 c) := by
  have hr := hs.ratio.comp (index_tendsto μ)
  have he := h.div hr ha.ne'
  rw [mul_div_cancel_left₀ _ ha.ne'] at he
  refine he.congr' ?_
  filter_upwards [hr.eventually (lt_mem_nhds ha)] with x hx
  change 0 < s x.1 ^ 2 * (n x.1 : ℝ) at hx
  have h0 := left_ne_zero_of_mul hx.ne'
  simp only [Pi.div_apply, Function.comp_apply, mul_div_mul_left _ _ h0, div_eq_inv_mul]

set_option maxHeartbeats 600000 in
theorem Sample.limit (hs : Sample μ n s a z) (ha : 0 < a)
    (D : Vec d →L[ℝ] Vec d) {ν : Measure (Vec d)} (hd : MeasurePreserving D (std d) ν)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ∀ i, Ω → Fin (n i) → Vec d} {y : ∀ i, A i → Fin (n i) → Vec d}
    (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (hlaw : ∀ i, P.map (x i) = (μ i).map (y i))
    (h : ∀ j, Near (complete μ) (fun t => s t.1 • fun r => y t.1 t.2 r j)
      (fun t => s t.1 • fun r => D (z t.1 t.2 r) j)) :
    ∀ᵐ ω ∂P, Cascade.W2Conv n (fun i => x i ω) ν := by
  have : IsProbabilityMeasure ν := by
    rw [← hd.map_eq, Measure.isProbabilityMeasure_map_iff hd.measurable.aemeasurable]; infer_instance
  have hm (j : Fin d) : MemLp (fun x => (D x j)^2) 4 (std d) := by
    have e := (coord_lip j).choose_spec.comp D.lipschitzWith
    simpa only [pow_two,Function.comp_apply] using prod_moment e e
  have hI : Integrable (fun y => 1 + ∑ j, y j ^ 2) ν := by
    refine Integrable.add (integrable_const (1 : ℝ)) (integrable_finsetSum (f := fun j (y : Vec d) => y j ^ 2) univ fun j _ => ?_)
    rw [← hd.map_eq, integrable_map_measure ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable hd.measurable.aemeasurable]
    exact (hm j).integrable (by norm_num)
  refine transfer_rows hs.pos hI hx hy hlaw ?_ ?_
  · intro f K M hf _
    have hl := hf.comp D.lipschitzWith
    have he := rows hs.pos hs.summable z hs.law hl.continuous.measurable
      (moments hl (by simp : (4 : ℝ≥0∞) ≠ ∞))
    have hr := hs.ratio.comp (index_tendsto μ)
    let w := fun t : Σ i, A i => s t.1 • (1 : Vec (n t.1))
    have hw : Tendsto (fun t => w t ⬝ᵥ w t) (complete μ) (𝓝 a) := by
      refine hr.congr fun t => ?_
      simp [w,dotProduct]; ring
    have hn := Near.lip (X := Σ i, A i) (I := fun t => Fin (n t.1)) (s := fun t => s t.1) (v := fun t => y t.1 t.2)
      (w := fun t r => D (z t.1 t.2 r)) h hf
    rw [← hd.map_eq, integral_map hd.measurable.aemeasurable hf.continuous.measurable.aestronglyMeasurable]
    apply unscale hs ha (f := fun t r => f (y t.1 t.2 r))
    have eq (t : Σ i, A i) (u : Vec (n t.1)) :
        (s t.1 • u) ⬝ᵥ w t = s t.1 ^ 2 * ∑ i, u i := by
      simp only [w,smul_dotProduct,dotProduct_smul,smul_eq_mul]
      simp [dotProduct]; ring
    simp_rw [← eq]
    refine dot_limit hn hw ((hr.mul he).congr fun t => ?_)
    rw [eq]
    have hn0 : (n t.1 : ℝ) ≠ 0 := by exact_mod_cast (hs.pos _).ne'
    simp only [Function.comp_apply]; field_simp
  · intro j
    let u := fun t : Σ i, A i => s t.1 • fun r => y t.1 t.2 r j
    let v := fun t : Σ i, A i => s t.1 • fun r => D (z t.1 t.2 r) j
    have eq (t : Σ i, A i) (q : Vec (n t.1)) :
        (s t.1 • q) ⬝ᵥ (s t.1 • q) = s t.1 ^ 2 * ∑ i, (q i)^2 := by
      rw [smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul,dotProduct,pow_two]; ring
    have hv : Tendsto (fun t => v t ⬝ᵥ v t) (complete μ) (𝓝 (a * ∫ x, (x j)^2 ∂ν)) := by
      rw [← hd.map_eq, integral_map hd.measurable.aemeasurable ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable]
      refine ((hs.ratio.comp (index_tendsto μ)).mul
        (rows hs.pos hs.summable z hs.law (by fun_prop) (hm j))).congr fun t => ?_
      unfold v; rw [eq]
      have hn0 : (n t.1 : ℝ) ≠ 0 := by exact_mod_cast (hs.pos _).ne'
      simp only [Function.comp_apply]; field_simp
    have h1 := dot_limit (h j) hv hv
    have h3 := (show Z0 (complete μ) (fun t => u t - v t) from h j)
    apply unscale hs ha (f := fun t r => (y t.1 t.2 r j)^2)
    have ht := (Tendsto.add h3 (h1.const_mul 2)).sub hv
    rw [zero_add, two_mul, add_sub_cancel_right] at ht
    refine ht.congr fun t => ?_
    rw [← eq t (fun r => y t.1 t.2 r j)]
    change (u t - v t) ⬝ᵥ (u t - v t) + 2 * (u t ⬝ᵥ v t) - v t ⬝ᵥ v t = u t ⬝ᵥ u t
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (v t) (u t)]; ring

end GaussianComparison.AMP
