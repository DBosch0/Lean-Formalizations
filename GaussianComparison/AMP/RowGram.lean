import GaussianComparison.AMP.History
import GaussianComparison.AMP.Complete
import GaussianComparison.AMP.Frames

/-! Empirical Gram limits for messages and innovations in the auxiliary model. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal NNReal
noncomputable section
namespace GaussianComparison.AMP
variable {K d : ℕ} {A : ℕ → Type} [∀ i, MeasurableSpace (A i)]
  {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)]
  {n : ℕ → ℕ} {s : ℕ → ℝ} {a : ℝ}

structure Sample (μ : ∀ i, Measure (A i)) (n : ℕ → ℕ) (s : ℕ → ℝ) (a : ℝ)
    (z : ∀ i, A i → Fin (n i) → Vec d) : Prop where
  pos : ∀ i, 0 < n i
  summable : Summable (fun i => 1 / (n i : ℝ)^2)
  law : ∀ i, MeasurePreserving (z i) (μ i) (Measure.pi fun _ => std d)
  ratio : Tendsto (fun i => s i ^ 2 * n i) atTop (𝓝 a)

variable {z : ∀ i, A i → Fin (n i) → Vec d}

def batch (s : ℕ → ℝ) (z : ∀ i, A i → Fin (n i) → Vec d)
    (f : Fin K → Vec d → ℝ) (x : Σ i, A i) (j : Fin K) : Vec (n x.1) :=
  s x.1 • fun r => f j (z x.1 x.2 r)

lemma prod_moment {f g : Vec d → ℝ} {c e : ℝ≥0}
    (hf : LipschitzWith c f) (hg : LipschitzWith e g) :
    MemLp (fun x => f x * g x) 4 (std d) := by
  have : ENNReal.HolderTriple 8 8 4 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]; norm_num⟩
  exact (moments hf (by simp : (8 : ℝ≥0∞) ≠ ∞)).fun_mul (moments hg (by simp : (8 : ℝ≥0∞) ≠ ∞))

lemma Sample.gram (hs : Sample μ n s a z) (f g : Fin K → Vec d → ℝ)
    (hf : ∀ i, ∃ c, LipschitzWith c (f i)) (hg : ∀ i, ∃ c, LipschitzWith c (g i))
    {C : Sq K} (hc : ∀ i j, C i j = a * ∫ x, f i x * g j x ∂std d) :
    Gram (complete μ) (batch s z f) (batch s z g) C := by
  intro i j
  obtain ⟨_, hi⟩ := hf i
  obtain ⟨_, hj⟩ := hg j
  rw [hc]
  refine ((hs.ratio.comp (index_tendsto μ)).mul (rows hs.pos hs.summable z hs.law
    (hi.continuous.measurable.mul hj.continuous.measurable) (prod_moment hi hj))).congr ?_
  intro x
  have hn : (n x.1 : ℝ) ≠ 0 := by exact_mod_cast (hs.pos _).ne'
  simp only [Function.comp_apply, batch, smul_dotProduct, dotProduct_smul, smul_eq_mul, Pi.mul_apply]
  field_simp
  rfl

abbrev Rule := ∀ j : ℕ, Vec (j+1) → ℝ

def message (F : Rule) (D : Vec d →L[ℝ] Vec d) (i : Fin K) (x : Vec d) :=
  F i (historyMap i D x)

lemma message_lip {F : Rule} (hf : ∀ i, ∃ c, LipschitzWith c (F i))
    (D : Vec d →L[ℝ] Vec d) (i : Fin K) : ∃ c, LipschitzWith c (message F D i) := by
  obtain ⟨_,h⟩ := hf i
  exact ⟨_, h.comp (historyMap i D).lipschitzWith⟩

lemma Sample.messages (hs : Sample μ n s a z) (F : Rule) (hf : ∀ i, ∃ c, LipschitzWith c (F i))
    (D : Vec d →L[ℝ] Vec d) {ν : Measure (Vec d)} (hd : MeasurePreserving D (std d) ν)
    {C : Sq K} (hc : ∀ i j : Fin K, C i j = a * ∫ x, F i (Cascade.rs i x) * F j (Cascade.rs j x) ∂ν) :
    Gram (complete μ) (batch s z (message F D)) (batch s z (message F D)) C := by
  refine hs.gram _ _ (message_lip hf D) (message_lip hf D) fun i j => ?_
  have hm (r : Fin K) : Measurable (fun x : Vec d => F r (Cascade.rs r x)) := by
    have e : Cascade.rs (d := d) r = historyMap r (ContinuousLinearMap.id ℝ _) := by
      funext x; exact (prefix_eq r (ContinuousLinearMap.id ℝ (Vec d)) x).symm
    rw [e]; exact (hf r).choose_spec.continuous.measurable.comp (historyMap _ _).continuous.measurable
  rw [hc, ← hd.map_eq, integral_map hd.measurable.aemeasurable (show AEStronglyMeasurable (fun x => F i (Cascade.rs i x) * F j (Cascade.rs j x)) ((std d).map D) from ((hm i).mul (hm j)).aestronglyMeasurable)]
  simp only [message, prefix_eq]

lemma coord_lip (i : Fin d) : ∃ c, LipschitzWith c (fun x : Vec d => x i) :=
  ⟨_, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).lipschitzWith⟩

lemma Sample.noises (hs : Sample μ n s a z) (e : Fin K → Fin d) :
    Gram (complete μ) (batch s z (fun i x => x (e i))) (batch s z (fun i x => x (e i)))
      (Matrix.of fun i j => a * (if e i = e j then 1 else 0)) := by
  refine hs.gram _ _ (fun i => coord_lip _) (fun i => coord_lip _) fun i j => ?_
  simp [std, cov_coord]

lemma Sample.crossY {z : ∀ i, A i → Fin (n i) → Vec K} (hs : Sample μ n s a z)
    (G : Rule) (hg : ∀ i, ∃ c, LipschitzWith c (G i)) {C : Sq K} (T : Factor C) (hc : C.PosDef)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ j < K, ∀ i : Fin (j+1), b j i = a * ∫ x, fderiv ℝ (G j) (Cascade.rs j x) (Pi.single i 1) ∂Limit.gaussCov C) :
    Gram (complete μ) (batch s z (message G (histY T))) (batch s z (fun i x => x i)) (coeff K b * T.L) := by
  refine hs.gram _ _ (message_lip hg _) coord_lip fun i j => ?_
  exact (steinY T hc i (hg i).choose_spec b a (hb i i.isLt) j).symm

lemma Sample.crossU {z : ∀ i, A i → Fin (n i) → Vec (K+1)} (hs : Sample μ n s 1 z)
    (G : Rule) (hg : ∀ i, ∃ c, LipschitzWith c (G i)) {C : Sq K} (T : Factor C) (hc : C.PosDef)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ j < K, ∀ i : Fin (j+1), b j i = ∫ x, fderiv ℝ (G j) (Cascade.rs j x) (Pi.single i 1) ∂Cascade.lawU C) :
    Gram (complete μ) (batch s z (message G (histU T))) (batch s z (fun i x => x i.succ)) (lag K b * T.L) := by
  refine hs.gram _ _ (message_lip hg _) (fun i => coord_lip i.succ) fun i j => ?_
  rw [one_mul]
  exact (steinU T hc i (hg i).choose_spec b (hb i i.isLt) j).symm

end GaussianComparison.AMP
