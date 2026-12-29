import GaussianComparison.Attention.ShortcutEmpirical
import GaussianComparison.Attention.ShortcutExpansion

/-! Paper VII. All finite moments of the exact empirical Taylor coefficients. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal
noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [SecondCountableTopology Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

structure Moments (μ : Measure Ω) (f : Ω → A) : Prop where
  cont : Continuous f
  lp : ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp f p μ

private theorem twice (p : ℝ≥0∞) : ENNReal.HolderTriple (2*p) (2*p) p := by
  constructor
  rw [← two_mul,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [NormedSpace ℝ A] in
theorem constantMom (μ : Measure Ω) [IsProbabilityMeasure μ] (a : A) :
    Moments μ (fun _ => a) := ⟨continuous_const,fun _ _ => memLp_const _⟩

variable {x y : Ω → A} {z : Ω → B} {f g : Ω → ℝ}

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] [NormedSpace ℝ A] in
theorem Moments.plus (hx : Moments μ x) (hy : Moments μ y) :
    Moments μ (fun a => x a + y a) :=
  ⟨hx.cont.add hy.cont,fun p hp => (hx.lp p hp).add (hy.lp p hp)⟩

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] [NormedSpace ℝ A] in
theorem Moments.minus (hx : Moments μ x) (hy : Moments μ y) :
    Moments μ (fun a => x a - y a) :=
  ⟨hx.cont.sub hy.cont,fun p hp => (hx.lp p hp).sub (hy.lp p hp)⟩

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] [NormedSpace ℝ A] in
private theorem Moments.negate (hx : Moments μ x) :
    Moments μ (fun a => -x a) :=
  ⟨hx.cont.neg,fun p hp => (hx.lp p hp).neg⟩

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] in
private theorem Moments.scale (hf : Moments μ f) (hx : Moments μ x) :
    Moments μ (fun a => f a • x a) := by
  refine ⟨hf.cont.smul hx.cont,fun p hp => ?_⟩
  have := twice p
  have h := ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hp
  exact (hf.lp _ h).smul (hx.lp _ h)

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] in
theorem Moments.times (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun a => f a * g a) := hf.scale hg

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] [NormedSpace ℝ A] in
private theorem Moments.norms (hx : Moments μ x) :
    Moments μ (fun a => ‖x a‖) :=
  ⟨hx.cont.norm,fun p hp => (hx.lp p hp).norm⟩

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] in
theorem Moments.powers (hf : Moments μ f) (n : ℕ) :
    Moments μ (fun a => f a ^ n) := by
  induction n with
  | zero => simpa using constantMom μ (1:ℝ)
  | succ n ih => simpa only [pow_succ] using ih.times hf

omit [IsProbabilityMeasure μ] [NormedSpace ℝ A] [NormedSpace ℝ B] in
private theorem Moments.pair (hx : Moments μ x) (hz : Moments μ z) :
    Moments μ (fun a => (x a,z a)) := by
  have h := hx.cont.prodMk hz.cont
  refine ⟨h,fun p hp => ((hx.lp p hp).norm.add (hz.lp p hp).norm).mono'
    h.aestronglyMeasurable (ae_of_all _ fun a => ?_)⟩
  change max ‖x a‖ ‖z a‖ ≤ ‖x a‖ + ‖z a‖
  exact max_le (le_add_of_nonneg_right (norm_nonneg (z a))) (le_add_of_nonneg_left (norm_nonneg (x a)))

omit [IsProbabilityMeasure μ] in
private theorem Moments.tensor {L : Ω → A →L[ℝ] ℝ} (hl : Moments μ L) (hz : Moments μ z) :
    Moments μ (fun a => (L a).smulRight (z a)) := by
  have h : Continuous (fun a => (L a).smulRight (z a)) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ A B).continuous₂.comp (hl.cont.prodMk hz.cont)
  refine ⟨h,fun p hp => ((hl.norms.times hz.norms).lp p hp).mono'
    h.aestronglyMeasurable (ae_of_all _ fun a => ?_)⟩
  exact le_of_eq (ContinuousLinearMap.norm_smulRight_apply _ _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X P : Ω → E}

omit [IsProbabilityMeasure μ] in
private theorem Moments.dual (hx : Moments μ X) :
    Moments μ (fun a => innerSL ℝ (X a)) := by
  have h := (innerSL ℝ).continuous.comp hx.cont
  refine ⟨h,fun p hp => (hx.lp p hp).norm.mono' h.aestronglyMeasurable
    (ae_of_all _ fun a => ?_)⟩
  exact ((innerSL ℝ).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ))

omit [IsProbabilityMeasure μ] in
private theorem Moments.sym (hx : Moments μ X) (hp : Moments μ P) :
    Moments μ (fun a => symOp (X a) (P a)) :=
  (hx.dual.tensor hp).plus (hp.dual.tensor hx)


private theorem Moments.third (hx : Moments μ X) (hp : Moments μ P) (hf : Moments μ f) :
    Moments μ (fun a => rowThird (X a) (P a) (f a)) := by
  simp only [rowThird,div_eq_mul_inv]
  exact (hf.negate.times (constantMom μ _)).scale
    (hx.dual.tensor (hp.dual.tensor (hx.sym hp)))

omit [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [InnerProductSpace ℝ E] in
private theorem Moments.envelope (hx : Moments μ X) (hp : Moments μ P) (hf : Moments μ f) :
    Moments μ (fun a => rowEnvelope (X a) (P a) (f a)) := by
  simp only [rowEnvelope,div_eq_mul_inv,← Real.norm_eq_abs]
  exact (hf.norms.times ((hx.norms.times hp.norms).powers 3)).times (constantMom μ _)

private theorem Moments.coeff {D : Ω → Example E}
    (hx : Moments μ (fun a => (D a).x)) (hy : Moments μ (fun a => (D a).y))
    (hk : Moments μ (fun a => (D a).k)) (ht : Moments μ (fun a => (D a).t))
    (hs : Moments μ (fun a => (D a).s)) (u : E) :
    Moments μ (fun a => coefficients (D a) u) := by
  have hu := constantMom μ u
  have hp := (hx.minus hy).plus (constantMom μ (2 • u))
  have hw := ((ht.scale hx).minus (hs.scale hy)).plus ((ht.plus hs).scale hu)
  have hh : Moments μ (fun a => (D a).hess u) := by
    simp only [Example.hess,div_eq_mul_inv]
    exact (hk.negate.times (constantMom μ _)).scale (hp.sym hw)
  have hc := ((hx.plus hu).third hp hk).plus ((hy.minus hu).third hp.negate hk)
  have he := ((hx.plus hu).envelope hp hk).plus ((hy.minus hu).envelope hp.negate hk)
  exact ((constantMom μ (-2:ℝ)).scale hh).pair (hc.pair he)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The random inputs to tokenLaw are standard normals. The token vectors use s = 1/2. -/
def gaussianExample (v : E) (d : ℝ) (p : E × E) : Example E :=
  let x := (1/2:ℝ) • p.1
  let y := (1/2:ℝ) • p.2
  ⟨x,y,‖x-y‖^2/d,targetField v p,targetField v p.swap⟩

theorem gaussian_coefficients (v : E) (d : ℝ) (g : Bool → E) (b : Bool)
    (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (sampleCoefficients (gaussianExample v d) g b) q (tokenLaw E) := by
  have hx : Moments (tokenLaw E) (fun p => (1/2:ℝ) • p.1) :=
    ⟨by fun_prop,fun p hp =>
      ((IsGaussian.memLp_id (stdGaussian E) p hp).comp_measurePreserving
        measurePreserving_fst).const_smul _⟩
  have hy : Moments (tokenLaw E) (fun p => (1/2:ℝ) • p.2) :=
    ⟨by fun_prop,fun p hp =>
      ((IsGaussian.memLp_id (stdGaussian E) p hp).comp_measurePreserving
        measurePreserving_snd).const_smul _⟩
  have ht : Moments (tokenLaw E) (targetField v) := by
    refine ⟨target_cont v,fun p hp => (memLp_const (1/2:ℝ)).mono'
      (target_cont v).aestronglyMeasurable (ae_of_all _ fun x => ?_)⟩
    rw [Real.norm_eq_abs]
    exact target_bound _ _
  have hs : Moments (tokenLaw E) (fun x => targetField v x.swap) :=
    ⟨ht.cont.comp continuous_swap,fun p hp =>
      (ht.lp p hp).comp_measurePreserving Measure.measurePreserving_swap⟩
  have hk : Moments (tokenLaw E) (fun a => ‖(1/2:ℝ) • a.1 - (1/2:ℝ) • a.2‖^2/d) := by
    simp only [div_eq_mul_inv]
    exact ((hx.minus hy).norms.powers 2).times (constantMom _ _)
  exact (Moments.coeff (D := gaussianExample v d) hx hy hk ht hs (g b)).lp q hq


open Filter Topology

def positionGate (u : E) (b : Bool) := if b then u else 0

def gaussianReference (u v : E) (d : ℝ) :=
  reference (tokenLaw E) (gaussianExample v d) (positionGate u)

/-- Deterministic remaining conditions on the finite-dimensional expectation. -/
def referenceReady (u v w : E) (d : ℝ) :=
  ∃ c k : ℝ, 0 < c ∧ 0 < k ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 0.01 →
    ∃ G : Growing E, c ≤ G.y w ∧ k ≤ G.K*G.y w*(G.m w)^2 ∧
    (∀ x, |G.y x| = |⟪v,x⟫_ℝ|) ∧
    (∀ x b, G.M x b = coeffStep ρ (gaussianReference u v d b) x) ∧
    (∀ x b, G.P x b = G.y ((gaussianReference u v d b).2.1 x x x))

theorem gaussian_growing (u v w : E) (d : ℝ) (h : referenceReady u v w d) :
    ∃ V : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n : ℕ, (1/ε)^5 ≤ (n:ℝ) →
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 0.01 →
    (sampleLaw (tokenLaw E) n).real {p | failsOrder (innerSL ℝ v).toLinearMap
      (sampleStep (gaussianExample v d) (positionGate u) ρ p) w ε} ≤
      V * ε^(0.004:ℝ) := by
  obtain ⟨c,k,hc,hk,hg⟩ := h
  obtain ⟨V,hV⟩ := empirical_growing
    (fun b => gaussian_coefficients v d (positionGate u) b 2 (by norm_num))
    (fun p => target_bound v p) (fun p => target_bound v p.swap) w hc hk
  refine ⟨V,?_⟩
  filter_upwards [hV] with ε he
  intro n hn ρ hρ hρ'
  obtain ⟨G,hy,hp,heq,hM,hP⟩ := hg ρ hρ hρ'
  have h' := he n hn G ρ hy hp hM hP
  simp only [failsOrder,heq] at h'
  exact h'


theorem growing_under_reference (u v w : E) (d : ℝ) (hd : 0 < d)
    (h : referenceReady u v w d) :
    ∃ V : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n : ℕ, (1/ε)^5 ≤ (n:ℝ) →
    (sampleLaw (tokenLaw E) n).real {p | failsOrder (innerSL ℝ v).toLinearMap
      (sampleStep (gaussianExample v d) (positionGate u) (0.01/(n/d)) p) w ε} ≤
      V * ε^(0.004:ℝ) := by
  obtain ⟨V,hV⟩ := gaussian_growing u v w d h
  refine ⟨V,?_⟩
  have ht : Tendsto (fun ε : ℝ => 1/ε) (𝓝[>] 0) atTop := by
    simpa [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [hV,ht.eventually (eventually_ge_atTop (max d 1))] with ε he hh
  intro n hn
  have hn' : d ≤ (n:ℝ) := (le_max_left _ _).trans (hh.trans
    ((le_self_pow₀ ((le_max_right _ _).trans hh) (by decide : 5 ≠ 0)).trans hn))
  have ha : 1 ≤ (n:ℝ)/d := (one_le_div hd).mpr hn'
  apply he n hn _ (by positivity)
  exact (div_le_self (by norm_num) ha)

end
end GaussianComparison.Attention.Shortcut
