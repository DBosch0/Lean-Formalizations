import GaussianComparison.Attention.ShortcutDelayRotation
import GaussianComparison.Attention.ShortcutDelayGate
namespace GaussianComparison.Attention.Shortcut
open Module Metric Real MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n d t : ℕ} {u v h g : E} {r C β ζ : ℝ} {X : TrainingPairs E n} {w : ℕ → E}

def UniformFresh (Z : Fin n → Example E) (u v h : E) (r C δ D : ℝ) :=
  ∀ w, FollowsGates Z r u h w → ∀ t : ℕ, (t:ℝ) ≤ δ*D →
    ∀ g, g = 0 ∨ g = u → novelty v w t * exp (-C*runRadius w t^2) ≤
      infDist (update Z r g (w t)) (historySpace v w (t+1) : Set E)

theorem UniformFresh.restrict {Z : Fin n → Example E} {δ D : ℝ}
    (hf : UniformFresh Z u v h r C δ D) : AllFresh Z u v h r C δ D :=
  fun w hw t ht _ => hf w hw t ht

def gateList (u : E) (b : Fin d → Bool) (j : ℕ) :=
  if hj : j < d then if b ⟨j,hj⟩ then u else 0 else 0

theorem gate_prefix (hw : FollowsGates (sampleDesign v d X) r u h w)
    (ht : t < d) (hg : g = 0 ∨ g = u) :
    ∃ b : Fin d → Bool, gateList u b t = g ∧
      ∀ j ≤ t, gatePath v d X h r (gateList u b) j = w j := by
  classical
  choose U hU hu using hw.2
  let V := fun j => if j = t then g else U j
  let b := fun j : Fin d => decide (V j = u)
  have he (j : ℕ) (hj : j < d) : gateList u b j = V j := by
    have hv : V j = 0 ∨ V j = u := by unfold V; split; exact hg; exact hU j
    simp only [gateList,dite_eq_left hj,b,decide_eq_true_eq]
    split
    · exact (by assumption : V j = u).symm
    · exact (hv.resolve_right (by assumption)).symm
  refine ⟨b,by rw [he t ht]; simp [V],?_⟩
  intro j hj
  induction j with
  | zero => exact hw.1.symm
  | succ j ih =>
    rw [gatePath,ih (by omega),he j (by omega),show V j = U j from ite_eq_right (by omega),← hu]

def PathTest (X : TrainingPairs E n) (v u h : E) (r C β ζ : ℝ) (d : ℕ) :=
  ∀ b : Fin d → Bool, ∀ j : Fin d, (j.val:ℝ) ≤ β/100*d →
    ¬ delayTrial v d C β ζ h r (gateList u b) j X


theorem PathTest.uniform (hp : PathTest X v u h r C β ζ d) (hb : β ≤ 0.0000000001)
    (hd : 4 ≤ (d:ℝ))
    (hs : ∀ g, g = 0 ∨ g = u → Responsive X v g d C ζ) :
    UniformFresh (sampleDesign v d X) u v h r (delayRate C β) (β/100) d := by
  intro w hw t ht g hg
  have hi : t < d := by
    exact_mod_cast (show (t:ℝ) < d by nlinarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg d)])
  obtain ⟨b,he,hf⟩ := gate_prefix hw hi hg
  let z := gatePath v d X h r (gateList u b)
  have hj : z (t+1) = update (sampleDesign v d X) r g (w t) := by
    unfold z
    rw [gatePath,hf t le_rfl,he]
  have hh := history_same (t := t+1) v (w := z) (z := w) (fun i hi => hf i (Nat.le_of_lt_succ hi))
  have hh' := history_same (t := t) v (w := z) (z := w) (fun i hi => hf i hi.le)
  by_contra! hn
  apply hp b ⟨t,hi⟩ ht
  change ManyIn {p | responsiveRow d C (runRadius z t) v (gateList u b t) (z t) p} ζ X ∧
    novelty v z (t+1) < novelty v z t*exp (-delayRate C β*runRadius z t^2)
  have hz : ∀ j ≤ t, z j = w j := hf
  rw [novelty,novelty,hh,hh',hj,hz t le_rfl,radius_same hz,he]
  refine ⟨hs g hg _ (radius_one _ _) _ ?_,hn⟩
  unfold runRadius
  exact le_trans (le_sup' (fun i => ‖w i‖) (mem_range.mpr (Nat.lt_succ_self t)))
    (le_add_of_nonneg_left zero_le_one)

theorem path_cost (hd : 4 ≤ (d:ℝ)) (hl : (d:ℝ) ≤ n) :
    (2:ℝ)^d*d*(exp (-5*n)+exp (-5*d)) ≤ exp (-(d:ℝ)) := by
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have h₃ : (d:ℝ) ≤ exp d := by linarith [add_one_le_exp (d:ℝ)]
  have h₄ : exp (-5*n)+exp (-5*d) ≤ exp 1*exp (-5*d) := by
    linarith [exp_le_exp.mpr (by linarith : -5*(n:ℝ) ≤ -5*d),
      mul_le_mul_of_nonneg_right h₂ (exp_pos (-5*d)).le]
  apply le_trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) h₂ d)
    h₃ (by positivity) (by positivity)) h₄ (by positivity) (by positivity))
  rw [← exp_natCast_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem path_risk (u h : E) (r : ℝ)
    {G : Set (TrainingPairs E n)} (hm : MeasurableSet G)
    (hx : ∀ X ∈ G, SparseDesign (sampleDesign v d X) 0)
    (hd : 4 ≤ (d:ℝ)) (he : finrank ℝ E = d) (hl : (d:ℝ) ≤ n) (hu : (n:ℝ) ≤ 9*d)
    (hc : 1 ≤ C) (hp : 0 < β) (hb : β ≤ 0.0000000001)
    (hz : 2*β ≤ ζ) (hn : 100 ≤ β*d) :
    (sampleLaw (tokenLaw E) n).real (G ∩ {X | ¬ PathTest X v u h r C β ζ d}) ≤
      exp (-(d:ℝ)) := by
  let μ := sampleLaw (tokenLaw E) n
  let D := fun j : (Fin d → Bool) × Fin d =>
    if (j.2.val:ℝ) ≤ β/100*d then
      G ∩ {X | delayTrial v d C β ζ h r (gateList u j.1) j.2 X} else ∅
  have hh (j) : μ.real (D j) ≤ exp (-5*n)+exp (-5*d) := by
    unfold D
    split
    next ht => exact sample_trial_risk h r _ hm hx hd (by exact_mod_cast he) hl hu hc hp hb hz hn ht
    next => rw [measureReal_empty]; positivity
  refine le_trans (measureReal_mono (μ := μ) (s₂ := ⋃ j, D j) ?_) ?_
  · rintro X ⟨hg,hf⟩
    unfold PathTest at hf
    push Not at hf
    obtain ⟨b,j,hj,ht⟩ := hf
    exact Set.mem_iUnion.mpr ⟨(b,j),by simp only [D,hj,↓reduceIte]; exact ⟨hg,ht⟩⟩
  · apply (measureReal_iUnion_fintype_le D).trans
    apply (sum_le_sum (s := univ) (fun j _ => hh j)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin]
    push_cast
    exact path_cost hd hl

theorem path_failure (u v h : E) (r : ℝ)
    (hd : 4 ≤ (d:ℝ)) (he : finrank ℝ E = d) (hl : (d:ℝ) ≤ n) (hu : (n:ℝ) ≤ 9*d)
    (hc : 1 ≤ C) (hp : 0 < β) (hb : β ≤ 0.0000000001)
    (hz : 2*β ≤ ζ) (hn : 100 ≤ β*d) :
    (sampleLaw (tokenLaw E) n).real {X | ¬ PathTest X v u h r C β ζ d} ≤
      (sampleLaw (tokenLaw E) n).real {X | ¬ SparseDesign (sampleDesign v d X) 0} +
      exp (-(d:ℝ)) := by
  let μ := sampleLaw (tokenLaw E) n
  let S := {X : TrainingPairs E n | ¬ SparseDesign (sampleDesign v d X) 0}
  let T := toMeasurable μ S
  have hh : ∀ X ∈ Tᶜ, SparseDesign (sampleDesign v d X) 0 :=
    fun X hX => by_contra fun hx => hX (subset_toMeasurable μ S hx)
  have ht : μ.real T = μ.real S := congrArg ENNReal.toReal (measure_toMeasurable S)
  let A := {X : TrainingPairs E n | ¬ PathTest X v u h r C β ζ d}
  have hi : A ⊆ T ∪ (Tᶜ ∩ A) := by tauto_set
  refine (measureReal_mono hi).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add ht.le (path_risk u h r (measurableSet_toMeasurable μ S).compl hh
    hd he hl hu hc hp hb hz hn)
end
end GaussianComparison.Attention.Shortcut
