/-
Paper V: facts about genuine Ruelle cascades (`Ruelle.lean`, section `Genuine`).

* `markLaw_map_br`: the marks along one branch have the law `brLaw` (the vertices `γ|l` are distinct).
* `expLaw_pos`, `rawW_pos`: the arrival times are positive a.s., so the weights are.
* `measurable_rawW`, `measurable_rpcW`: the weights are measurable functions of the arrival times.
* `RuelleFact`: the statement of `eq:ruelle` (`ruelle_log`, proved in `RuelleProof.lean`), in the form used below.
* `rpcW_sum` (from `RuelleFact`): `Σ_γ v_γ = 1` a.s.; the trick is `eq:ruelle` with a constant leaf, since a
  non-summable family has `tsum = 0` in Lean, and then `log (2 Σ_γ v_γ) = 0 ≠ log 2`.
* `lintegral_rpc` (from `RuelleFact`): `E Σ_γ v_γ g(γ's marks) = E_{brLaw} g` for `g ≥ 0`.
-/
import GaussianComparison.Cascade.RuelleProof
import GaussianComparison.Cascade.RecLip

open Finset Real MeasureTheory Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {r : ℕ}

/-! ### Branches of the tree -/

lemma anc_length (γ : Leaf r) {l : ℕ} (hl : l ≤ r) : (anc γ l).length = l := by
  simp [anc, List.length_take, hl]

lemma anc_inj (γ : Leaf r) : Function.Injective fun l : Fin (r + 1) => anc γ l := by
  intro a b h
  have := congrArg List.length h
  simp only at this
  rw [anc_length γ (Nat.lt_succ_iff.1 a.2), anc_length γ (Nat.lt_succ_iff.1 b.2)] at this
  exact Fin.ext this

section Marks

variable {M : Type*} [MeasurableSpace M]

lemma measurable_br (γ : Leaf r) : Measurable fun m : List ℕ → M => br m γ :=
  measurable_pi_iff.2 fun l => measurable_pi_apply _

/-- The marks along the branch of `γ` have the law `brLaw`. -/
theorem markLaw_map_br (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l)) (γ : Leaf r) :
    (markLaw P).map (fun m => br m γ) = brLaw P r := by
  classical
  haveI := hP
  symm
  refine Measure.pi_eq fun {t} ht => ?_
  set I : Finset (List ℕ) := univ.image fun l : Fin (r + 1) => anc γ l
  set t' : List ℕ → Set M := fun u =>
    if h : ∃ l : Fin (r + 1), anc γ l = u then t h.choose else Set.univ
  have ht' : ∀ l : Fin (r + 1), t' (anc γ l) = t l := fun l => by
    have h : ∃ l' : Fin (r + 1), anc γ l' = anc γ l := ⟨l, rfl⟩
    simp only [t', dif_pos h]
    rw [anc_inj γ h.choose_spec]
  have hpre : (fun m => br m γ) ⁻¹' Set.pi Set.univ t = Set.pi (↑I) t' := by
    ext m
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, br, I, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.forall_mem_range, ht']
  rw [Measure.map_apply (measurable_br γ) (MeasurableSet.univ_pi ht), hpre, markLaw, Measure.infinitePi_pi]
  · rw [Finset.prod_image fun a _ b _ h => anc_inj γ h]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [ht', anc_length γ (Nat.lt_succ_iff.1 l.2)]
  · intro u _
    simp only [t']
    split_ifs
    · exact ht _
    · exact MeasurableSet.univ

end Marks

/-! ### `eq:ruelle` as a hypothesis -/

/-- The statement of `eq:ruelle` (`ruelle_log`), for mark and replica spaces in `Type`. The results below are proved
from it; it holds by `ruelleFact` (proved in `RuelleProof.lean`, no `sorry`). -/
def RuelleFact : Prop :=
  ∀ {M S : Type} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ}, 1 ≤ r → ∀ (P : ℕ → Measure M),
    (∀ l, IsProbabilityMeasure (P l)) → ∀ (π₀ : Measure S) [IsFiniteMeasure π₀], π₀ ≠ 0 →
      ∀ (H : Branch M r → S → ℝ), Measurable (Function.uncurry H) → RecFin P π₀ H →
        ∫ x, logZT π₀ H x ∂treeLaw P = casc P (lfE π₀ H)

lemma ruelleFact : RuelleFact := fun hr P hP π₀ _ hπ₀ H hH hfin => ruelle_log hr P hP π₀ hπ₀ H hH hfin

/-! ### The weights -/

instance instExpProb : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos

lemma expMeasure_pos : ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, 0 < x := by
  rw [ae_iff]
  simp only [not_lt]
  show ProbabilityTheory.expMeasure 1 (Set.Iic 0) = 0
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure, withDensity_apply _ measurableSet_Iic,
    ← Measure.restrict_congr_set Iio_ae_eq_Iic]
  exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl

lemma expLaw_pos : ∀ᵐ e ∂expLaw, ∀ u, 0 < e u := by
  rw [ae_all_iff]
  intro u
  have hm := Measure.infinitePi_map_eval (fun _ : List ℕ => ProbabilityTheory.expMeasure 1) u
  have h : ∀ᵐ x ∂(expLaw.map fun e : List ℕ → ℝ => e u), 0 < x := by
    unfold expLaw; rw [hm]; exact expMeasure_pos
  exact ae_of_ae_map (measurable_pi_apply u).aemeasurable h

lemma arr_pos {e : List ℕ → ℝ} (he : ∀ u, 0 < e u) (u : List ℕ) (i : ℕ) : 0 < arr e u i :=
  Finset.sum_pos (fun j _ => he _) ⟨0, by simp⟩

section
variable [Grid r]
lemma rawW_pos {e : List ℕ → ℝ} (he : ∀ u, 0 < e u) (γ : Leaf r) : 0 < rawW e γ :=
  Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (arr_pos he _ _) _

lemma measurable_arr (u : List ℕ) (i : ℕ) : Measurable fun e : List ℕ → ℝ => arr e u i :=
  Finset.measurable_sum _ fun j _ => measurable_pi_apply _

lemma measurable_rawW (γ : Leaf r) : Measurable fun e : List ℕ → ℝ => rawW e γ :=
  Finset.measurable_prod _ fun l _ => (measurable_arr _ _).pow_const _

lemma measurable_rpcW (γ : Leaf r) : Measurable fun e : List ℕ → ℝ => rpcW e γ :=
  (measurable_rawW γ).div (Measurable.tsum fun γ' => measurable_rawW γ')

lemma rpcW_nonneg {e : List ℕ → ℝ} (he : ∀ u, 0 < e u) (γ : Leaf r) : 0 ≤ rpcW e γ :=
  div_nonneg (rawW_pos he γ).le (tsum_nonneg fun γ' => (rawW_pos he γ').le)

/-- For positive arrival times, either the weights are summable and `Σ_γ v_γ = 1`, or all `v_γ` vanish. -/
lemma tsum_ofReal_rpcW {e : List ℕ → ℝ} (he : ∀ u, 0 < e u) :
    (Summable (rawW e (r := r)) → ∑' γ : Leaf r, ENNReal.ofReal (rpcW e γ) = 1) ∧
      (¬ Summable (rawW e (r := r)) → ∑' γ : Leaf r, ENNReal.ofReal (rpcW e γ) = 0) := by
  constructor
  · intro hs
    have hS : 0 < ∑' γ, rawW e γ := hs.tsum_pos (fun γ => (rawW_pos he γ).le) (fun _ : Fin r => 0)
      (rawW_pos he _)
    rw [← ENNReal.ofReal_tsum_of_nonneg (rpcW_nonneg he) (hs.div_const _)]
    simp only [rpcW]
    rw [tsum_div_const, div_self hS.ne', ENNReal.ofReal_one]
  · intro hs
    simp only [rpcW, tsum_eq_zero_of_not_summable hs, div_zero, ENNReal.ofReal_zero, tsum_zero]

/-! ### A constant leaf -/

end

section Const
variable {M : Type*} [MeasurableSpace M]

lemma xrec_const (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l)) (c : ℝ) :
    ∀ m ≤ r, ∀ ω, Xrec P (fun _ : Branch M r => c) m ω = c
  | 0, _, ω => rfl
  | m + 1, hm, ω => by
      have ih := xrec_const P hP c m (by omega)
      have hζ : 0 < zt r (r - m) := zt_pos (by omega)
      haveI := hP (r - m)
      show (zt r (r - m))⁻¹ * log (∫ z, exp (zt r (r - m) * Xrec P (fun _ => c) m _) ∂P (r - m)) = c
      simp_rw [ih]
      rw [integral_const, probReal_univ, one_smul, Real.log_exp]
      field_simp

end Const

/-! ### `Σ_γ v_γ = 1` -/

/-- **`Σ_γ v_γ = 1` a.s.**, from `eq:ruelle` with a constant leaf. -/
theorem rpcW_sum (hR : RuelleFact) (hr : 1 ≤ r) :
    ∀ᵐ e ∂expLaw, Summable (rawW e (r := r)) ∧ ∑' γ : Leaf r, ENNReal.ofReal (rpcW e γ) = 1 := by
  classical
  set P : ℕ → Measure Unit := fun _ => Measure.dirac ()
  have hP : ∀ l, IsProbabilityMeasure (P l) := fun l => by simp only [P]; infer_instance
  set π₀ : Measure Unit := (2 : ENNReal) • Measure.dirac ()
  haveI : IsFiniteMeasure π₀ := ⟨by simp [π₀]⟩
  have hπ₀ : π₀ ≠ 0 := by simp [π₀]
  set H : Branch Unit r → Unit → ℝ := fun _ _ => 0
  have hint : ∫ s, exp (H (fun _ => ()) s) ∂π₀ = 2 := by
    simp [H, π₀, Measure.real]
  have hlf : lfE π₀ H = fun _ => log 2 := funext fun ω => by
    simp only [lfE, H]; rw [show (fun s : Unit => exp ((0 : ℝ))) = fun s => exp (H (fun _ => ()) s) from rfl, hint]
  have hfin : RecFin P π₀ H := by
    refine ⟨Eventually.of_forall fun ω => by simp only [H]; exact integrable_const _, fun m hm => Eventually.of_forall fun ω => ?_, ?_⟩
    · rw [hlf]; simp_rw [xrec_const P hP (log 2) m hm.le]; haveI := hP (r - m); exact integrable_const _
    · rw [hlf, show Xrec P (fun _ => log 2) r = fun _ => log 2 from funext (xrec_const P hP _ r le_rfl)]
      haveI : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
      exact integrable_const _
  have hR := hR hr P hP π₀ hπ₀ H measurable_const hfin
  have hc : casc P (lfE π₀ H) = log 2 := by
    rw [hlf]; unfold casc; simp_rw [xrec_const P hP (log 2) r le_rfl]
    haveI : IsProbabilityMeasure (brLaw P r) := by unfold brLaw; infer_instance
    rw [integral_const, probReal_univ, one_smul]
  rw [hc] at hR
  haveI : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => hP u.length
  haveI : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  haveI : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  haveI : IsProbabilityMeasure (treeLaw P) := by unfold treeLaw; infer_instance
  -- the value of `logZT`
  have hval : ∀ x : (List ℕ → ℝ) × (List ℕ → Unit), (∀ u, 0 < x.1 u) →
      logZT π₀ H x = if Summable (rawW x.1 (r := r)) then log 2 else 0 := by
    intro x hx
    have hu : ∀ c : Leaf r × Unit, exp (H (br x.2 c.1) c.2) = 1 := fun c => by simp [H]
    simp only [logZT, hu, integral_const, smul_eq_mul, mul_one]
    have hmeas : (treeMeas r x.1 π₀).real Set.univ =
        ((∑' γ : Leaf r, ENNReal.ofReal (rpcW x.1 γ)) * 2).toReal := by
      rw [Measure.real, treeMeas, ← Set.univ_prod_univ, Measure.prod_prod, Measure.sum_apply _ MeasurableSet.univ]
      simp [π₀]
    rw [hmeas]
    split_ifs with hs
    · rw [(tsum_ofReal_rpcW hx).1 hs, one_mul]; simp
    · rw [(tsum_ofReal_rpcW hx).2 hs]; simp
  have hpos : ∀ᵐ x ∂treeLaw P, ∀ u, 0 < x.1 u := by
    unfold treeLaw
    exact (Measure.quasiMeasurePreserving_fst).ae expLaw_pos
  have hint2 : Integrable (logZT π₀ H) (treeLaw P) := by
    by_contra h
    rw [integral_undef h] at hR
    exact absurd hR.symm (Real.log_pos (by norm_num)).ne'
  have hle : ∀ᵐ x ∂treeLaw P, logZT π₀ H x ≤ log 2 := by
    filter_upwards [hpos] with x hx
    rw [hval x hx]; split_ifs
    · exact le_rfl
    · exact (Real.log_pos (by norm_num)).le
  have hz : ∫ x, (log 2 - logZT π₀ H x) ∂treeLaw P = 0 := by
    rw [integral_sub (integrable_const _) hint2, hR, integral_const, probReal_univ, one_smul, sub_self]
  have hz2 := (integral_eq_zero_iff_of_nonneg_ae (by filter_upwards [hle] with x hx; simp only [Pi.zero_apply, Pi.sub_apply]; linarith)
    ((integrable_const _).sub hint2)).1 hz
  have hsum : ∀ᵐ x ∂treeLaw P, Summable (rawW x.1 (r := r)) ∧ ∀ u, 0 < x.1 u := by
    filter_upwards [hz2, hpos] with x hx hx'
    refine ⟨?_, hx'⟩
    simp only [Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at hx
    rw [hval x hx'] at hx
    by_contra hs
    rw [if_neg hs] at hx
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hx
  unfold treeLaw at hsum
  have := Measure.ae_ae_of_ae_prod hsum
  filter_upwards [this] with e he
  obtain ⟨y, hs, hp⟩ := he.exists
  exact ⟨hs, (tsum_ofReal_rpcW hp).1 hs⟩

/-! ### Averages over the cascade -/

section Avg

variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S]

/-- **`E Σ_γ v_γ g(marks along γ) = E_{brLaw} g`** for `g ≥ 0` (from `rpcW_sum`, so from `eq:ruelle`). -/
theorem lintegral_rpc (hR : RuelleFact) (hr : 1 ≤ r) (P : ℕ → Measure M) (hP : ∀ l, IsProbabilityMeasure (P l))
    {g : Branch M r → ENNReal} (hg : Measurable g) :
    ∫⁻ x, ∑' γ : Leaf r, ENNReal.ofReal (rpcW x.1 γ) * g (br x.2 γ) ∂treeLaw P = ∫⁻ ω, g ω ∂brLaw P r := by
  haveI : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => hP u.length
  haveI : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  haveI : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  have hm : ∀ γ : Leaf r, Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) =>
      ENNReal.ofReal (rpcW x.1 γ) * g (br x.2 γ) := fun γ =>
    ((measurable_rpcW γ).comp measurable_fst).ennreal_ofReal.mul (hg.comp ((measurable_br γ).comp measurable_snd))
  rw [lintegral_tsum fun γ => (hm γ).aemeasurable]
  have h1 : ∀ γ : Leaf r, ∫⁻ x, ENNReal.ofReal (rpcW x.1 γ) * g (br x.2 γ) ∂treeLaw P =
      (∫⁻ e, ENNReal.ofReal (rpcW e γ) ∂expLaw) * ∫⁻ ω, g ω ∂brLaw P r := fun γ => by
    unfold treeLaw
    rw [lintegral_prod_mul (f := fun e => ENNReal.ofReal (rpcW e γ)) (g := fun m => g (br m γ))
      ((measurable_rpcW γ).ennreal_ofReal.aemeasurable) ((hg.comp (measurable_br γ)).aemeasurable)]
    rw [← markLaw_map_br P hP γ, lintegral_map hg (measurable_br γ)]
  simp_rw [h1]
  rw [ENNReal.tsum_mul_right, ← lintegral_tsum fun γ => (measurable_rpcW γ).ennreal_ofReal.aemeasurable]
  have h2 : ∫⁻ e, ∑' γ : Leaf r, ENNReal.ofReal (rpcW e γ) ∂expLaw = 1 := by
    rw [lintegral_congr_ae ((rpcW_sum hR hr).mono fun e he => he.2)]
    simp
  rw [h2, one_mul]

lemma measurable_leafProd {β : Type*} [MeasurableSpace β] {F : Leaf r × S → β}
    (hF : ∀ γ, Measurable fun s => F (γ, s)) : Measurable F :=
  measurable_from_prod_countable_right hF

section
variable [Grid r]
/-- Integrals over `Σ_γ v_γ δ_γ ⊗ π`. -/
lemma lintegral_treeMeas (e : List ℕ → ℝ) (π₀ : Measure S) [SFinite π₀] {F : Leaf r × S → ENNReal}
    (hF : ∀ γ, Measurable fun s => F (γ, s)) :
    ∫⁻ c, F c ∂treeMeas r e π₀ = ∑' γ : Leaf r, ENNReal.ofReal (rpcW e γ) * ∫⁻ s, F (γ, s) ∂π₀ := by
  unfold treeMeas
  rw [lintegral_prod _ (measurable_leafProd hF).aemeasurable, lintegral_sum_measure]
  refine tsum_congr fun γ => ?_
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

lemma treeMeas_univ (e : List ℕ → ℝ) (π₀ : Measure S) [IsProbabilityMeasure π₀] :
    treeMeas r e π₀ Set.univ = ∑' γ : Leaf r, ENNReal.ofReal (rpcW e γ) := by
  rw [treeMeas, ← Set.univ_prod_univ, Measure.prod_prod, Measure.sum_apply _ MeasurableSet.univ]
  simp

lemma measurable_lintegral_treeMeas {X : Type*} [MeasurableSpace X] (π₀ : Measure S) [SFinite π₀]
    {E : X → List ℕ → ℝ} (hE : Measurable E) {F : X → Leaf r × S → ENNReal}
    (hF : ∀ γ, Measurable fun p : X × S => F p.1 (γ, p.2)) :
    Measurable fun x => ∫⁻ c, F x c ∂treeMeas r (E x) π₀ := by
  have hF' : ∀ x γ, Measurable fun s => F x (γ, s) := fun x γ =>
    (hF γ).comp (measurable_const.prodMk measurable_id)
  have e : (fun x => ∫⁻ c, F x c ∂treeMeas r (E x) π₀) =
      fun x => ∑' γ : Leaf r, ENNReal.ofReal (rpcW (E x) γ) * ∫⁻ s, F x (γ, s) ∂π₀ :=
    funext fun x => lintegral_treeMeas (E x) π₀ (hF' x)
  rw [e]
  exact Measurable.tsum fun γ => ((measurable_rpcW γ).comp hE).ennreal_ofReal.mul (hF γ).lintegral_prod_right'

/-- The random free energy is measurable. -/
lemma measurable_logZT (π₀ : Measure S) [SFinite π₀] {H : Branch M r → S → ℝ}
    (hH : Measurable (Function.uncurry H)) :
    Measurable (logZT π₀ H : (List ℕ → ℝ) × (List ℕ → M) → ℝ) := by
  have hs : ∀ (ω : Branch M r), Measurable fun s => H ω s := fun ω =>
    hH.comp (measurable_const.prodMk measurable_id)
  have e : ∀ x : (List ℕ → ℝ) × (List ℕ → M), logZT π₀ H x =
      log ((∫⁻ c, ENNReal.ofReal (exp (H (br x.2 c.1) c.2)) ∂treeMeas r x.1 π₀).toReal) := fun x => by
    have hm : Measurable fun c : Leaf r × S => exp (H (br x.2 c.1) c.2) :=
      measurable_leafProd (β := ℝ) fun γ => (hs (br x.2 γ)).exp
    unfold logZT
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun c : Leaf r × S => exp (H (br x.2 c.1) c.2))
      (Eventually.of_forall fun c => (exp_pos _).le) hm.aestronglyMeasurable]
  have hj : ∀ γ : Leaf r, Measurable fun p : ((List ℕ → ℝ) × (List ℕ → M)) × S => H (br p.1.2 γ) p.2 := fun γ =>
    hH.comp (((measurable_br γ).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hL : Measurable fun x : (List ℕ → ℝ) × (List ℕ → M) =>
      ∫⁻ c, ENNReal.ofReal (exp (H (br x.2 c.1) c.2)) ∂treeMeas r x.1 π₀ :=
    measurable_lintegral_treeMeas (F := fun x c => ENNReal.ofReal (exp (H (br x.2 c.1) c.2))) π₀ measurable_fst
      fun γ => (hj γ).exp.ennreal_ofReal
  have := Real.measurable_log.comp (ENNReal.measurable_toReal.comp hL)
  rwa [show (logZT π₀ H : (List ℕ → ℝ) × (List ℕ → M) → ℝ) = _ from funext e]

end

end Avg
end GaussianComparison.Cascade
