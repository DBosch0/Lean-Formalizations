/-
Paper V, `app:cavity`: one more row. The mean change of the free energy is `−λ𝖳_in` of the limit overlaps, and the averages
over the rows, `(αp)⁻¹ Σ_{i≤n} Ψ₁(y_i(R¹))Ψ₂(y_i(R²))`, follow the tree. No perturbation is needed for the second
statement: it follows from the first computation, applied to the row average itself as the test function.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavStep
import GaussianComparison.Cascade.CavSync

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

/-! ### Adding a function to the exponent -/

section Add

variable {r : ℕ} {I S : Type} [Fintype I] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] {π₀ : Measure S} [IsProbabilityMeasure π₀]

lemma GS_add (hr : 1 ≤ r) (h w : S → ℝ) (φ : S → ℕ → I → ℝ) : ∀ᵐ t ∂treeLaw (Pg I),
    GS (r := r) π₀ (fun s => h s + w s) φ t = (GS (r := r) π₀ h φ t).tilted fun c => w c.2 := by
  filter_upwards [(Hl_good (π₀ := π₀) hr h φ).2] with t ht
  have e : ∀ c : Leaf r × S, Hl (fun s => h s + w s) φ (br t.2 c.1) c.2 = Hl h φ (br t.2 c.1) c.2 + w c.2 := fun c => by unfold Hl; ring
  unfold GS gibbsT
  rw [tilted_tilted ht.1]
  congr 1
  funext c; exact e c

lemma RA_add (hr : 1 ≤ r) (h w : S → ℝ) (φ : S → ℕ → I → ℝ) (F : Leaf r × S → Leaf r × S → ℝ) : ∀ᵐ t ∂treeLaw (Pg I),
    RA (GS (r := r) π₀ h φ t) (fun c => w c.2) F =
      ∫ c, ∫ c', F c c' ∂GS (r := r) π₀ (fun s => h s + w s) φ t ∂GS (r := r) π₀ (fun s => h s + w s) φ t := by
  filter_upwards [GS_add (π₀ := π₀) hr h w φ] with t ht
  rw [ht, RA_tilted]

/-- The good event, for a random function `h₀`. -/
lemma good_gen {Ω₀ : Type} [MeasurableSpace Ω₀] {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] (hr : 1 ≤ r) {h₀ : Ω₀ → S → ℝ}
    (hh₀ : ∀ s, Measurable fun x => h₀ x s) (φ : S → ℕ → I → ℝ) : ∀ᵐ ω ∂Q₀.prod (treeLaw (Pg I)),
    Integrable (fun c : Leaf r × S => exp (Hl (h₀ ω.1) φ (br ω.2.2 c.1) c.2)) (treeMeas r ω.2.1 π₀) ∧
      0 < ∫ c : Leaf r × S, exp (Hl (h₀ ω.1) φ (br ω.2.2 c.1) c.2) ∂treeMeas r ω.2.1 π₀ := by
  have mt : Measurable fun x : Ω₀ × TX I => treeMeas r x.2.1 π₀ := (measurable_treeMeas _).comp measurable_snd.fst
  have mH : ∀ c : Leaf r × S, Measurable fun x : Ω₀ × TX I => Hl (h₀ x.1) φ (br x.2.2 c.1) c.2 := fun c =>
    ((hh₀ c.2).comp measurable_fst).add ((meas_YL φ c).comp measurable_snd)
  have ms : MeasurableSet {x : Ω₀ × TX I | Integrable (fun c : Leaf r × S => exp (Hl (h₀ x.1) φ (br x.2.2 c.1) c.2)) (treeMeas r x.2.1 π₀) ∧
      0 < ∫ c : Leaf r × S, exp (Hl (h₀ x.1) φ (br x.2.2 c.1) c.2) ∂treeMeas r x.2.1 π₀} := by
    have m2 : MeasurableSet {x : Ω₀ × TX I | 0 < ∫ c : Leaf r × S, exp (Hl (h₀ x.1) φ (br x.2.2 c.1) c.2) ∂treeMeas r x.2.1 π₀} :=
      measurableSet_lt measurable_const (GI.measurable_integral_exp mt mH)
    refine MeasurableSet.inter (s₁ := {x : Ω₀ × TX I | Integrable (fun c : Leaf r × S => exp (Hl (h₀ x.1) φ (br x.2.2 c.1) c.2)) (treeMeas r x.2.1 π₀)}) ?_ m2
    have m1 := GI.measurable_lintegral_ctb mt fun c => ((mH c).exp).ennreal_ofReal
    have e : {x : Ω₀ × TX I | Integrable (fun c : Leaf r × S => exp (Hl (h₀ x.1) φ (br x.2.2 c.1) c.2)) (treeMeas r x.2.1 π₀)} =
        {x | ∫⁻ c : Leaf r × S, ENNReal.ofReal (exp (Hl (h₀ x.1) φ (br x.2.2 c.1) c.2)) ∂treeMeas r x.2.1 π₀ < ⊤} := by
      ext x
      have e1 : ∀ c : Leaf r × S, ‖exp (Hl (h₀ x.1) φ (br x.2.2 c.1) c.2)‖ₑ = ENNReal.ofReal (exp (Hl (h₀ x.1) φ (br x.2.2 c.1) c.2)) := fun c =>
        Real.enorm_of_nonneg (exp_pos _).le
      exact ⟨fun hx => by have := hx.2; simpa only [HasFiniteIntegral, e1, Set.mem_ofPred_eq] using this,
        fun hx => ⟨(measurable_of_countable _).aestronglyMeasurable, by simpa only [HasFiniteIntegral, e1, Set.mem_ofPred_eq] using hx⟩⟩
    rw [e]; exact m1 measurableSet_Iio
  refine (Measure.ae_prod_iff_ae_ae ms).2 (Eventually.of_forall fun x => ?_)
  exact (Hl_good (r := r) (π₀ := π₀) hr (h₀ x) φ).2.mono fun y hy => ⟨hy.1, hy.2.1⟩

/-- The logarithm of the tilted sum. -/
lemma log_tilt {C : Type} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] (ρ : Measure C) (A D w : C → ℝ) (h : ∀ c, D c = A c + w c) (hA : 0 < ∫ c, exp (A c) ∂ρ)
    (hD : 0 < ∫ c, exp (D c) ∂ρ) : log (XX (ρ.tilted A) w) = log (∫ c, exp (D c) ∂ρ) - log (∫ c, exp (A c) ∂ρ) := by
  unfold XX; rw [tilt_add ρ A D w h, Real.log_div hD.ne' hA.ne']

end Add

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-! ### The new row -/

/-- The coefficients of the new row. -/
def rowφ (B : CavB k m) (s : ℝ) (c : Fin p → Fin m) (a : Fin k) : ℕ →₀ ℝ := ∑ j : Fin p, Finsupp.single (j : ℕ) (s * B.V (c j) a)

/-- `y(ζ)`, for one row `ζ`. -/
def yr (B : CavB k m) (s : ℝ) (ζ : ℕ → ℝ) (c : Fin p → Fin m) : Fin k → ℝ := fun a => lc ζ (rowφ B s c a)

lemma yr_apply (ζ : ℕ → ℝ) (c : Fin p → Fin m) (a : Fin k) : yr B s ζ c a = ∑ j : Fin p, ζ j * (s * B.V (c j) a) := by
  unfold yr rowφ; rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [lc_single, mul_comm]

lemma rowφ_dot (c c' : Fin p → Fin m) (a a' : Fin k) :
    lc (rowφ B s c a) (rowφ B s c' a') = s ^ 2 * ∑ j, B.V (c j) a * B.V (c' j) a' := by
  unfold rowφ
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lc_single, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · rw [Finsupp.single_eq_same]; ring
  · intro j' _ hj; rw [Finsupp.single_apply, ite_eq_right fun h => hj (Fin.ext h)]
  · intro h; exact absurd (mem_univ _) h

lemma y_yr (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) (i : ℕ) : B.y s g c i = yr B s (fun j => g (i, j)) c := by
  funext a
  rw [yr_apply, CavB.y, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The rows without the row `n`. -/
def insR (n : ℕ) (q : ℕ × ℕ) : ℕ × ℕ := (if q.1 < n then q.1 else q.1 + 1, q.2)

lemma row_mp (n : ℕ) : MeasurePreserving (fun g : ℕ × ℕ → ℝ => ((fun q => g (insR n q)), fun j => g (n, j))) (gInf (ℕ × ℕ))
    ((gInf (ℕ × ℕ)).prod (gInf ℕ)) := by
  refine gInf_split (f := insR n) (f' := fun j => (n, j)) ?_ (fun a b h => (Prod.ext_iff.1 h).2) ?_
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [insR, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    congr 1
    split_ifs at h1 <;> omega
  · rintro ⟨a, b⟩ j h
    simp only [insR, Prod.mk.injEq] at h
    have := h.1
    split_ifs at this <;> omega

lemma en_ins (n : ℕ) (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) : B.en s (n, fun q => g (insR n q)) c = B.en s (n, g) c := by
  unfold CavB.en
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [y_yr, y_yr]
  congr 1
  simp only [insR, ite_eq_left (Finset.mem_range.1 hi)]

lemma en_succ (n : ℕ) (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) :
    B.en s (n + 1, g) c = B.en s (n, g) c + -(B.lam * B.u (yr B s (fun j => g (n, j)) c)) := by
  unfold CavB.en
  simp only [Finset.sum_range_succ, y_yr]; ring

lemma hBx_succ (n : ℕ) (g : ℕ × ℕ → ℝ) : hBx (p := p) B r z s (n + 1, g) =
    fun c => hBx B r z s (n, fun q => g (insR n q)) c + -(B.lam * B.u (yr B s (fun j => g (n, j)) c)) := by
  funext c; unfold hBx; rw [en_succ, en_ins]; ring

variable [hB : Fact B.OK] (hr : 1 ≤ r)

/-- The exponent of the new row. -/
def Wr (B : CavB k m) (s : ℝ) (ζ : ℕ → ℝ) (c : Cf r p m) : ℝ := -(B.lam * B.u (yr B s ζ c.2))

lemma meas_yr (c : Fin p → Fin m) : Measurable fun ζ : ℕ → ℝ => yr B s ζ c := measurable_pi_iff.2 fun a => measurable_lc _

include hr

omit hr in
/-- The disorder split into the reference part and the new row. -/
lemma rowM_mp : MeasurePreserving (fun ω : OX k p T => (((ω.1.1, fun q => ω.1.2 (insR ω.1.1 q)), ω.2), fun j => ω.1.2 (ω.1.1, j)))
    (PO B T p) ((PO B T p).prod (gInf ℕ)) := by
  have hm : Measurable (Function.uncurry fun (n : ℕ) (g : ℕ × ℕ → ℝ) => ((fun q => g (insR n q)), fun j => g (n, j))) :=
    measurable_from_prod_countable_right fun n => (row_mp n).measurable
  have h1 : MeasurePreserving (fun q : ℕ × (ℕ × ℕ → ℝ) => (q.1, ((fun q' => q.2 (insR q.1 q')), fun j => q.2 (q.1, j)))) (B.Q p)
      ((poissonMeasure (B.α * p).toNNReal).prod ((gInf (ℕ × ℕ)).prod (gInf ℕ))) :=
    (MeasurePreserving.id (poissonMeasure (B.α * p).toNNReal)).skew_product hm (Eventually.of_forall fun n => (row_mp n).map_eq)
  have h2 : MeasurePreserving (fun q : ℕ × (ℕ × ℕ → ℝ) => ((q.1, fun q' => q.2 (insR q.1 q')), fun j => q.2 (q.1, j))) (B.Q p) ((B.Q p).prod (gInf ℕ)) :=
    ((measurePreserving_prodAssoc (poissonMeasure (B.α * p).toNNReal) (gInf (ℕ × ℕ)) (gInf ℕ)).symm MeasurableEquiv.prodAssoc).comp h1
  have h3 := h2.prod (MeasurePreserving.id (treeLaw (Pg (CI k p T))))
  -- exchange the last two factors
  have h4 : MeasurePreserving (fun q : ((ℕ × (ℕ × ℕ → ℝ)) × (ℕ → ℝ)) × TX (CI k p T) => ((q.1.1, q.2), q.1.2))
      (((B.Q p).prod (gInf ℕ)).prod (treeLaw (Pg (CI k p T)))) ((PO B T p).prod (gInf ℕ)) := by
    have a1 := measurePreserving_prodAssoc (B.Q p) (gInf ℕ) (treeLaw (Pg (CI k p T)))
    have a2 := (MeasurePreserving.id (B.Q p)).prod (Measure.measurePreserving_swap (μ := gInf ℕ) (ν := treeLaw (Pg (CI k p T))))
    have a3 := (measurePreserving_prodAssoc (B.Q p) (treeLaw (Pg (CI k p T))) (gInf ℕ)).symm MeasurableEquiv.prodAssoc
    exact a3.comp (a2.comp a1)
  exact h4.comp h3

omit hr in
lemma Gs_ins (n : ℕ) (g : ℕ × ℕ → ℝ) (x : TX (CI k p T)) : Gs B r T z s p ((n, fun q => g (insR n q)), x) = Gs B r T z s p ((n, g), x) := by
  unfold Gs
  have : hBx (p := p) B r z s (n, fun q => g (insR n q)) = hBx B r z s (n, g) := by funext c; unfold hBx; rw [en_ins]
  rw [this]

omit hr in
lemma Hl_succ (ω : OX k p T) (c : Cf r p m) : Hl (hBx B r z s (ω.1.1 + 1, ω.1.2)) (B.wf r T z) (br ω.2.2 c.1) c.2 =
    Hl (hBx B r z s ω.1) (B.wf r T z) (br ω.2.2 c.1) c.2 + Wr B s (fun j => ω.1.2 (ω.1.1, j)) c := by
  unfold Hl hBx Wr; rw [en_succ]; ring

omit hr in
lemma Gs_tilt {ω : OX k p T} (h : Integrable (fun c : Cf r p m => exp (Hl (hBx B r z s ω.1) (B.wf r T z) (br ω.2.2 c.1) c.2)) (treeMeas r ω.2.1 (muP p B.μ))) :
    (Gs B r T z s p ω).tilted (Wr B s fun j => ω.1.2 (ω.1.1, j)) = Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2) := by
  unfold Gs GS gibbsT
  rw [tilted_tilted h]
  congr 1
  funext c; exact (Hl_succ ω c).symm

/-- The average in the system with one more row. -/
lemma Gs_succ (F : ℕ × (ℕ × ℕ → ℝ) → Cf r p m → Cf r p m → ℝ) : ∀ᵐ ω ∂PO B T p,
    RA (Gs B r T z s p ((ω.1.1, fun q => ω.1.2 (insR ω.1.1 q)), ω.2)) (Wr B s fun j => ω.1.2 (ω.1.1, j)) (F ω.1) =
      av2 (Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (F ω.1) := by
  filter_upwards [Gs_good (B := B) (T := T) (z := z) (s := s) hr] with ω hω
  rw [Gs_ins, RA_tilted, Gs_tilt hω.1]; rfl

lemma row_logZ : ∀ᵐ ω ∂PO B T p, 
    log (XX (Gs B r T z s p ((ω.1.1, fun q => ω.1.2 (insR ω.1.1 q)), ω.2)) (Wr B s fun j => ω.1.2 (ω.1.1, j))) =
      logZT (muP p B.μ) (B.H r T z s (ω.1.1 + 1, ω.1.2)) ω.2 - logZT (muP p B.μ) (B.H r T z s ω.1) ω.2 := by
  have h2 := good_gen (π₀ := muP p B.μ) (Q₀ := B.Q p) hr (h₀ := fun x => hBx B r z s (x.1 + 1, x.2)) (fun c =>
    (meas_hBx hr c).comp (f := fun x : ℕ × (ℕ × ℕ → ℝ) => (x.1 + 1, x.2)) (by fun_prop)) (B.wf r T z)
  filter_upwards [Gs_good (B := B) (T := T) (z := z) (s := s) hr, h2] with ω hω hω2
  rw [Gs_ins]
  exact log_tilt _ _ _ _ (Hl_succ ω) hω.2 hω2.2

/-! ### The step for a row -/

/-- The overlap `p⁻¹ (R¹)ᵀR²`. -/
def Gam (B : CavB k m) (c c' : Fin p → Fin m) : KM k := Matrix.of fun a b => (p : ℝ)⁻¹ * ∑ j, B.V (c j) a * B.V (c' j) b

/-- `Σ_{ab}|M_{ab}|`. -/
def n1 (M : KM k) : ℝ := ∑ a, ∑ b, |M a b|

omit hB hr in
lemma n1_nonneg (M : KM k) : 0 ≤ n1 M := by unfold n1; positivity

omit hB hr in
lemma meas_av2 {E C : Type} [MeasurableSpace E] [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] {G : E → Measure C} (hG : Measurable G)
    [∀ x, IsZeroOrProbabilityMeasure (G x)] {F : E → C → C → ℝ} (hF : ∀ c c', Measurable fun x => F x c c') : Measurable fun x => av2 (G x) (F x) :=
  meas_avg hG (F := fun x c => ∫ c', F x c c' ∂G x) fun c => meas_avg hG (hF c)

omit hB hr in
lemma meas_RA' {E C : Type} [MeasurableSpace E] [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] {G : E → Measure C} (hG : Measurable G)
    [∀ x, IsZeroOrProbabilityMeasure (G x)] {W : E → C → ℝ} (hW : ∀ c, Measurable fun x => W x c) {F : E → C → C → ℝ}
    (hF : ∀ c c', Measurable fun x => F x c c') : Measurable fun x => RA (G x) (W x) (F x) := by
  simp only [RA_tilted]
  exact meas_av2 (GI.measurable_tilted hG hW) hF

/-- The distance of the overlaps from the tree. -/
def epsO (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (ρ : ℕ → KM k) (Qd : KM k) : ℝ :=
  ∫ ω, (av2 (Gs B r T z s p ω) (fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) + ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂Gs B r T z s p ω) ∂PO B T p

omit hr in
lemma Gam_abs (hp : 0 < p) (c c' : Fin p → Fin m) (a b : Fin k) : |Gam B c c' a b| ≤ 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Gam, Matrix.of_apply, abs_mul, abs_of_nonneg (inv_nonneg.2 hp'.le), inv_mul_le_iff₀ hp', mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_one₀ (V_abs hB.out _ _) (abs_nonneg _) (V_abs hB.out _ _)
    _ = p := by simp

omit hr in
lemma rowφ_Gam (hp : 0 < p) (c c' : Fin p → Fin m) (a a' : Fin k) : lc (rowφ B s c a) (rowφ B s c' a') = s ^ 2 * p * Gam B c c' a a' := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [rowφ_dot, Gam, Matrix.of_apply]; field_simp

omit hB hr in
lemma n1_le {M : KM k} {A : ℝ} (h : ∀ a b, |M a b| ≤ A) : n1 M ≤ k ^ 2 * A := by
  unfold n1
  calc _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, A := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit hB hr in
lemma n1_tri (M N : KM k) : n1 (M + N) ≤ n1 M + n1 N := by
  unfold n1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ => abs_add_le _ _

/-- The integrand of `epsO`. -/
def epsI (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (ρ : ℕ → KM k) (Qd : KM k) (ω : OX k p T) : ℝ :=
  av2 (Gs B r T z s p ω) (fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) + ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂Gs B r T z s p ω

omit hr in
lemma epsI_int (hp : 0 < p) {ρ : ℕ → KM k} {Qd : KM k} (hρ : ∀ l ≤ r, ∀ a b, |ρ l a b| ≤ 1) (hQ : ∀ a b, |Qd a b| ≤ 1) :
    Integrable (epsI B r T z s p ρ Qd) (PO B T p) := by
  have b1 : ∀ (M : KM k), (∀ a b, |M a b| ≤ 1) → ∀ c c' : Fin p → Fin m, |n1 (Gam B c c' - M)| ≤ k ^ 2 * 2 := fun M hM c c' => by
    rw [abs_of_nonneg (n1_nonneg _)]
    exact n1_le fun a b => by
      rw [Matrix.sub_apply]; exact (abs_sub _ _).trans (by have := Gam_abs (B := B) hp c c' a b; have := hM a b; linarith)
  have mG := meas_Gs (B := B) (r := r) (T := T) (z := z) (p := p) (s := s)
  have m1 : Measurable (epsI B r T z s p ρ Qd) := by
    unfold epsI av2
    refine Measurable.add ?_ ?_
    · exact meas_avg mG (F := fun ω c => ∫ c', n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1)) ∂Gs B r T z s p ω) fun c =>
        meas_avg mG (F := fun ω c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) fun c' => measurable_const
    · exact meas_avg mG (F := fun ω c => n1 (Gam B c.2 c.2 - Qd)) fun c => measurable_const
  refine (integrable_const (k ^ 2 * 2 + k ^ 2 * 2 : ℝ)).mono' m1.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact avg_le (by positivity) fun c => avg_le (by positivity) fun c' => b1 _ (hρ _ (meet_le _ _)) _ _
  · exact avg_le (by positivity) fun c => b1 _ hQ _ _

omit hB hr in
lemma av1_shift {C : Type} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] {G : Measure C} [IsProbabilityMeasure G] {f f' : C → ℝ} {A δ : ℝ}
    (hf : ∀ c, |f c| ≤ A) (hf' : ∀ c, |f' c| ≤ A) (h : ∀ c, f c ≤ f' c + δ) : ∫ c, f c ∂G ≤ ∫ c, f' c ∂G + δ := by
  have i : ∀ {f : C → ℝ}, (∀ c, |f c| ≤ A) → Integrable f G := fun {f} hf =>
    (integrable_const A).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall hf)
  calc _ ≤ ∫ c, (f' c + δ) ∂G := integral_mono (i hf) ((i hf').add (integrable_const _)) h
    _ = _ := by rw [integral_add (i hf') (integrable_const _)]; simp

omit hB hr in
lemma av2_shift {C : Type} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] {G : Measure C} [IsProbabilityMeasure G] {F F' : C → C → ℝ} {A δ : ℝ}
    (hF : ∀ c c', |F c c'| ≤ A) (hF' : ∀ c c', |F' c c'| ≤ A) (h : ∀ c c', F c c' ≤ F' c c' + δ) : av2 G F ≤ av2 G F' + δ := by
  have : Nonempty C := nonempty_of_isProbabilityMeasure G
  have hA : 0 ≤ A := (abs_nonneg _).trans (hF (Classical.arbitrary C) (Classical.arbitrary C))
  exact av1_shift (fun c => avg_le hA (hF c)) (fun c => avg_le hA (hF' c)) fun c => av1_shift (hF c) (hF' c) (h c)

omit hr in
/-- The distance for the covariance `κΓ` instead of `Γ`. -/
lemma DD_row {G : Measure (Cf r p m)} [IsProbabilityMeasure G] (hp : 0 < p) (hs : SOK s p) {ρ : ℕ → KM k} {Qd : KM k}
    (hρ : ∀ l ≤ r, ∀ a b, |ρ l a b| ≤ 1) (hQ : ∀ a b, |Qd a b| ≤ 1) :
    DD G (Measure.dirac ()) (fun _ => (0 : ℝ)) (fun c => rowφ B s c.2) (fun _ => 0) ρ Qd ≤
      av2 G (fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) + ∫ c, n1 (Gam B c.2 c.2 - Qd) ∂G + 2 * k ^ 2 * (1 - s ^ 2 * p) := by
  have h0 : 0 ≤ 1 - s ^ 2 * p := sub_nonneg.2 hs
  have h01 : 1 - s ^ 2 * p ≤ 1 := by have : 0 ≤ s ^ 2 * (p : ℝ) := by positivity
                                     linarith
  have e : ∀ (M : KM k) (c c' : Fin p → Fin m), ∑ d, ∑ d', |lc (rowφ B s c d) (rowφ B s c' d') - M d d'| = n1 ((s ^ 2 * p) • Gam B c c' - M) := fun M c c' => by
    unfold n1; simp only [rowφ_Gam hp, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have b0 : ∀ (M : KM k) (c c' : Fin p → Fin m), n1 ((s ^ 2 * p) • Gam B c c' - M) ≤ n1 (Gam B c c' - M) + k ^ 2 * (1 - s ^ 2 * p) := fun M c c' => by
    have h1 : (s ^ 2 * p) • Gam B c c' - M = (Gam B c c' - M) + (-(1 - s ^ 2 * p)) • Gam B c c' := by
      ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1]
    refine (n1_tri _ _).trans (add_le_add le_rfl (n1_le fun a b => ?_))
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (Gam_abs hp _ _ _ _)
  have b3 : ∀ (M : KM k), (∀ a b, |M a b| ≤ 1) → ∀ c c' : Fin p → Fin m, |n1 (Gam B c c' - M)| ≤ (3 : ℝ) * k ^ 2 := fun M hM c c' => by
    rw [abs_of_nonneg (n1_nonneg _)]
    refine (n1_le (A := 2) fun a b => ?_).trans (by nlinarith [sq_nonneg (k : ℝ)])
    rw [Matrix.sub_apply]; exact (abs_sub _ _).trans (by have := Gam_abs (B := B) hp c c' a b; have := hM a b; linarith)
  have b2 : ∀ (M : KM k), (∀ a b, |M a b| ≤ 1) → ∀ c c' : Fin p → Fin m, |n1 ((s ^ 2 * p) • Gam B c c' - M)| ≤ (3 : ℝ) * k ^ 2 := fun M hM c c' => by
    rw [abs_of_nonneg (n1_nonneg _)]
    refine (n1_le (A := 2) fun a b => ?_).trans (by nlinarith [sq_nonneg (k : ℝ)])
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    have h2 : |s ^ 2 * p * Gam B c c' a b| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ s ^ 2 * (p : ℝ) by positivity)]
      exact mul_le_one₀ hs (abs_nonneg _) (Gam_abs hp _ _ _ _)
    have := hM a b; linarith
  have a1 := av2_shift (G := G) (F := fun c c' => n1 ((s ^ 2 * p) • Gam B c.2 c'.2 - ρ (meet c.1 c'.1))) (F' := fun c c' => n1 (Gam B c.2 c'.2 - ρ (meet c.1 c'.1)))
    (fun c c' => b2 _ (hρ _ (meet_le _ _)) _ _) (fun c c' => b3 _ (hρ _ (meet_le _ _)) _ _) fun c c' => b0 _ _ _
  have a2 := av1_shift (G := G) (f := fun c => n1 ((s ^ 2 * p) • Gam B c.2 c.2 - Qd)) (f' := fun c => n1 (Gam B c.2 c.2 - Qd))
    (fun c => b2 _ hQ _ _) (fun c => b3 _ hQ _ _) fun c => b0 _ _ _
  unfold DD
  simp only [e, sub_zero, abs_zero, integral_zero, add_zero]
  linarith

/-- The level averages for one row. -/
def FLr (B : CavB k m) (r : ℕ) (ρ : ℕ → KM k) (Qd : KM k) (Ψ₁ Ψ₂ : (Fin k → ℝ) → ℝ) (l : ℕ) : ℝ :=
  FL r (Measure.dirac ()) (fun (_ : Unit) h => B.lam * B.u h) (fun _ => 0) ρ Qd (fun _ => Ψ₁) (fun _ => Ψ₂) l

omit hr in
lemma rowVOK : VOK (fun (_ : Unit) h => B.lam * B.u h) (B.lam * B.L).toNNReal (B.lam * |B.u 0|) where
  lip _ := LipschitzWith.of_dist_le_mul fun y y' => by
    have h := hB.out.hu.t1 y' (y - y')
    rw [add_sub_cancel] at h
    rw [Real.coe_toNNReal _ (mul_nonneg hB.out.hlam.le hB.out.hu.L0), Real.dist_eq, dist_eq_norm, ← mul_sub, abs_mul, abs_of_pos hB.out.hlam, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hB.out.hlam.le
  v0 _ := by rw [abs_mul, abs_of_pos hB.out.hlam]

omit hr hB in
lemma FV_row (ρ : ℕ → KM k) (Qd : KM k) (hlam : B.lam ≠ 0) : FV r (Measure.dirac ()) (fun (_ : Unit) h => B.lam * B.u h) (fun _ => 0) ρ Qd = -B.lam * TinStep B.lam B.u Qd r ρ := by
  have e : (lfE (Measure.dirac ()) (Hb (r := r) (fun (_ : Unit) h => B.lam * B.u h) (fun _ => 0) ρ Qd)) =
      lfE (gaussV (E := Fin k) 1) fun ω ξ => -B.lam * B.u (wq ρ ω + msq (Qd - ρ r) *ᵥ ξ) := by
    funext ω
    unfold lfE
    rw [integral_dirac, Real.log_exp]
    unfold Hb lfE TinLip.Hk
    rw [zero_add]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only []; congr 1; ring)
  unfold FV TinStep
  rw [e]; field_simp

omit hr in
/-- **One more row.** -/
theorem row_step (B : CavB k m) [hB : Fact B.OK] {Ψ₁ Ψ₂ : (Fin k → ℝ) → ℝ} (hΨ₁ : Continuous Ψ₁) (hΨ₂ : Continuous Ψ₂) (h₁ : ∀ h, |Ψ₁ h| ≤ 1)
    (h₂ : ∀ h, |Ψ₂ h| ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ} {s : ℝ}
    (hz : Z3 z) (hp : 0 < p) (hs : SOK s p) {ρ : ℕ → KM k} {Qd : KM k} (hL : LimOK r 1 (fun _ : Unit => (0 : ℝ)) ρ Qd) {Dt : ℝ}
    (hD : epsO B r T z s p ρ Qd + 2 * k ^ 2 * (1 - s ^ 2 * p) ≤ Dt),
    Integrable (fun x : ℕ × (ℕ × ℕ → ℝ) => Fx B r T z s p (x.1 + 1, x.2)) (B.Q p) ∧
    |∫ x, (Fx B r T z s p (x.1 + 1, x.2) - Fx B r T z s p x) ∂B.Q p - (-B.lam * TinStep B.lam B.u Qd r ρ)| ≤ ε + K₀ * Dt ∧
    ∀ A : ℕ × (ℕ × ℕ → ℝ) → ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ, (∀ l c c', Measurable fun x => A x l c c') → (∀ x l c c', |A x l c c'| ≤ 1) →
      (∀ n g, A (n, fun q => g (insR n q)) = A (n, g)) →
      |∫ ω : OX k p T, av2 (Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (fun c c' => A ω.1 (meet c.1 c'.1) c.2 c'.2 *
          (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1))) ∂PO B T p -
        ∫ ω : OX k p T, av2 (Gs B r T z s p ω) (fun c c' => A ω.1 (meet c.1 c'.1) c.2 c'.2 * FLr B r ρ Qd Ψ₁ Ψ₂ (meet c.1 c'.1)) ∂PO B T p| ≤ ε + K₀ * Dt := by
  obtain ⟨K₀, hK₀, key⟩ := step_c (rowVOK (B := B)) (Ψ₁ := fun _ => Ψ₁) (Ψ₂ := fun _ => Ψ₂) (fun _ => hΨ₁) (fun _ => hΨ₂) (fun _ => h₁) (fun _ => h₂)
    (cE k (B.lam * B.L).toNNReal (B.lam * |B.u 0|) 0 1) 1 hε
  refine ⟨K₀, hK₀, ?_⟩
  intro t r hr T z p s hz hp hs ρ Qd hL Dt hD
  have hvar : ∀ (c : Fin p → Fin m) a, lc (rowφ B s c a) (rowφ B s c a) ≤ 1 := fun c a => by
    rw [rowφ_Gam hp]
    have := (le_abs_self _).trans (Gam_abs (B := B) hp c c a a)
    calc _ ≤ s ^ 2 * p * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 := by rw [mul_one]; exact hs
  have hT : TrueOK (r := r) (X := Unit) (B.lam * B.L).toNNReal (B.lam * |B.u 0|) (B.Q p) (fun (_ : OX k p T) (_ : Cf r p m × Unit) => (0 : ℝ))
      (fun _ s' => rowφ B s s'.1.2) (fun _ => 0) (fun _ => 1) (cE k (B.lam * B.L).toNNReal (B.lam * |B.u 0|) 0 1) :=
    { mθ := fun s => measurable_const
      mφ := fun s a => (measurable_lc _).comp measurable_snd
      bΘ := fun ω s => by simp
      bV := fun ω s a => hvar _ _
      int := integrable_const _
      bC := by simp }
  have hDD : ∫ ω : OX k p T, DD (GS (r := r) (muP p B.μ) (hBx B r z s ω.1) (B.wf r T z) ω.2) (Measure.dirac ()) (fun _ => (0 : ℝ)) (fun c => rowφ B s c.2)
      (fun _ => 0) ρ Qd ∂(B.Q p).prod (treeLaw (Pg (CI k p T))) ≤ Dt := by
    have iE := epsI_int (B := B) (T := T) (z := z) (s := s) hp hL.b hL.bd
    refine (integral_mono_of_nonneg (g := fun ω => epsI B r T z s p ρ Qd ω + 2 * k ^ 2 * (1 - s ^ 2 * p)) (Eventually.of_forall fun ω => ?_)
      (iE.add (integrable_const _)) ?_).trans ?_
    · unfold DD av2; positivity
    · filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
      have : IsProbabilityMeasure (GS (r := r) (muP p B.μ) (hBx B r z s ω.1) (B.wf r T z) ω.2) := hω
      exact DD_row hp hs hL.b hL.bd
    · rw [integral_add iE (integrable_const _)]; simp only [integral_const, probReal_univ, one_smul]; exact hD
  obtain ⟨i1, k1, k2⟩ := key hr (π₀ := muP p B.μ) (πX := Measure.dirac ()) (h₀ := hBx B r z s) (fun c => meas_hBx hr c) (B.wf r T z)
    (Q₀ := B.Q p) (θ := fun _ _ => 0) (φ := fun _ c => rowφ B s c.2) hT (integrable_const _) (integrable_const _) (fun c c' a a' => measurable_const) hL hDD
  -- the marginal of the tree
  have eX : ∀ (q : OX k p T × (ℕ → ℝ)), IsProbabilityMeasure (Gs B r T z s p q.1) → XX (GX r (muP p B.μ) (Measure.dirac ()) (hBx B r z s) (B.wf r T z) q.1)
      (Wt' (fun (_ : Unit) h => B.lam * B.u h) (fun _ => 0) (fun s' => rowφ B s s'.1.2) q.2) = XX (Gs B r T z s p q.1) (Wr B s q.2) := fun q hq => by
    have : Wt' (fun (_ : Unit) h => B.lam * B.u h) (fun _ => 0) (fun s' : Cf r p m × Unit => rowφ B s s'.1.2) q.2 = fun s' => Wr B s q.2 s'.1 := by
      funext s'; unfold Wt' Wr yr; simp
    have hq' : IsProbabilityMeasure (GS (r := r) (muP p B.μ) (hBx B r z s q.1.1) (B.wf r T z) q.1.2) := hq
    rw [this]; exact XX_fst _ _ _
  have eP : ∀ᵐ q ∂(PO B T p).prod (gInf ℕ), IsProbabilityMeasure (Gs B r T z s p q.1) :=
    (measurePreserving_fst (μ := PO B T p) (ν := gInf ℕ)).quasiMeasurePreserving.ae (Gs_prob hr)
  have hR := rowM_mp (B := B) (T := T) (p := p)
  obtain ⟨C, hC, hdev⟩ := H_dev B hr T
  obtain ⟨iF, iL, -⟩ := hdev hp hs hz
  have mL : ∀ {f : ℕ × (ℕ × ℕ → ℝ) → ℕ × (ℕ × ℕ → ℝ)}, Measurable f → Measurable fun ω : OX k p T => logZT (muP p B.μ) (B.H r T z s (f ω.1)) ω.2 := fun {f} hf =>
    (meas_logZT (X := ℕ × (ℕ × ℕ → ℝ)) (h := fun x => hBx B r z s (f x)) (fun c => (meas_hBx hr c).comp hf) (B.wf r T z))
  have iL0 : Integrable (fun ω : OX k p T => logZT (muP p B.μ) (B.H r T z s ω.1) ω.2) (PO B T p) := by
    have h1 : Integrable (fun ω : OX k p T => logZT (muP p B.μ) (B.H r T z s ω.1) ω.2 - Fe B r T z s p) (PO B T p) :=
      (integrable_norm_iff ((mL measurable_id).sub_const _).aestronglyMeasurable).1 iL
    exact (h1.add (integrable_const (Fe B r T z s p))).congr (Eventually.of_forall fun ω => by simp only [Pi.add_apply]; ring)
  have i2 : Integrable (fun q : OX k p T × (ℕ → ℝ) => log (XX (Gs B r T z s p q.1) (Wr B s q.2))) ((PO B T p).prod (gInf ℕ)) :=
    i1.congr (eP.mono fun q hq => by dsimp only; rw [eX q hq])
  have i3 := (hR.integrable_comp i2.aestronglyMeasurable).2 i2
  have i4 : Integrable (fun ω : OX k p T => logZT (muP p B.μ) (B.H r T z s (ω.1.1 + 1, ω.1.2)) ω.2 - logZT (muP p B.μ) (B.H r T z s ω.1) ω.2) (PO B T p) :=
    i3.congr (row_logZ hr)
  have i5 : Integrable (fun ω : OX k p T => logZT (muP p B.μ) (B.H r T z s (ω.1.1 + 1, ω.1.2)) ω.2) (PO B T p) := by
    exact (i4.add iL0).congr (Eventually.of_forall fun ω => by simp only [Pi.add_apply]; ring)
  have e5 : ∀ x : ℕ × (ℕ × ℕ → ℝ), ∫ y, logZT (muP p B.μ) (B.H r T z s x) y ∂treeLaw (Pg (CI k p T)) = Fx B r T z s p x := fun x =>
    Hl_casc (π₀ := muP p B.μ) hr (hBx B r z s x) (B.wf r T z)
  have i6 : Integrable (fun x : ℕ × (ℕ × ℕ → ℝ) => Fx B r T z s p (x.1 + 1, x.2)) (B.Q p) := by
    have := i5.integral_prod_left
    simpa only [e5] using this
  refine ⟨i6, ?_, fun A mA bA hA => ?_⟩
  · have h1 : ∫ q : OX k p T × (ℕ → ℝ), log (XX (GX r (muP p B.μ) (Measure.dirac ()) (hBx B r z s) (B.wf r T z) q.1)
        (Wt' (fun (_ : Unit) h => B.lam * B.u h) (fun _ => 0) (fun s' => rowφ B s s'.1.2) q.2)) ∂(PO B T p).prod (gInf ℕ) =
        ∫ x, (Fx B r T z s p (x.1 + 1, x.2) - Fx B r T z s p x) ∂B.Q p := by
      calc _ = ∫ q : OX k p T × (ℕ → ℝ), log (XX (Gs B r T z s p q.1) (Wr B s q.2)) ∂(PO B T p).prod (gInf ℕ) :=
            integral_congr_ae (eP.mono fun q hq => by dsimp only; rw [eX q hq])
        _ = ∫ ω : OX k p T, (logZT (muP p B.μ) (B.H r T z s (ω.1.1 + 1, ω.1.2)) ω.2 - logZT (muP p B.μ) (B.H r T z s ω.1) ω.2) ∂PO B T p := by
            rw [← mp_int hR i2.aestronglyMeasurable]; exact integral_congr_ae (row_logZ hr)
        _ = _ := by
            rw [integral_sub i5 iL0, integral_sub i6 iF, integral_prod _ i5, integral_prod _ iL0]
            simp only [e5]
    rw [← h1, ← FV_row ρ Qd hB.out.hlam.ne']
    exact k1
  · have h := k2 A mA bA
    set F : OX k p T × (ℕ → ℝ) → Cf r p m → Cf r p m → ℝ := fun q c c' => A q.1.1 (meet c.1 c'.1) c.2 c'.2 *
      (Ψ₁ (yr B s q.2 c.2) * Ψ₂ (yr B s q.2 c'.2)) with hF
    have h1 : ∫ q : OX k p T × (ℕ → ℝ), RA (GX r (muP p B.μ) (Measure.dirac ()) (hBx B r z s) (B.wf r T z) q.1)
        (Wt' (fun (_ : Unit) h => B.lam * B.u h) (fun _ => 0) (fun s' => rowφ B s s'.1.2) q.2)
        (tst (fun _ => Ψ₁) (fun _ => Ψ₂) (fun c c' => A q.1.1 (meet c.1 c'.1) c.2 c'.2) (fun s' => rowφ B s s'.1.2) q.2) ∂(PO B T p).prod (gInf ℕ) =
        ∫ q : OX k p T × (ℕ → ℝ), RA (Gs B r T z s p q.1) (Wr B s q.2) (F q) ∂(PO B T p).prod (gInf ℕ) := by
      refine integral_congr_ae (eP.mono fun q hq => ?_)
      have e1 : Wt' (fun (_ : Unit) h => B.lam * B.u h) (fun _ => 0) (fun s' : Cf r p m × Unit => rowφ B s s'.1.2) q.2 = fun s' => Wr B s q.2 s'.1 := by
        funext s'; unfold Wt' Wr yr; simp
      have hq' : IsProbabilityMeasure (GS (r := r) (muP p B.μ) (hBx B r z s q.1.1) (B.wf r T z) q.1.2) := hq
      dsimp only
      rw [e1]
      exact RA_fst (GS (r := r) (muP p B.μ) (hBx B r z s q.1.1) (B.wf r T z) q.1.2) (Measure.dirac ()) (Wr B s q.2) (F q)
    have mF : Measurable fun q : OX k p T × (ℕ → ℝ) => RA (Gs B r T z s p q.1) (Wr B s q.2) (F q) := by
      refine meas_RA' (G := fun q : OX k p T × (ℕ → ℝ) => Gs B r T z s p q.1) (meas_Gs.comp measurable_fst) (W := fun q => Wr B s q.2) (fun c => ?_) fun c c' => ?_
      · exact ((hB.out.hu.cont.measurable.comp ((meas_yr c.2).comp measurable_snd)).const_mul _).neg
      · exact ((mA _ _ _).comp measurable_fst.fst).mul ((hΨ₁.measurable.comp ((meas_yr c.2).comp measurable_snd)).mul
          (hΨ₂.measurable.comp ((meas_yr c'.2).comp measurable_snd)))
    have h2 : ∫ q : OX k p T × (ℕ → ℝ), RA (Gs B r T z s p q.1) (Wr B s q.2) (F q) ∂(PO B T p).prod (gInf ℕ) =
        ∫ ω : OX k p T, av2 (Gs B r T z s p ((ω.1.1 + 1, ω.1.2), ω.2)) (fun c c' => A ω.1 (meet c.1 c'.1) c.2 c'.2 *
          (Ψ₁ (B.y s ω.1.2 c.2 ω.1.1) * Ψ₂ (B.y s ω.1.2 c'.2 ω.1.1))) ∂PO B T p := by
      rw [← mp_int hR mF.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [Gs_succ (B := B) (T := T) (z := z) (s := s) hr (fun x c c' => A x (meet c.1 c'.1) c.2 c'.2 *
          (Ψ₁ (B.y s x.2 c.2 x.1) * Ψ₂ (B.y s x.2 c'.2 x.1)))] with ω hω
      rw [← hω]
      congr 1
      funext c c'
      simp only [hF, y_yr]
      rw [hA]
    rw [← h2, ← h1]
    exact h

end GaussianComparison.Cascade.Cav
