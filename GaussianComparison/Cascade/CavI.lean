/-
Paper V, `app:cavity`: the law of the rescaled system, and the transfer of averages to the system with one more column.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavN

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise Topology NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-! ### The rescaled system -/

section Old

/-- The array at the larger scale. -/
def Rη (k p : ℕ) {t : ℕ} (T : Fin t → DIdx) (a b : ℝ) (q : OX k p T × YY ℕ Unit) : OX k p T := ((q.1.1.1, fun i => a * q.1.1.2 i + b * q.2.1 i), q.1.2)

lemma Rη_mp (B : CavB k m) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : MeasurePreserving (Rη k p T a b) ((PO B T p).prod (QY ℕ Unit)) (PO B T p) := by
  have h1 := gInf_rot (I := ℕ × ℕ) hab
  -- drop the trivial coordinates
  have h0 : MeasurePreserving (fun q : OX k p T × YY ℕ Unit => (q.1, q.2.1)) ((PO B T p).prod (QY ℕ Unit)) ((PO B T p).prod (gInf (ℕ × ℕ))) :=
    (MeasurePreserving.id (PO B T p)).prod measurePreserving_fst
  -- `((n,g),t),ζ ↦ ((n,(g,ζ)),t)`
  have h2 : MeasurePreserving (fun q : ((ℕ × (ℕ × ℕ → ℝ)) × TX (CI k p T)) × (ℕ × ℕ → ℝ) => ((q.1.1.1, (q.1.1.2, q.2)), q.1.2)) ((PO B T p).prod (gInf (ℕ × ℕ)))
      (((poissonMeasure (B.α * p).toNNReal).prod ((gInf (ℕ × ℕ)).prod (gInf (ℕ × ℕ)))).prod (treeLaw (Pg (CI k p T)))) := by
    have a1 := measurePreserving_prodAssoc (B.Q p) (treeLaw (Pg (CI k p T))) (gInf (ℕ × ℕ))
    have a2 := (MeasurePreserving.id (B.Q p)).prod (Measure.measurePreserving_swap (μ := treeLaw (Pg (CI k p T))) (ν := gInf (ℕ × ℕ)))
    have a3 := (measurePreserving_prodAssoc (B.Q p) (gInf (ℕ × ℕ)) (treeLaw (Pg (CI k p T)))).symm
    have a4 := (measurePreserving_prodAssoc (poissonMeasure (B.α * p).toNNReal) (gInf (ℕ × ℕ)) (gInf (ℕ × ℕ))).prod (MeasurePreserving.id (treeLaw (Pg (CI k p T))))
    exact a4.comp (a3.comp (a2.comp a1))
  have h3 := ((MeasurePreserving.id (poissonMeasure (B.α * p).toNNReal)).prod h1).prod (MeasurePreserving.id (treeLaw (Pg (CI k p T))))
  exact h3.comp (h2.comp h0)

variable [hB : Fact B.OK] (hr : 1 ≤ r)

/-- The logarithm of the increment of the rescaling. -/
def lOld (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s η : ℝ) (p : ℕ) (q : OX k p T × YY ℕ Unit) : ℝ :=
  log (XX (GX r (muP p B.μ) (Measure.dirac ()) (hBx B r z s) (B.wf r T z) q.1)
      (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DO B η) (fun _ _ => 0) (fun _ => 0) q))

lemma y_old {s' a b η : ℝ} (ha : s' * a = s) (hb : s' * b = η) (g ζ : ℕ × ℕ → ℝ) (c : Fin p → Fin m) (i : ℕ) :
    B.y s' (fun q => a * g q + b * ζ q) c i = B.y s g c i + dl' (DO B η (c, ())) (rw' ζ i) := by
  funext x
  have e : dl' (DO B η (c, ())) (rw' ζ i) x = ∑ j : Fin p, η * B.V (c j) x * ζ (i, j) := by
    unfold dl' DO rowφ
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [lc_single]; rfl
  rw [Pi.add_apply, e]
  unfold CavB.y
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ha, ← hb]; ring

lemma Hl_old {s' a b η : ℝ} (ha : s' * a = s) (hb : s' * b = η) (q : OX k p T × YY ℕ Unit) (c : Cf r p m × Unit) :
    Hl (hBx B r z s' (Rη k p T a b q).1) (B.wf r T z) (br (Rη k p T a b q).2.2 c.1.1) c.1.2 = Hl (hBx B r z s q.1.1) (B.wf r T z) (br q.1.2.2 c.1.1) c.1.2 +
      We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DO B η) (fun _ _ => 0) (fun _ => 0) q c := by
  have h2 : B.en s' (Rη k p T a b q).1 c.1.2 = B.en s q.1.1 c.1.2 + -B.lam * SE B.u (DO B η (c.1.2, c.2)) (fun i => B.y s q.1.1.2 c.1.2 i) q.1.1.1 q.2.1 := by
    unfold CavB.en SE dR
    have e0 : (Rη k p T a b q).1.1 = q.1.1.1 := rfl
    rw [← mul_add, e0, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := y_old (B := B) ha hb q.1.1.2 q.2.1 c.1.2 i
    simp only [Rη]
    rw [this]; ring
  unfold Hl We hBx
  rw [h2, map_zero]
  have : (Rη k p T a b q).2.2 = q.1.2.2 := rfl
  rw [this]; ring

include hr
/-- **The law of the rescaled system.** -/
theorem old_law (hz : Z3 z) (hp : 0 < p) {s' a b η : ℝ} (hs : SOK s p) (hs' : SOK s' p) (ha : s' * a = s) (hb : s' * b = η) (hab : a ^ 2 + b ^ 2 = 1) :
    ∫ q, lOld B r T z s η p q ∂(PO B T p).prod (QY ℕ Unit) = Fe B r T z s' p - Fe B r T z s p := by
  obtain ⟨i1, e1⟩ := lZ_int (T := T) (z := z) (s := s) (B := B) hr hz hp hs
  obtain ⟨i2, e2⟩ := lZ_int (T := T) (z := z) (s := s') (B := B) hr hz hp hs'
  have hR := Rη_mp (k := k) (p := p) (T := T) B hab
  have h1 := good_gen (Q₀ := B.Q p) (π₀ := muP p B.μ) hr (fun c => meas_hBx (B := B) (s := s) (z := z) hr c) (B.wf r T z)
  have h1' := (measurePreserving_fst (μ := PO B T p) (ν := QY ℕ Unit)).quasiMeasurePreserving.ae h1
  have h2 := good_gen (Q₀ := B.Q p) (π₀ := muP p B.μ) hr (fun c => meas_hBx (B := B) (s := s') (z := z) hr c) (B.wf r T z)
  have h2' := hR.quasiMeasurePreserving.ae h2
  have h3 : ∀ᵐ x ∂PO B T p, IsProbabilityMeasure (treeMeas r x.2.1 (muP p B.μ)) := by
    have := expLaw_prob
    have : IsProbabilityMeasure (markLaw (Pg (CI k p T))) := by unfold markLaw; infer_instance
    have m1 : MeasurePreserving (fun x : OX k p T => x.2.1) (PO B T p) expLaw := measurePreserving_fst.comp measurePreserving_snd
    exact m1.quasiMeasurePreserving.ae ((expLaw_ae (r := r) (π₀ := muP p B.μ) hr).mono fun e he => he.2)
  have h3' := (measurePreserving_fst (μ := PO B T p) (ν := QY ℕ Unit)).quasiMeasurePreserving.ae h3
  have key : ∀ᵐ q ∂(PO B T p).prod (QY ℕ Unit), lOld B r T z s η p q = lZ B r T z s' p (Rη k p T a b q) - lZ B r T z s p q.1 := by
    filter_upwards [h1', h2', h3'] with q ⟨a1, a2⟩ ⟨b1, b2⟩ a3
    set A : Cf r p m × Unit → ℝ := fun c => Hl (hBx B r z s q.1.1) (B.wf r T z) (br q.1.2.2 c.1.1) c.1.2
    have e3 : GX r (muP p B.μ) (Measure.dirac ()) (hBx B r z s) (B.wf r T z) q.1 = ((treeMeas r q.1.2.1 (muP p B.μ)).prod (Measure.dirac ())).tilted A :=
      tilted_prod_left (treeMeas r q.1.2.1 (muP p B.μ)) (Measure.dirac ()) (measurable_of_countable _)
    have e4 : ∀ G : Cf r p m → ℝ, ∫ c, G c.1 ∂(treeMeas r q.1.2.1 (muP p B.μ)).prod (Measure.dirac ()) = ∫ c, G c ∂treeMeas r q.1.2.1 (muP p B.μ) := fun G =>
      mp_int (measurePreserving_fst (μ := treeMeas r q.1.2.1 (muP p B.μ)) (ν := Measure.dirac ())) (g := G) (measurable_of_countable _).aestronglyMeasurable
    set D : Cf r p m → ℝ := fun c => Hl (hBx B r z s' (Rη k p T a b q).1) (B.wf r T z) (br (Rη k p T a b q).2.2 c.1) c.2
    have e5 := e4 fun c => exp (Hl (hBx B r z s q.1.1) (B.wf r T z) (br q.1.2.2 c.1) c.2)
    have e6 := e4 fun c => exp (D c)
    have b2' : 0 < ∫ c, exp (D c) ∂treeMeas r q.1.2.1 (muP p B.μ) := b2
    unfold lOld
    rw [e3, log_tilt _ A (fun c => D c.1) _ (fun c => Hl_old ha hb q c) (by rw [e5]; exact a2) (by rw [e6]; exact b2'), e5, e6]
    rfl
  have j2 : Integrable (fun q => lZ B r T z s' p (Rη k p T a b q)) ((PO B T p).prod (QY ℕ Unit)) := hR.integrable_comp_of_integrable i2
  rw [integral_congr_ae key, integral_sub j2 (i1.comp_fst _), mp_int hR (g := lZ B r T z s' p) i2.aestronglyMeasurable, e2]
  have := integral_fun_fst (μ := PO B T p) (ν := QY ℕ Unit) (f := lZ B r T z s p)
  simp only [probReal_univ, one_smul] at this
  rw [this, e1]

end Old

/-! ### Averages in the system with one more column -/

section Trans

variable [hB : Fact B.OK]

/-- A test function on the larger system: the old columns and the last one. -/
def FT (r p m : ℕ) (A : ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ) (Ψ₁ Ψ₂ : Fin m → ℝ) (c c' : Cf r (p + 1) m) : ℝ :=
  A (meet c.1 c'.1) (Fin.init c.2 : Fin p → Fin m) (Fin.init c'.2 : Fin p → Fin m) * (Ψ₁ (c.2 (Fin.last p)) * Ψ₂ (c'.2 (Fin.last p)))

lemma FT_abs {A : ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ} (hA : ∀ l c c', |A l c c'| ≤ 1) {Ψ₁ Ψ₂ : Fin m → ℝ} (h₁ : ∀ x, |Ψ₁ x| ≤ 1) (h₂ : ∀ x, |Ψ₂ x| ≤ 1) (c c' : Cf r (p + 1) m) :
    |FT r p m A Ψ₁ Ψ₂ c c'| ≤ 1 := by
  unfold FT
  rw [abs_mul, abs_mul]
  exact mul_le_one₀ (hA _ _ _) (by positivity) (mul_le_one₀ (h₁ _) (abs_nonneg _) (h₂ _))

lemma FT_sn (A : ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ) (Ψ₁ Ψ₂ : Fin m → ℝ) (c c' : Cf r p m × Fin m) :
    FT r p m A Ψ₁ Ψ₂ (snC c) (snC c') = A (meet c.1.1 c'.1.1) c.1.2 c'.1.2 * (Ψ₁ c.2 * Ψ₂ c'.2) := by
  simp only [FT, snC, Fin.init_snoc, Fin.snoc_last]

lemma τp_pos (p : ℕ) : 0 < τp p := by unfold τp; positivity

/-- The averages of the new column, in the notation of the limit. -/
abbrev FLc (B : CavB k m) (r : ℕ) (ℓ : ℕ → KM k) (Sb Hb' : KM k) (νb : Fin m → ℝ) (Ψ₁ Ψ₂ : Fin m → ℝ) (l : ℕ) : ℝ :=
  FL r (muM B.μ) (vN B) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb) (fun x _ => Ψ₁ x) (fun x _ => Ψ₂ x) l

/-- **The transfer of averages**, for a finite family of test functions. -/
theorem transfer (B : CavB k m) [hB : Fact B.OK] {ι : Type} [Fintype ι] (Ψ₁ Ψ₂ : ι → Fin m → ℝ) (h₁ : ∀ i x, |Ψ₁ i x| ≤ 1) (h₂ : ∀ i x, |Ψ₂ i x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ P₀ : ℕ, ∀ {t r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) (z : ZPar k m t) {p : ℕ} {s : ℝ} (hz : Z3 z) (hp : 0 < p) (hP : P₀ ≤ p) (hs : s ^ 2 * ((p : ℝ) + 1) = 1)
    {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') {νb : Fin m → ℝ} (hν : ∀ a, 0 ≤ νb a ∧ νb a ≤ 1) {Dt : ℝ} (hDt : 0 ≤ Dt)
    (hD : ∫ ω, (eCI B r T z s p ℓ Sb Hb' ω + eTI B r T z s p νb ω) ∂PO B T p ≤ Dt),
    (∀ _ : ι, Integrable (lNew B r T z s p) ((PO B T p).prod (QY Unit (List ℕ × Fin k))) ∧
      |∫ q, lNew B r T z s p q ∂(PO B T p).prod (QY Unit (List ℕ × Fin k)) - FV r (muM B.μ) (vN B) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb)| ≤ ε + K₀ * Dt) ∧
    ∀ (i : ι) (A : ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ), (∀ l c c', |A l c c'| ≤ 1) →
      |∫ x, av2 (Gs B r T z s (p + 1) x) (FT r p m A (Ψ₁ i) (Ψ₂ i)) ∂PM k (p + 1) T (B.α * p).toNNReal -
        ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => A (meet c.1 c'.1) c.2 c'.2 * FLc B r ℓ Sb Hb' νb (Ψ₁ i) (Ψ₂ i) (meet c.1 c'.1)) ∂PO B T p| ≤
          ε + K₀ * Dt + (1 + 4 * CTen k T) * √(τp p) := by
  choose K hK P hK' using fun i => new_col B (h₁ i) (h₂ i) hε
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK i, ∑ i, P i, ?_⟩
  intro t r hr T z p s hz hp hP hs ℓ Sb Hb' hR νb hν Dt hDt hD
  have hKi : ∀ i, K i ≤ ∑ i, K i := fun i => Finset.single_le_sum (fun i _ => hK i) (mem_univ i)
  have hPi : ∀ i, P i ≤ p := fun i => (Finset.single_le_sum (fun i _ => Nat.zero_le _) (mem_univ i)).trans hP
  refine ⟨fun i => ?_, fun i A hA => ?_⟩
  · obtain ⟨n1, n2, -⟩ := hK' i hr T z hz hp (hPi i) hs hR hν hD
    refine ⟨n1, n2.trans ?_⟩
    have := mul_le_mul_of_nonneg_right (hKi i) hDt; linarith
  · obtain ⟨-, -, n3⟩ := hK' i hr T z hz hp (hPi i) hs hR hν hD
    have n4 := n3 A hA
    have hτ := τp_pos p
    have h5 := bridge_avg (T := T) (z := z) (s := s) (B := B) hr hz hp (FT_abs (r := r) hA (h₁ i) (h₂ i)) (Real.sqrt_pos.2 hτ)
    have e5 : √(τp p) + 4 * (CTen k T * τp p) / √(τp p) = (1 + 4 * CTen k T) * √(τp p) := by
      have := Real.mul_self_sqrt hτ.le
      have h0 := (Real.sqrt_pos.2 hτ).ne'
      rw [add_mul, one_mul]; congr 1
      rw [div_eq_iff h0, mul_assoc (4 * CTen k T), this]; ring
    rw [e5] at h5
    have e6 : ∀ q, rNew B r T z s p (FT r p m A (Ψ₁ i) (Ψ₂ i)) q = RA (GX r (muP p B.μ) (muM B.μ) (hBx B r z s) (B.wf r T z) q.1)
          (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) q)
          (fun c c' => A (meet c.1.1 c'.1.1) c.1.2 c'.1.2 * (Ψ₁ i c.2 * Ψ₂ i c'.2)) := fun q => by
      unfold rNew; simp only [FT_sn]
    simp only [e6] at h5
    refine (abs_sub_le _ _ _).trans ((add_le_add h5 n4).trans ?_)
    have := mul_le_mul_of_nonneg_right (hKi i) hDt; linarith

/-- The averages of a constant are one. -/
lemma FLc_one (hB' : B.OK) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') (νb : Fin m → ℝ) {l : ℕ} (hl : l ≤ r) : FLc B r ℓ Sb Hb' νb (fun _ => 1) (fun _ => 1) l = 1 := by
  have hμ := muM_prob hB'.hV
  obtain ⟨K, C, hK⟩ := Hb_HOK (r := r) (vNOK hB') (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb)
  rw [Hb_new hB' hR] at hK
  unfold FLc
  rw [FL_new hB' hR (Ψ₁ := fun _ => 1) (Ψ₂ := fun _ => 1)]
  simp only [mul_one]
  exact (lev_one expMom_gauss (NeZero.ne _) hK hl (f := fun _ => 1) (C := 1) ⟨measurable_const, fun x => by simp⟩).trans (nuR_one hB'.hV hB'.hU _ _)

end Trans

section Succ

variable [hB : Fact B.OK]

lemma av2_near {C : Type} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] {G : Measure C} [IsZeroOrProbabilityMeasure G] {F F' : C → C → ℝ} {A e : ℝ}
    (hA : 0 ≤ A) (hF : ∀ c c', |F c c'| ≤ A) (hF' : ∀ c c', |F' c c'| ≤ A) (he : 0 ≤ e) (h : ∀ c c', |F c c' - F' c c'| ≤ e) : |av2 G F - av2 G F'| ≤ e := by
  have h1 := av2_lin (G := G) hA hA hF hF' 1 (-1)
  have h2 : av2 G F - av2 G F' = av2 G fun c c' => 1 * F c c' + -1 * F' c c' := by rw [h1]; ring
  rw [h2]
  exact av2_abs he fun c c' => by have := h c c'; rwa [one_mul, neg_one_mul, ← sub_eq_add_neg]

/-- The mean number of rows is changed from `αp` to `α(p+1)`. -/
lemma PM_tv (hr : 1 ≤ r) (hp : 0 < p) {q : ℕ} {F : Cf r q m → Cf r q m → ℝ} (hF : ∀ c c', |F c c'| ≤ 1) :
    |∫ x, av2 (Gs B r T z s q x) F ∂PM k q T (B.α * (p + 1 : ℕ)).toNNReal - ∫ x, av2 (Gs B r T z s q x) F ∂PM k q T (B.α * p).toNNReal| ≤ B.α * (1 / √(B.α * p)) := by
  have hα := hB.out.hα
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e : (B.α * (p + 1 : ℕ)).toNNReal = (B.α * p).toNNReal + B.α.toNNReal := by
    rw [← Real.toNNReal_add (by positivity) hα.le]; congr 1; push_cast; ring
  set φ : ℕ → ℝ := fun n => ∫ y : (ℕ × ℕ → ℝ) × TX (CI k q T), av2 (Gs B r T z s q ((n, y.1), y.2)) F ∂(gInf (ℕ × ℕ)).prod (treeLaw (Pg (CI k q T)))
  have hφ : ∀ n, |φ n| ≤ 1 := fun n => abs_int_le fun y => av2_abs zero_le_one hF
  have h1 : ∀ M : ℝ≥0, ∫ x, av2 (Gs B r T z s q x) F ∂PM k q T M = ∫ n, φ n ∂poissonMeasure M := fun M => by
    have hi := av2_int (B := B) (z := z) (s := s) (T := T) hr M zero_le_one hF
    have hm := (measurePreserving_prodAssoc (poissonMeasure M) (gInf (ℕ × ℕ)) (treeLaw (Pg (CI k q T)))).symm
    have h2 := mp_int hm hi.aestronglyMeasurable
    rw [← h2]
    exact integral_prod _ (hm.integrable_comp_of_integrable hi)
  rw [h1, h1, e]
  have h3 := pois_tv (N := (B.α * p).toNNReal) (a := B.α.toNNReal) (Real.toNNReal_pos.2 (by positivity)) hφ
  rwa [Real.coe_toNNReal _ hα.le, Real.coe_toNNReal _ (by positivity)] at h3

lemma Gam_init (hp : 0 < p) (c c' : Fin (p + 1) → Fin m) (a b : Fin k) :
    |Gam B c c' a b - Gam B (Fin.init c : Fin p → Fin m) (Fin.init c' : Fin p → Fin m) a b| ≤ 2 / ((p : ℝ) + 1) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 := Gam_abs (B := B) hp (Fin.init c : Fin p → Fin m) (Fin.init c' : Fin p → Fin m) a b
  have e : Gam B c c' a b - Gam B (Fin.init c : Fin p → Fin m) (Fin.init c' : Fin p → Fin m) a b =
      (B.V (c (Fin.last p)) a * B.V (c' (Fin.last p)) b - Gam B (Fin.init c : Fin p → Fin m) (Fin.init c' : Fin p → Fin m) a b) / ((p : ℝ) + 1) := by
    simp only [Gam, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.init]
    push_cast; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) + 1)]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
  have : |B.V (c (Fin.last p)) a * B.V (c' (Fin.last p)) b| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (V_abs hB.out _ _) (abs_nonneg _) (V_abs hB.out _ _)
  linarith

lemma typ_init (hp : 0 < p) (c : Fin (p + 1) → Fin m) (a : Fin m) : |typ c a - typ (Fin.init c : Fin p → Fin m) a| ≤ 1 / ((p : ℝ) + 1) := by
  have h := typ_snoc hp (Fin.init c : Fin p → Fin m) (c (Fin.last p)) a
  rw [Fin.snoc_init_self] at h
  rw [h, add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) + 1)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 := ix_mem (c (Fin.last p)) a
  have h2 := typ_mem (Fin.init c : Fin p → Fin m) a
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Averages in two consecutive systems.** -/
lemma avg_succ (hr : 1 ≤ r) (hp : 0 < p) {E : ℝ}
    (HT : ∀ A : ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ, (∀ l c c', |A l c c'| ≤ 1) →
      |∫ x, av2 (Gs B r T z s (p + 1) x) (FT r p m A (fun _ => 1) (fun _ => 1)) ∂PM k (p + 1) T (B.α * p).toNNReal -
        ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => A (meet c.1 c'.1) c.2 c'.2) ∂PO B T p| ≤ E)
    {A : ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ} (hA : ∀ l c c', |A l c c'| ≤ 1) {F : Cf r (p + 1) m → Cf r (p + 1) m → ℝ} (hF : ∀ c c', |F c c'| ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ c c', |F c c' - A (meet c.1 c'.1) (Fin.init c.2 : Fin p → Fin m) (Fin.init c'.2 : Fin p → Fin m)| ≤ e) :
    |∫ x, av2 (Gs B r T z s (p + 1) x) F ∂PM k (p + 1) T (B.α * p).toNNReal - ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => A (meet c.1 c'.1) c.2 c'.2) ∂PO B T p| ≤ E + e ∧
    |∫ x, av2 (Gs B r T z s (p + 1) x) F ∂PO B T (p + 1) - ∫ ω, av2 (Gs B r T z s p ω) (fun c c' => A (meet c.1 c'.1) c.2 c'.2) ∂PO B T p| ≤ E + e + B.α * (1 / √(B.α * p)) := by
  have hFT := FT_abs (r := r) hA (Ψ₁ := fun _ => 1) (Ψ₂ := fun _ => 1) (fun _ => by simp) (fun _ => by simp)
  have h1 : |∫ x, av2 (Gs B r T z s (p + 1) x) F ∂PM k (p + 1) T (B.α * p).toNNReal - ∫ x, av2 (Gs B r T z s (p + 1) x) (FT r p m A (fun _ => 1) (fun _ => 1)) ∂PM k (p + 1) T (B.α * p).toNNReal| ≤ e := by
    rw [← integral_sub (av2_int hr _ zero_le_one hF) (av2_int hr _ zero_le_one hFT)]
    refine abs_int_le fun x => av2_near zero_le_one hF hFT he fun c c' => ?_
    have := h c c'
    simpa only [FT, mul_one] using this
  have h2 := HT A hA
  have h3 := abs_sub_le (∫ x, av2 (Gs B r T z s (p + 1) x) F ∂PM k (p + 1) T (B.α * p).toNNReal) (∫ x, av2 (Gs B r T z s (p + 1) x) (FT r p m A (fun _ => 1) (fun _ => 1)) ∂PM k (p + 1) T (B.α * p).toNNReal)
    (∫ ω, av2 (Gs B r T z s p ω) (fun c c' => A (meet c.1 c'.1) c.2 c'.2) ∂PO B T p)
  have h4 := PM_tv (B := B) (T := T) (z := z) (s := s) hr hp hF
  have h5 := abs_sub_le (∫ x, av2 (Gs B r T z s (p + 1) x) F ∂PO B T (p + 1)) (∫ x, av2 (Gs B r T z s (p + 1) x) F ∂PM k (p + 1) T (B.α * p).toNNReal)
    (∫ ω, av2 (Gs B r T z s p ω) (fun c c' => A (meet c.1 c'.1) c.2 c'.2) ∂PO B T p)
  have h6 : |∫ x, av2 (Gs B r T z s (p + 1) x) F ∂PO B T (p + 1) - ∫ x, av2 (Gs B r T z s (p + 1) x) F ∂PM k (p + 1) T (B.α * p).toNNReal| ≤ B.α * (1 / √(B.α * p)) := h4
  exact ⟨by linarith, by linarith⟩

end Succ

end GaussianComparison.Cascade.Cav
