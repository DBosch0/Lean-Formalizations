/-
Paper V, `app:cavity`: a change of the mean number of rows, exchangeability of the columns, and the increment of the free energy.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavBr

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise Topology NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

section Pois

variable {N a : ℝ≥0}

lemma pois_conv {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure (N + a))) :
    Integrable (fun q : ℕ × ℕ => f (q.1 + q.2)) ((poissonMeasure N).prod (poissonMeasure a)) ∧
    ∫ n, f n ∂poissonMeasure (N + a) = ∫ q : ℕ × ℕ, f (q.1 + q.2) ∂(poissonMeasure N).prod (poissonMeasure a) := by
  have h : MeasurePreserving (fun q : ℕ × ℕ => q.1 + q.2) ((poissonMeasure N).prod (poissonMeasure a)) (poissonMeasure (N + a)) :=
    ⟨by fun_prop, by rw [← poissonMeasure_conv_poissonMeasure]; rfl⟩
  exact ⟨h.integrable_comp_of_integrable hf, (mp_int h hf.aestronglyMeasurable).symm⟩

/-- One more row, for a bounded function. -/
lemma pois_one (hN : 0 < N) {f : ℕ → ℝ} {A : ℝ} (hf : ∀ n, |f n| ≤ A) : |∫ n, f (n + 1) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N| ≤ A / √N := by
  have hN' : (0 : ℝ) < N := hN
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf 0)
  obtain ⟨d1, d2⟩ := pois_dev (N := N)
  have i0 : Integrable f (poissonMeasure N) := (integrable_const A).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall hf)
  have i1 : Integrable (fun n => f (n + 1)) (poissonMeasure N) := (integrable_const A).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun n => hf _)
  have i2 := (pois_shift_int hN).2 i1
  have h := pois_shift (N := N) f
  have e : (N : ℝ) * (∫ n, f (n + 1) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N) = ∫ n, ((n : ℝ) - N) * f n ∂poissonMeasure N := by
    rw [mul_sub, ← h, ← integral_const_mul, ← integral_sub i2 (i0.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun n => by ring)
  have b : |∫ n, ((n : ℝ) - N) * f n ∂poissonMeasure N| ≤ √N * A := by
    refine (norm_integral_le_of_norm_le (G := ℝ) (d1.mul_const A) (Eventually.of_forall fun n => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hf n) (abs_nonneg _)
    · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right d2 hA
  rw [← e, abs_mul, abs_of_pos hN'] at b
  rw [le_div_iff₀ (Real.sqrt_pos.2 hN')]
  have hs := Real.mul_self_sqrt hN'.le
  have hp := Real.sqrt_pos.2 hN'
  have : √(N : ℝ) * (√N * |∫ n, f (n + 1) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N|) ≤ √N * A := by rw [← mul_assoc, hs]; exact b
  have := le_of_mul_le_mul_left this hp
  linarith

lemma pois_many (hN : 0 < N) {f : ℕ → ℝ} {A : ℝ} (hf : ∀ n, |f n| ≤ A) (j : ℕ) : |∫ n, f (n + j) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N| ≤ j * (A / √N) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := pois_one hN (f := fun n => f (n + j)) fun n => hf _
    have e : ∀ n, f (n + 1 + j) = f (n + (j + 1)) := fun n => by congr 1; ring
    simp only [e] at h
    have := abs_sub_le (∫ n, f (n + (j + 1)) ∂poissonMeasure N) (∫ n, f (n + j) ∂poissonMeasure N) (∫ n, f n ∂poissonMeasure N)
    push_cast; linarith

/-- **Changing the mean, for a bounded function.** -/
lemma pois_tv (hN : 0 < N) {f : ℕ → ℝ} {A : ℝ} (hf : ∀ n, |f n| ≤ A) : |∫ n, f n ∂poissonMeasure (N + a) - ∫ n, f n ∂poissonMeasure N| ≤ a * (A / √N) := by
  have hi : ∀ M : ℝ≥0, Integrable f (poissonMeasure M) := fun M => (integrable_const A).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall hf)
  obtain ⟨c1, c2⟩ := pois_conv (N := N) (a := a) (hi _)
  obtain ⟨m1, m2, -⟩ := pois_mom (N := a)
  rw [c2, integral_prod_symm _ c1]
  have e : ∫ j, ∫ n, f (n + j) ∂poissonMeasure N ∂poissonMeasure a - ∫ n, f n ∂poissonMeasure N = ∫ j, (∫ n, f (n + j) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N) ∂poissonMeasure a := by
    rw [integral_sub c1.integral_prod_right (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e]
  refine (norm_integral_le_of_norm_le (G := ℝ) (m1.mul_const (A / √N)) (Eventually.of_forall fun j => pois_many hN hf j)).trans ?_
  rw [integral_mul_const, m2]

/-- **Changing the mean, for a function with bounded increments.** -/
lemma pois_inc (hN : 0 < N) {f : ℕ → ℝ} {A : ℝ} (hf : ∀ n, |f (n + 1) - f n| ≤ A) :
    |∫ n, f n ∂poissonMeasure (N + a) - ∫ n, f n ∂poissonMeasure N - a * ∫ n, (f (n + 1) - f n) ∂poissonMeasure N| ≤ a * (a + 1) * (A / √N) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf 0)
  have hg : ∀ n, |f n| ≤ |f 0| + A * n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := abs_add_le (f (n + 1) - f n) (f n); rw [sub_add_cancel] at this
      have := hf n; push_cast; linarith
  have hi : ∀ M : ℝ≥0, Integrable f (poissonMeasure M) := fun M => by
    refine (((integrable_const |f 0|)).add ((pois_mom (N := M)).1.const_mul A)).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall hg)
  have hij : ∀ j, Integrable (fun n => f (n + j)) (poissonMeasure N) := fun j => by
    refine (((integrable_const (|f 0| + A * j))).add ((pois_mom (N := N)).1.const_mul A)).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun n => ?_)
    have := hg (n + j); push_cast at this; rw [Real.norm_eq_abs, Pi.add_apply]; linarith
  obtain ⟨c1, c2⟩ := pois_conv (N := N) (a := a) (hi _)
  obtain ⟨m1, m2, m3, m4⟩ := pois_mom (N := a)
  set R := ∫ n, (f (n + 1) - f n) ∂poissonMeasure N
  have key : ∀ j : ℕ, |∫ n, f (n + j) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N - j * R| ≤ (j : ℝ) ^ 2 * (A / √N) := fun j => by
    have hq : 0 ≤ A / √(N : ℝ) := by positivity
    induction j with
    | zero => simp
    | succ j ih =>
      have h := pois_many hN (f := fun n => f (n + 1) - f n) hf j
      have e : ∫ n, (f (n + j + 1) - f (n + j)) ∂poissonMeasure N = ∫ n, f (n + (j + 1)) ∂poissonMeasure N - ∫ n, f (n + j) ∂poissonMeasure N := integral_sub (hij (j + 1)) (hij j)
      rw [e] at h
      have h3 := abs_add_le (∫ n, f (n + (j + 1)) ∂poissonMeasure N - ∫ n, f (n + j) ∂poissonMeasure N - R) (∫ n, f (n + j) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N - j * R)
      have e2 : ∫ n, f (n + (j + 1)) ∂poissonMeasure N - ∫ n, f (n + j) ∂poissonMeasure N - R + (∫ n, f (n + j) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N - j * R) =
          ∫ n, f (n + (j + 1)) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N - ((j + 1 : ℕ) : ℝ) * R := by push_cast; ring
      rw [e2] at h3
      refine h3.trans ((add_le_add h ih).trans ?_)
      have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      nlinarith [mul_nonneg h0 hq]
  rw [c2, integral_prod_symm _ c1]
  have e : ∫ j, ∫ n, f (n + j) ∂poissonMeasure N ∂poissonMeasure a - ∫ n, f n ∂poissonMeasure N - a * R =
      ∫ j : ℕ, (∫ n, f (n + j) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N - j * R) ∂poissonMeasure a := by
    have j1 : Integrable (fun j : ℕ => ∫ n, f (n + j) ∂poissonMeasure N) (poissonMeasure a) := c1.integral_prod_right
    have j2 : Integrable (fun j : ℕ => ∫ n, f (n + j) ∂poissonMeasure N - ∫ n, f n ∂poissonMeasure N) (poissonMeasure a) := j1.sub (integrable_const _)
    rw [integral_sub j2 (m1.mul_const R), integral_sub j1 (integrable_const _), integral_const, probReal_univ, one_smul, integral_mul_const, m2]
  rw [e]
  refine (norm_integral_le_of_norm_le (G := ℝ) (m3.mul_const (A / √N)) (Eventually.of_forall key)).trans ?_
  rw [integral_mul_const, m4]

end Pois

/-! ### Exchangeability of the columns -/

section Exch

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-- A permutation of the columns, on the marks. -/
def ισ (σ : Equiv.Perm (Fin p)) : CI k p T → CI k p T
  | .inl q => .inl (σ q.1, q.2)
  | .inr τ => .inr ⟨τ.1, fun j => (τ.2 j).map σ⟩

lemma ισ_inj (σ : Equiv.Perm (Fin p)) : Function.Injective (ισ (k := k) (T := T) σ) := by
  rintro (⟨j, a⟩ | ⟨e, i⟩) (⟨j', a'⟩ | ⟨e', i'⟩) h
  · simp only [ισ, Sum.inl.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    rw [h.1, h.2]
  · simp [ισ] at h
  · simp [ισ] at h
  · simp only [ισ, Sum.inr.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h' := eq_of_heq h
    have : i = i' := funext fun j => Option.map_injective σ.injective (congrFun h' j)
    rw [this]

/-- A permutation of the columns, on `ℕ`. -/
def σN (σ : Equiv.Perm (Fin p)) (j : ℕ) : ℕ := if h : j < p then σ ⟨j, h⟩ else j

lemma σN_fin (σ : Equiv.Perm (Fin p)) (j : Fin p) : σN σ j = σ j := by simp [σN]

lemma σN_inj (σ : Equiv.Perm (Fin p)) : Function.Injective (σN σ) := fun i j h => by
  unfold σN at h
  split_ifs at h with h1 h2 h2
  · have := σ.injective (Fin.val_injective h); exact congrArg Fin.val this
  · exact absurd (h ▸ (σ ⟨i, h1⟩).2) h2
  · exact absurd (h ▸ (σ ⟨j, h2⟩).2) h1
  · exact h

/-- A permutation of the columns, on the disorder. -/
def Pσ (σ : Equiv.Perm (Fin p)) (x : OX k p T) : OX k p T := ((x.1.1, fun q => x.1.2 (q.1, σN σ q.2)), (x.2.1, fun u i => x.2.2 u (ισ σ i)))

/-- The law of the disorder with a general mean number of rows. -/
abbrev PM (k p : ℕ) {t : ℕ} (T : Fin t → DIdx) (M : ℝ≥0) : Measure (OX k p T) := ((poissonMeasure M).prod (gInf (ℕ × ℕ))).prod (treeLaw (Pg (CI k p T)))

lemma Pσ_mp (M : ℝ≥0) (σ : Equiv.Perm (Fin p)) : MeasurePreserving (Pσ (k := k) (T := T) σ) (PM k p T M) (PM k p T M) := by
  have := expLaw_prob
  have h1 : MeasurePreserving (fun (g : ℕ × ℕ → ℝ) (q : ℕ × ℕ) => g (q.1, σN σ q.2)) (gInf (ℕ × ℕ)) (gInf (ℕ × ℕ)) :=
    gInf_inj (f := fun q : ℕ × ℕ => (q.1, σN σ q.2)) fun a b h => Prod.ext (Prod.mk.inj h).1 (σN_inj σ (Prod.mk.inj h).2)
  have h2 : MeasurePreserving (fun (g : List ℕ × CI k p T → ℝ) (q : List ℕ × CI k p T) => g (q.1, ισ σ q.2)) (gInf _) (gInf _) :=
    gInf_inj (f := fun q : List ℕ × CI k p T => (q.1, ισ σ q.2)) fun a b h => Prod.ext (Prod.mk.inj h).1 (ισ_inj σ (Prod.mk.inj h).2)
  have h3 : MeasurePreserving (fun x : TX (CI k p T) => (x.1, fun u i => x.2 u (ισ σ i))) (treeLaw (Pg (CI k p T))) (treeLaw (Pg (CI k p T))) := by
    refine ⟨by fun_prop, ?_⟩
    conv_lhs => rw [← (treeG (I := CI k p T)).map_eq]
    rw [Measure.map_map (by fun_prop) (treeG (I := CI k p T)).measurable]
    exact ((treeG (I := CI k p T)).comp ((MeasurePreserving.id expLaw).prod h2)).map_eq
  exact ((MeasurePreserving.id (poissonMeasure M)).prod h1).prod h3

lemma typ_perm (σ : Equiv.Perm (Fin p)) (c : Fin p → Fin m) (a : Fin m) : typ (c ∘ σ) a = typ c a := by
  unfold typ
  congr 2
  exact Finset.card_bij (fun j _ => σ j) (fun j hj => by simpa using hj) (fun i _ j _ h => σ.injective h) fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩

lemma feat_perm (σ : Equiv.Perm (Fin p)) (d : Dir k) (c : Fin p → Fin m) (o : Option (Fin p)) : B.feat d c (o.map σ) = B.feat d (c ∘ σ) o := by
  cases o with
  | none =>
    simp only [Option.map_none, CavB.feat, Function.comp]
    rw [Equiv.sum_comp σ fun i => (B.V (c i) ⬝ᵥ dirV d) ^ 2]
  | some i => rfl

lemma Hl_perm (σ : Equiv.Perm (Fin p)) (x : OX k p T) (γ : Leaf r) (c : Fin p → Fin m) :
    Hl (hBx B r z s (Pσ σ x).1) (B.wf r T z) (br (Pσ σ x).2.2 γ) (c ∘ σ) = Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 γ) c := by
  have h1 : bEv (br (Pσ σ x).2.2 γ) (fun l => toF (B.wf r T z (c ∘ σ) l)) = bEv (br x.2.2 γ) (fun l => toF (B.wf r T z c l)) := by
    rw [bEv_toF, bEv_toF]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hb := Finite.injective_iff_bijective.1 (ισ_inj (k := k) (T := T) σ)
    refine Fintype.sum_bijective (ισ σ) hb _ _ fun i => ?_
    have : B.wf r T z (c ∘ σ) l i = B.wf r T z c l (ισ σ i) := by
      rcases i with ⟨j, a⟩ | ⟨e, i⟩
      · rfl
      · simp only [CavB.wf, ισ, feat_perm]
    rw [this]; rfl
  have h2 : B.en s (Pσ σ x).1 (c ∘ σ) = B.en s x.1 c := by
    unfold CavB.en CavB.y
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [← Equiv.sum_comp σ fun j => x.1.2 (i, (j : ℕ)) • B.V (c j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pσ, σN_fin, Function.comp]
  have h3 : B.Dd r z (c ∘ σ) = B.Dd r z c := by
    have e1 : typ (c ∘ σ) = typ c := funext fun a => typ_perm σ c a
    unfold CavB.Dd
    rw [e1]
    congr 3
    simp only [Function.comp]
    rw [Equiv.sum_comp σ fun j => B.V (c j) ⬝ᵥ B.V (c j)]
  unfold Hl hBx
  rw [h1, h2, h3]

variable [hB : Fact B.OK]

lemma muP_perm (σ : Equiv.Perm (Fin p)) : MeasurePreserving (fun c : Fin p → Fin m => c ∘ σ) (muP p B.μ) (muP p B.μ) := by
  have := muM_prob hB.out.hV
  have h := measurePreserving_piCongrLeft (fun _ : Fin p => muM B.μ) σ.symm
  unfold muP
  convert h using 1
  funext c
  funext j
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']

/-- The Gibbs measure and a permutation of the columns. -/
lemma Gs_perm_col (σ : Equiv.Perm (Fin p)) (x : OX k p T) : MeasurePreserving (fun c : Cf r p m => (c.1, c.2 ∘ σ)) (Gs B r T z s p x) (Gs B r T z s p (Pσ σ x)) := by
  have h1 : MeasurePreserving (fun c : Cf r p m => ((c.1, c.2 ∘ σ) : Cf r p m)) (treeMeas r x.2.1 (muP p B.μ)) (treeMeas r x.2.1 (muP p B.μ)) := by
    unfold treeMeas
    exact (MeasurePreserving.id _).prod (muP_perm σ)
  have h2 := tilted_mp h1 (g := fun c : Cf r p m => Hl (hBx B r z s (Pσ σ x).1) (B.wf r T z) (br (Pσ σ x).2.2 c.1) c.2) (measurable_of_countable _)
  have e : ∀ c : Cf r p m, Hl (hBx B r z s (Pσ σ x).1) (B.wf r T z) (br (Pσ σ x).2.2 c.1) (c.2 ∘ σ) = Hl (hBx B r z s x.1) (B.wf r T z) (br x.2.2 c.1) c.2 := fun c => Hl_perm σ x c.1 c.2
  simp only [e] at h2
  exact h2

lemma av2_mp {C : Type} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] {G G' : Measure C} {f : C → C} (h : MeasurePreserving f G G') (F : C → C → ℝ) :
    av2 G' F = av2 G fun c c' => F (f c) (f c') := by
  unfold av2
  rw [← mp_int h (g := fun c => ∫ c', F c c' ∂G') (measurable_of_countable _).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun c => (mp_int h (g := fun c' => F (f c) c') (measurable_of_countable _).aestronglyMeasurable).symm)

lemma meas_avG (F : Cf r p m → Cf r p m → ℝ) : Measurable fun x : OX k p T => av2 (Gs B r T z s p x) F :=
  meas_av2 (G := Gs B r T z s p) (F := fun _ => F) meas_Gs fun _ _ => measurable_const

lemma av2_int (hr : 1 ≤ r) (M : ℝ≥0) {F : Cf r p m → Cf r p m → ℝ} {A : ℝ} (hA : 0 ≤ A) (hF : ∀ c c', |F c c'| ≤ A) :
    Integrable (fun x => av2 (Gs B r T z s p x) F) (PM k p T M) :=
  (integrable_const A).mono' (meas_avG F).aestronglyMeasurable (Eventually.of_forall fun x => av2_abs hA hF)

/-- **Exchangeability.** -/
lemma exch (hr : 1 ≤ r) (M : ℝ≥0) (σ : Equiv.Perm (Fin p)) (F : Cf r p m → Cf r p m → ℝ) :
    ∫ x, av2 (Gs B r T z s p x) (fun c c' => F (c.1, c.2 ∘ σ) (c'.1, c'.2 ∘ σ)) ∂PM k p T M = ∫ x, av2 (Gs B r T z s p x) F ∂PM k p T M := by
  have h : ∀ x : OX k p T, av2 (Gs B r T z s p x) (fun c c' => F (c.1, c.2 ∘ σ) (c'.1, c'.2 ∘ σ)) = av2 (Gs B r T z s p (Pσ σ x)) F := fun x => (av2_mp (Gs_perm_col σ x) F).symm
  simp only [h]
  exact mp_int (Pσ_mp M σ) (g := fun x => av2 (Gs B r T z s p x) F) (meas_avG F).aestronglyMeasurable

/-- **The last column has the mean overlap.** -/
lemma exch_last (hr : 1 ≤ r) (M : ℝ≥0) (a : ℕ → ℝ) (ha : ∀ l, |a l| ≤ 1) {Ψ₁ Ψ₂ : Fin m → ℝ} (h₁ : ∀ x, |Ψ₁ x| ≤ 1) (h₂ : ∀ x, |Ψ₂ x| ≤ 1) :
    ∫ x, av2 (Gs B r T z s (p + 1) x) (fun c c' => a (meet c.1 c'.1) * (Ψ₁ (c.2 (Fin.last p)) * Ψ₂ (c'.2 (Fin.last p)))) ∂PM k (p + 1) T M =
      ∫ x, av2 (Gs B r T z s (p + 1) x) (fun c c' => a (meet c.1 c'.1) * (((p : ℝ) + 1)⁻¹ * ∑ j, Ψ₁ (c.2 j) * Ψ₂ (c'.2 j))) ∂PM k (p + 1) T M := by
  have hb : ∀ (j : Fin (p + 1)) (c c' : Cf r (p + 1) m), |a (meet c.1 c'.1) * (Ψ₁ (c.2 j) * Ψ₂ (c'.2 j))| ≤ 1 := fun j c c' => by
    rw [abs_mul, abs_mul]
    exact mul_le_one₀ (ha _) (by positivity) (mul_le_one₀ (h₁ _) (abs_nonneg _) (h₂ _))
  have e1 : ∀ x : OX k (p + 1) T, av2 (Gs B r T z s (p + 1) x) (fun c c' => a (meet c.1 c'.1) * (((p : ℝ) + 1)⁻¹ * ∑ j, Ψ₁ (c.2 j) * Ψ₂ (c'.2 j))) =
      ((p : ℝ) + 1)⁻¹ * ∑ j, av2 (Gs B r T z s (p + 1) x) (fun c c' => a (meet c.1 c'.1) * (Ψ₁ (c.2 j) * Ψ₂ (c'.2 j))) := fun x => by
    rw [← av2_sum univ zero_le_one (fun j c c' => hb j c c')]
    congr 1; funext c c'
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e1]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => av2_int hr M zero_le_one (hb j)]
  have e2 : ∀ j : Fin (p + 1), ∫ x, av2 (Gs B r T z s (p + 1) x) (fun c c' => a (meet c.1 c'.1) * (Ψ₁ (c.2 j) * Ψ₂ (c'.2 j))) ∂PM k (p + 1) T M =
      ∫ x, av2 (Gs B r T z s (p + 1) x) (fun c c' => a (meet c.1 c'.1) * (Ψ₁ (c.2 (Fin.last p)) * Ψ₂ (c'.2 (Fin.last p)))) ∂PM k (p + 1) T M := fun j => by
    rw [← exch hr M (Equiv.swap j (Fin.last p)) fun c c' => a (meet c.1 c'.1) * (Ψ₁ (c.2 j) * Ψ₂ (c'.2 j))]
    simp only [Function.comp, Equiv.swap_apply_left]
  simp only [e2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((p : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp

end Exch

end GaussianComparison.Cascade.Cav
