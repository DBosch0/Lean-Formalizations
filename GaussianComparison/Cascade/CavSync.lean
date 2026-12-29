/-
Paper V, `app:cavity`, `lem:cavoverlap`: the Ghirlanda–Guerra identities for the cavity system, and synchronization.

-/
import GaussianComparison.Cascade.CavField
import GaussianComparison.Cascade.LowerSync

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-- The Gibbs measure in the notation of `TreeGG.lean`. -/
lemma GT_eq (x : OX k p T) : GT (muP p B.μ) (B.H r T z s (p := p)) x = Gs B r T z s p x := rfl

/-- Resampling of the tensors of `Y_e`. -/
def insB (e : Dir k × Fin t) (z : CI k p T → ℝ) (ξ : CI k p T → ℝ) : CI k p T → ℝ
  | .inl q => z (.inl q)
  | .inr τ => if τ.1 = e then ξ (.inr τ) else z (.inr τ)

lemma Kr_gram (hB : B.OK) (d : Dir k) (hp : 0 < p) : GramK (B.Kr (p := p) d) where
  symm c c' := Finset.sum_congr rfl fun i _ => mul_comm _ _
  psd N x a := by
    have e : ∑ i, ∑ j, a i * a j * B.Kr d (x i) (x j) = ∑ q, (∑ i, a i * B.feat d (x i) q) ^ 2 := by
      simp only [CavB.Kr, pow_two, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]; positivity
  diag c := Kr_self hB d hp c

lemma wf_zero (e : Dir k × Fin t) (c : Fin p → Fin m) (l : ℕ) (τ : Σ e : Dir k × Fin t, Fin (T e.2).a0 → Option (Fin p)) (h : τ.1 = e) :
    B.wf r T (Function.update z (.inr e) 0) c l (.inr τ) = 0 := by
  subst h; simp [CavB.wf]

section Main

variable [hB : Fact B.OK] (hr : 1 ≤ r)

omit hB in
open Classical in
lemma insB_mp (e : Dir k × Fin t) (l : ℕ) : MeasurePreserving (fun q : (CI k p T → ℝ) × (CI k p T → ℝ) => insB e q.1 q.2)
    ((Pg (CI k p T) l).prod (Measure.infinitePi fun _ : CI k p T => gaussianReal 0 1)) (Pg (CI k p T) l) := by
  have h1 := mp_swap (J := CI k p T) fun i => ∃ τ, i = .inr τ ∧ τ.1 = e
  have eg : (Measure.infinitePi fun _ : CI k p T => gaussianReal 0 1) = Pg (CI k p T) l := gInf_fin
  rw [eg] at h1 ⊢
  have e2 : (fun q : (CI k p T → ℝ) × (CI k p T → ℝ) => insB e q.1 q.2) =
      fun q j => if ∃ τ, j = .inr τ ∧ τ.1 = e then q.2 j else q.1 j := by
    funext q j
    cases j with
    | inl a => simp [insB]
    | inr τ => simp [insB]
  rw [e2]; exact h1

/-- The field `Y_e` on a branch. -/
def Yb (B : CavB k m) (T : Fin t → DIdx) (e : Dir k × Fin t) (_ : ℕ × (ℕ × ℕ → ℝ)) (ω : Branch (CI k p T → ℝ) r) (c : Fin p → Fin m) : ℝ :=
  bEv ω fun l => toF (wY B r T e c l)

omit hB in
lemma meas_Yb (e : Dir k × Fin t) : Measurable fun q : (ℕ × (ℕ × ℕ → ℝ)) × Branch (CI k p T → ℝ) r × (Fin p → Fin m) =>
    Yb B T e q.1 q.2.1 q.2.2 := by
  have h1 : ∀ c : Fin p → Fin m, Measurable fun ω : Branch (CI k p T → ℝ) r => bEv ω fun l => toF (wY B r T e c l) := fun c =>
    measurable_bEv fun l => toF (wY B r T e c l)
  have : Measurable fun q : Branch (CI k p T → ℝ) r × (Fin p → Fin m) => bEv q.1 fun l => toF (wY B r T e q.2 l) := by
    refine measurable_from_prod_countable_left fun c => ?_
    exact h1 c
  exact this.comp measurable_snd

omit hB in
lemma H_split (e : Dir k × Fin t) (x : ℕ × (ℕ × ℕ → ℝ)) (ω : Branch (CI k p T → ℝ) r) (ξ : Fin (r + 1) → CI k p T → ℝ) (c : Fin p → Fin m) :
    B.H r T z s x (fun l => insB e (ω l) (ξ l)) c = B.H r T (Function.update z (.inr e) 0) s x ω c +
      CavB.tp p * z (.inr e) * Yb B T e x (fun l => insB e (ω l) (ξ l)) c := by
  have h1 : (bEv (r := r) (fun l => insB e (ω l) (ξ l)) fun l => toF (B.wf r T z c l)) =
      bEv ω (fun l => toF (B.wf r T (Function.update z (.inr e) 0) c l)) +
        CavB.tp p * z (.inr e) * bEv (r := r) (fun l => insB e (ω l) (ξ l)) fun l => toF (wY B r T e c l) := by
    simp only [bEv_toF, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    have h := wf_upd (B := B) (r := r) (T := T) (z := z) e 0 c l i
    cases i with
    | inl q => simp [insB, wY, CavB.wf]
    | inr τ =>
      by_cases ht : τ.1 = e
      · have h0 := wf_zero (B := B) (r := r) (T := T) (z := z) e c l τ ht
        rw [h0] at h ⊢
        have h2 : B.wf r T z c l (.inr τ) = CavB.tp p * z (.inr e) * wY B r T e c l (.inr τ) := by linarith
        rw [h2]; ring
      · have h3 : wY B r T e c l (.inr τ) = 0 := by simp [wY, ht]
        rw [h3] at h ⊢
        have h4 : insB e (ω l) (ξ l) (.inr τ) = ω l (.inr τ) := by simp [insB, ht]
        rw [h, h4]; ring
  simp only [CavB.H, Yb, h1, Dd_upd_r]; ring

omit hB in
lemma Yb_eq (e : Dir k × Fin t) (x : ℕ × (ℕ × ℕ → ℝ)) (ω : Branch (CI k p T → ℝ) r) (ξ : Fin (r + 1) → CI k p T → ℝ) (c : Fin p → Fin m) :
    Yb B T e x (fun l => insB e (ω l) (ξ l)) c = ∑ l : Fin (r + 1), ∑' i, wY B r T e c l i * ξ l i := by
  simp only [Yb, bEv_toF, tsum_fintype]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  cases i with
  | inl q => simp [wY]
  | inr τ =>
    by_cases h : τ.1 = e
    · simp only [wY, insB, h, if_true]; ring
    · simp [wY, h]

/-- The cavity system with the field `Y_e`. -/
lemma treeField_B (hr : 1 ≤ r) (hp : 0 < p) (e : Dir k × Fin t) :
    TreeField (r := r) (B.Q p) (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p)) (B.H r T (Function.update z (.inr e) 0) s (p := p))
      (Yb B T e) (insB e) (fun _ l c i => wY B r T e c l i)
      (fun _ c c' => B.Kr e.1 c c' ^ (T e.2).a0) (CavB.tp p * z (.inr e)) (T e.2).b0 where
  insP := insB_mp e
  hH := measurable_H hB.out r T z s
  hH₀ := measurable_H hB.out r T _ s
  hY := meas_Yb e
  split := H_split e
  Yeq := Yb_eq e
  cm l i := (measurable_of_countable fun c => wY B r T e c l i).comp measurable_snd
  supp _ l c := Set.toFinite _
  cov _ l _ c c' := by rw [tsum_fintype]; exact wY_dot e c c' l
  diag _ c := by rw [Kr_self hB.out e.1 hp, one_pow]
  Km := (measurable_of_countable fun q : (Fin p → Fin m) × (Fin p → Fin m) => B.Kr e.1 q.1 q.2 ^ (T e.2).a0).comp measurable_snd
  int := (Gs_good (T := T) (z := Function.update z (.inr e) 0) (s := s) (p := p) (B := B) hr).mono fun x hx => hx.1

/-- **Ghirlanda–Guerra**: the defects are bounded by the deviation of the field. -/
theorem gg_B (hr : 1 ≤ r) (hp : 0 < p) (e : Dir k × Fin t) (hz : 0 < z (.inr e)) {q : ℕ} (hq : 1 ≤ q)
    {φ : (Fin q → Cf r p m) → ℝ} (hφ1 : ∀ y, |φ y| ≤ 1) :
    gDef (PO B T p) (Gs B r T z s p) q (fun _ => φ) (fun _ => kerKJ (fun _ : Unit => B.Kr e.1) (T e.2).a0 (T e.2).b0 ()) ≤
      (CavB.tp p * z (.inr e) * q)⁻¹ * ∫ x, ∫ c, |Dz B T (.inr e) x c - ∫ x, ∫ c, Dz B T (.inr e) x c ∂Gs B r T z s p x ∂PO B T p|
        ∂Gs B r T z s p x ∂PO B T p := by
  have htp : 0 < CavB.tp p := by unfold CavB.tp; have : (0 : ℝ) < p := by exact_mod_cast hp
                                 positivity
  have h := (treeField_B (B := B) (T := T) (z := z) (s := s) hr hp e).gg hr (mul_pos htp hz) hq (φ := fun _ => φ)
    ((measurable_of_countable φ).comp measurable_snd) fun _ => hφ1
  have hsf : ∀ᵐ x ∂PO B T p, SigmaFinite (Gs B r T z s p x) := (Gs_prob (z := z) (s := s) (T := T) (p := p) (B := B) hr).mono fun x hx => by
    have := hx; infer_instance
  have e1 := repE_one_eq (PO B T p) (Gs B r T z s p) hsf fun x c => Dz B T (.inr e) x c
  have e2 := repE_one_eq (PO B T p) (Gs B r T z s p) hsf fun x c => |Dz B T (.inr e) x c -
    ∫ x, ∫ c, Dz B T (.inr e) x c ∂Gs B r T z s p x ∂PO B T p|
  rw [← e2, ← e1]
  exact h

/-- Replica averages, given the array. -/
lemma repE_PO (hr : 1 ≤ r) {q : ℕ} {F : (Fin q → Cf r p m) → ℝ} {A : ℝ} (hA : ∀ y, |F y| ≤ A) :
    repE (PO B T p) (Gs B r T z s p) q (fun _ => F) =
      ∫ x, repE (treeLaw (Pg (CI k p T))) (GS (r := r) (muP p B.μ) (hBx B r z s x) (B.wf r T z)) q (fun _ => F) ∂B.Q p := by
  have hm : Measurable fun x : OX k p T => ∫ y, F y ∂Measure.pi fun _ : Fin q => Gs B r T z s p x :=
    GI.measurable_repl meas_Gs (fun x => inferInstance) fun _ => measurable_const
  have hb : ∀ᵐ x ∂PO B T p, ‖∫ y, F y ∂Measure.pi fun _ : Fin q => Gs B r T z s p x‖ ≤ A := by
    filter_upwards [Gs_prob (z := z) (s := s) (T := T) (p := p) (B := B) hr] with x hx
    refine (norm_integral_le_of_norm_le (integrable_const A) (Eventually.of_forall hA)).trans (le_of_eq ?_)
    simp
  have hi := (integrable_const A).mono' hm.aestronglyMeasurable hb
  unfold repE
  rw [integral_prod _ hi]; rfl

/-- The law of the depth `J`. -/
lemma meet_law (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ r) :
    repE (PO B T p) (Gs B r T z s p) 2 (fun _ x => if meet (x 0).1 (x 1).1 = l then 1 else 0) = dl r := by
  rw [repE_PO hr (A := 1) fun y => by split_ifs <;> simp]
  have h : ∀ x : ℕ × (ℕ × ℕ → ℝ), repE (treeLaw (Pg (CI k p T))) (GS (r := r) (muP p B.μ) (hBx B r z s x) (B.wf r T z)) 2
      (fun _ x => if meet (x 0).1 (x 1).1 = l then 1 else 0) = dl r := fun x => by
    obtain ⟨K, C, hK⟩ := Hl_HOK (r := r) (hBx (p := p) B r z s x) (B.wf r T z)
    exact lem_cascade_i hr _ expMom_Pg.prob _ (NeZero.ne _) _ hK.meas (Hl_finite _ _) hl
  simp only [h]; simp

/-- **Synchronization for the cavity system.** The number of fields depends on `(r, η)` only. -/
theorem sync_B (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) : ∃ (t : ℕ) (T : Fin t → DIdx), ∃ ε₁ > 0,
    ∀ {k m : ℕ} {B : CavB k m} [hB : Fact B.OK] {z : ZPar k m t} {p : ℕ} {s : ℝ}, 0 < p → (∀ e, 1 ≤ z (.inr e)) →
      (∀ e, (CavB.tp p)⁻¹ * ∫ x, ∫ c, |Dz B T (.inr e) x c - ∫ x, ∫ c, Dz B T (.inr e) x c ∂Gs B r T z s p x ∂PO B T p|
        ∂Gs B r T z s p x ∂PO B T p ≤ ε₁) →
      ∀ d : Dir k, dl r * ∑ l ∈ range (r + 1), condVarK (PO B T p) (Gs B r T z s p) (fun _ => B.Kr d) l ≤ dl r / 4 + η := by
  classical
  obtain ⟨T0, hT0, ε₀, hε₀, key⟩ := tree_sync r hr hη
  set d0 : DIdx := ⟨2, fun _ _ => (0, 0), 1, 0⟩
  set TT := insert d0 T0
  refine ⟨TT.card, fun j => (TT.equivFin.symm j : DIdx), ε₀ / (T0.card + 1), by positivity, fun {k m B hB z p s} hp hz hD d => ?_⟩
  set T : Fin TT.card → DIdx := fun j => (TT.equivFin.symm j : DIdx)
  have hT : ∀ i (hi : i ∈ TT), T (TT.equivFin ⟨i, hi⟩) = i := fun i hi => by simp [T]
  have hF := treeField_B (B := B) (T := T) (z := z) (s := s) hr hp (d, TT.equivFin ⟨d0, Finset.mem_insert_self _ _⟩)
  refine key hF (fun _ => B.Kr d) (Gs_prob hr) ((measurable_of_countable fun q : (Fin p → Fin m) × (Fin p → Fin m) => B.Kr d q.1 q.2).comp measurable_snd)
    (fun _ => Kr_gram hB.out d hp) (fun l hl => meet_law hr hl) ?_
  refine (Finset.sum_le_sum (g := fun _ => ε₀ / (T0.card + 1)) fun i hi => ?_).trans ?_
  · have hiT : i ∈ TT := Finset.mem_insert_of_mem hi
    set j := TT.equivFin ⟨i, hiT⟩
    have hs2 := hT0 i hi
    have h1 := gg_B (B := B) (T := T) (z := z) (s := s) hr hp (d, j) (lt_of_lt_of_le one_pos (hz _)) (q := i.s) (by omega)
      (φ := i.phi (fun _ : Unit => B.Kr d) ()) (i.phi_le (Kr_gram hB.out d hp).abs_le_one)
    have ej : T j = i := hT i hiT
    simp only [ej] at h1
    refine h1.trans (le_trans ?_ (hD (d, j)))
    have h0 : 0 ≤ ∫ x, ∫ c, |Dz B T (.inr (d, j)) x c - ∫ x, ∫ c, Dz B T (.inr (d, j)) x c ∂Gs B r T z s p x ∂PO B T p|
        ∂Gs B r T z s p x ∂PO B T p := integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ h0
    have htp : 0 < CavB.tp p := by
      have : (0 : ℝ) < p := by exact_mod_cast hp
      unfold CavB.tp; positivity
    refine inv_anti₀ htp ?_
    have h2 : (1 : ℝ) ≤ i.s := by exact_mod_cast (by omega : 1 ≤ i.s)
    have h3 : 1 ≤ z (.inr (d, j)) * i.s := one_le_mul_of_one_le_of_one_le (hz _) h2
    rw [mul_assoc]; exact le_mul_of_one_le_right htp.le h3
  · rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

end Main

end GaussianComparison.Cascade.Cav
