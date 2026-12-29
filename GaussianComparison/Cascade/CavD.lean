/-
Paper V, `app:cavity`: the overlaps of the cavity system follow the tree.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavJ
import GaussianComparison.Cascade.LowerSync
import GaussianComparison.Cascade.SkewTheta

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise Topology NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

/-! ### Gram matrices of level averages -/

section Gram

variable {M S : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace S]
  {r N k : ℕ} {P : ℕ → Measure M} {π₀ : Measure S} [IsFiniteMeasure π₀] {H : Branch M r → S → ℝ} {K C₀ : ℝ}

lemma gram_alg {N k : ℕ} (x y : Fin N → Fin k → ℝ) (v : Fin k → ℝ) (c : ℝ) :
    ∑ a, ∑ b, (v a * v b) * (c * ∑ j, x j a * y j b) = c * ∑ j, (∑ a, v a * x j a) * ∑ b, v b * y j b := by
  have e0 : ∀ j, (∑ a, v a * x j a) * ∑ b, v b * y j b = ∑ a, ∑ b, (v a * v b) * (x j a * y j b) := fun j => by
    rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e1 : ∑ j, (∑ a, v a * x j a) * ∑ b, v b * y j b = ∑ a, ∑ b, ∑ j, (v a * v b) * (x j a * y j b) := by
    calc _ = ∑ j, ∑ a, ∑ b, (v a * v b) * (x j a * y j b) := Finset.sum_congr rfl fun j _ => e0 j
      _ = ∑ a, ∑ j, ∑ b, (v a * v b) * (x j a * y j b) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]; ring

lemma quad_PB {X : Type} [MeasurableSpace X] {F : Fin k → Fin k → X → X → ℝ} {C : ℝ} (hF : ∀ a b, PB C (F a b)) (v : Fin k → ℝ) :
    PB (∑ a, ∑ b, |v a * v b| * C) fun x y => ∑ a, ∑ b, (v a * v b) * F a b x y := by
  have h1 : ∀ a b, PB (|v a * v b| * C) fun x y => (v a * v b) * F a b x y := fun a b => (hF a b).const_mul _
  have h2 : ∀ a, PB (∑ b, |v a * v b| * C) fun x y => ∑ b, (v a * v b) * F a b x y := fun a => PB.sum univ fun b _ => h1 a b
  exact PB.sum univ fun a _ => h2 a

/-- The quadratic form of a matrix of level averages. -/
lemma quad_lev (h : HOK H K C₀) (hP : ExpMom P) (hπ : π₀ ≠ 0) {l : ℕ} (hl : l ≤ r) {F : Fin k → Fin k → Branch M r × S → Branch M r × S → ℝ} {C : ℝ} (hF : ∀ a b, PB C (F a b)) (v : Fin k → ℝ) :
    ∑ a, ∑ b, v a * lev P π₀ H l (F a b) * v b = lev P π₀ H l fun x y => ∑ a, ∑ b, (v a * v b) * F a b x y := by
  have h1 : ∀ a b, PB (|v a * v b| * C) fun x y => (v a * v b) * F a b x y := fun a b => (hF a b).const_mul _
  have h2 : ∀ a, PB (∑ b, |v a * v b| * C) fun x y => ∑ b, (v a * v b) * F a b x y := fun a => PB.sum univ fun b _ => h1 a b
  rw [h.lev_sum hP hπ hl univ fun a _ => h2 a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h.lev_sum hP hπ hl univ fun b _ => h1 a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h.lev_const_mul hP hπ hl (hF a b)]; ring

/-- An entry of the Gram overlap. -/
def gO {X : Type} (c : ℝ) (f : X → Matrix (Fin N) (Fin k) ℝ) (a b : Fin k) (x y : X) : ℝ := c⁻¹ * ∑ j, f x j a * f y j b

/-- One self-overlap dominates the overlap at the last level. -/
lemma gram_top (h : HOK H K C₀) (hP : ExpMom P) (hπ : π₀ ≠ 0) {f : Branch M r × S → Matrix (Fin N) (Fin k) ℝ} {C c : ℝ} (hc : 0 < c)
    (hf : ∀ j a, OB C fun x => f x j a) (v : Fin k → ℝ) :
    0 ≤ ∑ a, ∑ b, v a * ((Matrix.of fun a b => tlt P (lfE π₀ H) (av π₀ H fun x => c⁻¹ * ∑ j, f x j a * f x j b)) -
      Matrix.of fun a b => lev P π₀ H r fun x y => c⁻¹ * ∑ j, f x j a * f y j b : Matrix (Fin k) (Fin k) ℝ) a b * v b := by
  obtain ⟨C', hC'⟩ : ∃ C', C' = |c⁻¹| * ∑ _j : Fin N, C * C := ⟨_, rfl⟩
  have hG : ∀ a b, PB C' (gO c f a b) := fun a b => by
    rw [hC']; exact (PB.sum univ fun j _ => (hf j a).pair (hf j b)).const_mul _
  have hG1 : ∀ a b, OB C' fun x => gO c f a b x x := fun a b =>
    ⟨(Finset.measurable_fun_sum _ fun j _ => (hf j a).meas.mul (hf j b).meas).const_mul _, fun x => (hG a b).bd x x⟩
  have hD : ∀ a b, PB C' fun x (_ : Branch M r × S) => gO c f a b x x := fun a b =>
    ⟨(hG1 a b).meas.comp measurable_fst, fun x _ => (hG1 a b).bd x⟩
  have eL : ∀ a b, tlt P (lfE π₀ H) (av π₀ H fun x => gO c f a b x x) = lev P π₀ H r fun x _ => gO c f a b x x := fun a b =>
    (lev_one hP hπ h le_rfl (hG1 a b)).symm
  have pG := quad_PB hG v
  have pD := quad_PB hD v
  have pD' := pD.swap
  have key : ∀ x y, (∑ a, ∑ b, (v a * v b) * gO c f a b x y) ≤ (1 / 2) * ((∑ a, ∑ b, (v a * v b) * gO c f a b x x) + ∑ a, ∑ b, (v a * v b) * gO c f a b y y) := fun x y => by
    have eG : ∀ x y, (∑ a, ∑ b, (v a * v b) * gO c f a b x y) = c⁻¹ * ∑ j, (∑ a, v a * f x j a) * ∑ b, v b * f y j b := fun x y => gram_alg (f x) (f y) v c⁻¹
    rw [eG, eG, eG, ← mul_add, ← Finset.sum_add_distrib, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hc).le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((∑ a, v a * f x j a) - ∑ a, v a * f y j a)]
  have h1 := h.lev_mono hP hπ le_rfl pG ((pD.add pD').const_mul (1 / 2)) key
  have h2 := h.lev_const_mul hP hπ le_rfl (pD.add pD') (1 / 2)
  have h3 := h.lev_add hP hπ le_rfl pD pD'
  have h4 := h.lev_swap hP hπ le_rfl pD
  have q1 := quad_lev h hP hπ le_rfl hD v
  have q2 := quad_lev h hP hπ le_rfl hG v
  have e : ∑ a, ∑ b, v a * ((Matrix.of fun a b => tlt P (lfE π₀ H) (av π₀ H fun x => c⁻¹ * ∑ j, f x j a * f x j b)) -
      Matrix.of fun a b => lev P π₀ H r fun x y => c⁻¹ * ∑ j, f x j a * f y j b : Matrix (Fin k) (Fin k) ℝ) a b * v b =
      ∑ a, ∑ b, v a * lev P π₀ H r (fun x _ => gO c f a b x x) * v b - ∑ a, ∑ b, v a * lev P π₀ H r (gO c f a b) * v b := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, ← sub_mul, ← mul_sub, ← eL]; rfl
  rw [e, q1, q2]
  linarith

/-- **Level averages of a Gram overlap** increase in the level and are bounded by the average of the self-overlap. -/
theorem gram_lev (h : HOK H K C₀) (hP : ExpMom P) (hπ : π₀ ≠ 0) {f : Branch M r × S → Matrix (Fin N) (Fin k) ℝ} {C c : ℝ} (hc : 0 < c)
    (hf : ∀ j a, OB C fun x => f x j a) :
    MonoT r (fun l => Matrix.of fun a b => lev P π₀ H l fun x y => c⁻¹ * ∑ j, f x j a * f y j b) ∧
    ((Matrix.of fun a b => tlt P (lfE π₀ H) (av π₀ H fun x => c⁻¹ * ∑ j, f x j a * f x j b)) -
      Matrix.of fun a b => lev P π₀ H r fun x y => c⁻¹ * ∑ j, f x j a * f y j b).PosSemidef := by
  have hL : LipB K (lfE π₀ H) := h.lfE_lip hπ
  have hN : ∀ j a, Nice π₀ H C fun x => f x j a := fun j a => (hf j a).nice h
  have hci : 0 ≤ c⁻¹ := (inv_pos.2 hc).le
  have hsym := fun l i j => lev_symm h.hK hP hπ h.int hL hN (c := c) l i j
  have hquad := fun {l : ℕ} (hl : l ≤ r) (v : Fin k → ℝ) => lev_quad h.hK hP hπ h.int hL hN (c := c) hl v
  have hNv : ∀ (v : Fin k → ℝ) j, OB (∑ i, |v i| * C) fun x => ∑ i, v i * f x j i := fun v j =>
    ⟨Finset.measurable_fun_sum _ fun i _ => (hf j i).meas.const_mul _, fun x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hf j i).bd x) (abs_nonneg _))⟩
  refine ⟨⟨psd_of_quad (fun i j => hsym 0 i j) fun v => ?_, fun l hl => psd_of_quad (fun i j => ?_) fun v => ?_⟩, psd_of_quad (fun i j => ?_) fun v => ?_⟩
  · have e := hquad (Nat.zero_le r) v
    simp only [Matrix.of_apply]
    rw [e]
    refine mul_nonneg hci (Finset.sum_nonneg fun a _ => integral_nonneg fun ω => ?_)
    rw [prod_Wt]
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · simp only [Matrix.sub_apply, Matrix.of_apply, hsym _ i j]
  · have e1 := hquad (l := l + 1) hl v
    have e2 := hquad hl.le v
    simp only [Matrix.sub_apply, Matrix.of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [e1, e2, ← mul_sub, ← Finset.sum_sub_distrib]
    exact mul_nonneg hci (Finset.sum_nonneg fun a _ => sub_nonneg.2
      (tilt_sq_mono h.hK hP hL ((hNv v a).nice h).meas (((hNv v a).nice h).abs_av_le hπ h.int) (Nat.le_succ l) hl))
  · simp only [Matrix.sub_apply, Matrix.of_apply, hsym _ i j]
    congr 4; funext x; congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · exact gram_top h hP hπ hc hf v

end Gram

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-! ### The law of two replicas -/

section PPs

variable [hB : Fact B.OK]

lemma Cf_ne (B : CavB k m) [hB : Fact B.OK] (r p : ℕ) : Nonempty (Cf r p m) :=
  have := muP_prob (B := B) hB.out.hV p
  ⟨(fun _ => 0, Classical.choice (nonempty_of_isProbabilityMeasure (muP p B.μ)))⟩

/-- The law of two replicas. -/
def P2 (B : CavB k m) [hB : Fact B.OK] (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) : Measure (Cf r p m × Cf r p m) :=
  ((PO B T p) ⊗ₘ (prK _ (meas_Gs (B := B) (r := r) (T := T) (z := z) (s := s) (p := p)) (Classical.choice (Cf_ne B r p)) ×ₖ
    prK _ (meas_Gs (B := B) (r := r) (T := T) (z := z) (s := s) (p := p)) (Classical.choice (Cf_ne B r p)))).map Prod.snd

instance : IsProbabilityMeasure (P2 B r T z s p) := by unfold P2; exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

lemma bdd_int {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] {P : Measure X} [IsFiniteMeasure P] {F : X → ℝ} {A : ℝ} (hF : ∀ x, |F x| ≤ A) : Integrable F P :=
  (integrable_const A).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hF x)

lemma PP_int (hr : 1 ≤ r) {F : Cf r p m → Cf r p m → ℝ} {A : ℝ} (hF : ∀ c c', |F c c'| ≤ A) :
    ∫ q, F q.1 q.2 ∂P2 B r T z s p = ∫ ω, av2 (Gs B r T z s p ω) F ∂PO B T p := by
  have mF : Measurable fun q : Cf r p m × Cf r p m => F q.1 q.2 := measurable_of_countable _
  unfold P2
  rw [integral_map measurable_snd.aemeasurable mF.aestronglyMeasurable, Measure.integral_compProd]
  · refine integral_congr_ae ?_
    filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
    rw [Kernel.prod_apply, prK_eq _ _ hω, integral_prod _ (bdd_int fun q => hF q.1 q.2)]
    rfl
  · exact (integrable_const A).mono' (mF.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hF _ _)

lemma PP_one (hr : 1 ≤ r) {F : Cf r p m → ℝ} {A : ℝ} (hF : ∀ c, |F c| ≤ A) :
    ∫ q, F q.1 ∂P2 B r T z s p = ∫ ω, ∫ c, F c ∂Gs B r T z s p ω ∂PO B T p := by
  rw [PP_int hr (F := fun c _ => F c) fun c _ => hF c]
  refine integral_congr_ae ?_
  filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
  unfold av2; simp

lemma PP_two (hr : 1 ≤ r) {F : Cf r p m → ℝ} {A : ℝ} (hF : ∀ c, |F c| ≤ A) :
    ∫ q, F q.2 ∂P2 B r T z s p = ∫ ω, ∫ c, F c ∂Gs B r T z s p ω ∂PO B T p := by
  rw [PP_int hr (F := fun _ c => F c) fun _ c => hF c]
  refine integral_congr_ae ?_
  filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
  unfold av2; simp

lemma muP_ne : muP p B.μ ≠ 0 := by
  have := muP_prob (B := B) hB.out.hV p
  exact IsProbabilityMeasure.ne_zero _

/-- **Averages on the tree**, given the array. -/
lemma PP_tree (hr : 1 ≤ r) {F : ℕ → (Fin p → Fin m) → (Fin p → Fin m) → ℝ} {A : ℝ} (hF : ∀ l c c', |F l c c'| ≤ A) :
    Integrable (fun x => pairB (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) fun l a b => F l a.2 b.2) (B.Q p) ∧
    ∫ q, F (meet q.1.1 q.2.1) q.1.2 q.2.2 ∂P2 B r T z s p = ∫ x, pairB (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) (fun l a b => F l a.2 b.2) ∂B.Q p := by
  have := muP_prob (B := B) hB.out.hV p
  have hb : ∀ c c' : Cf r p m, |F (meet c.1 c'.1) c.2 c'.2| ≤ A := fun c c' => hF _ _ _
  have hA : 0 ≤ A := by
    obtain ⟨c⟩ := Cf_ne B r p
    exact (abs_nonneg _).trans (hb c c)
  have hi : Integrable (fun ω : OX k p T => av2 (Gs B r T z s p ω) fun c c' => F (meet c.1 c'.1) c.2 c'.2) (PO B T p) := av2_int hr _ hA hb
  have e : ∀ x, ∫ y, av2 (Gs B r T z s p (x, y)) (fun c c' => F (meet c.1 c'.1) c.2 c'.2) ∂treeLaw (Pg (CI k p T)) =
      pairB (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) fun l a b => F l a.2 b.2 := fun x => by
    obtain ⟨K, C, hK⟩ := H_HOK B r T z s (p := p) x
    have h1 := lem_cascade_ii hr _ expMom_Pg.prob (muP p B.μ) muP_ne _ hK.meas (Hl_finite (r := r) (hBx B r z s x) (B.wf r T z)) (fun l a b => F l a.2 b.2)
      (fun l => (measurable_of_countable fun q : (Fin p → Fin m) × (Fin p → Fin m) => F l q.1 q.2).comp (f := fun q : (Branch (CI k p T → ℝ) r × (Fin p → Fin m)) × (Branch (CI k p T → ℝ) r × (Fin p → Fin m)) => (q.1.2, q.2.2)) (by fun_prop))
      ⟨A, fun l a b => hF _ _ _⟩
    rw [← h1]
    unfold repE
    refine integral_congr_ae ?_
    have h2 := (treeMeas_good_ae hr _ (muP p B.μ) muP_ne hK.meas (Hl_finite (r := r) (hBx B r z s x) (B.wf r T z))).2
    filter_upwards [h2] with y hy
    have : IsProbabilityMeasure (gibbsT (muP p B.μ) (B.H r T z s x) y) := gibbsT_prob_of_good hy.1 hy.2.1
    exact (pi_two_av (G := gibbsT (muP p B.μ) (B.H r T z s x) y) (F := fun c c' : Cf r p m => F (meet c.1 c'.1) c.2 c'.2) hb).symm
  have h3 := hi.integral_prod_left
  simp only [e] at h3
  refine ⟨h3, ?_⟩
  rw [PP_int hr (F := fun c c' => F (meet c.1 c'.1) c.2 c'.2) hb, integral_prod _ hi]
  exact integral_congr_ae (Eventually.of_forall e)

/-- The average given the depth. -/
def κl (B : CavB k m) [hB : Fact B.OK] (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (F : (Fin p → Fin m) → (Fin p → Fin m) → ℝ) (l : ℕ) : ℝ :=
  (dl r)⁻¹ * ∫ q, (if meet q.1.1 q.2.1 = l then F q.1.2 q.2.2 else 0) ∂P2 B r T z s p

lemma κl_lev (hr : 1 ≤ r) {F : (Fin p → Fin m) → (Fin p → Fin m) → ℝ} {A : ℝ} (hF : ∀ c c', |F c c'| ≤ A) {l : ℕ} (hl : l ≤ r) :
    Integrable (fun x => lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) l fun a b => F a.2 b.2) (B.Q p) ∧
    κl B r T z s p F l = ∫ x, lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) l (fun a b => F a.2 b.2) ∂B.Q p := by
  have := muP_prob (B := B) hB.out.hV p
  have hA : 0 ≤ A := by
    obtain ⟨c⟩ := Cf_ne B r p
    exact (abs_nonneg _).trans (hF c.2 c.2)
  have hd := dl_pos r
  obtain ⟨h1, h2⟩ := PP_tree (B := B) (T := T) (z := z) (s := s) hr (F := fun j c c' => if j = l then F c c' else 0) (A := A) fun j c c' => by
    split_ifs; exacts [hF _ _, by simpa using hA]
  have e : ∀ x, pairB (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) (fun j a b => if j = l then F a.2 b.2 else 0) =
      dl r * lev (Pg (CI k p T)) (muP p B.μ) (B.H r T z s (p := p) x) l fun a b => F a.2 b.2 := fun x => by
    obtain ⟨K, C, hK⟩ := H_HOK B r T z s (p := p) x
    unfold pairB
    rw [Finset.sum_eq_single l]
    · simp only [if_true]
    · intro j hj hne
      simp only [hne, if_false]
      exact hK.lev_const expMom_Pg muP_ne (by have := Finset.mem_range.1 hj; omega) 0
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  simp only [e] at h1 h2
  refine ⟨?_, ?_⟩
  · have := h1.const_mul (dl r)⁻¹
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only; rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  · unfold κl
    rw [h2, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]

/-- The average of a function of the depth. -/
lemma PP_meet (hr : 1 ≤ r) (F : ℕ → ℝ) : ∫ q, F (meet q.1.1 q.2.1) ∂P2 B r T z s p = dl r * ∑ l ∈ range (r + 1), F l := by
  rw [PP_int hr (F := fun c c' => F (meet c.1 c'.1)) (A := ∑ l ∈ range (r + 1), |F l|) fun c c' =>
    Finset.single_le_sum (f := fun l => |F l|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (meet_le c.1 c'.1)))]
  exact tree_avg hr F

/-- A function of the depth times a function of the replicas. -/
lemma PP_mul (hr : 1 ≤ r) {F : (Fin p → Fin m) → (Fin p → Fin m) → ℝ} {A : ℝ} (hF : ∀ c c', |F c c'| ≤ A) (g : ℕ → ℝ) :
    ∫ q, g (meet q.1.1 q.2.1) * F q.1.2 q.2.2 ∂P2 B r T z s p = dl r * ∑ l ∈ range (r + 1), g l * κl B r T z s p F l := by
  have hA : 0 ≤ A := by
    obtain ⟨c⟩ := Cf_ne B r p
    exact (abs_nonneg _).trans (hF c.2 c.2)
  have hd := dl_pos r
  have e : ∀ q : Cf r p m × Cf r p m, g (meet q.1.1 q.2.1) * F q.1.2 q.2.2 = ∑ l ∈ range (r + 1), g l * if meet q.1.1 q.2.1 = l then F q.1.2 q.2.2 else 0 := fun q => by
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (meet_le _ _)))]
  simp only [e]
  rw [integral_finsetSum _ fun l _ => (bdd_int (A := A) fun q : Cf r p m × Cf r p m => by split_ifs; exacts [hF _ _, by simpa using hA]).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, κl]; field_simp

/-- The conditional variance is the distance to the conditional average. -/
lemma PP_var (hr : 1 ≤ r) {F : (Fin p → Fin m) → (Fin p → Fin m) → ℝ} {A : ℝ} (hF : ∀ c c', |F c c'| ≤ A) :
    ∫ q, (F q.1.2 q.2.2 - κl B r T z s p F (meet q.1.1 q.2.1)) ^ 2 ∂P2 B r T z s p = ∫ q, F q.1.2 q.2.2 ^ 2 ∂P2 B r T z s p - dl r * ∑ l ∈ range (r + 1), κl B r T z s p F l ^ 2 := by
  have h1 := PP_mul (B := B) (T := T) (z := z) (s := s) hr hF (κl B r T z s p F)
  have h2 := PP_meet (B := B) (T := T) (z := z) (s := s) (p := p) hr fun l => κl B r T z s p F l ^ 2
  have i1 : Integrable (fun q : Cf r p m × Cf r p m => F q.1.2 q.2.2 ^ 2) (P2 B r T z s p) := bdd_int (A := A ^ 2) fun q => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hF _ _) 2
  set D := ∑ l ∈ range (r + 1), |κl B r T z s p F l|
  have bD : ∀ q : Cf r p m × Cf r p m, |κl B r T z s p F (meet q.1.1 q.2.1)| ≤ D := fun q =>
    Finset.single_le_sum (f := fun l => |κl B r T z s p F l|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (meet_le q.1.1 q.2.1)))
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have i2 : Integrable (fun q : Cf r p m × Cf r p m => 2 * (κl B r T z s p F (meet q.1.1 q.2.1) * F q.1.2 q.2.2)) (P2 B r T z s p) := (bdd_int (A := D * A) fun q => by
    rw [abs_mul]; exact mul_le_mul (bD q) (hF _ _) (abs_nonneg _) hD).const_mul 2
  have i3 : Integrable (fun q : Cf r p m × Cf r p m => κl B r T z s p F (meet q.1.1 q.2.1) ^ 2) (P2 B r T z s p) := bdd_int (A := D ^ 2) fun q => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bD q) 2
  have e : ∀ q : Cf r p m × Cf r p m, (F q.1.2 q.2.2 - κl B r T z s p F (meet q.1.1 q.2.1)) ^ 2 =
      F q.1.2 q.2.2 ^ 2 - 2 * (κl B r T z s p F (meet q.1.1 q.2.1) * F q.1.2 q.2.2) + κl B r T z s p F (meet q.1.1 q.2.1) ^ 2 := fun q => by ring
  simp only [e]
  have i12 : Integrable (fun q : Cf r p m × Cf r p m => F q.1.2 q.2.2 ^ 2 - 2 * (κl B r T z s p F (meet q.1.1 q.2.1) * F q.1.2 q.2.2)) (P2 B r T z s p) := i1.sub i2
  rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, h1, h2]
  have : ∀ l, κl B r T z s p F l * κl B r T z s p F l = κl B r T z s p F l ^ 2 := fun l => by ring
  simp only [this]; ring

lemma PP_condVar (hr : 1 ≤ r) {F : (Fin p → Fin m) → (Fin p → Fin m) → ℝ} {A : ℝ} (hF : ∀ c c', |F c c'| ≤ A) :
    ∫ q, (F q.1.2 q.2.2 - κl B r T z s p F (meet q.1.1 q.2.1)) ^ 2 ∂P2 B r T z s p = dl r * ∑ l ∈ range (r + 1), condVarK (PO B T p) (Gs B r T z s p) (fun _ => F) l := by
  have hA : 0 ≤ A := by
    obtain ⟨c⟩ := Cf_ne B r p
    exact (abs_nonneg _).trans (hF c.2 c.2)
  have hd := dl_pos r
  have h1 : ∀ {F : (Fin p → Fin m) → (Fin p → Fin m) → ℝ} {A : ℝ} (hA : 0 ≤ A) (hF : ∀ c c', |F c c'| ≤ A) (l : ℕ),
      repE (PO B T p) (Gs B r T z s p) 2 (fun _ x => if meet (x 0).1 (x 1).1 = l then F (x 0).2 (x 1).2 else 0) = dl r * κl B r T z s p F l := fun {F A} hA hF l => by
    have b : ∀ c c' : Cf r p m, |if meet c.1 c'.1 = l then F c.2 c'.2 else 0| ≤ A := fun c c' => by split_ifs; exacts [hF _ _, by simpa using hA]
    unfold κl
    rw [PP_int hr (F := fun c c' => if meet c.1 c'.1 = l then F c.2 c'.2 else 0) b, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    unfold repE
    refine integral_congr_ae ?_
    filter_upwards [Gs_prob (B := B) (T := T) (z := z) (s := s) (p := p) hr] with ω hω
    exact pi_two_av (F := fun c c' : Cf r p m => if meet c.1 c'.1 = l then F c.2 c'.2 else 0) b
  have hF2 : ∀ c c', |F c c' ^ 2| ≤ A ^ 2 := fun c c' => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hF _ _) 2
  have h2 := PP_mul (B := B) (T := T) (z := z) (s := s) hr hF2 fun _ => 1
  simp only [one_mul] at h2
  rw [PP_var hr hF, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  unfold condVarK
  rw [meet_law hr (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)), h1 hA hF l, h1 (F := fun c c' => F c c' ^ 2) (by positivity) hF2 l]
  show _ = dl r * _ / dl r - (dl r * _ / dl r) ^ 2
  rw [mul_div_cancel_left₀ _ hd.ne', mul_div_cancel_left₀ _ hd.ne']

/-- `L¹ ≤ L²`. -/
lemma PP_l1 {F : Cf r p m × Cf r p m → ℝ} {A : ℝ} (hF : ∀ q, |F q| ≤ A) : ∫ q, |F q| ∂P2 B r T z s p ≤ √(∫ q, F q ^ 2 ∂P2 B r T z s p) := by
  refine Real.le_sqrt_of_sq_le ?_
  have := _root_.GaussianComparison.Annealed.ES.sq_integral_le (μ := P2 B r T z s p) (G := fun q => |F q|) (MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable A (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_abs]; exact hF q))
  simpa only [sq_abs] using this

/-- The conditional average is the best function of the depth, up to a factor two. -/
lemma PP_best (hr : 1 ≤ r) {F : (Fin p → Fin m) → (Fin p → Fin m) → ℝ} {A : ℝ} (hF : ∀ c c', |F c c'| ≤ A) (g : ℕ → ℝ) :
    ∫ q, |F q.1.2 q.2.2 - κl B r T z s p F (meet q.1.1 q.2.1)| ∂P2 B r T z s p ≤ 2 * ∫ q, |F q.1.2 q.2.2 - g (meet q.1.1 q.2.1)| ∂P2 B r T z s p := by
  have hA : 0 ≤ A := by
    obtain ⟨c⟩ := Cf_ne B r p
    exact (abs_nonneg _).trans (hF c.2 c.2)
  have hd := dl_pos r
  set κ := κl B r T z s p F
  set X : Cf r p m × Cf r p m → ℝ := fun q => |F q.1.2 q.2.2 - g (meet q.1.1 q.2.1)|
  set Dg := ∑ l ∈ range (r + 1), |g l|
  have bg : ∀ q : Cf r p m × Cf r p m, |g (meet q.1.1 q.2.1)| ≤ Dg := fun q =>
    Finset.single_le_sum (f := fun l => |g l|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (meet_le q.1.1 q.2.1)))
  have bX : ∀ q, |X q| ≤ A + Dg := fun q => by
    simp only [X, abs_abs]; exact (abs_sub _ _).trans (add_le_add (hF _ _) (bg q))
  have hX0 : ∀ q, 0 ≤ X q := fun q => abs_nonneg _
  have hAD : 0 ≤ A + Dg := by have : 0 ≤ Dg := Finset.sum_nonneg fun _ _ => abs_nonneg _; linarith
  have iX : Integrable X (P2 B r T z s p) := bdd_int bX
  -- the error at one level
  have h1 : ∀ l ≤ r, |g l - κ l| ≤ (dl r)⁻¹ * ∫ q, (if meet q.1.1 q.2.1 = l then X q else 0) ∂P2 B r T z s p := fun l hl => by
    have e0 : g l = (dl r)⁻¹ * ∫ q, (if meet q.1.1 q.2.1 = l then g l else 0) ∂P2 B r T z s p := by
      have := PP_meet (B := B) (T := T) (z := z) (s := s) (p := p) hr fun j => if j = l then g l else 0
      rw [this, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]; field_simp
    have i1 : Integrable (fun q : Cf r p m × Cf r p m => if meet q.1.1 q.2.1 = l then g l else 0) (P2 B r T z s p) := bdd_int (A := |g l|) fun q => by split_ifs <;> simp
    have i2 : Integrable (fun q : Cf r p m × Cf r p m => if meet q.1.1 q.2.1 = l then F q.1.2 q.2.2 else 0) (P2 B r T z s p) := bdd_int (A := A) fun q => by
      split_ifs; exacts [hF _ _, by simpa using hA]
    have i3 : Integrable (fun q : Cf r p m × Cf r p m => if meet q.1.1 q.2.1 = l then X q else 0) (P2 B r T z s p) := bdd_int (A := A + Dg) fun q => by
      split_ifs; exacts [bX q, by simpa using hAD]
    have e1 : g l - κ l = (dl r)⁻¹ * ∫ q, ((if meet q.1.1 q.2.1 = l then g l else 0) - if meet q.1.1 q.2.1 = l then F q.1.2 q.2.2 else 0) ∂P2 B r T z s p := by
      rw [integral_sub i1 i2, mul_sub, ← e0]; rfl
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hd)]
    refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (G := ℝ) i3 (Eventually.of_forall fun q => ?_)) (inv_pos.2 hd).le
    rw [Real.norm_eq_abs]
    split_ifs with h
    · simp only [X]; rw [h, abs_sub_comm]
    · simp
  -- the sum over the levels
  have h2 : ∫ q : Cf r p m × Cf r p m, |g (meet q.1.1 q.2.1) - κ (meet q.1.1 q.2.1)| ∂P2 B r T z s p ≤ ∫ q, X q ∂P2 B r T z s p := by
    rw [PP_meet hr fun l => |g l - κ l|]
    have i3 : ∀ l, Integrable (fun q : Cf r p m × Cf r p m => if meet q.1.1 q.2.1 = l then X q else 0) (P2 B r T z s p) := fun l => bdd_int (A := A + Dg) fun q => by
      split_ifs; exacts [bX q, by simpa using hAD]
    calc _ ≤ dl r * ∑ l ∈ range (r + 1), (dl r)⁻¹ * ∫ q, (if meet q.1.1 q.2.1 = l then X q else 0) ∂P2 B r T z s p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => h1 l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) hd.le
      _ = ∑ l ∈ range (r + 1), ∫ q, (if meet q.1.1 q.2.1 = l then X q else 0) ∂P2 B r T z s p := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
      _ = ∫ q, X q ∂P2 B r T z s p := by
          rw [← integral_finsetSum _ fun l _ => i3 l]
          refine integral_congr_ae (Eventually.of_forall fun q => ?_)
          simp only
          rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (meet_le _ _)))]
      _ ≤ _ := le_rfl
  set Dk := ∑ l ∈ range (r + 1), |κ l|
  have bk : ∀ q : Cf r p m × Cf r p m, |κ (meet q.1.1 q.2.1)| ≤ Dk := fun q =>
    Finset.single_le_sum (f := fun l => |κ l|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (meet_le q.1.1 q.2.1)))
  have i4 : Integrable (fun q : Cf r p m × Cf r p m => |g (meet q.1.1 q.2.1) - κ (meet q.1.1 q.2.1)|) (P2 B r T z s p) := bdd_int (A := Dg + Dk) fun q => by
    rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (bg q) (bk q))
  have i5 : Integrable (fun q : Cf r p m × Cf r p m => |F q.1.2 q.2.2 - κ (meet q.1.1 q.2.1)|) (P2 B r T z s p) := bdd_int (A := A + Dk) fun q => by
    rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hF _ _) (bk q))
  have h3 := integral_mono i5 (iX.add i4) fun q => abs_sub_le (F q.1.2 q.2.2) (g (meet q.1.1 q.2.1)) (κ (meet q.1.1 q.2.1))
  have h4 := integral_add iX i4
  simp only [Pi.add_apply] at h3
  rw [h4] at h3
  linarith

end PPs

end GaussianComparison.Cascade.Cav
