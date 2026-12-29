/-
Paper V, `thm:lowerall_k`, Step 2: at a contact point the symmetric part of `Γ_R` is close to its level means, modulo
synchronization.

`tree_sync` is `lem:finsync` for a perturbed cascade, possibly with outer disorder (it is also used for the cavity).
`contact_var` combines it with `lem:contactgg`: at every maximiser of `Ψ_𝗌`, `δ Σ_l Var(𝖪_v | J = l) ≤ δ/4 + η`.

-/
import GaussianComparison.Cascade.LowerBlock
import GaussianComparison.Cascade.FinSync

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### Synchronization for a perturbed cascade -/

section Tree

variable {r : ℕ}

lemma repE_congr_ae {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C] {P : Measure Ω} {G G' : Ω → Measure C}
    (h : ∀ᵐ ω ∂P, G ω = G' ω) (s : ℕ) (F : Ω → (Fin s → C) → ℝ) : repE P G s F = repE P G' s F := by
  unfold repE
  exact integral_congr_ae (h.mono fun ω hω => by dsimp only; rw [hω])

lemma gDef_congr_ae {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C] {P : Measure Ω} {G G' : Ω → Measure C}
    (h : ∀ᵐ ω ∂P, G ω = G' ω) (s : ℕ) (φ : Ω → (Fin s → C) → ℝ) (κ : Ω → C → C → ℝ) : gDef P G s φ κ = gDef P G' s φ κ := by
  unfold gDef; simp only [repE_congr_ae h]

lemma condVarK_congr_ae {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    {G G' : Ω → Measure (Leaf r × S)} (h : ∀ᵐ ω ∂P, G ω = G' ω) (K : Ω → S → S → ℝ) (l : ℕ) :
    condVarK P G K l = condVarK P G' K l := by
  unfold condVarK; simp only [repE_congr_ae h]

variable {X M S I : Type} [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace S] [Countable I]

/-- **`lem:finsync`** for the Gibbs measures of a cascade with a perturbation field. -/
theorem tree_sync (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ T : Finset DIdx, (∀ i ∈ T, 2 ≤ i.s) ∧ ∃ ε₀ > 0, ∀ {X M S I : Type} [MeasurableSpace X] [MeasurableSpace M]
      [MeasurableSpace S] [Countable I] {Q : Measure X} [IsProbabilityMeasure Q] {P : ℕ → Measure M}
      [hP : ∀ l, IsProbabilityMeasure (P l)] {π₀ : Measure S} [IsProbabilityMeasure π₀]
      {H H₀ Y : X → Branch M r → S → ℝ} {ins : M → (I → ℝ) → M} {c : X → ℕ → S → I → ℝ} {K' : X → S → S → ℝ} {b : ℝ}
      {b0 : ℕ} (h : TreeField Q P π₀ H H₀ Y ins c K' b b0) (K : X → S → S → ℝ),
      (∀ᵐ ω ∂(Q.prod (treeLaw P)), IsProbabilityMeasure (GT π₀ H ω)) →
      (Measurable fun x : X × S × S => K x.1 x.2.1 x.2.2) → (∀ x, GramK (K x)) →
      (∀ l ≤ r, repE (Q.prod (treeLaw P)) (GT π₀ H) 2 (fun _ x => if meet (x 0).1 (x 1).1 = l then 1 else 0) = dl r) →
      ∑ i ∈ T, gDef (Q.prod (treeLaw P)) (GT π₀ H) i.s (i.phi fun ω : TDis X M => K ω.1)
        (kerKJ (fun ω : TDis X M => K ω.1) i.a0 i.b0) ≤ ε₀ →
      dl r * ∑ l ∈ range (r + 1), condVarK (Q.prod (treeLaw P)) (GT π₀ H) (fun ω : TDis X M => K ω.1) l ≤ dl r / 4 + η := by
  classical
  obtain ⟨T, hT, ε₀, hε₀, key⟩ := lem_finsync r hη
  refine ⟨T, hT, ε₀, hε₀, ?_⟩
  intro X M S I _ _ _ _ Q _ P hP π₀ _ H H₀ Y ins c K' b b0 h K hprob hKm hK hJ hdef
  have := treeLaw_prob (P := P)
  have hae := mB_ae (Q := Q) (P := P) (π₀ := π₀) hr
  have hne : Nonempty S := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := (measure_univ (μ := π₀)); rw [Set.univ_eq_empty_iff.2 hcon, measure_empty] at this; exact zero_ne_one this
  obtain ⟨s₀⟩ := hne
  set z₀ : Leaf r × S := (fun _ => 0, s₀)
  set G : TDis X M → Measure (Leaf r × S) := fun ω => if GB π₀ H ω Set.univ = 1 then GB π₀ H ω else Measure.dirac z₀
  have hfin : ∀ ω, IsFiniteMeasure (GB π₀ H ω) := fun ω => by unfold GB; infer_instance
  -- measurability
  have hco : ∀ A : Set (Leaf r × S), MeasurableSet A → Measurable fun ω => GB π₀ H ω A := fun A hA => by
    have h1 := h.avg_meas hr one_ne_zero (F := fun _ (y : Fin 1 → Leaf r × S) => A.indicator (fun _ => (1 : ℝ)) (y 0))
      ((measurable_const.indicator hA).comp (f := fun q : TDis X M × (Fin 1 → Leaf r × S) => q.2 0) (by fun_prop))
    have e : (fun ω => GB π₀ H ω A) = fun ω => ENNReal.ofReal (∫ y, A.indicator (fun _ => (1 : ℝ)) (y 0)
        ∂(Measure.pi fun _ : Fin 1 => GB π₀ H ω)) := by
      funext ω
      have h2 := (measurePreserving_funUnique (GB π₀ H ω) (Fin 1)).integral_comp'
        (f := MeasurableEquiv.funUnique (Fin 1) (Leaf r × S)) (A.indicator fun _ => (1 : ℝ))
      have h3 : ∫ y, A.indicator (fun _ => (1 : ℝ)) (y 0) ∂(Measure.pi fun _ : Fin 1 => GB π₀ H ω) = (GB π₀ H ω).real A := by
        refine h2.trans ?_
        rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
      rw [h3, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [e]; exact h1.ennreal_ofReal
  have hG : Measurable G := Measurable.ite (hco _ MeasurableSet.univ (measurableSet_singleton 1))
    (Measure.measurable_of_measurable_coe _ hco) measurable_const
  have hGp : ∀ ω, IsProbabilityMeasure (G ω) := fun ω => by
    simp only [G]; split_ifs with h1
    · exact ⟨h1⟩
    · infer_instance
  have hGG : ∀ᵐ ω ∂(Q.prod (treeLaw P)), GT π₀ H ω = G ω := by
    filter_upwards [hae, hprob] with ω h1 h2
    have e : GT π₀ H ω = GB π₀ H ω := by unfold GB; rw [h1]; rfl
    rw [e] at h2 ⊢
    simp only [G, if_pos h2.measure_univ]
  have k1 := key (Q.prod (treeLaw P)) G hG hGp (fun ω : TDis X M => K ω.1)
    (hKm.comp (f := fun x : TDis X M × S × S => (x.1.1, x.2)) (by fun_prop)) (fun ω => hK ω.1)
    (fun l hl => by rw [← repE_congr_ae hGG]; exact hJ l hl)
    (by simp only [← gDef_congr_ae hGG]; exact hdef)
  simpa only [← condVarK_congr_ae hGG] using k1

end Tree

/-! ### The kernels `𝖪_v` -/

section Kv

variable {p k : ℕ} {QR : KM k} {SR : Set (Mat p k)}

lemma Kv_gram {v : Fin k → ℝ} (hp : 0 < p) (hv : 0 < dvQ QR v) (hS : ∀ R ∈ SR, OnShell (p : ℝ) QR R) {R0 : Mat p k}
    (h0 : R0 ∈ SR) : GramK fun R R' => Kv QR v (prj SR R0 R) (prj SR R0 R') where
  symm R R' := by simp only [Kv, dotProduct_comm]
  psd N x c := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    set D := (p : ℝ) * dvQ QR v
    have hD : 0 < D := by positivity
    have e : ∑ i, ∑ j, c i * c j * Kv QR v (prj SR R0 (x i)) (prj SR R0 (x j)) =
        D⁻¹ * ∑ a, (∑ i, c i * (prj SR R0 (x i) *ᵥ v) a) ^ 2 := by
      have e1 : ∀ a, (∑ i, c i * (prj SR R0 (x i) *ᵥ v) a) ^ 2 =
          ∑ i, ∑ j, c i * (prj SR R0 (x i) *ᵥ v) a * (c j * (prj SR R0 (x j) *ᵥ v) a) := fun a => by
        rw [pow_two, Finset.sum_mul_sum]
      have e2 : ∀ i j, c i * c j * Kv QR v (prj SR R0 (x i)) (prj SR R0 (x j)) =
          ∑ a, D⁻¹ * (c i * (prj SR R0 (x i) *ᵥ v) a * (c j * (prj SR R0 (x j) *ᵥ v) a)) := fun i j => by
        rw [← Finset.mul_sum, Kv, dotProduct, div_eq_inv_mul, ← mul_assoc, mul_comm (c i * c j), mul_assoc, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
      simp only [e1, e2]
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := univ (α := Fin p))]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [e]; positivity
  diag R := Kv_self hp hv (hS _ (prj_mem h0 R))

lemma GramK.abs_le_one {S : Type*} {K : S → S → ℝ} (h : GramK K) (x y : S) : |K x y| ≤ 1 := by
  have h1 := h.psd 2 ![x, y] ![1, 1]
  have h2 := h.psd 2 ![x, y] ![1, -1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h.diag, h.symm y x] at h1 h2
  rw [_root_.abs_le]; constructor <;> linarith

lemma measurable_Kv (hS : IsCompact SR) (R0 : Mat p k) (v : Fin k → ℝ) :
    Measurable fun x : Mat p k × Mat p k => Kv QR v (prj SR R0 x.1) (prj SR R0 x.2) := by
  have hv : ∀ i, Measurable fun R : Mat p k => (R *ᵥ v) i := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_fun_sum _ fun a _ => ?_
    have h1 : Measurable fun R : Mat p k => R i a := (measurable_pi_apply a).comp (measurable_pi_apply i)
    exact h1.mul_const _
  have hpr := measurable_prj hS R0
  simp only [Kv, dotProduct]
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  exact ((hv i).comp (hpr.comp measurable_fst)).mul ((hv i).comp (hpr.comp measurable_snd))

end Kv

/-! ### Contact points -/

section Contact

variable {k r : ℕ}

/-- The conditional variance on the tree is a variance under the level average. -/
lemma condVarK_tree {M S : Type} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace S] {P : ℕ → Measure M} (hP : ExpMom P) (hr : 1 ≤ r) {π₀ : Measure S} [IsFiniteMeasure π₀]
    (hπ : π₀ ≠ 0) {H : Branch M r → S → ℝ} {A C₀ : ℝ} (hH : HOK H A C₀) {K : S → S → ℝ}
    (hKm : Measurable fun x : S × S => K x.1 x.2) (hK : ∀ x y, |K x y| ≤ 1) {l : ℕ} (hl : l ≤ r) :
    condVarK (treeLaw P) (gibbsT π₀ H) (fun _ => K) l =
      lev P π₀ H l (fun x y => K x.2 y.2 ^ 2) - lev P π₀ H l (fun x y => K x.2 y.2) ^ 2 := by
  have hPp := hP.prob
  have hfin := recFin_of_lip hH.hK hP hπ (fun ω => hH.int ω) (Eventually.of_forall hH.lip)
  have hd := dl_pos r
  have key : ∀ f : S → S → ℝ, (Measurable fun x : S × S => f x.1 x.2) → (∀ x y, |f x y| ≤ 1) →
      repE (treeLaw P) (gibbsT π₀ H) 2 (fun _ x => if meet (x 0).1 (x 1).1 = l then f (x 0).2 (x 1).2 else 0) =
        dl r * lev P π₀ H l fun x y => f x.2 y.2 := fun f hf hf1 => by
    have h1 := lem_cascade_ii hr P hP.prob π₀ hπ H hH.meas hfin (fun l' x y => if l' = l then f x.2 y.2 else 0)
      (fun l' => by
        by_cases h : l' = l
        · simp only [h, if_true]
          exact hf.comp (f := fun q : (Branch M r × S) × (Branch M r × S) => (q.1.2, q.2.2)) (by fun_prop)
        · simp only [h, if_false]; exact measurable_const)
      ⟨1, fun l' x y => by split_ifs <;> simp [hf1]⟩
    refine h1.trans ?_
    unfold pairB
    rw [Finset.sum_eq_single l]
    · simp only [if_true]
    · intro l' hl' hne
      simp only [hne, if_false]
      exact hH.lev_const hP hπ (by have := Finset.mem_range.1 hl'; omega) 0
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have hq := key (fun _ _ => 1) measurable_const (by simp)
  rw [hH.lev_const hP hπ hl, mul_one] at hq
  unfold condVarK
  rw [hq, key (fun x y => K x y ^ 2) (hKm.pow_const 2) (fun x y => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hK x y)), key K hKm hK]
  show (dl r * _) / dl r - ((dl r * _) / dl r) ^ 2 = _
  rw [mul_div_cancel_left₀ _ hd.ne', mul_div_cancel_left₀ _ hd.ne']

/-- The directions `e_a`, `e_a + e_b`. -/
def vab (q : Fin k × Fin k) : Fin k → ℝ := if q.1 = q.2 then Pi.single q.1 1 else Pi.single q.1 1 + Pi.single q.2 1

/-- The kernels that occur in the defects `T`, for all directions with `d_v > 0`. -/
abbrev Kix (QR : KM k) (T : Finset DIdx) : Type := {q : Fin k × Fin k // 0 < dvQ QR (vab q)} × T

instance (QR : KM k) (T : Finset DIdx) : Fintype (Kix QR T) := by classical exact inferInstance
instance (QR : KM k) (T : Finset DIdx) : DecidableEq (Kix QR T) := Classical.decEq _

lemma card_Kix_le (QR : KM k) (T : Finset DIdx) : Fintype.card (Kix QR T) ≤ k * k * T.card := by
  classical
  have e : Fintype.card (Kix QR T) = Fintype.card {q : Fin k × Fin k // 0 < dvQ QR (vab q)} * Fintype.card T := by
    rw [← Fintype.card_prod]
  rw [e, Fintype.card_coe]
  refine Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans ?_)
  simp

/-- The family of kernels. -/
def Kfam (QR : KM k) (T : Finset DIdx) : PertK k (Kix QR T) where
  v m := vab m.1.1
  a0 m := m.2.1.a0
  b0 m := m.2.1.b0

lemma DIdx.phi_meas {S : Type} [MeasurableSpace S] (i : DIdx) {K : S → S → ℝ} (hK : Measurable fun x : S × S => K x.1 x.2) :
    Measurable (i.phi (r := r) (fun _ : Unit => K) ()) := by
  unfold DIdx.phi
  refine Finset.measurable_fun_prod _ fun a _ => Finset.measurable_fun_prod _ fun b _ => Measurable.mul ?_ ?_
  · exact (hK.comp (f := fun x : Fin i.s → Leaf r × S => ((x a).2, (x b).2)) (by fun_prop)).pow_const _
  · have : Measurable fun q : Leaf r × Leaf r => Jhat q.1 q.2 := Measurable.of_discrete
    exact (this.comp (f := fun x : Fin i.s → Leaf r × S => ((x a).1, (x b).1)) (by fun_prop)).pow_const _

lemma Jhat_abs (x y : Leaf r) : |Jhat x y| ≤ 1 := by
  have h1 : meet x y ≤ r := meet_le x y
  have hd := dl_pos r
  have h2 : ((meet x y : ℝ) + 1) * dl r ≤ 1 := by
    have : ((r : ℝ) + 1) * dl r = 1 := by unfold dl; field_simp
    rw [← this]
    refine mul_le_mul_of_nonneg_right ?_ hd.le
    have : (meet x y : ℝ) ≤ r := by exact_mod_cast h1
    linarith
  have h3 : 0 ≤ Jhat x y := by unfold Jhat; positivity
  rw [abs_of_nonneg h3]; exact h2

lemma DIdx.phi_le {S : Type} (i : DIdx) {K : S → S → ℝ} (hK : ∀ x y, |K x y| ≤ 1) (x : Fin i.s → Leaf r × S) :
    |i.phi (fun _ : Unit => K) () x| ≤ 1 := by
  unfold DIdx.phi
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => ?_
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ => ?_
  rw [abs_mul, abs_pow, abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (hK _ _)) (by positivity) (pow_le_one₀ (abs_nonneg _) (Jhat_abs _ _))

/-- **Contact points and synchronization**: for a finite family of kernels, at every maximiser of `Ψ_𝗌` and for every
direction `v` with `d_v > 0`, `δ Σ_l Var(𝖪_v | J = l) ≤ δ/4 + η` for `n ≥ n₀`. Uniform over shells with bounded traces. -/
theorem contact_var (hr : 1 ≤ r) (k : ℕ) (tL tR : ℝ) {lam ab ε η : ℝ} (hlam : 0 < lam)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hη : 0 < η) : ∃ T : Finset DIdx, ∃ n0 : ℕ,
    ∀ (QL QR : KM k), trace QL ≤ tL → trace QR ≤ tR → ∀ {n p : ℕ} {S : Sys n p k} {SR : Set (Mat p k)}, S.Good QL QR SR → S.lam = lam →
      (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab → n0 ≤ n → ∀ s : State k, SEps r QL QR ε s →
      ConvexOn ℝ Set.univ (S.Pn r QR (Kfam QR T) s) ∧
      (∃ x, IsMaxOn (S.Psn r QR (Kfam QR T) s) Set.univ x) ∧
      ∀ x, IsMaxOn (S.Psn r QR (Kfam QR T) s) Set.univ x → (∀ m, x m ∈ Set.Icc (1 / 2 : ℝ) 2) ∧
        ∀ q : Fin k × Fin k, 0 < dvQ QR (vab q) → ∀ R0 ∈ SR,
          dl r * ∑ l ∈ range (r + 1), (Cascade.lev (r := r) (pLaw n p k (Kfam QR T)) S.π₀ (HpK S QR (Kfam QR T) s SR R0 x ()) l
              (fun x y => Kv QR (vab q) (prj SR R0 x.2) (prj SR R0 y.2) ^ 2) -
            Cascade.lev (r := r) (pLaw n p k (Kfam QR T)) S.π₀ (HpK S QR (Kfam QR T) s SR R0 x ()) l
              (fun x y => Kv QR (vab q) (prj SR R0 x.2) (prj SR R0 y.2)) ^ 2) ≤ dl r / 4 + η := by
  classical
  obtain ⟨T0, hT0, ε₀, hε₀, key⟩ := tree_sync r hr hη
  set d0 : DIdx := ⟨2, fun _ _ => (0, 0), 1, 0⟩
  set T := insert d0 T0
  have hT : ∀ i ∈ T, 2 ≤ i.s := fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | h
    · exact le_rfl
    · exact hT0 i h
  obtain ⟨C, n0, hC, hcg⟩ := lem_contactgg_unif k r hr (k * k * T.card) tL tR (ab := ab) hlam hε
  -- `(|T| + 1) C n^{−1/16} ≤ ε₀` for large `n`
  have hlim : Tendsto (fun n : ℕ => (T0.card : ℝ) * (C * (n : ℝ) ^ (-(1 / 16) : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
    simpa using (h1.const_mul C).const_mul (T0.card : ℝ)
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε₀))
  refine ⟨T, max n0 n1, fun QL QR hL hR {n p S SR} h hSl h1 h2 hn s hs => ?_⟩
  obtain ⟨⟨a1, -⟩, ⟨b1, b2⟩, c1⟩ := hcg (card_Kix_le QR T) QL QR hL hR (Kfam QR T) (fun m => m.1.2) h hSl h1 h2 ((le_max_left _ _).trans hn) s hs
  refine ⟨a1, b1, fun x hx => ⟨b2 x hx, fun q hq R0 hR0 => ?_⟩⟩
  have hκ : ∀ m, 0 < dvQ QR ((Kfam QR T).v m) := fun m => m.1.2
  have hst := hs.state hε.1.le
  have := h.prob
  have hP : ExpMom (pLaw n p k (Kfam QR T)) := expMom_wLaw (T := TK p (Kfam QR T))
  have hPp := hP.prob
  have := treeLaw_prob (P := pLaw n p k (Kfam QR T))
  set K : Mat p k → Mat p k → ℝ := fun R R' => Kv QR (vab q) (prj SR R0 R) (prj SR R0 R') with hKd
  have hKg : GramK K := Kv_gram h.hp hq h.outer.shell hR0
  have hKm : Measurable fun x : Mat p k × Mat p k => K x.1 x.2 := measurable_Kv h.outer.cpt R0 _
  obtain ⟨A, C₀, hOK⟩ := Hp_OK (r := r) h hκ hst hR0 x
  have hfin := recFin_of_lip hOK.hK hP h.outer.nz (fun ω => hOK.int ω) (Eventually.of_forall hOK.lip)
  have mpS : MeasurePreserving (Prod.snd : Unit × _ → _) ((Measure.dirac ()).prod (treeLaw (pLaw n p k (Kfam QR T))))
    (treeLaw (pLaw n p k (Kfam QR T))) := measurePreserving_snd
  have hF := treeField_P (r := r) h hκ hst hR0 hr x (⟨q, hq⟩, ⟨d0, Finset.mem_insert_self _ _⟩)
  have h3 := key hF (fun _ => K)
    (by
      have h4 := (treeMeas_good_ae hr (pLaw n p k (Kfam QR T)) S.π₀ h.outer.nz hOK.meas hfin).2
      exact mpS.quasiMeasurePreserving.ae (p := fun ω => IsProbabilityMeasure (gibbsT S.π₀ (HpK S QR (Kfam QR T) s SR R0 x ()) ω))
        (h4.mono fun y hy => gibbsT_prob_of_good hy.1 hy.2.1))
    (hKm.comp measurable_snd) (fun _ => hKg)
    (fun l hl => (repE_unit (treeLaw (pLaw n p k (Kfam QR T))) (gibbsT S.π₀ (HpK S QR (Kfam QR T) s SR R0 x ()))
      (s := 2) fun _ c => if meet (c 0).1 (c 1).1 = l then 1 else 0).trans
        (lem_cascade_i hr _ hP.prob S.π₀ h.outer.nz _ hOK.meas hfin hl))
    (by
      refine (Finset.sum_le_sum (g := fun _ => C * (n : ℝ) ^ (-(1 / 16) : ℝ)) fun i hi => ?_).trans ?_
      · have hiT : i ∈ T := Finset.mem_insert_of_mem hi
        have h5 := c1 x hx (⟨q, hq⟩, ⟨i, hiT⟩) i.s (hT i hiT) (i.phi (fun _ : Unit => K) ()) (i.phi_meas hKm)
          (i.phi_le hKg.abs_le_one)
        rw [gDef_proj (r := r) h hκ hst hR0 x] at h5
        exact h5
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact (hn1 n ((le_max_right _ _).trans hn)).le)
  refine le_trans (le_of_eq ?_) h3
  refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
  rw [← condVarK_tree hP hr h.outer.nz hOK hKm hKg.abs_le_one (by have := Finset.mem_range.1 hl; omega)]
  unfold condVarK
  simp only [← repE_unit (treeLaw (pLaw n p k (Kfam QR T))) (gibbsT S.π₀ (HpK S QR (Kfam QR T) s SR R0 x ()))]

end Contact

end GaussianComparison.Cascade
