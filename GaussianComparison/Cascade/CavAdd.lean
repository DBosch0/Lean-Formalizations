/-
Paper V, tools for `app:cavity`: cascades with independent marks and additive exponents factorise.

If the marks are pairs of independent marks and the exponent is a sum `H₁(ω₁,s₁) + H₂(ω₂,s₂)` over a product measure, the
recursion is the sum of the recursions (`casc_prod`), and the averages at each level of a product are the products of
the averages (`lev_prod`, `oneB_prod`).

Everything here is proved.
-/
import GaussianComparison.Cascade.CavGauss
import GaussianComparison.Cascade.MarkMap

open MeasureTheory ProbabilityTheory Finset Real Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {M₁ M₂ S₁ S₂ : Type} [NormedAddCommGroup M₁] [MeasurableSpace M₁] [BorelSpace M₁] [SecondCountableTopology M₁]
  [NormedAddCommGroup M₂] [MeasurableSpace M₂] [BorelSpace M₂] [SecondCountableTopology M₂] [MeasurableSpace S₁]
  [MeasurableSpace S₂] {r : ℕ}

lemma mp_four {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] (a : Measure A)
    (b : Measure B) (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun x : (A × B) × (C × D) => ((x.1.1, x.2.1), (x.1.2, x.2.2))) ((a.prod b).prod (c.prod d))
      ((a.prod c).prod (b.prod d)) := by
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc
  have h3 := (Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)
  have h4 := measurePreserving_prodAssoc c b d
  have h5 := (measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc
  exact h5.comp (((MeasurePreserving.id a).prod (h4.comp (h3.comp h2))).comp h1)

/-- The two parts of a branch. -/
def b1 (ω : Branch (M₁ × M₂) r) : Branch M₁ r := fun i => (ω i).1
/-- The two parts of a branch. -/
def b2 (ω : Branch (M₁ × M₂) r) : Branch M₂ r := fun i => (ω i).2

/-- The law of pairs of independent marks. -/
abbrev PP (P₁ : ℕ → Measure M₁) (P₂ : ℕ → Measure M₂) : ℕ → Measure (M₁ × M₂) := fun l => (P₁ l).prod (P₂ l)

/-- The sum of two exponents. -/
def HP (H₁ : Branch M₁ r → S₁ → ℝ) (H₂ : Branch M₂ r → S₂ → ℝ) (ω : Branch (M₁ × M₂) r) (s : S₁ × S₂) : ℝ :=
  H₁ (b1 ω) s.1 + H₂ (b2 ω) s.2

/-- The parts of a replica. -/
def r1 (x : Branch (M₁ × M₂) r × (S₁ × S₂)) : Branch M₁ r × S₁ := (b1 x.1, x.2.1)
/-- The parts of a replica. -/
def r2 (x : Branch (M₁ × M₂) r × (S₁ × S₂)) : Branch M₂ r × S₂ := (b2 x.1, x.2.2)

lemma b1_spl (ω ω' : Branch (M₁ × M₂) r) (l : ℕ) : b1 (spl ω ω' l) = spl (b1 ω) (b1 ω') l := by
  funext i; simp only [b1, spl]; split_ifs <;> rfl
lemma b2_spl (ω ω' : Branch (M₁ × M₂) r) (l : ℕ) : b2 (spl ω ω' l) = spl (b2 ω) (b2 ω') l := by
  funext i; simp only [b2, spl]; split_ifs <;> rfl

lemma measurable_b1 : Measurable (b1 : Branch (M₁ × M₂) r → _) := measurable_pi_iff.2 fun i => (measurable_pi_apply i).fst
lemma measurable_b2 : Measurable (b2 : Branch (M₁ × M₂) r → _) := measurable_pi_iff.2 fun i => (measurable_pi_apply i).snd

variable {P₁ : ℕ → Measure M₁} {P₂ : ℕ → Measure M₂} (hP₁ : ExpMom P₁) (hP₂ : ExpMom P₂)
include hP₁ hP₂

lemma expMom_prod : ExpMom (PP P₁ P₂) where
  prob l := by have := hP₁.prob l; have := hP₂.prob l; infer_instance
  exp l c := by
    have := hP₁.prob l; have := hP₂.prob l
    have h1 := (hP₁.exp l |c|).mul_prod (hP₂.exp l |c|)
    refine h1.mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add]
    refine exp_le_exp.2 ?_
    calc c * ‖z‖ ≤ |c| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)
      _ ≤ |c| * (‖z.1‖ + ‖z.2‖) := mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = _ := by ring

/-- The branch law of pairs. -/
lemma brLaw_prod : MeasurePreserving (fun ω : Branch (M₁ × M₂) r => (b1 ω, b2 ω)) (brLaw (PP P₁ P₂) r)
    ((brLaw P₁ r).prod (brLaw P₂ r)) := by
  have h1 := hP₁.prob; have h2 := hP₂.prob
  exact measurePreserving_arrowProdEquivProdArrow M₁ M₂ (Fin (r + 1)) (fun i => P₁ i) (fun i => P₂ i)

variable {K₁ K₂ : ℝ} {L₁ : Branch M₁ r → ℝ} {L₂ : Branch M₂ r → ℝ}

omit hP₁ hP₂ in
lemma upd_b1 (ω : Branch (M₁ × M₂) r) (i : Fin (r + 1)) (z : M₁ × M₂) :
    b1 (Function.update ω i z) = Function.update (b1 ω) i z.1 := by
  funext j; by_cases h : j = i
  · subst h; simp [b1]
  · simp [b1, h]
omit hP₁ hP₂ in
lemma upd_b2 (ω : Branch (M₁ × M₂) r) (i : Fin (r + 1)) (z : M₁ × M₂) :
    b2 (Function.update ω i z) = Function.update (b2 ω) i z.2 := by
  funext j; by_cases h : j = i
  · subst h; simp [b2]
  · simp [b2, h]

/-- **The recursion is additive.** -/
lemma xrec_prod (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (h₁ : LipB K₁ L₁) (h₂ : LipB K₂ L₂) : ∀ m ≤ r, ∀ ω : Branch (M₁ × M₂) r,
    Xrec (PP P₁ P₂) (fun ω => L₁ (b1 ω) + L₂ (b2 ω)) m ω = Xrec P₁ L₁ m (b1 ω) + Xrec P₂ L₂ m (b2 ω)
  | 0, _, _ => rfl
  | m + 1, hm, ω => by
      have ih := xrec_prod hK₁ hK₂ h₁ h₂ m (by omega)
      have hζ : 0 < zt r (r - m) := zt_pos (by omega)
      have := hP₁.prob (r - m); have := hP₂.prob (r - m)
      simp only [Xrec, ih, upd_b1, upd_b2]
      set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      set ζ := gridZ r (r - m)
      have i1 := (h₁.xrec hK₁ hP₁ m (by omega)).integrable_exp_update hK₁ hP₁ ζ (b1 ω) i (r - m)
      have i2 := (h₂.xrec hK₂ hP₂ m (by omega)).integrable_exp_update hK₂ hP₂ ζ (b2 ω) i (r - m)
      have e : ∫ z : M₁ × M₂, exp (ζ * (Xrec P₁ L₁ m (Function.update (b1 ω) i z.1) + Xrec P₂ L₂ m (Function.update (b2 ω) i z.2)))
          ∂(P₁ (r - m)).prod (P₂ (r - m)) = (∫ z, exp (ζ * Xrec P₁ L₁ m (Function.update (b1 ω) i z)) ∂P₁ (r - m)) *
            ∫ z, exp (ζ * Xrec P₂ L₂ m (Function.update (b2 ω) i z)) ∂P₂ (r - m) := by
        rw [← integral_prod_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [mul_add, exp_add])
      rw [e, Real.log_mul (integral_exp_pos i1).ne' (integral_exp_pos i2).ne', mul_add]

lemma lgW_prod (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (h₁ : LipB K₁ L₁) (h₂ : LipB K₂ L₂) {I : Finset ℕ} (hI : I ⊆ Icc 1 r)
    (ω : Branch (M₁ × M₂) r) : lgW (PP P₁ P₂) (fun ω => L₁ (b1 ω) + L₂ (b2 ω)) I ω = lgW P₁ L₁ I (b1 ω) + lgW P₂ L₂ I (b2 ω) := by
  unfold lgW
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_Icc.1 (hI hi)
  rw [xrec_prod hP₁ hP₂ hK₁ hK₂ h₁ h₂ _ (by omega), xrec_prod hP₁ hP₂ hK₁ hK₂ h₁ h₂ _ (by omega)]; ring

/-- The root value is additive. -/
lemma casc_add (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (h₁ : LipB K₁ L₁) (h₂ : LipB K₂ L₂) :
    casc (PP P₁ P₂) (fun ω => L₁ (b1 ω) + L₂ (b2 ω)) = casc P₁ L₁ + casc P₂ L₂ := by
  have := brLaw_prob (r := r) hP₁; have := brLaw_prob (r := r) hP₂
  have i1 := (h₁.xrec hK₁ hP₁ r le_rfl).integrable hP₁
  have i2 := (h₂.xrec hK₂ hP₂ r le_rfl).integrable hP₂
  unfold casc
  simp only [xrec_prod hP₁ hP₂ hK₁ hK₂ h₁ h₂ r le_rfl]
  have h := mp_int (brLaw_prod (r := r) hP₁ hP₂) (g := fun q => Xrec P₁ L₁ r q.1 + Xrec P₂ L₂ r q.2)
    ((i1.comp_fst (brLaw P₂ r)).add (i2.comp_snd (brLaw P₁ r))).1
  dsimp only at h
  rw [h, integral_add (i1.comp_fst _) (i2.comp_snd _), integral_fun_fst, integral_fun_snd]
  simp

/-! ### Averages -/

variable {H₁ : Branch M₁ r → S₁ → ℝ} {H₂ : Branch M₂ r → S₂ → ℝ} {C₁ C₂ : ℝ} {π₁ : Measure S₁} {π₂ : Measure S₂}
  [IsFiniteMeasure π₁] [IsFiniteMeasure π₂] (h₁ : HOK H₁ K₁ C₁) (h₂ : HOK H₂ K₂ C₂) (hπ₁ : π₁ ≠ 0) (hπ₂ : π₂ ≠ 0)

omit hP₁ hP₂ [IsFiniteMeasure π₁] in
lemma prod_ne (hπ₁ : π₁ ≠ 0) (hπ₂ : π₂ ≠ 0) : π₁.prod π₂ ≠ 0 := by
  intro h
  have := congrArg (fun μ => μ Set.univ) h
  simp only [← Set.univ_prod_univ, Measure.prod_prod, Measure.coe_zero, Pi.zero_apply, mul_eq_zero, Measure.measure_univ_eq_zero] at this
  exact this.elim hπ₁ hπ₂

omit hP₁ hP₂ [IsFiniteMeasure π₁] [IsFiniteMeasure π₂] in
include h₁ h₂ in
lemma HOK_prod : HOK (HP H₁ H₂) (K₁ + K₂) (C₁ + C₂) where
  hK := add_nonneg h₁.hK h₂.hK
  meas := (h₁.meas.comp ((measurable_b1.comp measurable_fst).prodMk measurable_snd.fst)).add
    (h₂.meas.comp ((measurable_b2.comp measurable_fst).prodMk measurable_snd.snd))
  lip s ω ω' := by
    have a1 := h₁.lip s.1 (b1 ω) (b1 ω')
    have a2 := h₂.lip s.2 (b2 ω) (b2 ω')
    have e1 : ∑ i, ‖b1 ω i - b1 ω' i‖ ≤ ∑ i, ‖ω i - ω' i‖ := Finset.sum_le_sum fun i _ => norm_fst_le (ω i - ω' i)
    have e2 : ∑ i, ‖b2 ω i - b2 ω' i‖ ≤ ∑ i, ‖ω i - ω' i‖ := Finset.sum_le_sum fun i _ => norm_snd_le (ω i - ω' i)
    have := mul_le_mul_of_nonneg_left e1 h₁.hK
    have := mul_le_mul_of_nonneg_left e2 h₂.hK
    simp only [HP] at *
    linarith
  bd0 s := (abs_add_le _ _).trans (add_le_add (h₁.bd0 s.1) (h₂.bd0 s.2))

omit hP₁ hP₂ in
include h₁ h₂ hπ₁ hπ₂ in
lemma lfE_prod : lfE (π₁.prod π₂) (HP H₁ H₂) = fun ω => lfE π₁ H₁ (b1 ω) + lfE π₂ H₂ (b2 ω) := by
  funext ω
  unfold lfE HP
  simp only [exp_add]
  rw [integral_prod_mul (fun s => exp (H₁ (b1 ω) s)) (fun s => exp (H₂ (b2 ω) s)), Real.log_mul (h₁.Z_pos hπ₁ _).ne' (h₂.Z_pos hπ₂ _).ne']

include h₁ h₂ hπ₁ hπ₂

/-- **`E log 𝒵` is additive.** -/
theorem casc_prod : casc (PP P₁ P₂) (lfE (π₁.prod π₂) (HP H₁ H₂)) = casc P₁ (lfE π₁ H₁) + casc P₂ (lfE π₂ H₂) := by
  rw [lfE_prod h₁ h₂ hπ₁ hπ₂]
  exact casc_add hP₁ hP₂ h₁.hK h₂.hK (h₁.lfE_lip hπ₁) (h₂.lfE_lip hπ₂)

lemma dn_prod (l : ℕ) (η : Branch (M₁ × M₂) r) (s : S₁ × S₂) :
    dn (PP P₁ P₂) (π₁.prod π₂) (HP H₁ H₂) l η s = dn P₁ π₁ H₁ l (b1 η) s.1 * dn P₂ π₂ H₂ l (b2 η) s.2 := by
  unfold dn
  rw [lfE_prod h₁ h₂ hπ₁ hπ₂, lgW_prod hP₁ hP₂ h₁.hK h₂.hK (h₁.lfE_lip hπ₁) (h₂.lfE_lip hπ₂) (Ioc_sub l r)]
  simp only [HP, ← exp_add]
  congr 1; ring

omit h₁ h₂ hπ₁ hπ₂ in
/-- The branch laws with the priors. -/
lemma br_prior : MeasurePreserving (fun x : Branch (M₁ × M₂) r × (S₁ × S₂) => (r1 x, r2 x))
    ((brLaw (PP P₁ P₂) r).prod (π₁.prod π₂)) (((brLaw P₁ r).prod π₁).prod ((brLaw P₂ r).prod π₂)) := by
  have := brLaw_prob (r := r) hP₁; have := brLaw_prob (r := r) hP₂
  have := brLaw_prob (r := r) (expMom_prod hP₁ hP₂)
  have a := (brLaw_prod (r := r) hP₁ hP₂).prod (MeasurePreserving.id (π₁.prod π₂))
  have b : MeasurePreserving (fun x : (Branch M₁ r × Branch M₂ r) × (S₁ × S₂) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      (((brLaw P₁ r).prod (brLaw P₂ r)).prod (π₁.prod π₂)) (((brLaw P₁ r).prod π₁).prod ((brLaw P₂ r).prod π₂)) :=
    mp_four _ _ _ _
  exact b.comp a

/-- `Ẽ[g₁ ⊗ g₂ | 𝒢_l]` factorises. -/
lemma condB_prod {l : ℕ} (hl : l ≤ r) {A₁ A₂ : ℝ} {g₁ : Branch M₁ r × S₁ → ℝ} {g₂ : Branch M₂ r × S₂ → ℝ} (hg₁ : OB A₁ g₁)
    (hg₂ : OB A₂ g₂) (ω : Branch (M₁ × M₂) r) :
    condB (PP P₁ P₂) (π₁.prod π₂) (HP H₁ H₂) l (fun x => g₁ (r1 x) * g₂ (r2 x)) ω =
      condB P₁ π₁ H₁ l g₁ (b1 ω) * condB P₂ π₂ H₂ l g₂ (b2 ω) := by
  have hr1 : Measurable (r1 : Branch (M₁ × M₂) r × (S₁ × S₂) → _) := (measurable_b1.comp measurable_fst).prodMk measurable_snd.fst
  have hr2 : Measurable (r2 : Branch (M₁ × M₂) r × (S₁ × S₂) → _) := (measurable_b2.comp measurable_fst).prodMk measurable_snd.snd
  have := brLaw_prob (r := r) hP₁; have := brLaw_prob (r := r) hP₂
  have hg : OB (A₁ * A₂) fun x : Branch (M₁ × M₂) r × (S₁ × S₂) => g₁ (r1 x) * g₂ (r2 x) :=
    OB.mul ⟨hg₁.1.comp hr1, fun x => hg₁.2 _⟩ ⟨hg₂.1.comp hr2, fun x => hg₂.2 _⟩
  rw [(HOK_prod h₁ h₂).condB_prod (expMom_prod hP₁ hP₂) (prod_ne hπ₁ hπ₂) l ω hg, h₁.condB_prod hP₁ hπ₁ l _ hg₁,
    h₂.condB_prod hP₂ hπ₂ l _ hg₂, ← integral_prod_mul]
  have i1 := h₁.dn_integrable hP₁ hπ₁ l (b1 ω) hg₁
  have i2 := h₂.dn_integrable hP₂ hπ₂ l (b2 ω) hg₂
  rw [← mp_int (br_prior (r := r) (π₁ := π₁) (π₂ := π₂) hP₁ hP₂) (i1.mul_prod i2).1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [dn_prod hP₁ hP₂ h₁ h₂ hπ₁ hπ₂]
  simp only [b1_spl, b2_spl, r1, r2]
  ring

/-- **Averages at level `l` factorise.** -/
theorem lev_prod {l : ℕ} (hl : l ≤ r) {A₁ A₂ : ℝ} {F₁ : Branch M₁ r × S₁ → Branch M₁ r × S₁ → ℝ}
    {F₂ : Branch M₂ r × S₂ → Branch M₂ r × S₂ → ℝ} (hF₁ : PB A₁ F₁) (hF₂ : PB A₂ F₂) :
    lev (PP P₁ P₂) (π₁.prod π₂) (HP H₁ H₂) l (fun x y => F₁ (r1 x) (r1 y) * F₂ (r2 x) (r2 y)) =
      lev P₁ π₁ H₁ l F₁ * lev P₂ π₂ H₂ l F₂ := by
  have := brLaw_prob (r := r) hP₁; have := brLaw_prob (r := r) hP₂
  have e : condPair (PP P₁ P₂) (π₁.prod π₂) (HP H₁ H₂) l (fun x y => F₁ (r1 x) (r1 y) * F₂ (r2 x) (r2 y)) =
      fun ω => condPair P₁ π₁ H₁ l F₁ (b1 ω) * condPair P₂ π₂ H₂ l F₂ (b2 ω) := by
    funext ω
    unfold condPair
    simp only [fun x => condB_prod hP₁ hP₂ h₁ h₂ hπ₁ hπ₂ hl (hF₁.left (r1 x)) (hF₂.left (r2 x)) ω]
    exact condB_prod hP₁ hP₂ h₁ h₂ hπ₁ hπ₂ hl (h₁.condB_pair hP₁ hπ₁ hl (b1 ω) hF₁) (h₂.condB_pair hP₂ hπ₂ hl (b2 ω) hF₂) ω
  rw [lev_eq_tlt, lev_eq_tlt, lev_eq_tlt, e, tlt_exp, tlt_exp, tlt_exp, lfE_prod h₁ h₂ hπ₁ hπ₂, ← integral_prod_mul]
  have i1 := h₁.tlt_int hP₁ hπ₁ (h₁.condPair_OB hP₁ hπ₁ hl hF₁)
  have i2 := h₂.tlt_int hP₂ hπ₂ (h₂.condPair_OB hP₂ hπ₂ hl hF₂)
  rw [← mp_int (brLaw_prod (r := r) hP₁ hP₂) (i1.mul_prod i2).1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [lgW_prod hP₁ hP₂ h₁.hK h₂.hK (h₁.lfE_lip hπ₁) (h₂.lfE_lip hπ₂) subset_rfl, exp_add]
  ring

/-- Averages of a function of one part. -/
theorem lev_fst {l : ℕ} (hl : l ≤ r) {A₁ : ℝ} {F₁ : Branch M₁ r × S₁ → Branch M₁ r × S₁ → ℝ} (hF₁ : PB A₁ F₁) :
    lev (PP P₁ P₂) (π₁.prod π₂) (HP H₁ H₂) l (fun x y => F₁ (r1 x) (r1 y)) = lev P₁ π₁ H₁ l F₁ := by
  have h := lev_prod hP₁ hP₂ h₁ h₂ hπ₁ hπ₂ hl hF₁ (PB.const 1)
  rw [h₂.lev_const hP₂ hπ₂ hl, mul_one] at h
  simpa using h

theorem lev_snd {l : ℕ} (hl : l ≤ r) {A₂ : ℝ} {F₂ : Branch M₂ r × S₂ → Branch M₂ r × S₂ → ℝ} (hF₂ : PB A₂ F₂) :
    lev (PP P₁ P₂) (π₁.prod π₂) (HP H₁ H₂) l (fun x y => F₂ (r2 x) (r2 y)) = lev P₂ π₂ H₂ l F₂ := by
  have h := lev_prod hP₁ hP₂ h₁ h₂ hπ₁ hπ₂ hl (PB.const 1) hF₂
  rw [h₁.lev_const hP₁ hπ₁ hl, one_mul] at h
  simpa using h

end GaussianComparison.Cascade.Cav
