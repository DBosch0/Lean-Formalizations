/-
Paper V, tools for `app:cavity`: infinite families of standard Gaussians.

Changes of index (`gInf_inj`), splitting (`gInf_sum`), rotations (`gInf_rot`), and the laws of linear functions with finitely
many coefficients (`gLaw_lc`), with their moments.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavIbp
import GaussianComparison.Cascade.CavMM

open MeasureTheory ProbabilityTheory Finset Real Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

open GaussianComparison.Static GaussianComparison.Limit

variable {I J A B : Type}

instance : IsProbabilityMeasure (gInf I) := by unfold gInf; infer_instance

/-- A choice of coordinates. -/
lemma gInf_inj {f : J → I} (hf : Function.Injective f) :
    MeasurePreserving (fun (ξ : I → ℝ) j => ξ (f j)) (gInf I) (gInf J) :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : I => gaussianReal 0 1) hf⟩

/-- Independent families can be joined. -/
lemma gInf_elim : MeasurePreserving (fun q : (A → ℝ) × (B → ℝ) => (Sum.elim q.1 q.2 : A ⊕ B → ℝ))
    ((gInf A).prod (gInf B)) (gInf (A ⊕ B)) := by
  classical
  have hm : Measurable fun q : (A → ℝ) × (B → ℝ) => (Sum.elim q.1 q.2 : A ⊕ B → ℝ) :=
    measurable_pi_iff.2 fun i => by rcases i with a | b <;> simp <;> fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun _ _ => ht _)]
  have e : (fun q : (A → ℝ) × (B → ℝ) => (Sum.elim q.1 q.2 : A ⊕ B → ℝ)) ⁻¹' ((s : Set (A ⊕ B)).pi t) =
      (((s.toLeft : Finset A) : Set A).pi fun a => t (.inl a)) ×ˢ (((s.toRight : Finset B) : Set B).pi fun b => t (.inr b)) := by
    ext q; simp [Set.mem_pi]
  rw [e, Measure.prod_prod, gInf, gInf, Measure.infinitePi_pi _ fun _ _ => ht _, Measure.infinitePi_pi _ fun _ _ => ht _]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s), Finset.prod_disjSum]

/-- A family split into two independent parts. -/
lemma gInf_split {f : A → I} {f' : B → I} (hf : Function.Injective f) (hf' : Function.Injective f') (hd : ∀ a b, f a ≠ f' b) :
    MeasurePreserving (fun ξ : I → ℝ => ((fun a => ξ (f a)), fun b => ξ (f' b))) (gInf I) ((gInf A).prod (gInf B)) := by
  have h1 : MeasurePreserving (fun (ξ : I → ℝ) (j : A ⊕ B) => ξ (Sum.elim f f' j)) (gInf I) (gInf (A ⊕ B)) :=
    gInf_inj (hf.sumElim hf' hd)
  have hm : Measurable fun ξ : A ⊕ B → ℝ => ((fun a => ξ (.inl a)), fun b => ξ (.inr b)) := by fun_prop
  have h2 : MeasurePreserving (fun ξ : A ⊕ B → ℝ => ((fun a => ξ (.inl a)), fun b => ξ (.inr b))) (gInf (A ⊕ B))
      ((gInf A).prod (gInf B)) := by
    refine ⟨hm, ?_⟩
    rw [← (gInf_elim (A := A) (B := B)).map_eq, Measure.map_map hm gInf_elim.measurable]
    exact (congrArg (fun F => Measure.map F ((gInf A).prod (gInf B))) (funext fun q => rfl)).trans Measure.map_id
  exact h2.comp h1

/-- `gInf` of a finite family. -/
lemma gInf_fin [Fintype I] : gInf I = gaussV (E := I) 1 := by
  unfold gInf; rw [Measure.infinitePi_eq_pi]

/-- Rows. -/
lemma gInf_curry : MeasurePreserving (fun (ξ : A × B → ℝ) a b => ξ (a, b)) (gInf (A × B)) (Measure.infinitePi fun _ : A => gInf B) :=
  ⟨by fun_prop, Measure.infinitePi_map_curry (fun (_ : A) (_ : B) => gaussianReal 0 1)⟩

lemma gInf_uncurry : MeasurePreserving (fun (ξ : A → B → ℝ) (q : A × B) => ξ q.1 q.2) (Measure.infinitePi fun _ : A => gInf B)
    (gInf (A × B)) :=
  ⟨by fun_prop, Measure.infinitePi_map_curry_symm (fun (_ : A) (_ : B) => gaussianReal 0 1)⟩

/-! ### Joint laws of linear functions -/

/-- **The joint law of finitely many linear functions** is the Gaussian law of their covariances. -/
lemma gLaw_lc {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → I →₀ ℝ) :
    (gInf I).map (fun ξ i => lc ξ (f i)) = gLaw (Matrix.of fun i j => lc (f i) (f j)) := by
  classical
  set S : Finset I := univ.biUnion fun i => (f i).support
  set T : Matrix ι S ℝ := Matrix.of fun i s => f i s
  have hT : ∀ (ξ : I → ℝ) i, lc ξ (f i) = (T *ᵥ fun s : S => ξ s) i := fun ξ i => by
    simp only [lc_def, Finsupp.sum, mulVec, dotProduct, T, Matrix.of_apply]
    rw [Finset.sum_coe_sort S fun s => f i s * ξ s]
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_biUnion_of_mem (fun i => (f i).support) (mem_univ i)) (fun x hx => ?_)
      (fun x _ => rfl)
    have := (Finset.mem_sdiff.1 hx).2
    rw [Finsupp.notMem_support_iff.1 this, zero_mul]
  have h1 := gInf_inj (I := I) (J := S) (f := fun s : S => (s : I)) Subtype.val_injective
  have e : (fun (ξ : I → ℝ) i => lc ξ (f i)) = (fun g : S → ℝ => T *ᵥ g) ∘ fun ξ s => ξ (s : I) :=
    funext fun ξ => funext fun i => hT ξ i
  rw [e, ← Measure.map_map (measurable_mv T) h1.measurable, h1.map_eq, gInf_fin, gLaw_of_lin]
  congr 1
  ext i j
  rw [Matrix.of_apply, hT, mulVec, dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun s _ => by simp [T, Matrix.transpose_apply]; ring

lemma lc_psd {ι : Type} [Fintype ι] (f : ι → I →₀ ℝ) : (Matrix.of fun i j => lc (f i) (f j)).PosSemidef := by
  classical
  set S : Finset I := univ.biUnion fun i => (f i).support
  have : (Matrix.of fun i j => lc (f i) (f j)) = (Matrix.of fun i (s : S) => f i s) * (Matrix.of fun i (s : S) => f i s)ᴴ := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, lc_def, Finsupp.sum]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [Finset.sum_coe_sort S fun s => f i s * f j s]
    refine (Finset.sum_subset_zero_on_sdiff (Finset.subset_biUnion_of_mem (fun i => (f i).support) (mem_univ j)) (fun x hx => ?_)
      (fun x _ => by ring))
    have := (Finset.mem_sdiff.1 hx).2
    rw [Finsupp.notMem_support_iff.1 this, mul_zero]
  rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _

/-- A field that is linear in fresh Gaussians is a fresh field in the sense of `FldOK`. -/
lemma FldOK_lc {S0 D N : Type} [Fintype D] [DecidableEq D] [MeasurableSpace S0] (φ : S0 → D → I →₀ ℝ) (ψ : S0 → D → N →₀ ℝ) :
    FldOK (gInf N) (gInf I) (fun s ν y d => lc y (φ s d) + lc ν (ψ s d))
      (fun s s' => Matrix.of fun d d' => lc (φ s d) (φ s' d'))
      (fun s => Matrix.of fun d d' => lc (φ s d) (φ s d') + lc (ψ s d) (ψ s d')) := by
  classical
  -- the coefficients on the noises of the replicas and the common variables
  let F : ∀ {q : ℕ} (s : Fin q → S0), Fin q × D → ((Fin q × N) ⊕ I) →₀ ℝ := fun s a =>
    (φ (s a.1) a.2).mapDomain Sum.inr + (ψ (s a.1) a.2).mapDomain fun n => Sum.inl (a.1, n)
  have hF : ∀ {q : ℕ} (s : Fin q → S0) (ξ : (Fin q × N) ⊕ I → ℝ) a,
      lc ξ (F s a) = lc (fun i => ξ (.inr i)) (φ (s a.1) a.2) + lc (fun n => ξ (.inl (a.1, n))) (ψ (s a.1) a.2) := fun s ξ a => by
    simp only [F, map_add, lc_mapDomain]
  have hG : ∀ {q : ℕ} (s : Fin q → S0), (Matrix.of fun a b => lc (F s a) (F s b)) = BM
      (fun s s' => Matrix.of fun d d' => lc (φ s d) (φ s' d'))
      (fun s => Matrix.of fun d d' => lc (φ s d) (φ s d') + lc (ψ s d) (ψ s d')) s := fun {q} s => by
    ext a b
    rw [Matrix.of_apply, hF]
    have e1 : (fun i => F s a (Sum.inr i)) = φ (s a.1) a.2 := by
      funext i
      simp only [F, Finsupp.add_apply]
      rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    have e2 : (fun n => F s a (Sum.inl (b.1, n))) = if a.1 = b.1 then ⇑(ψ (s a.1) a.2) else 0 := by
      funext n
      simp only [F, Finsupp.add_apply]
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
      split_ifs with h
      · rw [← h]
        exact Finsupp.mapDomain_apply_of_injective (f := fun n => (Sum.inl (a.1, n) : (Fin q × N) ⊕ I)) (fun x y h => by simpa using h) _ _
      · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, hx⟩; exact h (by simpa using (Prod.mk.inj (Sum.inl_injective hx)).1))
    rw [e1, e2]
    simp only [BM, Matrix.of_apply]
    split_ifs with h
    · rw [h]
    · simp [lc_def, Finsupp.sum]
  refine ⟨fun s => measurable_pi_iff.2 fun d => ((measurable_lc _).comp measurable_snd).add ((measurable_lc _).comp measurable_fst),
    fun s => by rw [← hG]; exact lc_psd _, fun {q} s => ?_⟩
  rw [← hG, ← gLaw_lc]
  have m1 : MeasurePreserving (fun q' : (Fin q → N → ℝ) × (I → ℝ) => (Sum.elim (fun a : Fin q × N => q'.1 a.1 a.2) q'.2 : (Fin q × N) ⊕ I → ℝ))
      ((Measure.pi fun _ : Fin q => gInf N).prod (gInf I)) (gInf ((Fin q × N) ⊕ I)) := by
    have h0 : (Measure.pi fun _ : Fin q => gInf N) = Measure.infinitePi fun _ : Fin q => gInf N := (Measure.infinitePi_eq_pi _).symm
    rw [h0]
    exact gInf_elim.comp (gInf_uncurry.prod (MeasurePreserving.id _))
  rw [← m1.map_eq, Measure.map_map (measurable_pi_iff.2 fun a => measurable_lc _) m1.measurable]
  congr 1
  funext z a
  simp only [Function.comp, hF, Sum.elim_inl, Sum.elim_inr]

/-! ### One linear function -/

/-- The law of one linear function. -/
lemma lc_law (f : I →₀ ℝ) : (gInf I).map (fun ξ => lc ξ f) = gaussianReal 0 (lc f f).toNNReal := by
  classical
  have hv : 0 ≤ lc f f := lc_self_nonneg f
  have h1 := gLaw_lc (ι := Unit) fun _ => f
  -- compare with `√v g`
  have h2 := gLaw_lc (I := Unit) (ι := Unit) fun _ => Finsupp.single () √(lc f f)
  have e : (Matrix.of fun (_ _ : Unit) => lc f f) = Matrix.of fun (_ _ : Unit) => lc (Finsupp.single () √(lc f f)) (Finsupp.single () √(lc f f)) := by
    ext; simp [lc_single, Real.mul_self_sqrt hv]
  rw [e, ← h2] at h1
  have h3 := congrArg (fun μ => μ.map fun x : Unit → ℝ => x ()) h1
  erw [Measure.map_map (by fun_prop) (measurable_pi_iff.2 fun _ => measurable_lc _),
    Measure.map_map (by fun_prop) (measurable_pi_iff.2 fun _ => measurable_lc _)] at h3
  refine h3.trans ?_
  have e2 : ((fun x : Unit → ℝ => x ()) ∘ fun (ξ : Unit → ℝ) (_ : Unit) => lc ξ (Finsupp.single () √(lc f f))) =
      (fun x => √(lc f f) * x) ∘ fun ξ : Unit → ℝ => ξ () := by funext ξ; simp [lc_single]
  rw [e2, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have e3 : (gInf Unit).map (fun ξ => ξ ()) = gaussianReal 0 1 := Measure.infinitePi_map_eval (fun _ : Unit => gaussianReal 0 1) ()
  rw [e3, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]

lemma lc_int {f : I →₀ ℝ} {g : ℝ → ℝ} (hg : Measurable g) (hi : Integrable g (gaussianReal 0 (lc f f).toNNReal)) :
    Integrable (fun ξ => g (lc ξ f)) (gInf I) ∧ ∫ ξ, g (lc ξ f) ∂gInf I = ∫ x, g x ∂gaussianReal 0 (lc f f).toNNReal := by
  rw [← lc_law f] at hi ⊢
  exact ⟨hi.comp_measurable (measurable_lc f), (integral_map (measurable_lc f).aemeasurable hg.aestronglyMeasurable).symm⟩

/-- `E e^{s|⟨ξ,f⟩|} ≤ 2e^{s²v/2}`. -/
lemma lc_exp (f : I →₀ ℝ) {s v : ℝ} (hv : lc f f ≤ v) :
    Integrable (fun ξ => exp (s * |lc ξ f|)) (gInf I) ∧ ∫ ξ, exp (s * |lc ξ f|) ∂gInf I ≤ 2 * exp (s ^ 2 * v / 2) := by
  have key : ∀ s : ℝ, Integrable (fun ξ => exp (s * lc ξ f)) (gInf I) ∧ ∫ ξ, exp (s * lc ξ f) ∂gInf I ≤ exp (s ^ 2 * v / 2) := fun s => by
    have h := lc_int (f := f) (g := fun x => exp (s * x)) (by fun_prop) (integrable_exp_mul_gaussianReal s)
    refine ⟨h.1, h.2.trans_le ?_⟩
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := (lc f f).toNNReal)) s
    simp only [mgf, id] at this
    rw [this]
    refine exp_le_exp.2 ?_
    rw [Real.coe_toNNReal _ (lc_self_nonneg f)]
    nlinarith [sq_nonneg s]
  have h1 := key s
  have h2 := key (-s)
  have hb : ∀ ξ : I → ℝ, exp (s * |lc ξ f|) ≤ exp (s * lc ξ f) + exp (-s * lc ξ f) := fun ξ => by
    rcases abs_cases (lc ξ f) with h | h <;> rw [h.1]
    · linarith [exp_pos (-s * lc ξ f)]
    · rw [mul_neg, ← neg_mul]; linarith [exp_pos (s * lc ξ f)]
  have hi := (h1.1.add h2.1).mono' (f := fun ξ => exp (s * |lc ξ f|)) (((measurable_lc f).abs.const_mul s).exp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hb ξ)
  refine ⟨hi, (integral_mono hi (h1.1.add h2.1) hb).trans ?_⟩
  have := integral_add h1.1 h2.1
  simp only [Pi.add_apply] at this ⊢
  rw [this]
  have h3 := h2.2; rw [neg_sq] at h3
  linarith [h1.2]

/-- `E⟨ξ,f⟩⟨ξ,g⟩ = f·g`. -/
lemma lc_cov (f g : I →₀ ℝ) : Integrable (fun ξ => lc ξ f * lc ξ g) (gInf I) ∧ ∫ ξ, lc ξ f * lc ξ g ∂gInf I = lc f g := by
  have sq : ∀ f : I →₀ ℝ, Integrable (fun ξ => lc ξ f ^ 2) (gInf I) ∧ ∫ ξ, lc ξ f ^ 2 ∂gInf I = lc f f := fun f => by
    have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (lc f f).toNNReal) := (memLp_id_gaussianReal 2).integrable_sq
    have h := lc_int (f := f) (g := fun x => x ^ 2) (by fun_prop) hi
    refine ⟨h.1, h.2.trans ?_⟩
    have h2 := variance_id_gaussianReal (μ := 0) (v := (lc f f).toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simpa using integral_id_gaussianReal)] at h2
    simpa [Real.coe_toNNReal _ (lc_self_nonneg f)] using h2
  have e : ∀ ξ : I → ℝ, lc ξ f * lc ξ g = 1 / 2 * (lc ξ (f + g) ^ 2 - lc ξ f ^ 2 - lc ξ g ^ 2) := fun ξ => by rw [map_add]; ring
  simp only [e]
  have i := ((sq (f + g)).1.sub (sq f).1).sub (sq g).1
  refine ⟨i.const_mul _, ?_⟩
  rw [integral_const_mul]
  have h3 : ∫ ξ, (lc ξ (f + g) ^ 2 - lc ξ f ^ 2 - lc ξ g ^ 2) ∂gInf I = lc (f + g) (f + g) - lc f f - lc g g := by
    rw [← (sq (f + g)).2, ← (sq f).2, ← (sq g).2, ← integral_sub (sq (f + g)).1 (sq f).1]
    exact integral_sub ((sq (f + g)).1.sub (sq f).1) (sq g).1
  rw [h3]
  have h4 : lc (f + g) (f + g) = lc f f + 2 * lc f g + lc g g := by
    have a1 : lc (f + g) f = lc f f + lc f g := by rw [lc_comm, map_add]
    have a2 : lc (f + g) g = lc f g + lc g g := by rw [lc_comm, map_add, lc_comm g f]
    rw [map_add, a1, a2]; ring
  rw [h4]; ring

/-- `E⟨ξ,f⟩⁴ ≤ 4! v²·8`, from the exponential moment. -/
lemma lc_four (f : I →₀ ℝ) {v : ℝ} (hv : lc f f ≤ v) :
    Integrable (fun ξ => lc ξ f ^ 4) (gInf I) ∧ ∫ ξ, lc ξ f ^ 4 ∂gInf I ≤ 100 * v ^ 2 := by
  have hv0 := (lc_self_nonneg f).trans hv
  rcases hv0.eq_or_lt with h0 | h0
  · have hf : f = 0 := lc_self_eq_zero (le_antisymm (by linarith) (lc_self_nonneg f))
    subst hf; simp; positivity
  have h := lc_exp f (s := (√v)⁻¹) hv
  have hs : 0 < √v := Real.sqrt_pos.2 h0
  have hb : ∀ ξ : I → ℝ, lc ξ f ^ 4 ≤ v ^ 2 * (24 * exp ((√v)⁻¹ * |lc ξ f|)) := fun ξ => by
    set x := (√v)⁻¹ * |lc ξ f|
    have hx : 0 ≤ x := by positivity
    have h1 := Real.pow_div_factorial_le_exp x hx 4
    have h2 : lc ξ f ^ 4 = v ^ 2 * x ^ 4 := by
      have : |lc ξ f| = √v * x := by simp only [x]; field_simp
      rw [← abs_of_nonneg (by positivity : 0 ≤ lc ξ f ^ 4), abs_pow, this, mul_pow]
      have : √v ^ 4 = v ^ 2 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hv0]
      rw [this]
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)] at h1
    have : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [this] at h1; linarith
  have hi := (h.1.const_mul 24).const_mul (v ^ 2)
  have hi4 := hi.mono' (f := fun ξ => lc ξ f ^ 4) ((measurable_lc f).pow_const 4).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (by positivity)]; exact hb ξ)
  refine ⟨hi4, (integral_mono hi4 hi hb).trans ?_⟩
  rw [integral_const_mul, integral_const_mul]
  have e : (√v)⁻¹ ^ 2 * v / 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt hv0]; field_simp
  have h2 := h.2; rw [e] at h2
  have h3 : exp (1 / 2 : ℝ) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h5 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have h6 : v ^ 2 * (24 * ∫ ξ, exp ((√v)⁻¹ * |lc ξ f|) ∂gInf I) ≤ v ^ 2 * (24 * (2 * 2)) := by gcongr; linarith
  nlinarith [sq_nonneg v]

/-! ### Rotations -/

/-- `aξ + bη` is standard if `a² + b² = 1`. -/
lemma gInf_rot {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (fun (q : (I → ℝ) × (I → ℝ)) i => a * q.1 i + b * q.2 i) ((gInf I).prod (gInf I)) (gInf I) := by
  have h1 : MeasurePreserving (fun q : (I → ℝ) × (I → ℝ) => (Sum.elim q.1 q.2 : I ⊕ I → ℝ)) ((gInf I).prod (gInf I)) (gInf (I ⊕ I)) := gInf_elim
  have hj : Function.Injective fun q : I × Bool => (if q.2 then Sum.inl q.1 else Sum.inr q.1 : I ⊕ I) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h; cases x <;> cases y <;> simp_all
  have h2 := (gInf_curry (A := I) (B := Bool)).comp ((gInf_inj hj).comp h1)
  have hs : ∀ i : I, Measurable fun x : Bool → ℝ => lc x (Finsupp.single true a + Finsupp.single false b) := fun _ => measurable_lc _
  have h3 : MeasurePreserving (fun (x : I → Bool → ℝ) i => lc (x i) (Finsupp.single true a + Finsupp.single false b))
      (Measure.infinitePi fun _ : I => gInf Bool) (gInf I) := by
    refine ⟨measurable_pi_iff.2 fun i => (hs i).comp (measurable_pi_apply i), ?_⟩
    rw [Measure.infinitePi_map_pi _ hs]
    unfold gInf
    congr 1; funext i
    have := lc_law (Finsupp.single true a + Finsupp.single false b)
    rw [show (Measure.infinitePi fun _ : Bool => gaussianReal 0 1) = gInf Bool from rfl, this]
    congr 1
    have : lc (Finsupp.single true a + Finsupp.single false b) (Finsupp.single true a + Finsupp.single false b) = 1 := by
      simp [lc_single, map_add]; nlinarith
    rw [this]; simp
  convert h3.comp h2 using 1
  funext q i
  simp [Function.comp, lc_single]

end GaussianComparison.Cascade.Cav
