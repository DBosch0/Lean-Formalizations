/-
Paper V, `lem:functionals` (c): `∂ψ_f(q)` exists, for a step path it is the path of level averages, and `ψ_f` has the
directional derivative `∫₀¹⟨q' − q, ∂ψ_f(q)⟩`.

* The level averages are positive semi-definite, non-decreasing and `⪯ I` (`dpsiStep_mono`), do not depend on the depth
  (`LevRefine.lean`), and are Lipschitz in the path in `L¹` with an explicit constant (`dpsi_dist`), by part (b).
* For step paths, `ψ(q') − ψ(q) = δΣ_l⟨q'_l − q_l, D_l(q)⟩ + O(max_l‖q'_l − q_l‖_F · δΣ_l‖q'_l − q_l‖_F)` uniformly in the
  depth (`psi_expand`): the mean value theorem along the interpolation, whose law at `θ` is that of `q + θ(q'−q)`
  (`lev_HI`), and `dpsi_dist`.
* The limit path is found by Helly's theorem.
-/
import GaussianComparison.Cascade.LevRefine
import GaussianComparison.Cascade.FunctionalsB
import GaussianComparison.Cascade.TypeAllC
import GaussianComparison.Cascade.Helly

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

open GI

variable {k m r : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}

/-! ### The level averages -/

lemma dpsiStep_mono (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) (q : ℕ → KM k) :
    MonoT r (dpsiStep V μ f r q) ∧ ((1 : KM k) - dpsiStep V μ f r q r).PosSemidef := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have hOK := Hq_OK (r := r) hU f q
  have hob : ∀ (a : Fin 1) i, OB 1 fun x : Branch (Fin k → ℝ) r × Fin m => (Matrix.of fun (_ : Fin 1) i => V x.2 i) a i :=
    fun _ i => ⟨(measurable_of_finite (fun s : Fin m => V s i)).comp measurable_snd, fun x => abs_coord_le_of_unit hU x.2 i⟩
  have h := level_psd (r := r) (P := gK k) (π₀ := muM μ) (H := Hq V f q) (m := 1) (c := 1) hOK.hK expMom_gauss hπ
    (fun ω => hOK.int ω) (hOK.lfE_lip hπ) (f := fun x => Matrix.of fun _ i => V x.2 i) (C := 1)
    (fun a i => (hob a i).nice hOK) one_pos (Q := 1)
    (fun i j => by simp [Matrix.one_apply, eq_comm]) (fun ω => Eventually.of_forall fun s v => by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ v (V s)
      have h2 : ∑ i, V s i ^ 2 ≤ 1 := by have := hU s; simpa [dotProduct, pow_two] using this
      have h3 : ∑ i, ∑ j, v i * (1 : KM k) i j * v j = ∑ i, v i ^ 2 := by
        simp [Matrix.one_apply, pow_two]
      rw [h3]
      simp only [Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, one_mul]
      have := Finset.sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (v i)
      nlinarith)
    (dpsiStep V μ f r q) (fun l i j => by simp [dpsiStep])
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- A level average as a replica average on the tree. -/
lemma lev_tree {M : Type} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {P : ℕ → Measure M} (hP : ExpMom P) (hr : 1 ≤ r) (hπ : muM μ ≠ 0) {H : Branch M r → Fin m → ℝ} {K C₀ : ℝ} (hOK : HOK H K C₀)
    (w : ℕ → ℝ) (hw : ∀ l, |w l| ≤ 1) (g h : Fin m → ℝ) (hg : ∀ s, |g s| ≤ 1) (hh : ∀ s, |h s| ≤ 1) :
    repE (treeLaw P) (gibbsT (muM μ) H) 2 (fun _ c => w (meet (c 0).1 (c 1).1) * (g (c 0).2 * h (c 1).2)) =
      dl r * ∑ l ∈ range (r + 1), w l * lev P (muM μ) H l fun x y => g x.2 * h y.2 := by
  have hPp : ∀ l, IsProbabilityMeasure (P l) := hP.prob
  have hfin := recFin_of_lip hOK.hK hP hπ (fun ω => hOK.int ω) (Eventually.of_forall hOK.lip)
  have hG : OB 1 fun x : Branch M r × Fin m => g x.2 := ⟨(measurable_of_finite g).comp measurable_snd, fun x => hg _⟩
  have hHH : OB 1 fun x : Branch M r × Fin m => h x.2 := ⟨(measurable_of_finite h).comp measurable_snd, fun x => hh _⟩
  have h3 := lem_cascade_ii hr P hPp (muM μ) hπ H hOK.meas hfin (fun l x y => w l * (g x.2 * h y.2))
    (fun l => ((hG.pair hHH).const_mul (w l)).1) ⟨1 * (1 * 1), fun l x y => by
      rw [abs_mul]; exact mul_le_mul (hw l) ((hG.pair hHH).2 x y) (abs_nonneg _) zero_le_one⟩
  refine h3.trans ?_
  unfold pairB
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  exact hOK.lev_const_mul hP hπ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) (hG.pair hHH) (w l)

/-- The Lipschitz constant of the level averages. -/
def cD (k : ℕ) : ℝ := (k * k) * (12 * π)

lemma cD_nonneg (k : ℕ) : 0 ≤ cD k := by unfold cD; positivity

lemma dpsi_entry_lip (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) (hr : 1 ≤ r) {q q' : ℕ → KM k} (hq : MonoT r q)
    (hq' : MonoT r q') (i j : Fin k) :
    dl r * ∑ l ∈ range (r + 1), |dpsiStep V μ f r q l i j - dpsiStep V μ f r q' l i j| ≤
      12 * π * (dl r * ∑ l ∈ range (r + 1), nF (q l - q' l)) := by
  have hπ := muM_ne_zero hV.ne hV.pos
  set w : ℕ → ℝ := fun l => if 0 ≤ dpsiStep V μ f r q l i j - dpsiStep V μ f r q' l i j then 1 else -1
  have hw : ∀ l, |w l| ≤ 1 := fun l => by simp only [w]; split_ifs <;> simp
  have hc : ∀ (a : Fin k) (s : Fin m), |V s a| ≤ 1 := fun a s => abs_coord_le_of_unit hU s a
  have h1 := lem_functionals_b_explicit (f := f) hV hU hr (s := 2)
    (fun c => w (meet (c 0).1 (c 1).1) * (V (c 0).2 i * V (c 1).2 j)) (M := 1) (fun c => by
      rw [abs_mul, abs_mul]
      exact mul_le_one₀ (hw _) (by positivity) (mul_le_one₀ (hc _ _) (abs_nonneg _) (hc _ _))) hq hq'
  rw [lev_tree expMom_gauss hr hπ (Hq_OK hU f q) w hw (fun s => V s i) (fun s => V s j) (hc i) (hc j),
    lev_tree expMom_gauss hr hπ (Hq_OK hU f q') w hw (fun s => V s i) (fun s => V s j) (hc i) (hc j),
    ← mul_sub, ← Finset.sum_sub_distrib] at h1
  have e : ∀ l, |dpsiStep V μ f r q l i j - dpsiStep V μ f r q' l i j| =
      w l * dpsiStep V μ f r q l i j - w l * dpsiStep V μ f r q' l i j := fun l => by
    simp only [w]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  simp only [e]
  refine (le_abs_self _).trans (h1.trans (le_of_eq ?_))
  push_cast; ring

lemma dpsi_lip (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) (hr : 1 ≤ r) {q q' : ℕ → KM k} (hq : MonoT r q)
    (hq' : MonoT r q') :
    dl r * ∑ l ∈ range (r + 1), nF (dpsiStep V μ f r q l - dpsiStep V μ f r q' l) ≤
      cD k * (dl r * ∑ l ∈ range (r + 1), nF (q l - q' l)) := by
  have h1 : ∑ l ∈ range (r + 1), nF (dpsiStep V μ f r q l - dpsiStep V μ f r q' l) ≤
      ∑ i, ∑ j, ∑ l ∈ range (r + 1), |dpsiStep V μ f r q l i j - dpsiStep V μ f r q' l i j| := by
    refine (Finset.sum_le_sum fun l _ => nF_le_sumabs _).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; rfl
  refine (mul_le_mul_of_nonneg_left h1 (dl_pos r).le).trans ?_
  simp only [Finset.mul_sum]
  simp only [← Finset.mul_sum (s := range (r + 1))]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => dpsi_entry_lip hV hU f hr hq hq' i j).trans
    (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cD]
  ring

/-! ### The law of the interpolating field -/

/-- Linear images of standard Gaussian vectors with the same covariance have the same law. -/
lemma gaussV_map_cov {E E' F : Type} [Fintype E] [Fintype E'] [Fintype F] [DecidableEq E] [DecidableEq E'] [DecidableEq F]
    (T : Matrix F E ℝ) (T' : Matrix F E' ℝ) (hT : T * Tᵀ = T' * T'ᵀ) :
    (gaussV (E := E) 1).map (fun g => T *ᵥ g) = (gaussV (E := E') 1).map fun g => T' *ᵥ g := by
  have hcont : ∀ {G : Type} [Fintype G] (T : Matrix F G ℝ), Continuous (fun g : G → ℝ => T *ᵥ g) := fun T =>
    continuous_const.matrix_mulVec continuous_id
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply, integral_map (hcont T).measurable.aemeasurable (by fun_prop),
    integral_map (hcont T').measurable.aemeasurable (by fun_prop)]
  let w : F → ℝ := fun f => L (Pi.single f 1)
  have hL_eq : ∀ x : F → ℝ, L x = w ⬝ᵥ x := fun x => by
    have hx : x = ∑ f, x f • Pi.single f (1 : ℝ) := by
      ext f; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hLT : ∀ {G : Type} [Fintype G] (T : Matrix F G ℝ) (g : G → ℝ), L (T *ᵥ g) = ∑ e, (w ᵥ* T) e * g e := fun T g => by
    rw [hL_eq, dotProduct_mulVec]; rfl
  have hn : ∀ {G : Type} [Fintype G] (T : Matrix F G ℝ), ∑ e, (w ᵥ* T) e ^ 2 = w ⬝ᵥ ((T * Tᵀ) *ᵥ w) := fun T => by
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
    exact Finset.sum_congr rfl fun e _ => pow_two _
  simp_rw [hLT]
  have hcf1 := GaussianComparison.Static.integral_exp_lin_gaussV (E := E) 1 (w ᵥ* T)
  have hcf2 := GaussianComparison.Static.integral_exp_lin_gaussV (E := E') 1 (w ᵥ* T')
  simp only [NNReal.coe_one, one_mul] at hcf1 hcf2
  rw [hcf1, hcf2, hn, hn, hT]

/-- `q + θ(q' − q)`. -/
def lin (q q' : ℕ → KM k) (θ : ℝ) (l : ℕ) : KM k := (1 - θ) • q l + θ • q' l

lemma lin_mono {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    MonoT r (lin q q' θ) := by
  have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
  refine ⟨(hq.zero.smul h1).add (hq'.zero.smul hθ.1), fun l hl => ?_⟩
  have := ((hq.step l hl).smul h1).add ((hq'.step l hl).smul hθ.1)
  convert this using 1
  simp only [lin, smul_sub]; abel

lemma incr_lin (q q' : ℕ → KM k) (θ : ℝ) (l : ℕ) : incr (lin q q' θ) l = (1 - θ) • incr q l + θ • incr q' l := by
  rcases l with _ | l <;> simp only [incr, prevM, lin, smul_sub] <;> simp <;> abel

/-- The exponent as a function of the increments of the field. -/
def Hinc (V : Fin m → Fin k → ℝ) (f : Fin m → ℝ) (A : KM k) (u : Branch (Fin k → ℝ) r) (x : Fin m) : ℝ :=
  √2 * ((∑ l, u l) ⬝ᵥ V x) - V x ⬝ᵥ (A *ᵥ V x) + f x

/-- The two halves of the marks, with the coefficients of the interpolation. -/
def T2 (q q' : ℕ → KM k) (θ : ℝ) (l : ℕ) : Matrix (Fin k) (E2 k) ℝ :=
  Matrix.of fun a e => Sum.elim (fun b => √(1 - θ) * msq (incr q l) a b) (fun b => √θ * msq (incr q' l) a b) e

lemma T2_cov {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {l : ℕ} (hl : l ≤ r) :
    T2 q q' θ l * (T2 q q' θ l)ᵀ = msq (incr (lin q q' θ) l) * (msq (incr (lin q q' θ) l))ᵀ := by
  rw [msq_transpose, msq_mul_self (incr_psd (lin_mono hq hq' hθ) hl), incr_lin]
  have e1 := msq_mul_self (incr_psd hq hl)
  have e2 := msq_mul_self (incr_psd hq' hl)
  have t1 := msq_transpose (incr q l)
  have t2 := msq_transpose (incr q' l)
  have s1 := Real.mul_self_sqrt (show 0 ≤ 1 - θ by linarith [hθ.2])
  have s2 := Real.mul_self_sqrt hθ.1
  ext a b
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, ← e1, ← e2]
  simp only [T2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    smul_eq_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    have : msq (incr q l) b c = msq (incr q l) c b := congrFun (congrFun t1 c) b
    rw [← this]; linear_combination (msq (incr q l) a c * msq (incr q l) b c) * s1
  · refine Finset.sum_congr rfl fun c _ => ?_
    have : msq (incr q' l) b c = msq (incr q' l) c b := congrFun (congrFun t2 c) b
    rw [← this]; linear_combination (msq (incr q' l) a c * msq (incr q' l) b c) * s2

lemma HI_eq_Hinc (f : Fin m → ℝ) (q q' : ℕ → KM k) (θ : ℝ) (ω : Branch (E2 k → ℝ) r) (x : Fin m) :
    HI V f q q' θ ω x = Hinc V f (lin q q' θ r) (fun l => T2 q q' θ l *ᵥ ω l) x := by
  unfold HI Hinc
  congr 2
  rw [sum_dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs : ∀ (A : KM k) (hA : Aᵀ = A) (z : Fin k → ℝ), (A *ᵥ z) ⬝ᵥ V x = ∑ a, z a * (A *ᵥ V x) a := fun A hA z => by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]; rfl
  have e : T2 q q' θ l *ᵥ ω l = √(1 - θ) • (msq (incr q l) *ᵥ fun a => ω l (Sum.inl a)) +
      √θ • (msq (incr q' l) *ᵥ fun a => ω l (Sum.inr a)) := by
    funext a
    simp only [T2, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, add_dotProduct, smul_dotProduct, smul_dotProduct, hs _ (msq_transpose _), hs _ (msq_transpose _),
    Fintype.sum_sum_type]
  simp only [cfI, Sum.elim_inl, Sum.elim_inr, alf, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun b _ => by ring

lemma Hq_eq_Hinc (f : Fin m → ℝ) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) (x : Fin m) :
    Hq V f q ω x = Hinc V f (q r) (fun l => msq (incr q l) *ᵥ ω l) x := rfl

/-- Changing the marks, with a map that depends on the level. -/
lemma repE_map_marks' {M M' S : Type} [MeasurableSpace M] [MeasurableSpace M'] [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {P : ℕ → Measure M} {P' : ℕ → Measure M'}
    [∀ l, IsProbabilityMeasure (P l)] [∀ l, IsProbabilityMeasure (P' l)] {g : ℕ → M' → M} (hg : ∀ l, Measurable (g l))
    (hP : ∀ l, (P' l).map (g l) = P l) (π₀ : Measure S) [SFinite π₀] {H : Branch M r → S → ℝ}
    (hH : ∀ s, Measurable fun ω => H ω s) {s : ℕ} (φ : (Fin s → Leaf r × S) → ℝ) :
    repE (treeLaw P') (gibbsT π₀ fun ω x => H (fun i => g i (ω i)) x) s (fun _ => φ) =
      repE (treeLaw P) (gibbsT π₀ H) s fun _ => φ := by
  have : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => inferInstance
  have : ∀ u : List ℕ, IsProbabilityMeasure (P' u.length) := fun u => inferInstance
  have h1 : (markLaw P').map (fun x u => g u.length (x u)) = markLaw P := by
    unfold markLaw
    rw [Measure.infinitePi_map_pi _ fun u => hg _]
    simp_rw [hP]
  have : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  have : IsProbabilityMeasure (markLaw P') := by unfold markLaw; infer_instance
  have : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  have hgm : Measurable fun (x : List ℕ → M') u => g u.length (x u) :=
    measurable_pi_iff.2 fun u => (hg _).comp (measurable_pi_apply u)
  have h2 : (treeLaw P').map (Prod.map id fun (x : List ℕ → M') u => g u.length (x u)) = treeLaw P := by
    unfold treeLaw
    rw [← Measure.map_prod_map _ _ measurable_id hgm, h1, Measure.map_id]
  unfold repE
  rw [← h2, integral_map (measurable_id.prodMap hgm).aemeasurable (measurable_repE_inner π₀ hH φ).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : gibbsT (r := r) π₀ (fun ω x => H (fun i => g i (ω i)) x) x =
      gibbsT π₀ H (Prod.map id (fun (x : List ℕ → M') u => g u.length (x u)) x) := by
    unfold gibbsT
    congr 1; funext c
    simp only [Prod.map, br, id]
    congr 1; funext l
    show g l _ = g (anc c.1 l).length _
    rw [anc_length c.1 (show (l : ℕ) ≤ r by omega)]
  dsimp only
  rw [e]

/-- At `θ` the interpolating cascade has the law of the cascade of `q + θ(q' − q)`. -/
lemma lev_HI (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) (hr : 1 ≤ r) {q q' : ℕ → KM k} (hq : MonoT r q)
    (hq' : MonoT r q') {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {l : ℕ} (hl : l ≤ r) (i j : Fin k) :
    lev (P2 k) (muM μ) (HI (r := r) V f q q' θ) l (fun x y => V x.2 i * V y.2 j) =
      dpsiStep V μ f r (lin q q' θ) l i j := by
  have hπ := muM_ne_zero hV.ne hV.pos
  set w : ℕ → ℝ := fun l' => if l' = l then 1 else 0
  have hw : ∀ l, |w l| ≤ 1 := fun l => by simp only [w]; split_ifs <;> simp
  have hc : ∀ (a : Fin k) (s : Fin m), |V s a| ≤ 1 := fun a s => abs_coord_le_of_unit hU s a
  have h1 := lev_tree expMom_gauss hr hπ (HI_OK (r := r) hU f q q' hθ) w hw (fun s => V s i) (fun s => V s j) (hc i) (hc j)
  have h2 := lev_tree expMom_gauss hr hπ (Hq_OK (r := r) hU f (lin q q' θ)) w hw (fun s => V s i) (fun s => V s j) (hc i) (hc j)
  have hs : ∀ F : ℕ → ℝ, ∑ l' ∈ range (r + 1), w l' * F l' = F l := fun F => by
    simp only [w, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (range (r + 1)) l F, if_pos (Finset.mem_range.2 (by omega))]
  rw [hs] at h1 h2
  refine mul_left_cancel₀ (dl_pos r).ne' ?_
  refine h1.symm.trans (Eq.trans ?_ h2)
  -- the common law of the increments; irrelevant levels are set to `0`
  set G : ℕ → (E2 k → ℝ) → Fin k → ℝ := fun l z => if l ≤ r then T2 q q' θ l *ᵥ z else 0
  set G' : ℕ → (Fin k → ℝ) → Fin k → ℝ := fun l z => if l ≤ r then msq (incr (lin q q' θ) l) *ᵥ z else 0
  have hGm : ∀ l, Measurable (G l) := fun l => by
    simp only [G]; split_ifs
    · exact (continuous_const.matrix_mulVec continuous_id).measurable
    · exact measurable_const
  have hGm' : ∀ l, Measurable (G' l) := fun l => by
    simp only [G']; split_ifs
    · exact (continuous_const.matrix_mulVec continuous_id).measurable
    · exact measurable_const
  have hlaw : ∀ l, (gK k l).map (G' l) = (P2 k l).map (G l) := fun l => by
    simp only [G, G']; split_ifs with h
    · exact (gaussV_map_cov _ _ (T2_cov hq hq' hθ h)).symm
    · rw [Measure.map_const, Measure.map_const]; simp
  have hprob : ∀ l, IsProbabilityMeasure ((P2 k l).map (G l)) := fun l =>
    ⟨by rw [Measure.map_apply (hGm l) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hHm : ∀ x, Measurable fun u : Branch (Fin k → ℝ) r => Hinc V f (lin q q' θ r) u x := fun x => by
    unfold Hinc; fun_prop
  have a1 := repE_map_marks' (r := r) (P := fun l => (P2 k l).map (G l)) (P' := P2 k) hGm (fun l => rfl) (muM μ) hHm
    fun c : Fin 2 → Leaf r × Fin m => w (meet (c 0).1 (c 1).1) * (V (c 0).2 i * V (c 1).2 j)
  have a2 := repE_map_marks' (r := r) (P := fun l => (P2 k l).map (G l)) (P' := gK k) hGm' hlaw (muM μ) hHm
    fun c : Fin 2 → Leaf r × Fin m => w (meet (c 0).1 (c 1).1) * (V (c 0).2 i * V (c 1).2 j)
  have b1 : (fun (ω : Branch (E2 k → ℝ) r) x => Hinc V f (lin q q' θ r) (fun i => G i (ω i)) x) = HI V f q q' θ := by
    funext ω x; rw [HI_eq_Hinc]
    simp only [G, show ∀ i : Fin (r + 1), (i : ℕ) ≤ r from fun i => by omega, if_true]
  have b2 : (fun (ω : Branch (Fin k → ℝ) r) x => Hinc V f (lin q q' θ r) (fun i => G' i (ω i)) x) = Hq V f (lin q q' θ) := by
    funext ω x; rw [Hq_eq_Hinc]
    simp only [G', show ∀ i : Fin (r + 1), (i : ℕ) ≤ r from fun i => by omega, if_true]
  rw [b1] at a1; rw [b2] at a2
  exact a1.trans a2.symm

/-! ### The first-order expansion at fixed depth -/

/-- **First-order expansion, uniformly in the depth.** -/
theorem psi_expand (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) (hr : 1 ≤ r) {q q' : ℕ → KM k} (hq : MonoT r q)
    (hq' : MonoT r q') {B : ℝ} (hB : ∀ l ≤ r, nF (q' l - q l) ≤ B) :
    |psiStep V μ f r q' - psiStep V μ f r q - dl r * ∑ l ∈ range (r + 1), frob (q' l - q l) (dpsiStep V μ f r q l)| ≤
      cD k * B ^ 2 := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have hB0 : 0 ≤ B := (nF_nn _).trans (hB 0 (Nat.zero_le r))
  obtain ⟨c, hc, hF⟩ := exists_hasDerivAt_eq_slope (fun θ => casc (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ)))
    (fun θ => tlt (P2 k) (lfE (muM μ) (HI (r := r) V f q q' θ)) (av (muM μ) (HI V f q q' θ) (HDI V q q' θ)))
    zero_lt_one (casc_HI_contOn hV hU f q q') fun θ hθ => hasDerivAt_casc_HI hV hU f q q' hθ
  have hcI := Set.Ioo_subset_Icc_self hc
  rw [tlt_HDI hV hU f hq hq' hc, casc_HI_one hV hU f q q', casc_HI_zero hV hU f q q', sub_zero, div_one] at hF
  have hOK := HI_OK (r := r) hU f q q' hcI
  have hob : ∀ i, OB 1 fun x : Branch (E2 k → ℝ) r × Fin m => V x.2 i := fun i =>
    ⟨(measurable_of_finite (fun s : Fin m => V s i)).comp measurable_snd, fun x => abs_coord_le_of_unit hU x.2 i⟩
  have hlev : ∀ l ∈ range (r + 1), lev (P2 k) (muM μ) (HI (r := r) V f q q' c) l
      (fun x y => V x.2 ⬝ᵥ ((q' l - q l) *ᵥ V y.2)) = frob (q' l - q l) (dpsiStep V μ f r (lin q q' c) l) := fun l hl => by
    have hl' : l ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    set w : Fin k → Fin k → ℝ := fun i j => (q' l - q l) i j with hw
    have e : (fun x y : Branch (E2 k → ℝ) r × Fin m => V x.2 ⬝ᵥ ((q' l - q l) *ᵥ V y.2)) =
        fun x y => ∑ i, ∑ j, w i j * (V x.2 i * V y.2 j) := by
      funext x y
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e, hOK.lev_sum expMom_gauss hπ hl' univ fun i _ => PB.sum univ fun j _ => ((hob i).pair (hob j)).const_mul (w i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hOK.lev_sum expMom_gauss hπ hl' univ fun j _ => ((hob i).pair (hob j)).const_mul (w i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hOK.lev_const_mul expMom_gauss hπ hl' ((hob i).pair (hob j)), lev_HI hV hU f hr hq hq' hcI hl' i j]
  rw [Finset.sum_congr rfl hlev] at hF
  have e : psiStep V μ f r q' - psiStep V μ f r q - dl r * ∑ l ∈ range (r + 1), frob (q' l - q l) (dpsiStep V μ f r q l) =
      dl r * ∑ l ∈ range (r + 1), frob (q' l - q l) (dpsiStep V μ f r (lin q q' c) l - dpsiStep V μ f r q l) := by
    have h1 : psiStep V μ f r q' - psiStep V μ f r q =
        dl r * ∑ l ∈ range (r + 1), frob (q' l - q l) (dpsiStep V μ f r (lin q q' c) l) := by
      simp only [psiStep]; linarith
    rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [frob, Matrix.sub_apply, ← Finset.sum_sub_distrib, mul_sub]
  have hdl := (dl_pos r).le
  have h2 : dl r * ∑ l ∈ range (r + 1), nF (lin q q' c l - q l) ≤ B := by
    have h3 : ∀ l ∈ range (r + 1), nF (lin q q' c l - q l) ≤ B := fun l hl => by
      have : lin q q' c l - q l = c • (q' l - q l) := by simp only [lin, sub_smul, one_smul, smul_sub]; abel
      rw [this]
      have h4 : nF (c • (q' l - q l)) = c * nF (q' l - q l) := by
        unfold nF
        rw [show frob (c • (q' l - q l)) (c • (q' l - q l)) = c ^ 2 * frob (q' l - q l) (q' l - q l) by
          simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.1.le]
      rw [h4]
      have := hB l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
      have := nF_nn (q' l - q l)
      nlinarith [hc.1, hc.2]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3) hdl).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, dl]
    push_cast; field_simp
  rw [e, abs_mul, abs_of_nonneg hdl]
  calc dl r * |∑ l ∈ range (r + 1), frob (q' l - q l) (dpsiStep V μ f r (lin q q' c) l - dpsiStep V μ f r q l)|
      ≤ dl r * ∑ l ∈ range (r + 1), B * nF (dpsiStep V μ f r (lin q q' c) l - dpsiStep V μ f r q l) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl =>
          (abs_frob_le _ _).trans (mul_le_mul_of_nonneg_right (hB l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))
            (nF_nn _)))) hdl
    _ = B * (dl r * ∑ l ∈ range (r + 1), nF (dpsiStep V μ f r (lin q q' c) l - dpsiStep V μ f r q l)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ B * (cD k * B) := mul_le_mul_of_nonneg_left ((dpsi_lip hV hU f hr (lin_mono hq hq' hcI) hq).trans
        (mul_le_mul_of_nonneg_left h2 (cD_nonneg k))) hB0
    _ = _ := by ring

/-! ### The limit path -/

/-- The level averages are Lipschitz in the path across depths. -/
theorem dpsi_dist (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) {R R' : ℕ} {a b : ℕ → KM k} (ha : MonoT R a)
    (hb : MonoT R' b) :
    L1d (stp R (dpsiStep V μ f R a)) (stp R' (dpsiStep V μ f R' b)) ≤ cD k * L1d (stp R a) (stp R' b) := by
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = (R + 1) * (R' + 1) := ⟨(R + 1) * (R' + 1) - 1, by
    have : 1 ≤ (R + 1) * (R' + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega⟩
  have hN' : N + 1 = (R' + 1) * (R + 1) := by rw [hN]; ring
  rw [L1d_stp hN, L1d_stp hN]
  rcases Nat.eq_zero_or_pos N with h | hN1
  · -- both depths are `0`: refine once more
    subst h
    have h1 : R = 0 := by nlinarith
    have h2 : R' = 0 := by nlinarith
    subst h1; subst h2
    have h11 : 1 + 1 = (0 + 1) * 2 := rfl
    have h := dpsi_lip hV hU f le_rfl (ha.rfq one_le_two h11) (hb.rfq one_le_two h11)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h ⊢
    rw [dpsiStep_refine hV hU f a one_le_two h11 (Nat.zero_le 1), dpsiStep_refine hV hU f b one_le_two h11 (Nat.zero_le 1),
      dpsiStep_refine hV hU f a one_le_two h11 le_rfl, dpsiStep_refine hV hU f b one_le_two h11 le_rfl] at h
    simp only [rfq, Nat.zero_div, show 1 / 2 = 0 from rfl] at h ⊢
    simp only [dl] at h ⊢
    norm_num at h ⊢
    linarith
  · refine le_trans (le_of_eq ?_) (dpsi_lip hV hU f hN1 (ha.rfq (by omega) hN) (hb.rfq (by omega) hN'))
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [dpsiStep_refine hV hU f a (by omega) hN hl', dpsiStep_refine hV hU f b (by omega) hN' hl']
    rfl

/-! ### Distances of paths -/

lemma nF_tri (A B C : KM k) : nF (A - C) ≤ nF (A - B) + nF (B - C) := by
  have := nF_add' (A - B) (B - C)
  rwa [sub_add_sub_cancel] at this

lemma L1d_nn (q q' : ℝ → KM k) : 0 ≤ L1d q q' := intervalIntegral.integral_nonneg zero_le_one fun _ _ => nF_nn _

lemma WPath.L1d_tri {a b c : ℝ → KM k} {T₁ T₂ T₃ : ℝ} (ha : WPath a T₁) (hb : WPath b T₂) (hc : WPath c T₃) :
    L1d a c ≤ L1d a b + L1d b c := by
  unfold L1d
  rw [← intervalIntegral.integral_add (ha.nF_intg hb) (hb.nF_intg hc)]
  exact intervalIntegral.integral_mono_on zero_le_one (ha.nF_intg hc) ((ha.nF_intg hb).add (hb.nF_intg hc))
    fun s _ => nF_tri _ _ _

/-- The samples of a path converge to it in `L¹`, at rate `δ`. -/
lemma L1d_smp_self {q : ℝ → KM k} {T : ℝ} (hq : WPath q T) (R : ℕ) :
    L1d (stp R (smp R q)) q ≤ k * (T - trK (q 0)) * dl R := by
  unfold L1d
  have hG := (ii_floor (gR q T R) R).const_mul (k : ℝ)
  refine (integral_le_of_Ioo (fun s => nF_nonneg' _) hG fun s hs => ?_).trans_eq ?_
  · have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    obtain ⟨a1, a2, -⟩ := floor_cell (R := R) hs'
    have h1 := nF_le_tr (hq.mono _ (zt_mem a1) s hs' a2)
    have h2 := hq.cell R hs'
    rw [nF_sub_comm]
    simp only [stp, smp]
    rw [trK_sub] at h1
    rw [trK_sub] at h2
    simp only [stp, smp] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  · rw [intervalIntegral.integral_const_mul, integral_floor, hq.sum_gR]; ring

/-! ### Existence of `∂ψ_f(q)` -/

lemma stp_QP {a : ℕ → KM k} (ha : MonoT r a) : stp r a ∈ QP k := by
  have hW := WPath.stp ha
  refine ⟨hW.psd, hW.mono, fun s hs => ?_, trK (a r) * k, fun s hs => le_smul_one_of_entry (psd_symm (hW.psd s hs))
    fun i j => (abs_entry_le_trK (hW.psd s hs) i j).trans (hW.tr s hs)⟩
  · refine (continuousWithinAt_const (b := stp r a s)).congr_of_eventuallyEq ?_ rfl
    have h1 := (floor_cell (R := r) hs).2.2
    filter_upwards [Ico_mem_nhdsGE h1] with t ht
    have ht0 : 0 ≤ t * (r + 1) := mul_nonneg (hs.1.trans ht.1) (by positivity)
    have hr : (0 : ℝ) < r + 1 := by positivity
    simp only [stp]
    congr 1
    refine le_antisymm ?_ (Nat.floor_le_floor (by gcongr; exact ht.1))
    have h2 := ht.2
    simp only [zt, dl, ← div_eq_mul_inv] at h2
    rw [lt_div_iff₀ hr] at h2
    exact Nat.lt_succ_iff.1 ((Nat.floor_lt ht0).2 (by exact_mod_cast h2))

/-- `∂ψ_f(q)` exists, and the level averages on the samples converge to it at rate `δ`. -/
theorem exists_dpsi (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) {q : ℝ → KM k} (hq : q ∈ QP k) :
    ∃ D, IsDPsi V μ f q D := by
  obtain ⟨T, hT⟩ := QP.wpath hq
  set B : ℕ → ℝ → KM k := fun r => stp r (dpsiStep V μ f r (smp r q))
  have hm : ∀ r, MonoT r (dpsiStep V μ f r (smp r q)) := fun r => (dpsiStep_mono hV hU f _).1
  have hle : ∀ r, ∀ s ∈ Set.Ico (0 : ℝ) 1, ((1 : KM k) - B r s).PosSemidef := fun r s hs => by
    have h1 := (hm r).le_last (floor_cell (R := r) hs).1
    have h2 := (dpsiStep_mono (r := r) hV hU f (smp r q)).2
    have := h2.add h1
    convert this using 1
    simp only [B, stp]; abel
  have hW : ∀ r, WPath (B r) k := fun r => by
    have h := WPath.stp (hm r)
    refine ⟨h.psd, h.mono, fun s hs => ?_⟩
    have := trK_nonneg (hle r s hs)
    rw [trK_sub] at this
    have e : trK (1 : KM k) = k := by simp [trK, Matrix.one_apply_eq]
    linarith
  obtain ⟨φ, hφ, D, hD, hDW, hlim, hcl⟩ := helly_QP hW
  have hD1 : ∀ s ∈ Set.Ico (0 : ℝ) 1, ((1 : KM k) - D s).PosSemidef :=
    hcl {A | ((1 : KM k) - A).PosSemidef} (isClosed_psd.preimage (continuous_const.sub continuous_id))
      (Eventually.of_forall hle)
  refine ⟨D, ⟨hD, hD1⟩, ?_⟩
  set C := cD k * (k * (T - trK (q 0)))
  have hdist : ∀ r R, L1d (B r) (B R) ≤ C * (dl r + dl R) := fun r R => by
    refine (dpsi_dist hV hU f (hT.monoT r) (hT.monoT R)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hT.L1d_smp r R) (cD_nonneg k)).trans (le_of_eq ?_)
    ring
  have hb : ∀ r, L1d (B r) D ≤ C * dl r := fun r => by
    have h1 : ∀ j, L1d (B r) D ≤ C * (dl r + dl (φ j)) + L1d (B (φ j)) D := fun j =>
      ((hW r).L1d_tri (hW (φ j)) hDW).trans (add_le_add (hdist r (φ j)) le_rfl)
    have h2 : Tendsto (fun j => C * (dl r + dl (φ j)) + L1d (B (φ j)) D) atTop (𝓝 (C * (dl r + 0) + 0)) :=
      (((tendsto_const_nhds.add (dl_tendsto.comp hφ.tendsto_atTop)).const_mul C)).add hlim
    have := ge_of_tendsto' h2 h1
    simpa using this
  refine squeeze_zero (fun r => L1d_nn _ _) hb ?_
  simpa using dl_tendsto.const_mul C

lemma isDPsi_dpsiF (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) {q : ℝ → KM k} (hq : q ∈ QP k) :
    IsDPsi V μ f q (dpsiF V μ f q) := Classical.epsilon_spec (exists_dpsi hV hU f hq)

/-- For a step path, `∂ψ_f(q)` is the path of the level averages. -/
lemma isDPsi_stp (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) {q : ℕ → KM k} (hq : MonoT r q) :
    IsDPsi V μ f (stp r q) (stp r (dpsiStep V μ f r q)) := by
  have hm := dpsiStep_mono (r := r) hV hU f q
  refine ⟨⟨stp_QP hm.1, fun s hs => ?_⟩, ?_⟩
  · have := hm.2.add (hm.1.le_last (floor_cell (R := r) hs).1)
    convert this using 1
    simp only [stp]; abel
  · have hW := WPath.stp hq
    have hb : ∀ R, L1d (stp R (dpsiStep V μ f R (smp R (stp r q)))) (stp r (dpsiStep V μ f r q)) ≤
        cD k * (k * (trK (q r) - trK (stp r q 0)) * dl R) := fun R =>
      (dpsi_dist hV hU f (hW.monoT R) hq).trans (mul_le_mul_of_nonneg_left (L1d_smp_self hW R) (cD_nonneg k))
    refine squeeze_zero (fun r => L1d_nn _ _) hb ?_
    simpa using (dl_tendsto.const_mul (k * (trK (q r) - trK (stp r q 0)))).const_mul (cD k)

/-! ### The directional derivative -/

lemma mix_psd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : KM k} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (a • A + b • B).PosSemidef := (hA.smul ha).add (hB.smul hb)

lemma cw_mix (a b : ℝ) {q q' : ℝ → KM k} {S : Set ℝ} {s : ℝ} (h : ContinuousWithinAt q S s) (h' : ContinuousWithinAt q' S s) :
    ContinuousWithinAt (fun s => a • q s + b • q' s) S s := by
  have hc : Continuous fun p : KM k × KM k => a • p.1 + b • p.2 :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_const.mul ((continuous_apply_apply i j).comp continuous_fst)).add
        (continuous_const.mul ((continuous_apply_apply i j).comp continuous_snd))
  exact hc.continuousAt.comp_continuousWithinAt (f := fun s => (q s, q' s)) (h.prodMk h')

lemma QP_lin {q q' : ℝ → KM k} (hq : q ∈ QP k) (hq' : q' ∈ QP k) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    q + θ • (q' - q) ∈ QP k := by
  have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
  have e : q + θ • (q' - q) = fun s => (1 - θ) • q s + θ • q' s := by
    funext s; ext i j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [e]
  obtain ⟨a1, a2, a3, M, hM⟩ := hq
  obtain ⟨b1, b2, b3, M', hM'⟩ := hq'
  refine ⟨fun s hs => mix_psd h1 hθ.1 (a1 s hs) (b1 s hs), fun s hs t ht hst => ?_, fun s hs => ?_,
    (1 - θ) * M + θ * M', fun s hs => ?_⟩
  · have := mix_psd h1 hθ.1 (a2 s hs t ht hst) (b2 s hs t ht hst)
    have e2 : ((1 - θ) • q t + θ • q' t) - ((1 - θ) • q s + θ • q' s) = (1 - θ) • (q t - q s) + θ • (q' t - q' s) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    dsimp only
    rw [e2]; exact this
  · exact cw_mix (1 - θ) θ (a3 s hs) (b3 s hs)
  · have := mix_psd h1 hθ.1 (hM s hs) (hM' s hs)
    have e2 : ((1 - θ) * M + θ * M') • (1 : KM k) - ((1 - θ) • q s + θ • q' s) =
        (1 - θ) • (M • (1 : KM k) - q s) + θ • (M' • (1 : KM k) - q' s) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    dsimp only
    rw [e2]; exact this

lemma smp_lin (q q' : ℝ → KM k) (θ : ℝ) (l : ℕ) :
    smp r (q + θ • (q' - q)) l - smp r q l = θ • (smp r q' l - smp r q l) := by
  simp only [smp, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; abel

lemma nF_smul' {c : ℝ} (hc : 0 ≤ c) (A : KM k) : nF (c • A) = c * nF A := by
  unfold nF
  rw [show frob (c • A) (c • A) = c ^ 2 * frob A A by
    simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- The Riemann sums of the pairing converge. -/
lemma ip_tendsto {q q' D : ℝ → KM k} (hq : q ∈ QP k) (hq' : q' ∈ QP k) (hD : D ∈ QP k) {E : ℕ → ℕ → KM k}
    (hE : ∀ r, MonoT r (E r)) (hE1 : ∀ r, ((1 : KM k) - E r r).PosSemidef) (hlim : Tendsto (fun r => L1d (stp r (E r)) D) atTop (𝓝 0)) :
    Tendsto (fun r => dl r * ∑ l ∈ range (r + 1), frob (smp r q' l - smp r q l) (E r l)) atTop (𝓝 (ipP (q' - q) D)) := by
  obtain ⟨T, hT⟩ := QP.wpath hq
  obtain ⟨T', hT'⟩ := QP.wpath hq'
  obtain ⟨U, hU⟩ := QP.wpath hD
  have hWE : ∀ r, WPath (stp r (E r)) (trK (E r r)) := fun r => WPath.stp (hE r)
  have hS := fun r => WPath.stp (hT.monoT r)
  have hS' := fun r => WPath.stp (hT'.monoT r)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hT0 : 0 ≤ T := (trK_nonneg (hT.psd 0 ⟨le_rfl, one_pos⟩)).trans (hT.tr 0 ⟨le_rfl, one_pos⟩)
  have hT0' : 0 ≤ T' := (trK_nonneg (hT'.psd 0 ⟨le_rfl, one_pos⟩)).trans (hT'.tr 0 ⟨le_rfl, one_pos⟩)
  -- bounds
  have b1 : ∀ r, ∀ s ∈ Set.Ico (0 : ℝ) 1, nF (stp r (E r) s) ≤ k * k := fun r s hs => by
    refine (nF_le_tr ((hWE r).psd s hs)).trans (mul_le_mul_of_nonneg_left (((hWE r).tr s hs).trans ?_) hk)
    have := trK_nonneg (hE1 r)
    rw [trK_sub] at this
    have e : trK (1 : KM k) = k := by simp [trK, Matrix.one_apply_eq]
    linarith
  have b2 : ∀ s ∈ Set.Ico (0 : ℝ) 1, nF (q' s - q s) ≤ k * (T' + T) := fun s hs => by
    refine (nF_sub_le_tr (hT'.psd s hs) (hT.psd s hs)).trans (mul_le_mul_of_nonneg_left ?_ hk)
    exact add_le_add (hT'.tr s hs) (hT.tr s hs)
  have e : ∀ r, dl r * ∑ l ∈ range (r + 1), frob (smp r q' l - smp r q l) (E r l) =
      ∫ s in (0 : ℝ)..1, frob (stp r (smp r q') s - stp r (smp r q) s) (stp r (E r) s) := fun r => by
    rw [← integral_floor (fun l => frob (smp r q' l - smp r q l) (E r l)) r]; rfl
  have hb : ∀ r, |dl r * ∑ l ∈ range (r + 1), frob (smp r q' l - smp r q l) (E r l) - ipP (q' - q) D| ≤
      k * k * (L1d (stp r (smp r q')) q' + L1d (stp r (smp r q)) q) + k * (T' + T) * L1d (stp r (E r)) D := fun r => by
    have i1 := (((hS' r).nF_intg hT').add ((hS r).nF_intg hT)).const_mul ((k : ℝ) * k)
    have i2 := ((hWE r).nF_intg hU).const_mul ((k : ℝ) * (T' + T))
    have ia : IntervalIntegrable (fun s => frob (stp r (smp r q') s - stp r (smp r q) s) (stp r (E r) s)) volume 0 1 :=
      ii_floor (fun l => frob (smp r q' l - smp r q l) (E r l)) r
    have ib : IntervalIntegrable (fun s => frob ((q' - q) s) (D s)) volume 0 1 := by
      refine ((QP_frob_ii hq' hD).sub (QP_frob_ii hq hD)).congr fun s _ => ?_
      simp only [frob, Pi.sub_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib, sub_mul]
    rw [e, ipP, ← intervalIntegral.integral_sub ia ib]
    unfold L1d
    rw [← intervalIntegral.integral_add ((hS' r).nF_intg hT') ((hS r).nF_intg hT), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 i2]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine integral_le_of_Ioo (fun s => abs_nonneg _) (i1.add i2) fun s hs => ?_
    have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have e2 : frob (stp r (smp r q') s - stp r (smp r q) s) (stp r (E r) s) - frob ((q' - q) s) (D s) =
        frob ((stp r (smp r q') s - q' s) - (stp r (smp r q) s - q s)) (stp r (E r) s) +
          frob (q' s - q s) (stp r (E r) s - D s) := by
      simp only [frob, Pi.sub_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add ((abs_frob_le _ _).trans ?_) ((abs_frob_le _ _).trans
      (mul_le_mul_of_nonneg_right (b2 s hs') (nF_nn _))))
    rw [mul_comm]
    refine mul_le_mul (b1 r s hs') ?_ (nF_nn _) (by positivity)
    refine (nF_tri _ 0 _).trans ?_
    rw [sub_zero, nF_sub_comm 0, sub_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun r => norm_nonneg _) hb ?_
  have t1 : ∀ {q : ℝ → KM k} {T : ℝ}, WPath q T → Tendsto (fun r => L1d (stp r (smp r q)) q) atTop (𝓝 0) := fun {q T} h =>
    squeeze_zero (fun r => L1d_nn _ _) (fun r => L1d_smp_self h r) (by simpa using dl_tendsto.const_mul (k * (T - trK (q 0))))
  simpa using (((t1 hT').add (t1 hT)).const_mul ((k : ℝ) * k)).add (hlim.const_mul ((k : ℝ) * (T' + T)))

/-- **First-order expansion on `𝒬`**: `|ψ(q+θ(q'−q)) − ψ(q) − θ∫⟨q'−q, ∂ψ(q)⟩| ≤ Cθ²`. -/
theorem psiF_expand (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) {q q' : ℝ → KM k} (hq : q ∈ QP k) (hq' : q' ∈ QP k)
    {D : ℝ → KM k} (hD : IsDPsi V μ f q D) {B : ℝ} (hB : ∀ s ∈ Set.Ico (0 : ℝ) 1, nF (q' s - q s) ≤ B) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    |psiF V μ f (q + θ • (q' - q)) - psiF V μ f q - θ * ipP (q' - q) D| ≤ cD k * B ^ 2 * θ ^ 2 := by
  have hθq := QP_lin hq hq' hθ
  obtain ⟨T, hT⟩ := QP.wpath hq
  obtain ⟨T', hT'⟩ := QP.wpath hθq
  have h1 := (hT'.psi_tendsto hV hU f).1
  have h2 := (hT.psi_tendsto hV hU f).1
  have h3 := (ip_tendsto hq hq' hD.1.1 (E := fun r => dpsiStep V μ f r (smp r q)) (fun r => (dpsiStep_mono hV hU f _).1)
    (fun r => (dpsiStep_mono hV hU f _).2) hD.2).const_mul θ
  refine le_of_tendsto ((h1.sub h2).sub h3).abs ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hb : ∀ l ≤ r, nF (smp r (q + θ • (q' - q)) l - smp r q l) ≤ θ * B := fun l hl => by
    rw [smp_lin, nF_smul' hθ.1]
    exact mul_le_mul_of_nonneg_left (hB _ (zt_mem hl)) hθ.1
  have h := psi_expand hV hU f hr (hT.monoT r) (hT'.monoT r) hb
  have e : θ * (dl r * ∑ l ∈ range (r + 1), frob (smp r q' l - smp r q l) (dpsiStep V μ f r (smp r q) l)) =
      dl r * ∑ l ∈ range (r + 1), frob (smp r (q + θ • (q' - q)) l - smp r q l) (dpsiStep V μ f r (smp r q) l) := by
    simp only [smp_lin, Finset.mul_sum, frob, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact h.trans (le_of_eq (by ring))

/-- A first-order expansion with a quadratic error gives the one-sided derivative. -/
lemma hasDerivWithinAt_of_quad {F : ℝ → ℝ} {d C : ℝ} (h : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |F θ - F 0 - θ * d| ≤ C * θ ^ 2) :
    HasDerivWithinAt F d (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun θ : ℝ => θ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ)] with θ hθ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg θ), sub_zero, smul_eq_mul]
    exact h θ hθ
  · have h2 := (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two).mono (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
    simpa using h2

lemma nF_diff_bdd {q q' : ℝ → KM k} (hq : q ∈ QP k) (hq' : q' ∈ QP k) :
    ∃ B, ∀ s ∈ Set.Ico (0 : ℝ) 1, nF (q' s - q s) ≤ B := by
  obtain ⟨T, hT⟩ := QP.wpath hq
  obtain ⟨T', hT'⟩ := QP.wpath hq'
  exact ⟨k * (T' + T), fun s hs => (nF_sub_le_tr (hT'.psd s hs) (hT.psd s hs)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hT'.tr s hs) (hT.tr s hs)) (Nat.cast_nonneg _))⟩

/-- **`lem:functionals` (c)**: `d/dθ ψ_f(q + θ(q'−q))|_{θ=0⁺} = ∫₀¹⟨q'(s) − q(s), ∂ψ_f(q)(s)⟩ ds`, where
`∂ψ_f(q) ∈ 𝒬_{⪯I}` exists, and for a step path has the values `E⟨x¹(x²)ᵀ⟩_{q,f,l}`. -/
theorem lem_functionals_c (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ) :
    (∀ q ∈ QP k, IsDPsi V μ f q (dpsiF V μ f q)) ∧
    (∀ (r : ℕ) (q : ℕ → KM k), MonoT r q → IsDPsi V μ f (stp r q) (stp r (dpsiStep V μ f r q))) ∧
    ∀ q ∈ QP k, ∀ q' ∈ QP k, HasDerivWithinAt (fun θ : ℝ => psiF V μ f (q + θ • (q' - q)))
      (ipP (q' - q) (dpsiF V μ f q)) (Set.Ici 0) 0 := by
  refine ⟨fun q hq => isDPsi_dpsiF hV hU f hq, fun r q hq => isDPsi_stp hV hU f hq, fun q hq q' hq' => ?_⟩
  obtain ⟨B, hB⟩ := nF_diff_bdd hq hq'
  refine hasDerivWithinAt_of_quad (C := cD k * B ^ 2) fun θ hθ => ?_
  have := psiF_expand hV hU f hq hq' (isDPsi_dpsiF hV hU f hq) hB hθ
  simpa using this

end GaussianComparison.Cascade
