/-
Paper V, `app:contact`: **`lem:contactgg`** (contact points), proved.

Part (a) is in `ContactA.lean`. Part (b) follows from the gradient bound. For part (c), at a maximiser `x` of `Ψ_𝗌`, with
`y = n^{−3/16}`, `t = n^{3/8}y` and `c = n^{1/2}(x_m − 1)`,
`t⟨|Y_m − c|⟩ ≤ log 2 + max(log 𝒵(x+ye_m) − log 𝒵(x) − tc, log 𝒵(x−ye_m) − log 𝒵(x) + tc)` (`exp_sandwich`).
The means of the two increments are at most `½n^{7/8}y²` because `x` is a maximiser, and the fluctuations are `O(√n)`
(`logZT_dev`). So `E⟨|Y_m − c|⟩ = O(n^{5/16})`, and `TreeField.gg` gives the defects. No second derivative of the pressure
and no convexity are needed for (c).

Everything here is proved.
-/
import GaussianComparison.Cascade.ContactA
import GaussianComparison.Cascade.RootConc
import GaussianComparison.Cascade.TreeGG

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

/-! ### The exponential sandwich -/

/-- `t⟨|Y − c|⟩ ≤ log 2 + max(log Z₊ − log Z − tc, log Z₋ − log Z + tc)`, where `Z_± = ∫e^{A ± tY}`. -/
lemma exp_sandwich {C : Type*} [MeasurableSpace C] {ν : Measure C} (hν : ν ≠ 0) {A Y : C → ℝ} (hY : Measurable Y)
    {t : ℝ} (ht : 0 < t) (c : ℝ) (h0 : Integrable (fun x => exp (A x)) ν)
    (h1 : Integrable (fun x => exp (A x + t * Y x)) ν) (h2 : Integrable (fun x => exp (A x - t * Y x)) ν) :
    Integrable Y (ν.tilted A) ∧
    t * ∫ x, |Y x - c| ∂ν.tilted A ≤ log 2 +
      max (log (∫ x, exp (A x + t * Y x) ∂ν) - log (∫ x, exp (A x) ∂ν) - t * c)
        (log (∫ x, exp (A x - t * Y x) ∂ν) - log (∫ x, exp (A x) ∂ν) + t * c) := by
  have : NeZero ν := ⟨hν⟩
  have hp : IsProbabilityMeasure (ν.tilted A) := isProbabilityMeasure_tilted h0
  have hZ := integral_exp_pos h0
  have hZ1 := integral_exp_pos h1
  have hZ2 := integral_exp_pos h2
  set U1 := log (∫ x, exp (A x + t * Y x) ∂ν) - log (∫ x, exp (A x) ∂ν) - t * c
  set U2 := log (∫ x, exp (A x - t * Y x) ∂ν) - log (∫ x, exp (A x) ∂ν) + t * c
  have i1 : Integrable (fun x => exp (t * (Y x - c))) (ν.tilted A) := by
    rw [integrable_tilted_iff h0]
    refine (h1.mul_const (exp (-(t * c)))).congr (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, ← exp_add]; congr 1; ring
  have i2 : Integrable (fun x => exp (-(t * (Y x - c)))) (ν.tilted A) := by
    rw [integrable_tilted_iff h0]
    refine (h2.mul_const (exp (t * c))).congr (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, ← exp_add]; congr 1; ring
  have e1 : ∫ x, exp (t * (Y x - c)) ∂ν.tilted A = exp U1 := by
    rw [integral_exp_tilted]
    have : ∀ x, exp ((A + fun x => t * (Y x - c)) x) = exp (A x + t * Y x) * exp (-(t * c)) := fun x => by
      rw [← exp_add]; congr 1; simp only [Pi.add_apply]; ring
    simp only [this]
    rw [integral_mul_const]
    simp only [U1]
    rw [exp_sub, exp_sub, exp_log hZ1, exp_log hZ, exp_neg]; field_simp
  have e2 : ∫ x, exp (-(t * (Y x - c))) ∂ν.tilted A = exp U2 := by
    rw [integral_exp_tilted]
    have : ∀ x, exp ((A + fun x => -(t * (Y x - c))) x) = exp (A x - t * Y x) * exp (t * c) := fun x => by
      rw [← exp_add]; congr 1; simp only [Pi.add_apply]; ring
    simp only [this]
    rw [integral_mul_const]
    simp only [U2]
    rw [exp_add, exp_sub, exp_log hZ2, exp_log hZ]; field_simp
  set a := log (exp U1 + exp U2)
  have hea : exp a = exp U1 + exp U2 := exp_log (by positivity)
  have hpt : ∀ x, t * |Y x - c| ≤ a - 1 + exp (-a) * (exp (t * (Y x - c)) + exp (-(t * (Y x - c)))) := fun x => by
    have q1 : t * |Y x - c| - a + 1 ≤ exp (t * |Y x - c| - a) := by linarith [Real.add_one_le_exp (t * |Y x - c| - a)]
    have q2 : exp (t * |Y x - c|) ≤ exp (t * (Y x - c)) + exp (-(t * (Y x - c))) := by
      rcases abs_cases (Y x - c) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · linarith [exp_pos (-(t * (Y x - c)))]
      · rw [mul_neg]; linarith [exp_pos (t * (Y x - c))]
    have q3 : exp (t * |Y x - c| - a) = exp (-a) * exp (t * |Y x - c|) := by rw [← exp_add]; congr 1; ring
    rw [q3] at q1
    nlinarith [mul_le_mul_of_nonneg_left q2 (exp_pos (-a)).le]
  have hR : Integrable (fun x => a - 1 + exp (-a) * (exp (t * (Y x - c)) + exp (-(t * (Y x - c))))) (ν.tilted A) :=
    (integrable_const _).add ((i1.add i2).const_mul _)
  have hL : Integrable (fun x => t * |Y x - c|) (ν.tilted A) := by
    refine hR.mono' (((hY.sub_const c).abs).const_mul t).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact hpt x
  have hI : Integrable (fun x => |Y x - c|) (ν.tilted A) := by
    refine (hL.const_mul t⁻¹).congr (Eventually.of_forall fun x => ?_)
    field_simp
  refine ⟨?_, ?_⟩
  · have h3 : Integrable (fun x => Y x - c) (ν.tilted A) :=
      (integrable_norm_iff (hY.sub_const c).aestronglyMeasurable).1 hI
    refine (h3.add (integrable_const c)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  · rw [← integral_const_mul]
    refine (integral_mono hL hR hpt).trans ?_
    have i3 : Integrable (fun x => exp (t * (Y x - c)) + exp (-(t * (Y x - c)))) (ν.tilted A) := i1.add i2
    rw [integral_add (integrable_const _) (i3.const_mul _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_add i1 i2, e1, e2, ← hea, ← exp_add, neg_add_cancel, exp_zero]
    have h4 : a ≤ log 2 + max U1 U2 := by
      rw [← Real.log_exp (max U1 U2), ← Real.log_mul two_ne_zero (exp_pos _).ne']
      refine Real.log_le_log (by positivity) ?_
      have := exp_le_exp.2 (le_max_left U1 U2)
      have := exp_le_exp.2 (le_max_right U1 U2)
      linarith
    linarith

section Mean

variable {r : ℕ} {X M S I : Type} [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace S] [Countable I]
  {Q : Measure X} [IsProbabilityMeasure Q] {P : ℕ → Measure M} [hP : ∀ l, IsProbabilityMeasure (P l)]
  {π₀ : Measure S} [IsProbabilityMeasure π₀] {H H₀ Y : X → Branch M r → S → ℝ} {ins : M → (I → ℝ) → M}
  {c : X → ℕ → S → I → ℝ} {K : X → S → S → ℝ} {b : ℝ} {b0 : ℕ}

lemma repE_one_eq {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C] (R : Measure Ω) (G : Ω → Measure C)
    (hG : ∀ᵐ ω ∂R, SigmaFinite (G ω)) (f : Ω → C → ℝ) :
    repE R G 1 (fun ω y => f ω (y 0)) = ∫ ω, ∫ x, f ω x ∂G ω ∂R := by
  unfold repE
  refine integral_congr_ae ?_
  filter_upwards [hG] with ω hω
  have h := measurePreserving_funUnique (G ω) (Fin 1)
  exact h.integral_comp' (f := MeasurableEquiv.funUnique (Fin 1) C) (f ω)

/-- The mean deviation of the field, from a deviation around any constant. -/
lemma TreeField.dev (h : TreeField Q P π₀ H H₀ Y ins c K b b0) (hr : 1 ≤ r) (c' : ℝ) {D : TDis X M → ℝ}
    (hD : Integrable D (Q.prod (treeLaw P)))
    (hb : ∀ᵐ ω ∂(Q.prod (treeLaw P)), IsProbabilityMeasure (GT π₀ H ω) ∧
      Integrable (fun z : Leaf r × S => Y ω.1 (br ω.2.2 z.1) z.2) (GT π₀ H ω) ∧
      ∫ z, |Y ω.1 (br ω.2.2 z.1) z.2 - c'| ∂GT π₀ H ω ≤ D ω) :
    repE (Q.prod (treeLaw P)) (GT π₀ H) 1 (fun ω y => |Y ω.1 (br ω.2.2 (y 0).1) (y 0).2 -
        repE (Q.prod (treeLaw P)) (GT π₀ H) 1 fun ω y => Y ω.1 (br ω.2.2 (y 0).1) (y 0).2|) ≤
      2 * ∫ ω, D ω ∂(Q.prod (treeLaw P)) := by
  have := treeLaw_prob (P := P)
  have hae := mB_ae (Q := Q) (P := P) (π₀ := π₀) hr
  have hsf : ∀ᵐ ω ∂(Q.prod (treeLaw P)), SigmaFinite (GT π₀ H ω) := hb.mono fun ω hω => by have := hω.1; infer_instance
  have mY : Measurable fun q : TDis X M × (Fin 1 → Leaf r × S) => Y q.1.1 (br q.1.2.2 (q.2 0).1) (q.2 0).2 :=
    (measurable_exT h.hY).comp (f := fun q : TDis X M × (Fin 1 → Leaf r × S) => (q.1, q.2 0)) (by fun_prop)
  have m1 : ∀ F : TDis X M → (Fin 1 → Leaf r × S) → ℝ, Measurable (Function.uncurry F) →
      AEStronglyMeasurable (fun ω => ∫ y, F ω y ∂Measure.pi fun _ : Fin 1 => GT π₀ H ω) (Q.prod (treeLaw P)) := fun F hF => by
    refine (h.avg_meas hr one_ne_zero hF).aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω hω
    have : GT π₀ H ω = GB π₀ H ω := by unfold GB; rw [hω]; rfl
    rw [this]
  have one : ∀ (f : TDis X M → Leaf r × S → ℝ), ∀ᵐ ω ∂(Q.prod (treeLaw P)),
      ∫ y, f ω (y 0) ∂(Measure.pi fun _ : Fin 1 => GT π₀ H ω) = ∫ x, f ω x ∂GT π₀ H ω := fun f => by
    filter_upwards [hsf] with ω hω
    exact (measurePreserving_funUnique (GT π₀ H ω) (Fin 1)).integral_comp' (f := MeasurableEquiv.funUnique (Fin 1) _) (f ω)
  set y0 : TDis X M → Leaf r × S → ℝ := fun ω z => Y ω.1 (br ω.2.2 z.1) z.2
  set f : TDis X M → ℝ := fun ω => ∫ z, y0 ω z ∂GT π₀ H ω
  set g : TDis X M → ℝ := fun ω => ∫ z, |y0 ω z - c'| ∂GT π₀ H ω
  have mf : AEStronglyMeasurable f (Q.prod (treeLaw P)) := (m1 (fun ω y => y0 ω (y 0)) mY).congr (one y0)
  have mg : AEStronglyMeasurable g (Q.prod (treeLaw P)) :=
    (m1 (fun ω y => |y0 ω (y 0) - c'|) ((mY.sub_const c').abs)).congr (one fun ω z => |y0 ω z - c'|)
  have ig : Integrable g (Q.prod (treeLaw P)) := by
    refine hD.mono' mg (hb.mono fun ω hω => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]; exact hω.2.2
  have hfg : ∀ᵐ ω ∂(Q.prod (treeLaw P)), |f ω - c'| ≤ g ω := hb.mono fun ω hω => by
    have := hω.1
    have e : f ω - c' = ∫ z, (y0 ω z - c') ∂GT π₀ H ω := by
      rw [integral_sub hω.2.1 (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e]; exact abs_integral_le_integral_abs
  have ifc : Integrable (fun ω => f ω - c') (Q.prod (treeLaw P)) :=
    ig.mono' (mf.sub aestronglyMeasurable_const) (hfg.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hω)
  set μ0 := ∫ ω, f ω ∂(Q.prod (treeLaw P))
  have hμ : |μ0 - c'| ≤ ∫ ω, g ω ∂(Q.prod (treeLaw P)) := by
    have iff' : Integrable f (Q.prod (treeLaw P)) := by
      refine (ifc.add (integrable_const c')).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, sub_add_cancel]
    have e : μ0 - c' = ∫ ω, (f ω - c') ∂(Q.prod (treeLaw P)) := by
      rw [integral_sub iff' (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae ifc.abs ig hfg)
  have hgD : ∫ ω, g ω ∂(Q.prod (treeLaw P)) ≤ ∫ ω, D ω ∂(Q.prod (treeLaw P)) :=
    integral_mono_ae ig hD (hb.mono fun ω hω => hω.2.2)
  rw [repE_one_eq _ _ hsf y0, repE_one_eq _ _ hsf fun ω z => |y0 ω z - _|]
  show ∫ ω, ∫ z, |y0 ω z - μ0| ∂GT π₀ H ω ∂(Q.prod (treeLaw P)) ≤ _
  calc _ ≤ ∫ ω, (g ω + |μ0 - c'|) ∂(Q.prod (treeLaw P)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => integral_nonneg fun _ => abs_nonneg _)
          (ig.add (integrable_const _)) (hb.mono fun ω hω => ?_)
        have := hω.1
        have i1 : Integrable (fun z => y0 ω z - c') (GT π₀ H ω) := hω.2.1.sub (integrable_const _)
        have i2 : Integrable (fun z => |y0 ω z - c'| + |μ0 - c'|) (GT π₀ H ω) := i1.abs.add (integrable_const _)
        have e : ∫ z, (|y0 ω z - c'| + |μ0 - c'|) ∂GT π₀ H ω = g ω + |μ0 - c'| := by
          rw [integral_add i1.abs (integrable_const _), integral_const, probReal_univ, one_smul]
        dsimp only
        rw [← e]
        refine integral_mono (hω.2.1.sub (integrable_const _)).abs i2 fun z => ?_
        have := abs_sub_le (y0 ω z) c' μ0
        rwa [abs_sub_comm c' μ0] at this
    _ = (∫ ω, g ω ∂(Q.prod (treeLaw P))) + |μ0 - c'| := by
        rw [integral_add ig (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ _ := by linarith

end Mean

/-! ### The perturbation field as a `TreeField` -/

section Pert

variable {n p k r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Gaussian coordinates in a set can be resampled. -/
lemma mp_swap {J : Type} (A : J → Prop) [DecidablePred A] :
    MeasurePreserving (fun (q : (J → ℝ) × (J → ℝ)) j => if A j then q.2 j else q.1 j)
      ((Measure.infinitePi fun _ : J => ProbabilityTheory.gaussianReal 0 1).prod
        (Measure.infinitePi fun _ : J => ProbabilityTheory.gaussianReal 0 1))
      (Measure.infinitePi fun _ : J => ProbabilityTheory.gaussianReal 0 1) := by
  have h1 := infinitePi_zip (fun _ : J => ProbabilityTheory.gaussianReal 0 1) fun _ : J => ProbabilityTheory.gaussianReal 0 1
  have hf : ∀ j, Measurable fun q : ℝ × ℝ => if A j then q.2 else q.1 := fun j => by
    split_ifs <;> fun_prop
  have h2 : MeasurePreserving (fun (z : J → ℝ × ℝ) j => if A j then (z j).2 else (z j).1)
      (Measure.infinitePi fun _ : J => (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
      (Measure.infinitePi fun _ : J => ProbabilityTheory.gaussianReal 0 1) := by
    refine ⟨measurable_pi_iff.2 fun j => (hf j).comp (measurable_pi_apply j), ?_⟩
    have := Measure.infinitePi_map_pi
      (μ := fun _ : J => (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
      (f := fun j (q : ℝ × ℝ) => if A j then q.2 else q.1) hf
    rw [this]
    congr 1; funext j
    by_cases hj : A j
    · simp only [hj, if_true]; exact measurePreserving_snd.map_eq
    · simp only [hj, if_false]; exact measurePreserving_fst.map_eq
  exact h2.comp h1

open Classical in
/-- The projection to the outer set. -/
def prj (SR : Set (Mat p k)) (R0 R : Mat p k) : Mat p k := if R ∈ SR then R else R0

lemma prj_mem {SR : Set (Mat p k)} {R0 : Mat p k} (h0 : R0 ∈ SR) (R : Mat p k) : prj SR R0 R ∈ SR := by
  unfold prj; split_ifs with h
  · exact h
  · exact h0

lemma prj_of {SR : Set (Mat p k)} {R0 R : Mat p k} (h : R ∈ SR) : prj SR R0 R = R := if_pos h

lemma measurable_prj {SR : Set (Mat p k)} (hS : IsCompact SR) (R0 : Mat p k) : Measurable (prj SR R0) :=
  Measurable.ite hS.isClosed.measurableSet measurable_id measurable_const

variable (S : Sys n p k) (QR : KM k) (κ : PertK k ι) (s : State k)

/-- The perturbed exponent, projected to the outer set. -/
def HpK (SR : Set (Mat p k)) (R0 : Mat p k) (x : ι → ℝ) (_ : Unit) (ω : Branch (PMark n p k κ) r) (R : Mat p k) : ℝ :=
  S.Hx QR κ s x ω (prj SR R0 R)

/-- The field, projected to the outer set. -/
def YpK (SR : Set (Mat p k)) (R0 : Mat p k) (m : ι) (_ : Unit) (ω : Branch (PMark n p k κ) r) (R : Mat p k) : ℝ :=
  Yk QR κ m ω (prj SR R0 R)

/-- Resampling of the tensors of the kernel `m`. -/
def insK (m : ι) (z : PMark n p k κ) (ξ : TK p κ → ℝ) : PMark n p k κ := (z.1, fun τ => if τ.1 = m then ξ τ else z.2 τ)

/-- The coefficients of the field. -/
def cK' (r : ℕ) (SR : Set (Mat p k)) (R0 : Mat p k) (m : ι) (_ : Unit) (l : ℕ) (R : Mat p k) (τ : TK p κ) : ℝ :=
  if τ.1 = m then √(Jinc r (κ.b0 m) l) * wK QR κ τ (prj SR R0 R) else 0

variable {S QR κ s}

lemma Jinc_nonneg (r b l : ℕ) : 0 ≤ Jinc r b l := by
  have := dl_pos r
  unfold Jinc
  rw [sub_nonneg]
  split_ifs
  · positivity
  · exact pow_le_pow_left₀ (by positivity) (by nlinarith) b

lemma Yk_eq (m : ι) (ω : Branch (PMark n p k κ) r) (R : Mat p k) :
    Yk QR κ m ω R = ∑ l : Fin (r + 1), ∑ τ : TK p κ,
      (if τ.1 = m then √(Jinc r (κ.b0 m) l) * wK QR κ τ R else 0) * (ω l).2 τ := by
  unfold Yk
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single m (fun m' _ hm' => by simp [hm']) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [if_true, wK]; ring

lemma Hx_update (x : ι → ℝ) (m : ι) (v : ℝ) (ω : Branch (PMark n p k κ) r) (R : Mat p k) :
    S.Hx QR κ s (Function.update x m v) ω R = S.Hx QR κ s x ω R + (n : ℝ) ^ (3 / 8 : ℝ) * (v - x m) * Yk QR κ m ω R := by
  have e : ∑ m', Function.update x m v m' * Yk QR κ m' ω R = ∑ m', x m' * Yk QR κ m' ω R + (v - x m) * Yk QR κ m ω R := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single m]
    · simp; ring
    · intro m' _ hm'; simp [Function.update_of_ne hm']
    · simp
  simp only [Sys.Hx, e]; ring

lemma measurable_Yk (m : ι) : Measurable (Function.uncurry (Yk (n := n) (p := p) (r := r) QR κ m)) := by
  have e : Function.uncurry (Yk (n := n) (p := p) (r := r) QR κ m) = fun q : Branch (PMark n p k κ) r × Mat p k =>
      ∑ l : Fin (r + 1), ∑ τ : TK p κ, (if τ.1 = m then √(Jinc r (κ.b0 m) l) * wK QR κ τ q.2 else 0) * (q.1 l).2 τ :=
    funext fun q => Yk_eq m q.1 q.2
  rw [e]
  refine Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun τ _ => ?_
  have h1 : Measurable fun q : Branch (PMark n p k κ) r × Mat p k =>
      (if τ.1 = m then √(Jinc r (κ.b0 m) l) * wK QR κ τ q.2 else 0) := by
    by_cases hτ : τ.1 = m
    · simp only [if_pos hτ]
      exact ((measurable_wK QR κ τ).comp measurable_snd).const_mul (√(Jinc r (κ.b0 m) l))
    · simpa only [if_neg hτ] using measurable_const
  have h2 : Measurable fun q : Branch (PMark n p k κ) r × Mat p k => (q.1 l).2 τ :=
    (measurable_pi_apply τ).comp (measurable_snd.comp ((measurable_pi_apply l).comp measurable_fst))
  exact h1.mul h2

variable {QL : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (hκ : ∀ m, 0 < dvQ QR (κ.v m)) (hs : IsState r s)
  {R0 : Mat p k} (hR0 : R0 ∈ SR)
include h hκ hs hR0

lemma Hp_OK (x : ι → ℝ) : ∃ K C, HOK (r := r) (HpK S QR κ s SR R0 x ()) K C := by
  obtain ⟨K, C, hK⟩ := h.HwnOK (r := r) (grK κ) (wK QR κ) (continuous_wK QR κ) (measurable_wK QR κ) hs.1
    fun l m => sgK x m * √(incD (dU n S.lam r κ fun m => x m ^ 2) l m)
  have e : HpK S QR κ s SR R0 x () = fun (ω : Branch (PMark n p k κ) r) R => S.Hwn (grK κ) (wK QR κ) SR s
      (fun l m => sgK x m * √(incD (dU n S.lam r κ fun m => x m ^ 2) l m)) ω (prj SR R0 R) := by
    funext ω R
    simp only [HpK, Sys.Hwn, prj_mem hR0 R, if_true, Hx_eq h.hn h.hlam QR κ s x]
  refine ⟨K, C, hK.hK, ?_, fun R => ?_, fun R => ?_⟩
  · rw [e]
    exact hK.meas.comp (measurable_fst.prodMk ((measurable_prj h.outer.cpt R0).comp measurable_snd))
  · rw [e]; exact hK.lip _
  · rw [e]; exact hK.bd0 _

lemma Hp_casc (x : ι → ℝ) : casc (r := r) (pLaw n p k κ) (lfE S.π₀ (HpK S QR κ s SR R0 x ())) = n * S.Pn r QR κ s x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have e : lfE S.π₀ (HpK (r := r) S QR κ s SR R0 x ()) = lfE S.π₀ (S.Hx QR κ s x) :=
    lfE_congr (h.outer.ae_mem.mono fun R hR ω => by simp only [HpK, prj_of hR])
  rw [e, Sys.Pn]; field_simp

lemma treeField_P (hr : 1 ≤ r) (x : ι → ℝ) (m : ι) :
    TreeField (r := r) (Measure.dirac ()) (pLaw n p k κ) S.π₀ (HpK S QR κ s SR R0 x)
      (HpK S QR κ s SR R0 (Function.update x m 0)) (YpK QR κ SR R0 m) (insK κ m) (cK' QR κ r SR R0 m)
      (fun _ R R' => Kv QR (κ.v m) (prj SR R0 R) (prj SR R0 R') ^ κ.a0 m) ((n : ℝ) ^ (3 / 8 : ℝ) * x m) (κ.b0 m) where
  insP l := by
    have h1 := mp_swap (J := TK p κ) fun τ => τ.1 = m
    have eg : (Measure.infinitePi fun _ : TK p κ => ProbabilityTheory.gaussianReal 0 1) = gaussV (E := TK p κ) 1 :=
      Measure.infinitePi_eq_pi _
    rw [eg] at h1 ⊢
    exact ((MeasurePreserving.id (gam n p k)).prod h1).comp
      (measurePreserving_prodAssoc (gam n p k) (gaussV (E := TK p κ) 1) (gaussV (E := TK p κ) 1))
  hH := by
    obtain ⟨K, C, hK⟩ := Hp_OK (r := r) h hκ hs hR0 x
    exact hK.meas.comp measurable_snd
  hH₀ := by
    obtain ⟨K, C, hK⟩ := Hp_OK (r := r) h hκ hs hR0 (Function.update x m 0)
    exact hK.meas.comp measurable_snd
  hY := (measurable_Yk m).comp (f := fun q : Unit × Branch (PMark n p k κ) r × Mat p k => (q.2.1, prj SR R0 q.2.2))
    (measurable_snd.fst.prodMk ((measurable_prj h.outer.cpt R0).comp measurable_snd.snd))
  split _ ω ξ R := by
    have e1 := Hx_update (S := S) (QR := QR) (s := s) x m 0 (fun l => insK κ m (ω l) (ξ l)) (prj SR R0 R)
    have e2 : S.Hx QR κ s (Function.update x m 0) (fun l => insK κ m (ω l) (ξ l)) (prj SR R0 R) =
        S.Hx QR κ s (Function.update x m 0) ω (prj SR R0 R) := by
      simp only [Sys.Hx, insK]
      congr 2
      refine Finset.sum_congr rfl fun m' _ => ?_
      by_cases hm : m' = m
      · subst hm; simp
      · congr 1
        rw [Yk_eq, Yk_eq]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτ : τ.1 = m'
        · have : ¬ τ.1 = m := fun h => hm (hτ.symm.trans h)
          simp only [this, if_false]
        · simp only [hτ, if_false, zero_mul]
    simp only [HpK, YpK]
    rw [← e2, e1]; ring
  Yeq _ ω ξ R := by
    simp only [YpK, Yk_eq, tsum_fintype, insK, cK']
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> simp
  cm l τ := by
    unfold cK'
    split_ifs
    · exact ((measurable_wK QR κ τ).comp ((measurable_prj h.outer.cpt R0).comp measurable_snd)).const_mul _
    · exact measurable_const
  supp _ l R := Set.toFinite _
  cov _ l hl R R' := by
    rw [tsum_fintype, ← Kw_wK QR κ h.hp m (hκ m), Kw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : τ.1 = m
    · have hτ' : grK κ τ = m := hτ
      simp only [cK', if_pos hτ, if_pos hτ']
      linear_combination (wK QR κ τ (prj SR R0 R) * wK QR κ τ (prj SR R0 R')) * Real.mul_self_sqrt (Jinc_nonneg r (κ.b0 m) l)
    · have hτ' : ¬ grK κ τ = m := hτ
      simp only [cK', if_neg hτ, if_neg hτ', mul_zero]
  diag _ R := by rw [Kv_self h.hp (hκ m) (h.outer.shell _ (prj_mem hR0 R)), one_pow]
  Km := by
    have hv : ∀ i, Measurable fun R : Mat p k => (R *ᵥ κ.v m) i := fun i => by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_fun_sum _ fun a _ => ?_
      have h1 : Measurable fun R : Mat p k => R i a := (measurable_pi_apply a).comp (measurable_pi_apply i)
      exact h1.mul_const _
    have hpr := measurable_prj h.outer.cpt R0
    unfold Kv
    simp only [dotProduct]
    refine ((Finset.measurable_fun_sum _ fun i _ => ?_).div_const _).pow_const _
    exact ((hv i).comp (hpr.comp measurable_snd.fst)).mul ((hv i).comp (hpr.comp measurable_snd.snd))
  int := by
    have := h.prob
    have hP : ExpMom (pLaw n p k κ) := expMom_wLaw (T := TK p κ)
    have hPp := hP.prob
    have := treeLaw_prob (P := pLaw n p k κ)
    obtain ⟨K, C, hK⟩ := Hp_OK (r := r) h hκ hs hR0 (Function.update x m 0)
    have hfin := recFin_of_lip hK.hK hP h.outer.nz (fun ω => hK.int ω) (Eventually.of_forall hK.lip)
    have h1 := (treeMeas_good_ae hr (pLaw n p k κ) S.π₀ h.outer.nz hK.meas hfin).2
    exact (measurePreserving_snd (μ := Measure.dirac ()) (ν := treeLaw (pLaw n p k κ))).quasiMeasurePreserving.ae
      (h1.mono fun y hy => hy.1)

/-! ### The Lipschitz constant in the root mark -/

/-- A root mark, from one Gaussian vector. -/
def rootφ (n p k : ℕ) (κ : PertK k ι) (z : Noise n p k ⊕ TK p κ → ℝ) : PMark n p k κ := (fun e => z (Sum.inl e), fun τ => z (Sum.inr τ))

omit h hκ hs hR0 in
lemma Yk_root (m : ι) (ω : Branch (PMark n p k κ) r) (a b : PMark n p k κ) (R : Mat p k) :
    Yk QR κ m (Function.update ω 0 a) R - Yk QR κ m (Function.update ω 0 b) R =
      √(Jinc r (κ.b0 m) 0) * ∑ τ : TK p κ, (if τ.1 = m then wK QR κ τ R else 0) * (a.2 τ - b.2 τ) := by
  rw [Yk_eq, Yk_eq, ← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
  · simp only [Function.update_self, Fin.val_zero, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> ring
  · intro l _ hl; simp [Function.update_of_ne hl]
  · simp

omit hs hR0 in
lemma Hx_root_lip (hs : IsState r s) {cL : ℝ} (hcL : trace QL ≤ cL) (ha : trace (s.2.1 0) ≤ cL) (hb : trace (s.2.2 0) ≤ trace QR)
    {R : Mat p k} (hR : R ∈ SR) {x : ι → ℝ} {B : ℝ} (hx : ∀ m, |x m| ≤ B) (ω : Branch (PMark n p k κ) r)
    (z z' : Noise n p k ⊕ TK p κ → ℝ) :
    |S.Hx QR κ s x (Function.update ω 0 (rootφ n p k κ z)) R - S.Hx QR κ s x (Function.update ω 0 (rootφ n p k κ z')) R| ≤
      √(n : ℝ) * (3 * S.lam * √(cL * trace QR) + Fintype.card ι * B) * √(∑ e, (z e - z' e) ^ 2) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.hn
  have hl := h.hlam
  set D := √(∑ e, (z e - z' e) ^ 2) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hs1 : ∑ e, (z e - z' e) ^ 2 = ∑ e, (z (Sum.inl e) - z' (Sum.inl e)) ^ 2 + ∑ τ, (z (Sum.inr τ) - z' (Sum.inr τ)) ^ 2 :=
    Fintype.sum_sum_type _
  have p1 : 0 ≤ ∑ e, (z (Sum.inl e) - z' (Sum.inl e)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 ≤ ∑ τ, (z (Sum.inr τ) - z' (Sum.inr τ)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have d1 : √(∑ e, (z (Sum.inl e) - z' (Sum.inl e)) ^ 2) ≤ D := Real.sqrt_le_sqrt (by linarith)
  have d2 : √(∑ τ, (z (Sum.inr τ) - z' (Sum.inr τ)) ^ 2) ≤ D := Real.sqrt_le_sqrt (by linarith)
  have eu : ∀ z : Noise n p k ⊕ TK p κ → ℝ, (fun l => (Function.update ω 0 (rootφ n p k κ z) l).1) =
      Function.update (fun l => (ω l).1) 0 (fun e => z (Sum.inl e)) := fun z => by
    funext l
    by_cases hl : l = 0
    · subst hl; simp [rootφ]
    · simp [Function.update_of_ne hl]
  -- the unperturbed exponent
  have a1 := (h.H_root_lip hs hcL ha hb hR (fun l => (ω l).1) (fun e => z (Sum.inl e)) fun e => z' (Sum.inl e)).trans
    (mul_le_mul_of_nonneg_left d1 (by positivity))
  rw [Real.sqrt_mul (Nat.cast_nonneg n)] at a1
  -- the fields
  have a2 : ∀ m, |Yk QR κ m (Function.update ω 0 (rootφ n p k κ z)) R - Yk QR κ m (Function.update ω 0 (rootφ n p k κ z')) R| ≤ D := fun m => by
    rw [Yk_root, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have j1 : √(Jinc r (κ.b0 m) 0) ≤ 1 := by
      refine Real.sqrt_le_one.2 ?_
      have hd := dl_pos r
      have hd1 : dl r ≤ 1 := by unfold dl; exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
      simp only [Jinc, if_true, sub_zero, Nat.cast_zero, zero_add, one_mul]
      exact pow_le_one₀ hd.le hd1
    have j2 : ∑ τ : TK p κ, (if τ.1 = m then wK QR κ τ R else 0) ^ 2 = 1 := by
      have := Kw_one h κ hκ R hR m
      rw [← this, Kw]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases hτ : τ.1 = m
      · have hτ' : grK κ τ = m := hτ
        rw [if_pos hτ, if_pos hτ', pow_two]
      · have hτ' : ¬ grK κ τ = m := hτ
        rw [if_neg hτ, if_neg hτ']; ring
    have j3 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun τ : TK p κ => if τ.1 = m then wK QR κ τ R else 0)
      fun τ => (rootφ n p k κ z).2 τ - (rootφ n p k κ z').2 τ
    rw [j2, one_mul] at j3
    refine (mul_le_of_le_one_left (abs_nonneg _) j1).trans ((Real.abs_le_sqrt j3).trans d2)
  have hnp : (n : ℝ) ^ (3 / 8 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have a3 : |∑ m, x m * (Yk QR κ m (Function.update ω 0 (rootφ n p k κ z)) R -
      Yk QR κ m (Function.update ω 0 (rootφ n p k κ z')) R)| ≤ Fintype.card ι * (B * D) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans (le_of_eq (by
      rw [Finset.sum_const, card_univ, nsmul_eq_mul])))
    rw [abs_mul]
    exact mul_le_mul (hx m) (a2 m) (abs_nonneg _) ((abs_nonneg _).trans (hx m))
  have e3 : S.Hx QR κ s x (Function.update ω 0 (rootφ n p k κ z)) R - S.Hx QR κ s x (Function.update ω 0 (rootφ n p k κ z')) R =
      (S.H s (Function.update (fun l => (ω l).1) 0 (fun e => z (Sum.inl e))) R -
        S.H s (Function.update (fun l => (ω l).1) 0 (fun e => z' (Sum.inl e))) R) +
      (n : ℝ) ^ (3 / 8 : ℝ) * ∑ m, x m * (Yk QR κ m (Function.update ω 0 (rootφ n p k κ z)) R -
        Yk QR κ m (Function.update ω 0 (rootφ n p k κ z')) R) := by
    simp only [Sys.Hx, eu, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ))]
  have a4 := mul_le_mul hnp a3 (abs_nonneg _) (Real.sqrt_nonneg _)
  refine (add_le_add a1 a4).trans (le_of_eq (by ring))

/-! ### The fluctuations of the field -/

omit hκ hs hR0 h in
lemma repE_unit {M C : Type} [MeasurableSpace M] [MeasurableSpace C] (R : Measure ((List ℕ → ℝ) × (List ℕ → M)))
    [IsProbabilityMeasure R] (G : (List ℕ → ℝ) × (List ℕ → M) → Measure C) {s : ℕ}
    (F : (List ℕ → ℝ) × (List ℕ → M) → (Fin s → C) → ℝ) :
    repE ((Measure.dirac ()).prod R) (fun ω => G ω.2) s (fun ω => F ω.2) = repE R G s F := by
  unfold repE
  have h1 : MeasurePreserving (MeasurableEquiv.punitProd (α := (List ℕ → ℝ) × (List ℕ → M)))
      ((Measure.dirac ()).prod R) R := measurePreserving_snd
  exact h1.integral_comp' fun ω => ∫ x, F ω x ∂(Measure.pi fun _ : Fin s => G ω)

/-- The free energy of the projected system, centred, in absolute value. -/
def dvP (S : Sys n p k) (QR : KM k) (κ : PertK k ι) (s : State k) (r : ℕ) (SR : Set (Mat p k)) (R0 : Mat p k) (x : ι → ℝ)
    (ω : (List ℕ → ℝ) × (List ℕ → PMark n p k κ)) : ℝ :=
  |logZT S.π₀ (HpK (r := r) S QR κ s SR R0 x ()) ω - n * S.Pn r QR κ s x|

/-- The mean deviation of the field `Y_m`, from the increments of the pressure. -/
lemma Y_dev (hr : 1 ≤ r) (x : ι → ℝ) (m : ι) {y c' M K : ℝ} (hy : 0 < y)
    (hdev : ∀ v ∈ ({x m, x m + y, x m - y} : Set ℝ),
      Integrable (dvP S QR κ s r SR R0 (Function.update x m v)) (treeLaw (pLaw n p k κ)) ∧
      ∫ ω, dvP S QR κ s r SR R0 (Function.update x m v) ω ∂treeLaw (pLaw n p k κ) ≤ K)
    (h1 : n * S.Pn r QR κ s (Function.update x m (x m + y)) - n * S.Pn r QR κ s x - (n : ℝ) ^ (3 / 8 : ℝ) * y * c' ≤ M)
    (h2 : n * S.Pn r QR κ s (Function.update x m (x m - y)) - n * S.Pn r QR κ s x + (n : ℝ) ^ (3 / 8 : ℝ) * y * c' ≤ M) :
    repE ((Measure.dirac ()).prod (treeLaw (pLaw n p k κ))) (GT S.π₀ (HpK (r := r) S QR κ s SR R0 x)) 1
      (fun ω z => |YpK QR κ SR R0 m ω.1 (br ω.2.2 (z 0).1) (z 0).2 -
        repE ((Measure.dirac ()).prod (treeLaw (pLaw n p k κ))) (GT S.π₀ (HpK (r := r) S QR κ s SR R0 x)) 1
          fun ω z => YpK QR κ SR R0 m ω.1 (br ω.2.2 (z 0).1) (z 0).2|) ≤
      2 * (((n : ℝ) ^ (3 / 8 : ℝ) * y)⁻¹ * (log 2 + M + 4 * K)) := by
  have := h.prob
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hP : ExpMom (pLaw n p k κ) := expMom_wLaw (T := TK p κ)
  have hPp := hP.prob
  have := treeLaw_prob (P := pLaw n p k κ)
  have hF := treeField_P (r := r) h hκ hs hR0 hr x m
  set t := (n : ℝ) ^ (3 / 8 : ℝ) * y with ht_def
  have ht : 0 < t := by positivity
  set R := treeLaw (pLaw n p k κ)
  obtain ⟨i0, j0⟩ := hdev (x m) (by simp)
  obtain ⟨i1, j1⟩ := hdev (x m + y) (by simp)
  obtain ⟨i2, j2⟩ := hdev (x m - y) (by simp)
  rw [Function.update_eq_self] at i0 j0
  set f0 := dvP S QR κ s r SR R0 x
  set f1 := dvP S QR κ s r SR R0 (Function.update x m (x m + y))
  set f2 := dvP S QR κ s r SR R0 (Function.update x m (x m - y))
  have mpS : MeasurePreserving (Prod.snd : Unit × _ → _) ((Measure.dirac ()).prod R) R := measurePreserving_snd
  have iD0 : Integrable (fun ω => t⁻¹ * (log 2 + M + f1 ω + f2 ω + 2 * f0 ω)) R :=
    ((((integrable_const _).add i1).add i2).add (i0.const_mul 2)).const_mul _
  have key := hF.dev hr c' (D := fun ω => t⁻¹ * (log 2 + M + f1 ω.2 + f2 ω.2 + 2 * f0 ω.2))
    (mpS.integrable_comp_of_integrable iD0) (by
      have good : ∀ x' : ι → ℝ, ∀ᵐ ω ∂((Measure.dirac ()).prod R),
          Integrable (fun c : Leaf r × Mat p k => exp (HpK S QR κ s SR R0 x' () (br ω.2.2 c.1) c.2)) (treeMeas r ω.2.1 S.π₀) ∧
          0 < ∫ c : Leaf r × Mat p k, exp (HpK S QR κ s SR R0 x' () (br ω.2.2 c.1) c.2) ∂treeMeas r ω.2.1 S.π₀ := fun x' => by
        obtain ⟨K, C, hK⟩ := Hp_OK (r := r) h hκ hs hR0 x'
        have hfin := recFin_of_lip hK.hK hP h.outer.nz (fun ω => hK.int ω) (Eventually.of_forall hK.lip)
        have h1 := (treeMeas_good_ae hr (pLaw n p k κ) S.π₀ h.outer.nz hK.meas hfin).2
        have h3 : ∀ᵐ ω ∂R, Integrable (fun c : Leaf r × Mat p k => exp (HpK S QR κ s SR R0 x' () (br ω.2 c.1) c.2)) (treeMeas r ω.1 S.π₀) ∧
          0 < ∫ c : Leaf r × Mat p k, exp (HpK S QR κ s SR R0 x' () (br ω.2 c.1) c.2) ∂treeMeas r ω.1 S.π₀ :=
          h1.mono fun y hy => ⟨hy.1, hy.2.1⟩
        exact mpS.quasiMeasurePreserving.ae h3
      filter_upwards [good x, good (Function.update x m (x m + y)), good (Function.update x m (x m - y))] with ω g0 g1 g2
      set ν := treeMeas r ω.2.1 S.π₀
      have hν : ν ≠ 0 := fun h0 => by
        have := g0.2; rw [h0, integral_zero_measure] at this; exact lt_irrefl _ this
      have hYm : Measurable fun c : Leaf r × Mat p k => YpK QR κ SR R0 m ω.1 (br ω.2.2 c.1) c.2 :=
        (measurable_exT hF.hY).comp (f := fun c : Leaf r × Mat p k => (ω, c)) (by fun_prop)
      have ep : ∀ c : Leaf r × Mat p k, HpK S QR κ s SR R0 (Function.update x m (x m + y)) () (br ω.2.2 c.1) c.2 =
          HpK S QR κ s SR R0 x () (br ω.2.2 c.1) c.2 + t * YpK QR κ SR R0 m ω.1 (br ω.2.2 c.1) c.2 := fun c => by
        simp only [HpK, YpK, Hx_update]; rw [ht_def]; ring
      have em : ∀ c : Leaf r × Mat p k, HpK S QR κ s SR R0 (Function.update x m (x m - y)) () (br ω.2.2 c.1) c.2 =
          HpK S QR κ s SR R0 x () (br ω.2.2 c.1) c.2 - t * YpK QR κ SR R0 m ω.1 (br ω.2.2 c.1) c.2 := fun c => by
        simp only [HpK, YpK, Hx_update]; rw [ht_def]; ring
      simp only [ep] at g1
      simp only [em] at g2
      obtain ⟨s1, s2⟩ := exp_sandwich hν hYm ht c' g0.1 g1.1 g2.1
      refine ⟨gibbsT_prob_of_good (H := HpK S QR κ s SR R0 x ()) g0.1 g0.2, s1, ?_⟩
      show _ ≤ t⁻¹ * _
      rw [← div_eq_inv_mul, le_div_iff₀ ht, mul_comm]
      refine s2.trans ?_
      have a0 : |log (∫ c, exp (HpK S QR κ s SR R0 x () (br ω.2.2 c.1) c.2) ∂ν) - n * S.Pn r QR κ s x| = f0 ω.2 := rfl
      have a1 : |log (∫ c, exp (HpK S QR κ s SR R0 x () (br ω.2.2 c.1) c.2 + t * YpK QR κ SR R0 m ω.1 (br ω.2.2 c.1) c.2) ∂ν) -
          n * S.Pn r QR κ s (Function.update x m (x m + y))| = f1 ω.2 := by simp only [← ep]; rfl
      have a2 : |log (∫ c, exp (HpK S QR κ s SR R0 x () (br ω.2.2 c.1) c.2 - t * YpK QR κ SR R0 m ω.1 (br ω.2.2 c.1) c.2) ∂ν) -
          n * S.Pn r QR κ s (Function.update x m (x m - y))| = f2 ω.2 := by simp only [← em]; rfl
      have b0 := abs_le.1 a0.le
      have b1 := abs_le.1 a1.le
      have b2 := abs_le.1 a2.le
      have p1 : 0 ≤ f1 ω.2 := abs_nonneg _
      have p2 : 0 ≤ f2 ω.2 := abs_nonneg _
      have p0 : 0 ≤ f0 ω.2 := abs_nonneg _
      have : max (log (∫ c, exp (HpK S QR κ s SR R0 x () (br ω.2.2 c.1) c.2 + t * YpK QR κ SR R0 m ω.1 (br ω.2.2 c.1) c.2) ∂ν) -
          log (∫ c, exp (HpK S QR κ s SR R0 x () (br ω.2.2 c.1) c.2) ∂ν) - t * c')
          (log (∫ c, exp (HpK S QR κ s SR R0 x () (br ω.2.2 c.1) c.2 - t * YpK QR κ SR R0 m ω.1 (br ω.2.2 c.1) c.2) ∂ν) -
            log (∫ c, exp (HpK S QR κ s SR R0 x () (br ω.2.2 c.1) c.2) ∂ν) + t * c') ≤ M + f1 ω.2 + f2 ω.2 + 2 * f0 ω.2 := by
        refine max_le ?_ ?_
        · linarith [b0.1, b0.2, b1.1, b1.2]
        · linarith [b0.1, b0.2, b2.1, b2.2]
      linarith)
  refine key.trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
  have e1 : ∫ ω, t⁻¹ * (log 2 + M + f1 ω.2 + f2 ω.2 + 2 * f0 ω.2) ∂((Measure.dirac ()).prod R) =
      ∫ ω, t⁻¹ * (log 2 + M + f1 ω + f2 ω + 2 * f0 ω) ∂R := by
    have hq : MeasurePreserving (MeasurableEquiv.punitProd (α := (List ℕ → ℝ) × (List ℕ → PMark n p k κ)))
      ((Measure.dirac ()).prod R) R := measurePreserving_snd
    exact hq.integral_comp' fun ω => t⁻¹ * (log 2 + M + f1 ω + f2 ω + 2 * f0 ω)
  have i3 : Integrable (fun ω => log 2 + M + f1 ω) R := (integrable_const _).add i1
  have i4 : Integrable (fun ω => log 2 + M + f1 ω + f2 ω) R := i3.add i2
  rw [e1, integral_const_mul, integral_add i4 (i0.const_mul 2), integral_add i3 i2, integral_add (integrable_const _) i1,
    integral_const, probReal_univ, one_smul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 ht.le)

/-! ### The defects of the projected system -/

/-- Under the Gibbs measure the configurations lie in the outer set. -/
lemma gDef_proj (x : ι → ℝ) (m : ι) {s' : ℕ} {φ : (Fin s' → Leaf r × Mat p k) → ℝ} :
    gDef (treeLaw (pLaw n p k κ)) (gibbsT S.π₀ (S.Hx QR κ s x)) s' (fun _ => φ) (fun _ => kerM QR κ m) =
      gDef ((Measure.dirac ()).prod (treeLaw (pLaw n p k κ))) (GT S.π₀ (HpK (r := r) S QR κ s SR R0 x)) s' (fun _ => φ)
        (κT (fun _ R R' => Kv QR (κ.v m) (prj SR R0 R) (prj SR R0 R') ^ κ.a0 m) (κ.b0 m)) := by
  have := h.prob
  have hP : ExpMom (pLaw n p k κ) := expMom_wLaw (T := TK p κ)
  have hPp := hP.prob
  have := treeLaw_prob (P := pLaw n p k κ)
  have hsnd : ∀ e, ∀ᵐ c : Leaf r × Mat p k ∂treeMeas r e S.π₀, c.2 ∈ SR := fun e =>
    Measure.quasiMeasurePreserving_snd.ae h.outer.ae_mem
  have hG : ∀ ω, gibbsT S.π₀ (S.Hx (r := r) QR κ s x) ω = gibbsT S.π₀ (HpK S QR κ s SR R0 x ()) ω := fun ω =>
    tilted_congr ((hsnd ω.1).mono fun c hc => by simp only [HpK, prj_of hc])
  have hmem : ∀ ω (t : ℕ), ∀ᵐ y ∂(Measure.pi fun _ : Fin t => gibbsT S.π₀ (HpK (r := r) S QR κ s SR R0 x ()) ω), ∀ i, (y i).2 ∈ SR :=
    fun ω t => by
      have h1 : ∀ᵐ c ∂gibbsT S.π₀ (HpK (r := r) S QR κ s SR R0 x ()) ω, c.2 ∈ SR :=
        (tilted_absolutelyContinuous _ _).ae_le (hsnd ω.1)
      have hf : IsFiniteMeasure (gibbsT S.π₀ (HpK (r := r) S QR κ s SR R0 x ()) ω) := by unfold gibbsT; infer_instance
      refine ae_all_iff.2 fun i => ?_
      exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin t => gibbsT S.π₀ (HpK (r := r) S QR κ s SR R0 x ()) ω) i).ae h1
  have tr : ∀ {t : ℕ} {F : (Fin t → Leaf r × Mat p k) → ℝ}
      {F' : TDis Unit (PMark n p k κ) → (Fin t → Leaf r × Mat p k) → ℝ},
      (∀ ω y, (∀ i, (y i).2 ∈ SR) → F y = F' ω y) →
      repE (treeLaw (pLaw n p k κ)) (gibbsT S.π₀ (S.Hx QR κ s x)) t (fun _ => F) =
        repE ((Measure.dirac ()).prod (treeLaw (pLaw n p k κ))) (GT S.π₀ (HpK (r := r) S QR κ s SR R0 x)) t F' := fun {t F F'} hF => by
    rw [← repE_unit (treeLaw (pLaw n p k κ)) (gibbsT S.π₀ (S.Hx QR κ s x)) fun _ => F]
    unfold repE
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [hG ω.2]
    exact integral_congr_ae ((hmem ω.2 t).mono fun y hy => hF ω y hy)
  have ek : ∀ (ω : TDis Unit (PMark n p k κ)) (a b : Leaf r × Mat p k), a.2 ∈ SR → b.2 ∈ SR → kerM QR κ m a b =
      κT (fun _ R R' => Kv QR (κ.v m) (prj SR R0 R) (prj SR R0 R') ^ κ.a0 m) (κ.b0 m) ω a b := fun ω a b ha hb => by
    simp only [kerM, κT, prj_of ha, prj_of hb]
  unfold gDef
  rw [tr (F := fun y => φ (fun i => y i.castSucc) * kerM QR κ m (y 0) (y (Fin.last s')))
      (F' := fun ω y => φ (fun i => y i.castSucc) * κT _ _ ω (y 0) (y (Fin.last s'))) fun ω y hy => by rw [ek ω _ _ (hy _) (hy _)],
    tr (F := φ) (F' := fun _ => φ) fun ω y hy => rfl,
    tr (F := fun y => kerM QR κ m (y 0) (y 1)) (F' := fun ω y => κT _ _ ω (y 0) (y 1)) fun ω y hy => ek ω _ _ (hy _) (hy _)]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact tr (F := fun y => φ (fun i => y i.castSucc) * kerM QR κ m (y 0) (y i.castSucc))
      (F' := fun ω y => φ (fun i => y i.castSucc) * κT _ _ ω (y 0) (y i.castSucc)) fun ω y hy => by rw [ek ω _ _ (hy _) (hy _)]

end Pert

/-! ### The lemma -/

section Final

variable {k r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma SEps.state {QL QR : KM k} {ε : ℝ} (hε : 0 ≤ ε) {s : State k} (hs : SEps r QL QR ε s) : IsState r s := by
  have one : (1 : KM k).PosSemidef := Matrix.PosSemidef.one
  refine ⟨hs.t, ⟨?_, fun l hl => ?_⟩, hs.b⟩
  · have := hs.a0.add (one.smul hε); simpa using this
  · have := (hs.ainc l hl).add (one.smul (mul_nonneg hε (dl_pos r).le)); simpa using this

lemma SEps.tr {n p : ℕ} {S : Sys n p k} {SR : Set (Mat p k)} {QL QR : KM k} {ε : ℝ} (h : S.Good QL QR SR)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {s : State k} (hs : SEps r QL QR ε s) :
    trace (s.2.1 0) ≤ trace QL + 2 * k ∧ trace (s.2.2 0) ≤ trace QR := by
  have hst := hs.state hε.1.le
  have h1 := (hst.2.1.le_last (Nat.zero_le r)).trace_nonneg
  have h2 := hs.ar.trace_nonneg
  have h3 := (hst.2.2.le_last (Nat.zero_le r)).trace_nonneg
  have h4 := h.trQR
  rw [trace_sub] at h1 h2 h3
  rw [trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h2
  rw [hs.br, trace_smul, smul_eq_mul] at h3
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have := hε.2
  have h5 := hs.t
  exact ⟨by nlinarith, by nlinarith [h5.1, h5.2]⟩

/-- Powers of `n` in terms of `q = n^{1/16}`. -/
lemma pow16 {n : ℕ} (hn : 65536 ≤ n) : ∃ q : ℝ, 2 ≤ q ∧ (n : ℝ) = q ^ 16 ∧ (n : ℝ) ^ (3 / 8 : ℝ) = q ^ 6 ∧ √(n : ℝ) = q ^ 8 ∧
    (n : ℝ) ^ (-(1 / 16) : ℝ) = q⁻¹ ∧ (n : ℝ) ^ (-(1 / 4) : ℝ) = (q ^ 4)⁻¹ ∧ (n : ℝ) ^ (-(1 / 8) : ℝ) = (q ^ 2)⁻¹ := by
  have hn' : (65536 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ n := by linarith
  have hp : ∀ (j : ℕ), ((n : ℝ) ^ (1 / 16 : ℝ)) ^ j = (n : ℝ) ^ ((j : ℝ) / 16) := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; congr 1; ring
  refine ⟨(n : ℝ) ^ (1 / 16 : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 : (2 : ℝ) = (65536 : ℝ) ^ (1 / 16 : ℝ) := by
      rw [show (65536 : ℝ) = 2 ^ (16 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2]; exact Real.rpow_le_rpow (by norm_num) hn' (by norm_num)
  · rw [hp]; norm_num
  · rw [hp]; norm_num
  · rw [hp, Real.sqrt_eq_rpow]; norm_num
  · rw [← Real.rpow_neg h0]
  · rw [hp, ← Real.rpow_neg h0]; norm_num
  · rw [hp, ← Real.rpow_neg h0]; norm_num

/-- `Ψ_𝗌` attains its maximum. -/
lemma Psn_max {n p : ℕ} {S : Sys n p k} {SR : Set (Mat p k)} {QL QR : KM k} (h : S.Good QL QR SR) (κ : PertK k ι)
    (hκ : ∀ m, 0 < dvQ QR (κ.v m)) (hr : 1 ≤ r) (hn : 65536 ≤ n) {s : State k} (hs : IsState r s) :
    ∃ x, IsMaxOn (S.Psn r QR κ s) Set.univ x := by
  obtain ⟨q, hq, -, -, -, -, q4, q8⟩ := pow16 hn
  have hq0 : 0 < q := by linarith
  have hd : Differentiable ℝ (S.Pn r QR κ s) := fun x => (Pn_hasFDerivAt h κ hκ hr hs x).differentiableAt
  have hc : Continuous (S.Psn r QR κ s) := by
    unfold Sys.Psn
    exact hd.continuous.sub (by fun_prop)
  set M : ℝ := (Fintype.card ι : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ι → ℝ) (2 * (M + 2))).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hc.continuousOn
  refine ⟨x, fun y _ => ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : ι → ℝ) (2 * (M + 2))
  · exact hx hy
  have h1 : (1 : ι → ℝ) ∈ Metric.closedBall (0 : ι → ℝ) (2 * (M + 2)) := by
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by simp; linarith
  have hx1 : S.Psn r QR κ s 1 ≤ S.Psn r QR κ s x := hx h1
  refine le_trans ?_ hx1
  rw [mem_closedBall_zero_iff, not_le] at hy
  obtain ⟨m, hm⟩ : ∃ m, 2 * (M + 2) < |y m| := by
    by_contra hcon
    push Not at hcon
    exact absurd ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hcon i) (not_le.2 hy)
  have c1 := (Pn_cost h κ hκ hr hs y).2
  have c2 := (Pn_cost h κ hκ hr hs 1).1
  simp only [Set.mem_setOf_eq, Sys.Psn, Pi.one_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, sub_zero]
  rw [q4] at c1
  rw [q8]
  have hb : (q ^ 4)⁻¹ ≤ (q ^ 2)⁻¹ * (1 / 4) := by
    have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    rw [this, mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hS : 0 ≤ ∑ m, y m ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : ∑ m, (y m ^ 2 / 4 - (y m - 1) ^ 2) ≤ 0 := by
    have hb1 : ∀ i, y i ^ 2 / 4 - (y i - 1) ^ 2 ≤ 1 := fun i => by nlinarith [sq_nonneg (y i - 1), sq_nonneg (3 * y i - 4)]
    have hm2 : y m ^ 2 / 4 - (y m - 1) ^ 2 ≤ 1 - (M + 2) ^ 2 := by
      have h4 : (2 * (M + 2)) ^ 2 < y m ^ 2 := by rw [← sq_abs (y m)]; exact pow_lt_pow_left₀ hm (by positivity) two_ne_zero
      nlinarith [sq_nonneg (y m - 2)]
    rw [← Finset.add_sum_erase _ _ (mem_univ m)]
    have h5 : ∑ i ∈ univ.erase m, (y i ^ 2 / 4 - (y i - 1) ^ 2) ≤ M := by
      refine (Finset.sum_le_sum fun i _ => hb1 i).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (univ.erase m).card ≤ Fintype.card ι := Finset.card_le_card (Finset.erase_subset m univ)
      exact Nat.cast_le.2 this
    nlinarith
  have key2 : ∑ m, (y m ^ 2 / 4 - (y m - 1) ^ 2) = 1 / 4 * ∑ m, y m ^ 2 - ∑ m, (y m - 1) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [key2] at key
  have h6 := mul_le_mul_of_nonneg_right hb hS
  have h7 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (q ^ 2)⁻¹)
  nlinarith

/-- At a maximiser of `Ψ_𝗌`, `x ∈ [½, 2]^{M'}`. -/
lemma Psn_box {n p : ℕ} {S : Sys n p k} {SR : Set (Mat p k)} {QL QR : KM k} (h : S.Good QL QR SR) (κ : PertK k ι)
    (hκ : ∀ m, 0 < dvQ QR (κ.v m)) (hr : 1 ≤ r) (hn : 65536 ≤ n) {s : State k} (hs : IsState r s) {x : ι → ℝ}
    (hx : IsMaxOn (S.Psn r QR κ s) Set.univ x) (m : ι) : x m ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  obtain ⟨q, hq, -, -, -, -, q4, q8⟩ := pow16 hn
  have hq0 : 0 < q := by linarith
  have hd := Pn_hasFDerivAt h κ hκ hr hs x
  have hl : HasDerivAt (fun v : ℝ => x + v • Pi.single m (1 : ℝ)) (Pi.single m (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single m (1 : ℝ) : ι → ℝ)).const_add x
  have hd' : HasFDerivAt (S.Pn r QR κ s) (fderiv ℝ (S.Pn r QR κ s) x) (x + (0 : ℝ) • Pi.single m (1 : ℝ)) := by
    rw [zero_smul, add_zero]; exact hd.differentiableAt.hasFDerivAt
  have h1 := hd'.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun v : ℝ => 1 / 2 * (n : ℝ) ^ (-(1 / 8) : ℝ) * ∑ i, ((x + v • (Pi.single m (1 : ℝ) : ι → ℝ)) i - 1) ^ 2)
      (1 / 2 * (n : ℝ) ^ (-(1 / 8) : ℝ) * ∑ i, 2 * (x i - 1) * (Pi.single m (1 : ℝ) : ι → ℝ) i) 0 := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => ?_)
    have h3 : HasDerivAt (fun v : ℝ => (x + v • (Pi.single m (1 : ℝ) : ι → ℝ)) i - 1) ((Pi.single m (1 : ℝ) : ι → ℝ) i) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single m (1 : ℝ) : ι → ℝ) i)).const_add (x i) |>.sub_const 1
      simpa using this
    have := h3.fun_pow 2
    simpa using this
  have h3 := h1.sub h2
  have hmax : IsLocalMax (fun v : ℝ => S.Psn r QR κ s (x + v • Pi.single m (1 : ℝ))) 0 :=
    Eventually.of_forall fun v => by
      have := hx (Set.mem_univ (x + v • Pi.single m (1 : ℝ)))
      simpa using this
  have h4 := hmax.hasDerivAt_eq_zero h3
  have h5 : ∑ i, 2 * (x i - 1) * (Pi.single m (1 : ℝ) : ι → ℝ) i = 2 * (x m - 1) := by
    rw [Finset.sum_eq_single m (fun i _ hi => by simp [Pi.single_apply, hi]) (by simp)]; simp
  rw [h5] at h4
  have h6 := Pn_grad h κ hκ hr hs x m
  have h7 : fderiv ℝ (S.Pn r QR κ s) x (Pi.single m 1) = (n : ℝ) ^ (-(1 / 8) : ℝ) * (x m - 1) := by linarith
  rw [h7, q8, q4, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q ^ 2)⁻¹)] at h6
  have h8 : |x m - 1| ≤ |x m| / 4 := by
    have h9 : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    rw [h9, mul_inv, mul_assoc] at h6
    have h10 := le_of_mul_le_mul_left h6 (by positivity : (0 : ℝ) < (q ^ 2)⁻¹)
    refine h10.trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) (by nlinarith)) (abs_nonneg _)
  rcases abs_cases (x m) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at h8 <;> have := abs_le.1 h8 <;>
    exact ⟨by linarith [this.1, this.2], by linarith [this.1, this.2]⟩

/-- **`lem:contactgg`, uniform form**: the constants depend only on `r`, `λ`, `ε`, the number of kernels and bounds for
`tr Q_L`, `tr Q_R`; they do not depend on the shells or on the kernels. -/
theorem lem_contactgg_unif (k r : ℕ) (hr : 1 ≤ r) (N : ℕ) (tL tR : ℝ) {lam ab ε : ℝ} (hlam : 0 < lam)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (C : ℝ) (n0 : ℕ), 0 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ N → ∀ (QL QR : KM k),
      trace QL ≤ tL → trace QR ≤ tR → ∀ (κ : PertK k ι), (∀ m, 0 < dvQ QR (κ.v m)) →
      ∀ {n p : ℕ} {S : Sys n p k} {SR : Set (Mat p k)}, S.Good QL QR SR → S.lam = lam →
      (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab → n0 ≤ n → ∀ s : State k, SEps r QL QR ε s →
      (ConvexOn ℝ Set.univ (S.Pn r QR κ s) ∧
        (∀ x, 0 ≤ S.Pn r QR κ s x - S.Pn r QR κ s 0 ∧
          S.Pn r QR κ s x - S.Pn r QR κ s 0 ≤ (n : ℝ) ^ (-(1 / 4) : ℝ) * ∑ m, x m ^ 2) ∧
        Differentiable ℝ (S.Pn r QR κ s) ∧
        ∀ x m, |fderiv ℝ (S.Pn r QR κ s) x (Pi.single m 1)| ≤ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) * |x m|) ∧
      ((∃ x, IsMaxOn (S.Psn r QR κ s) Set.univ x) ∧
        ∀ x, IsMaxOn (S.Psn r QR κ s) Set.univ x → ∀ m, x m ∈ Set.Icc (1 / 2 : ℝ) 2) ∧
      ∀ x, IsMaxOn (S.Psn r QR κ s) Set.univ x → ∀ m, ∀ s' ≥ 2, ∀ φ : (Fin s' → Leaf r × Mat p k) → ℝ,
        Measurable φ → (∀ c, |φ c| ≤ 1) →
          gDef (treeLaw (pLaw n p k κ)) (gibbsT S.π₀ (S.Hx QR κ s x)) s' (fun _ => φ) (fun _ => kerM QR κ m) ≤
            C * (n : ℝ) ^ (-(1 / 16) : ℝ) := by
  obtain ⟨cr, hcr0, hcr⟩ := logZT_dev
  set K1 : ℝ := 3 * lam * √((|tL| + 2 * k) * |tR|) + N * 3 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set C1 : ℝ := 2 + 4 * (cr r + 4 * K1) with hC1
  have hC10 : 0 < C1 := by have := hcr0 r; positivity
  refine ⟨2 * C1, 65536, by positivity, fun {ι _ _} hN QL QR hL hR κ hκ {n p S SR} h hSl hab1 hab2 hn s hsE => ?_⟩
  subst hSl
  have hK1' : 3 * S.lam * √((trace QL + 2 * k) * trace QR) + Fintype.card ι * 3 ≤ K1 := by
    have hTL := h.hQL.trace_nonneg
    have hTR := h.hQR.trace_nonneg
    have e1 : (trace QL + 2 * k) * trace QR ≤ (|tL| + 2 * k) * |tR| :=
      mul_le_mul (by linarith [le_abs_self tL]) (hR.trans (le_abs_self tR)) hTR (by positivity)
    have e2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt e1) (show 0 ≤ 3 * S.lam by linarith)
    have e3 : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hN
    simp only [hK1]; linarith
  have hs := hsE.state hε.1.le
  obtain ⟨ta, tb⟩ := hsE.tr h hε
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hr4 : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  refine ⟨⟨Pn_convex h κ hκ hs, fun x => ⟨(Pn_cost h κ hκ hr hs x).1, (Pn_cost h κ hκ hr hs x).2.trans ?_⟩,
    fun x => (Pn_hasFDerivAt h κ hκ hr hs x).differentiableAt, fun x m => (Pn_grad h κ hκ hr hs x m).trans ?_⟩,
    ⟨Psn_max h κ hκ hr hn hs, fun x hx m => Psn_box h κ hκ hr hn hs hx m⟩, fun x hx m s' hs' φ hφ hφ1 => ?_⟩
  · have : 0 ≤ ∑ m, x m ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_nonneg hr4 this]
  · nlinarith [mul_nonneg hr4 (abs_nonneg (x m))]
  obtain ⟨q, hq, q16, q6, qs, q1, q4, q2⟩ := pow16 hn
  have hq0 : 0 < q := by linarith
  have hbox := Psn_box h κ hκ hr hn hs hx
  obtain ⟨R0, hR0⟩ := h.outer.ne
  have := h.prob
  have hP : ExpMom (pLaw n p k κ) := expMom_wLaw (T := TK p κ)
  have hF := treeField_P (r := r) h hκ hs hR0 hr x m
  have hxm := hbox m
  have hb : 0 < (n : ℝ) ^ (3 / 8 : ℝ) * x m := by have : 0 < x m := by linarith [hxm.1]
                                                  positivity
  rw [gDef_proj (r := r) h hκ hs hR0 x m]
  have hPp := hP.prob
  have g1 := hF.gg hr hb (s := s') (by omega) (φ := fun _ => φ) (hφ.comp measurable_snd) fun _ y => hφ1 y
  refine g1.trans ?_
  -- the deviation of the free energies
  set y : ℝ := (q ^ 3)⁻¹ with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy]; refine inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hdev : ∀ v ∈ ({x m, x m + y, x m - y} : Set ℝ),
      Integrable (dvP S QR κ s r SR R0 (Function.update x m v)) (treeLaw (pLaw n p k κ)) ∧
      ∫ ω, dvP S QR κ s r SR R0 (Function.update x m v) ω ∂treeLaw (pLaw n p k κ) ≤ cr r + 4 * (√(n : ℝ) * K1) := fun v hv => by
    have hv3 : |v| ≤ 3 := by
      rw [_root_.abs_le]
      rcases hv with rfl | rfl | rfl <;> constructor <;> linarith [hxm.1, hxm.2]
    have hu : ∀ i, |Function.update x m v i| ≤ 3 := fun i => by
      by_cases hi : i = m
      · subst hi; simpa using hv3
      · rw [Function.update_of_ne hi, _root_.abs_le]; have := hbox i; constructor <;> linarith [this.1, this.2]
    obtain ⟨K, C, hK⟩ := Hp_OK (r := r) h hκ hs hR0 (Function.update x m v)
    have hφm : Measurable (rootφ n p k κ) :=
      (measurable_pi_iff.2 fun _ => measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
    have key := hcr hr hP h.outer.nz hK hφm (gauss_sum (Noise n p k) (TK p κ)) (K := √(n : ℝ) * K1) (by positivity)
      fun ω R z z' => (Hx_root_lip (r := r) h hκ hs (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) ta tb (prj_mem hR0 R) hu ω z z').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1' (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    rw [Hp_casc (r := r) h hκ hs hR0] at key
    exact ⟨key.2.1, key.2.2⟩
  -- maximality of `Ψ` at `x`
  have hmx : ∀ v : ℝ, n * S.Pn r QR κ s (Function.update x m v) - n * S.Pn r QR κ s x ≤
      1 / 2 * q ^ 14 * ((v - 1) ^ 2 - (x m - 1) ^ 2) := fun v => by
    have h1 : S.Psn r QR κ s (Function.update x m v) ≤ S.Psn r QR κ s x := hx (Set.mem_univ _)
    simp only [Sys.Psn, q2] at h1
    have e : ∑ i, (Function.update x m v i - 1) ^ 2 = ∑ i, (x i - 1) ^ 2 + ((v - 1) ^ 2 - (x m - 1) ^ 2) := by
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single m]
      · simp
      · intro i _ hi; simp [Function.update_of_ne hi]
      · simp
    rw [e] at h1
    have h2 : S.Pn r QR κ s (Function.update x m v) - S.Pn r QR κ s x ≤ 1 / 2 * (q ^ 2)⁻¹ * ((v - 1) ^ 2 - (x m - 1) ^ 2) := by
      linarith
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left h2 hn0.le).trans (le_of_eq ?_)
    rw [q16]; field_simp
  have g2 := Y_dev (r := r) h hκ hs hR0 hr x m (y := y) (c' := q ^ 8 * (x m - 1)) (M := 1 / 2 * q ^ 8) hy0 hdev
    (by
      have := hmx (x m + y)
      have e : 1 / 2 * q ^ 14 * ((x m + y - 1) ^ 2 - (x m - 1) ^ 2) = q ^ 6 * y * (q ^ 8 * (x m - 1)) + 1 / 2 * q ^ 8 := by
        rw [hy]; field_simp; ring
      rw [q6]; linarith)
    (by
      have := hmx (x m - y)
      have e : 1 / 2 * q ^ 14 * ((x m - y - 1) ^ 2 - (x m - 1) ^ 2) = -(q ^ 6 * y * (q ^ 8 * (x m - 1))) + 1 / 2 * q ^ 8 := by
        rw [hy]; field_simp; ring
      rw [q6]; linarith)
  have hs2 : (1 : ℝ) ≤ x m * s' := by
    have : (2 : ℝ) ≤ s' := by exact_mod_cast hs'
    nlinarith [hxm.1]
  have hinv : 0 ≤ ((n : ℝ) ^ (3 / 8 : ℝ) * x m * s')⁻¹ := by
    have : (0 : ℝ) ≤ s' := Nat.cast_nonneg _
    positivity
  refine (mul_le_mul_of_nonneg_left g2 hinv).trans ?_
  rw [q6, qs, q1]
  have h1q : (1 : ℝ) ≤ q ^ 8 := one_le_pow₀ (by linarith)
  have hl2 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hA : log 2 + 1 / 2 * q ^ 8 + 4 * (cr r + 4 * (q ^ 8 * K1)) ≤ q ^ 8 * C1 := by
    have := hcr0 r
    rw [hC1]; nlinarith
  have e1 : (q ^ 6 * y)⁻¹ = (q ^ 3)⁻¹ := by rw [hy]; field_simp
  rw [e1]
  have e2 : (q ^ 6 * x m * s')⁻¹ ≤ (q ^ 6)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) hs2
  have hAn : 0 ≤ q ^ 8 * C1 := by positivity
  calc _ ≤ (q ^ 6 * x m * s')⁻¹ * (2 * ((q ^ 3)⁻¹ * (q ^ 8 * C1))) := by
        rw [q6] at hinv
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by positivity)) two_pos.le) hinv
    _ ≤ (q ^ 6)⁻¹ * (2 * ((q ^ 3)⁻¹ * (q ^ 8 * C1))) := mul_le_mul_of_nonneg_right e2 (by positivity)
    _ = _ := by field_simp

/-- **`lem:contactgg`** (contact points). For `n ≥ n₀`, uniformly over `𝔖_ε`:
(a) `x ↦ P_n(𝗌;x)` is convex, `0 ≤ P_n(𝗌;x) − P_n(𝗌;0) ≤ n^{−1/4}|x|²`, `|∂_{x_m}P_n| ≤ 2n^{−1/4}|x_m|`;
(b) `Ψ_𝗌` attains its maximum, and every maximiser lies in `[½,2]^{M'}`;
(c) at every maximiser the defects of the kernels are at most `Cn^{−1/16}`. No synchronization is used. -/
theorem lem_contactgg (r : ℕ) (hr : 1 ≤ r) (QL QR : KM k) (κ : PertK k ι) (hκ : ∀ m, 0 < dvQ QR (κ.v m))
    {lam ab ε : ℝ} (hlam : 0 < lam) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (C : ℝ) (n0 : ℕ), 0 < C ∧ ∀ {n p : ℕ} {S : Sys n p k} {SR : Set (Mat p k)}, S.Good QL QR SR → S.lam = lam →
      (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab → n0 ≤ n → ∀ s : State k, SEps r QL QR ε s →
      (ConvexOn ℝ Set.univ (S.Pn r QR κ s) ∧
        (∀ x, 0 ≤ S.Pn r QR κ s x - S.Pn r QR κ s 0 ∧
          S.Pn r QR κ s x - S.Pn r QR κ s 0 ≤ (n : ℝ) ^ (-(1 / 4) : ℝ) * ∑ m, x m ^ 2) ∧
        Differentiable ℝ (S.Pn r QR κ s) ∧
        ∀ x m, |fderiv ℝ (S.Pn r QR κ s) x (Pi.single m 1)| ≤ 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) * |x m|) ∧
      ((∃ x, IsMaxOn (S.Psn r QR κ s) Set.univ x) ∧
        ∀ x, IsMaxOn (S.Psn r QR κ s) Set.univ x → ∀ m, x m ∈ Set.Icc (1 / 2 : ℝ) 2) ∧
      ∀ x, IsMaxOn (S.Psn r QR κ s) Set.univ x → ∀ m, ∀ s' ≥ 2, ∀ φ : (Fin s' → Leaf r × Mat p k) → ℝ,
        Measurable φ → (∀ c, |φ c| ≤ 1) →
          gDef (treeLaw (pLaw n p k κ)) (gibbsT S.π₀ (S.Hx QR κ s x)) s' (fun _ => φ) (fun _ => kerM QR κ m) ≤
            C * (n : ℝ) ^ (-(1 / 16) : ℝ) := by
  obtain ⟨C, n0, hC, key⟩ := lem_contactgg_unif k r hr (Fintype.card ι) (trace QL) (trace QR) (ab := ab) hlam hε
  exact ⟨C, n0, hC, key le_rfl QL QR le_rfl le_rfl κ hκ⟩

end Final

end GaussianComparison.Cascade
