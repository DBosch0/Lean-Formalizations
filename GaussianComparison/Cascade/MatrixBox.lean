import GaussianComparison.Cascade.MatrixInterval
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Repeated integration of the matrix inequality over a box.
We keep the remaining spatial coordinates as parameters. -/
open MeasureTheory Matrix Finset Filter Topology
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw.Box
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
local notation "X" => J → ℝ
local notation "S" => C((X),ℝ)
local notation "V" => I → ℝ
local notation "M" => Matrix I I ℝ

def Partial (i : J) (f g : S) : Prop :=
  ∀ (x : X) (t : ℝ), HasDerivAt (fun z => f (Function.update x i z))
    (g (Function.update x i t)) t

private lemma cup (x : X) (i : J) : Continuous (Function.update x i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j; simp; exact continuous_id
  · simp [Function.update_of_ne h]; exact continuous_const

def step (l r : ℝ) (i : J) : S →ₗ[ℝ] S where
  toFun f := ⟨fun x => ∫ t in l..r, f (Function.update x i t), by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply f.continuous.comp
    refine continuous_pi fun j => ?_
    by_cases h : j = i
    · subst j; simp; exact continuous_snd
    · simp [Function.update_of_ne h]; fun_prop⟩
  map_add' f g := by
    ext x
    exact intervalIntegral.integral_add ((f.continuous.comp (cup x i)).intervalIntegrable _ _)
      ((g.continuous.comp (cup x i)).intervalIntegrable _ _)
  map_smul' a f := by
    ext x
    exact intervalIntegral.integral_const_mul a _

def integrate (l r : ℝ) : List J → S →ₗ[ℝ] S
  | [] => LinearMap.id
  | i :: is => (step l r i).comp (integrate l r is)

private lemma par_step {i j : J} (hne : i ≠ j) {f g : S} (h : Partial i f g) (l r : ℝ) :
    Partial i (step l r j f) (step l r j g) := by
  intro x t
  let u (s z : ℝ) := Function.update (Function.update x i s) j z
  have cu : Continuous (Function.uncurry u) := by
    refine continuous_pi fun k => ?_
    by_cases he : k = j
    · subst k; simp [Function.uncurry,u]; exact continuous_snd
    · simp only [Function.uncurry,u,Function.update_of_ne he]
      exact (continuous_apply k).comp ((cup x i).comp continuous_fst)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := t-1) (b := t+1)).prod
      (isCompact_uIcc (a := l) (b := r))).exists_bound_of_continuousOn
        (g.continuous.comp cu).continuousOn
  have hd (z s : ℝ) : HasDerivAt (fun a => f (u a z)) (g (u s z)) s := by
    simpa only [u, Function.update_comm hne] using h (Function.update x j z) s
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => f (u s z)) (F' := fun s z => g (u s z))
    (bound := fun _ => C) (a := l) (b := r) (μ := volume)
    (Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith))
    (Eventually.of_forall fun s => (f.continuous.comp (cup _ j)).aestronglyMeasurable)
    ((f.continuous.comp (cup _ j)).intervalIntegrable _ _)
    (g.continuous.comp (cup _ j)).aestronglyMeasurable
    (Eventually.of_forall fun z hz s hs => hC (s,z) ⟨hs,Set.uIoc_subset_uIcc hz⟩)
    intervalIntegrable_const (Eventually.of_forall fun z _ s _ => hd z s)).2

private lemma par_int {i : J} {f g : S} (h : Partial i f g) (l r : ℝ)
    {is : List J} (hi : i ∉ is) : Partial i (integrate l r is f) (integrate l r is g) := by
  induction is with
  | nil => exact h
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at hi
    exact par_step hi.1 (ih hi.2) l r

def mat (G : I → I → S) (x : X) : M := Matrix.of fun i j => G i j x

def mm (G : I → I → S) (u : V) (i : I) : S := ∑ j, u j • G i j
def dot (u : V) (b : I → S) : S := ∑ j, u j • b j

omit [DecidableEq I] [DecidableEq J] in
private lemma eval_mm (L : S →ₗ[ℝ] S) (G : I → I → S) (x : X) (u : V) (i : I) :
    L (mm G u i) x = (mat (fun a b => L (G a b)) x *ᵥ u) i := by
  simp [mm,mat,mulVec,dotProduct,map_sum,mul_comm,ContinuousMap.sum_apply]

omit [DecidableEq I] [DecidableEq J] in
private lemma eval_dot (L : S →ₗ[ℝ] S) (b : I → S) (x : X) (u : V) :
    L (dot u b) x = u ⬝ᵥ (fun i => L (b i) x) := by
  simp [dot,dotProduct,map_sum,ContinuousMap.sum_apply]

private lemma p_add {i : J} {f g u v : S} (hf : Partial i f g) (hu : Partial i u v) :
    Partial i (f+u) (g+v) := fun x t => (hf x t).add (hu x t)

omit [DecidableEq I] in
private lemma p_mm {j : J} {G H : I → I → S} (h : ∀ a b, Partial j (G a b) (H a b))
    (u : V) (i : I) : Partial j (mm G u i) (mm H u i) := by
  intro x t
  simp only [mm,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  exact HasDerivAt.fun_sum fun k _ => (h i k x t).const_mul _

omit [DecidableEq I] in
theorem pos {G : I → I → S} (hp : ∀ x, (mat G x).PosDef)
    {l r : ℝ} (hl : l < r) (is : List J) (x : X) :
    (mat (fun a b => integrate l r is (G a b)) x).PosDef := by
  induction is generalizing x with
  | nil => exact hp x
  | cons i is ih =>
    exact Interval.avg_pos hl
      (G := fun t => mat (fun a b => integrate l r is (G a b)) (Function.update x i t))
      (fun a b => (integrate l r is (G a b)).continuous.comp (cup x i))
      (fun t => ih _)


/-- A direction u adds H u to the column and contributes the corresponding
linear and quadratic terms to the scalar. After all directions have been
chosen the inequality is tested at a single spatial point. -/
def Test (G : I → I → S) (H : J → I → I → S) (K : J → J → I → I → S) : List J → (I → S) → (J → I → S) → S → Prop
  | [], b, _, h => ∀ x (y : V), mat G x *ᵥ y = (fun i => b i x) → h x ≤ y ⬝ᵥ mat G x *ᵥ y
  | j :: js, b, d, h => ∀ u : V, Test G H K js (b + mm (H j) u)
      (fun k => d k + mm (K k j) u) (h + (2 : ℝ) • dot u (d j) + dot u (mm (K j j) u))

/-- The inverse-weight inequality survives integration over any finite box.
The constant c solves the averaged linear system, even for noncommuting
matrix weights. -/
theorem eliminate (G : I → I → S) (H : J → I → I → S) (K : J → J → I → I → S)
    {l r : ℝ} (hl : l < r)
    (hp : ∀ x, (mat G x).PosDef)
    (hg : ∀ j a b, Partial j (G a b) (H j a b))
    (hh : ∀ j k a b, Partial j (H k a b) (K j k a b))
    {is : List J} (hn : is.Nodup)
    (b : I → S) (d : J → I → S) (h : S)
    (hb : ∀ j a, Partial j (b a) (d j a)) (ht : Test G H K is b d h)
    (x : X) :
    ∃ c : V, mat (fun a b => integrate l r is (G a b)) x *ᵥ c =
      (fun i => integrate l r is (b i) x) ∧
      integrate l r is h x ≤ c ⬝ᵥ mat (fun a b => integrate l r is (G a b)) x *ᵥ c := by
  induction is generalizing b d h x with
  | nil =>
    let c := (mat G x)⁻¹ *ᵥ fun i => b i x
    have he : mat G x *ᵥ c = fun i => b i x := by
      unfold c
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hp x).isUnit), one_mulVec]
    rw [Test] at ht
    exact ⟨c,he,ht x c he⟩
  | cons j js ih =>
    obtain ⟨hj,hn'⟩ := List.nodup_cons.mp hn
    let L := integrate l r js
    let z := Function.update x j
    let A := fun t => mat (fun a b => L (G a b)) (z t)
    let B := fun t => mat (fun a b => L (H j a b)) (z t)
    let D := fun t => mat (fun a b => L (K j j a b)) (z t)
    let p := fun t i => L (b i) (z t)
    let q := fun t i => L (d j i) (z t)
    have ha (t : ℝ) : (A t).PosDef := pos hp hl js (z t)
    refine Interval.marginal hl (G := A) (H := B) (K := D) (b := p) (d := q)
      (h := fun t => L h (z t)) ha (fun t a b => par_int (hg j a b) l r hj x t)
      (fun t a b => par_int (hh j j a b) l r hj x t)
      (fun t => hasDerivAt_pi.mpr fun i => par_int (hb j i) l r hj x t)
      ((L h).continuous.comp (cup x j)) ?_
    intro t u y hy
    rw [Test] at ht
    obtain ⟨v,hv,hv'⟩ := ih hn' _ _ _ (fun k a => p_add (hb k a) (p_mm (hh k j) u a))
      (ht u) (z t)
    have he : v = y := by
      apply (Matrix.mulVec_injective_iff_isUnit.mpr (ha t).isUnit)
      rw [hy]
      refine hv.trans ?_
      funext i
      simp only [Pi.add_apply,map_add,ContinuousMap.add_apply,eval_mm]
      rfl
    subst v
    simp only [map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      eval_dot,eval_mm,smul_eq_mul] at hv'
    exact hv'
end GaussianComparison.Cascade.FixedLaw.Box
