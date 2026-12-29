/-
Paper IV, `app:ampub`, `app:ubk`: the state-evolution law as the law of the explored fields.

**Status: proved.** `se_ach`: for bounded measurable output maps, the state-evolution array of `prop:ampub`/`prop:ampubk` is
realised by an orthonormal adapted family, so that `explore_ach` applies. No regularity of the output maps is used.
-/
import GaussianComparison.Attention.SEGram
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit

noncomputable section

namespace GaussianComparison.Attention

namespace Explore

variable {𝒵 : Type} [MeasurableSpace 𝒵] {L J : ℕ}

/-! ### Gaussian laws are determined by the covariance -/

lemma charFun_map_eq {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] (μ : Measure E) {g : E → F} (hg : Measurable g)
    (t : F) (w : E) (h : ∀ x, inner ℝ (g x) t = inner ℝ x w) : charFun (μ.map g) t = charFun μ w := by
  rw [charFun_apply, charFun_apply, integral_map hg.aemeasurable (by fun_prop)]
  simp only [h]

variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']

lemma gauss_row_law {S : Matrix I I ℝ} (hS : S.PosSemidef) (e : I' → I) (C : I' → Fin J → ℝ)
    (h : ∀ i i', S (e i) (e i') = ∑ j, C i j * C i' j) :
    (multivariateGaussian 0 S).map (fun (x : EuclideanSpace ℝ I) (i : I') => x (e i)) =
      (gaussV (E := Fin J) 1).map (fun y i => ∑ j, C i j * y j) := by
  have hm1 : Measurable (fun (x : EuclideanSpace ℝ I) => (WithLp.toLp 2 (fun i : I' => x (e i)) : EuclideanSpace ℝ I')) := by fun_prop
  have hm2 : Measurable (fun (x : EuclideanSpace ℝ (Fin J)) => (WithLp.toLp 2 (fun i : I' => ∑ j, C i j * x j) : EuclideanSpace ℝ I')) := by fun_prop
  have h1 : (multivariateGaussian 0 S).map (fun (x : EuclideanSpace ℝ I) => (WithLp.toLp 2 (fun i : I' => x (e i)) : EuclideanSpace ℝ I')) =
      (multivariateGaussian 0 (1 : Matrix (Fin J) (Fin J) ℝ)).map (fun x => WithLp.toLp 2 (fun i : I' => ∑ j, C i j * x j)) := by
    haveI := Measure.isFiniteMeasure_map (multivariateGaussian 0 S) (fun (x : EuclideanSpace ℝ I) => (WithLp.toLp 2 (fun i : I' => x (e i)) : EuclideanSpace ℝ I'))
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_eq _ hm1 t (WithLp.toLp 2 fun a => ∑ i, if e i = a then t i else 0),
      charFun_map_eq _ hm2 t (WithLp.toLp 2 fun j => ∑ i, C i j * t i), charFun_multivariateGaussian hS, charFun_multivariateGaussian Matrix.PosSemidef.one]
    · have h2 : (WithLp.toLp 2 (fun a => ∑ i, if e i = a then t i else 0) : EuclideanSpace ℝ I) ⬝ᵥ S *ᵥ (WithLp.toLp 2 (fun a => ∑ i, if e i = a then t i else 0) : EuclideanSpace ℝ I) =
          (WithLp.toLp 2 (fun j => ∑ i, C i j * t i) : EuclideanSpace ℝ (Fin J)) ⬝ᵥ (1 : Matrix (Fin J) (Fin J) ℝ) *ᵥ (WithLp.toLp 2 (fun j => ∑ i, C i j * t i) : EuclideanSpace ℝ (Fin J)) := by
        rw [Matrix.one_mulVec]
        simp only [dotProduct, Matrix.mulVec]
        have a1 : ∀ a, ∑ b, S a b * ∑ i, (if e i = b then t i else 0) = ∑ i, S a (e i) * t i := fun a => by
          simp only [Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]; simp
        simp only [a1]
        have a2 : ∑ a, (∑ i, if e i = a then t i else 0) * ∑ i, S a (e i) * t i = ∑ i, t i * ∑ i', S (e i) (e i') * t i' := by
          simp only [Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]; simp
        rw [a2]
        simp only [Finset.sum_mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin J)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin J)))]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [h, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2]; simp
    · intro x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    · intro x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      simp only [Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]; simp
  have hof : Measurable (fun x : EuclideanSpace ℝ I' => fun i => x i) := by fun_prop
  have h3 := congrArg (fun μ => Measure.map (fun x : EuclideanSpace ℝ I' => fun i => x i) μ) h1
  simp only at h3
  rw [Measure.map_map hof hm1, Measure.map_map hof hm2, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (hof.comp hm2) (by fun_prop)] at h3
  exact h3

/-- Integrals of functions of `(z, fields)` under two Gaussian descriptions of the fields. -/
lemma law_eq (ζ : Measure 𝒵) [IsProbabilityMeasure ζ] {S : Matrix I I ℝ} (hS : S.PosSemidef) (e : I' → I) (C : I' → Fin J → ℝ)
    (h : ∀ i i', S (e i) (e i') = ∑ j, C i j * C i' j) {φ : 𝒵 × (Fin L → I' → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (ω.1, fun l i => ω.2 l (e i)) ∂(ζ.prod (Measure.pi fun _ : Fin L => multivariateGaussian 0 S)) =
      ∫ ω, φ (ω.1, Pf C ω) ∂sampLaw ζ L J := by
  have hrow := gauss_row_law hS e C h
  set ν := (gaussV (E := Fin J) 1).map (fun y (i : I') => ∑ j, C i j * y j) with hν
  have m1 : MeasurePreserving (fun (x : EuclideanSpace ℝ I) (i : I') => x (e i)) (multivariateGaussian 0 S) ν := ⟨by fun_prop, hrow⟩
  have m2 : MeasurePreserving (fun (y : Fin J → ℝ) (i : I') => ∑ j, C i j * y j) (gaussV (E := Fin J) 1) ν := ⟨by fun_prop, rfl⟩
  haveI : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have M1 := (MeasurePreserving.id ζ).prod (measurePreserving_pi (fun _ : Fin L => multivariateGaussian 0 S) (fun _ => ν) fun _ => m1)
  have M2 := (MeasurePreserving.id ζ).prod ((measurePreserving_pi (fun _ : Fin L => gaussV (E := Fin J) 1) (fun _ => ν) fun _ => m2).comp (mp_transp (A := Fin J) (B := Fin L)))
  have i1 := integral_map (μ := ζ.prod (Measure.pi fun _ : Fin L => multivariateGaussian 0 S)) M1.measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable
  have i2 := integral_map (μ := sampLaw ζ L J) M2.measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable
  rw [M1.map_eq] at i1
  rw [M2.map_eq] at i2
  exact i1.symm.trans i2

/-! ### The state-evolution array -/

section SE

variable {k T : ℕ}

/-- The linear index of `(t, b)`. -/
abbrev ix (T k : ℕ) : Fin T × Fin k ≃ Fin (T * k) := finProdFinEquiv

lemma ix_lt {t t' : Fin T} (b b' : Fin k) (h : t < t') : ix T k (t, b) < ix T k (t', b') := by
  rw [Fin.lt_def, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  have h1 : t.val + 1 ≤ t'.val := h
  have h2 := b.2
  calc b.val + k * t.val < k + k * t.val := by omega
    _ = k * (t.val + 1) := by ring
    _ ≤ k * t'.val := Nat.mul_le_mul_left _ h1
    _ ≤ _ := Nat.le_add_left _ _

/-- The iterate `Pᵗ` as a function of the columns: `P⁰ = 0`. -/
def Xc (P : Fin L → Fin (T * k) → ℝ) : Fin (T + 1) → Fin L → Fin k → ℝ :=
  Fin.cases (fun _ _ => 0) (fun t l b => P l (ix T k (t, b)))

/-- The coefficients of `Pᵗ`. -/
def Dc (C : Fin (T * k) → Fin J → ℝ) : Fin (T + 1) → Fin k → Fin J → ℝ :=
  Fin.cases (fun _ _ => 0) (fun t b => C (ix T k (t, b)))

lemma Xc_Pf (C : Fin (T * k) → Fin J → ℝ) (ω : 𝒵 × (Fin J → Fin L → ℝ)) (t : Fin (T + 1)) :
    Xc (Pf C ω) t = Pf (Dc C t) ω := by
  refine Fin.cases ?_ (fun t => ?_) t
  · funext l b; simp [Xc, Pf, Dc]
  · funext l b; simp [Xc, Pf, Dc]

lemma measurable_Xc (t : Fin (T + 1)) : Measurable fun P : Fin L → Fin (T * k) → ℝ => Xc P t := by
  refine Fin.cases ?_ (fun t => ?_) t
  · exact measurable_const
  · exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => by simp only [Xc, Fin.cases_succ]; fun_prop

/-- `s_t(P;z) a_t`. -/
def sa (s : ℕ → 𝒵 → (Fin L → Fin k → ℝ) → Fin L → Fin k → ℝ) (a : ℕ → Fin k → Fin k → ℝ) (t : ℕ) (z : 𝒵) (P : Fin L → Fin k → ℝ) :
    Fin L → Fin k → ℝ := fun l b => ∑ c, s t z P l c * a t c b

/-- The recursion as an adapted family. -/
def fse (s : ℕ → 𝒵 → (Fin L → Fin k → ℝ) → Fin L → Fin k → ℝ) (a : ℕ → Fin k → Fin k → ℝ) (j : Fin (T * k)) (z : 𝒵)
    (P : Fin L → Fin (T * k) → ℝ) : Fin L → ℝ := fun l =>
  sa s a ((ix T k).symm j).1 z (Xc P ((ix T k).symm j).1.castSucc) l ((ix T k).symm j).2

lemma measurable_sa {s : ℕ → 𝒵 → (Fin L → Fin k → ℝ) → Fin L → Fin k → ℝ} (a : ℕ → Fin k → Fin k → ℝ) {t : ℕ}
    (hs : Measurable fun q : 𝒵 × (Fin L → Fin k → ℝ) => s t q.1 q.2) : Measurable fun q : 𝒵 × (Fin L → Fin k → ℝ) => sa s a t q.1 q.2 :=
  measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => Finset.measurable_sum _ fun c _ =>
    ((measurable_pi_apply c).comp ((measurable_pi_apply l).comp hs)).mul_const _

lemma sa_bdd {s : ℕ → 𝒵 → (Fin L → Fin k → ℝ) → Fin L → Fin k → ℝ} (a : ℕ → Fin k → Fin k → ℝ) {t : ℕ} {B : ℝ}
    (hB : ∀ z P l b, |s t z P l b| ≤ B) (z : 𝒵) (P : Fin L → Fin k → ℝ) (l : Fin L) (b : Fin k) : |sa s a t z P l b| ≤ ∑ c, B * |a t c b| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB _ _ _ _) (abs_nonneg _))

variable {ζ : Measure 𝒵} [IsProbabilityMeasure ζ]

lemma Xc_congr {t : Fin T} {b : Fin k} {P P' : Fin L → Fin (T * k) → ℝ} (h : ∀ l, ∀ i < ix T k (t, b), P l i = P' l i) :
    Xc P t.castSucc = Xc P' t.castSucc := by
  obtain ⟨t, ht⟩ := t
  cases t with
  | zero => rfl
  | succ t =>
    have he : (⟨t + 1, ht⟩ : Fin T).castSucc = (⟨t, Nat.lt_of_succ_lt ht⟩ : Fin T).succ := rfl
    rw [he]
    funext l b'
    simp only [Xc, Fin.cases_succ]
    exact h l _ (ix_lt b' b (Fin.lt_def.2 (Nat.lt_succ_self t)))

lemma adFam_fse {s : ℕ → 𝒵 → (Fin L → Fin k → ℝ) → Fin L → Fin k → ℝ} (a : ℕ → Fin k → Fin k → ℝ)
    (hs : ∀ t < T, Measurable fun q : 𝒵 × (Fin L → Fin k → ℝ) => s t q.1 q.2)
    (h2 : ∀ (t : Fin T) (C : Fin (T * k) → Fin (T * k) → ℝ) l b, MemLp (fun ω => sa s a t ω.1 (Pf (Dc C t.castSucc) ω) l b) 2 (sampLaw ζ L (T * k))) :
    AdFam ζ (fse (T := T) s a) where
  meas j := by
    have h1 : Measurable fun q : 𝒵 × (Fin L → Fin (T * k) → ℝ) => sa s a ((ix T k).symm j).1 q.1 (Xc q.2 ((ix T k).symm j).1.castSucc) :=
      (measurable_sa a (hs _ ((ix T k).symm j).1.2)).comp (measurable_fst.prodMk ((measurable_Xc ((ix T k).symm j).1.castSucc).comp measurable_snd))
    exact measurable_pi_iff.2 fun l => (measurable_pi_apply ((ix T k).symm j).2).comp ((measurable_pi_apply l).comp h1)
  l2 j C l := by
    have := h2 ((ix T k).symm j).1 C l ((ix T k).symm j).2
    simp only [fse, Xc_Pf]; exact this
  ad j z P P' h := by
    funext l
    simp only [fse]
    rw [Xc_congr (t := ((ix T k).symm j).1) (b := ((ix T k).symm j).2) (P := P) (P' := P') fun l i hi => h l i (by rwa [Prod.mk.eta, Equiv.apply_symm_apply] at hi)]

/-- **State evolution, realised.** -/
theorem se_core {s : ℕ → 𝒵 → (Fin L → Fin k → ℝ) → Fin L → Fin k → ℝ} (a : ℕ → Fin k → Fin k → ℝ)
    (hs : ∀ t < T, Measurable fun q : 𝒵 × (Fin L → Fin k → ℝ) => s t q.1 q.2)
    (h2 : ∀ (t : Fin T) (C : Fin (T * k) → Fin (T * k) → ℝ) l b, MemLp (fun ω => sa s a t ω.1 (Pf (Dc C t.castSucc) ω) l b) 2 (sampLaw ζ L (T * k)))
    {α : ℝ} (hα : 0 < α) :
    ∃ (V : Fin (T * k) → 𝒵 × (Fin (T * k) → Fin L → ℝ) → Fin L → ℝ) (e : Fin (T * k) → ℝ) (C : Fin (T * k) → Fin (T * k) → ℝ), OrthoFam ζ V e ∧
      (∀ t : Fin T, ∀ᵐ ω ∂sampLaw ζ L (T * k), idealF V (√α)⁻¹ (fun b => C (ix T k (t, b))) ω =
        fun l b => sa s a t ω.1 (Pf (Dc C t.castSucc) ω) l b + Pf (Dc C t.succ) ω l b) ∧
      ∀ (t r : Fin T) b b', ∑ j, Dc C t.succ b j * Dc C r.succ b' j =
        α * ∫ ω, ∑ l, sa s a t ω.1 (Pf (Dc C t.castSucc) ω) l b * sa s a r ω.1 (Pf (Dc C r.castSucc) ω) l b' ∂sampLaw ζ L (T * k) := by
  obtain ⟨V, e, C, hV, h3, h4⟩ := se_gram (adFam_fse a hs h2) hα
  have hf : ∀ (t : Fin T) b (ω : 𝒵 × (Fin (T * k) → Fin L → ℝ)), fse (T := T) s a (ix T k (t, b)) ω.1 (Pf C ω) =
      fun l => sa s a t ω.1 (Pf (Dc C t.castSucc) ω) l b := fun t b ω => by
    funext l; simp only [fse, Equiv.symm_apply_apply, Xc_Pf]
  refine ⟨V, e, C, hV, fun t => ?_, fun t r b b' => ?_⟩
  · have := ae_all_iff.2 fun b => h3 (ix T k (t, b))
    filter_upwards [this] with ω hω
    funext l b
    have h5 := congrFun (hω b) l
    rw [hf] at h5
    simp only at h5
    rw [h5]
    simp only [idealF, Pf, Dc, Fin.cases_succ, mul_add, Finset.sum_add_distrib]
  · have := h4 (ix T k (t, b)) (ix T k (r, b'))
    simp only [hf] at this
    simp only [Dc, Fin.cases_succ]; exact this

/-- The covariance recursion determines the Gram matrix even for singular iterates. -/
theorem se_identify {s : ℕ → 𝒵 → (Fin L → Fin k → ℝ) → Fin L → Fin k → ℝ} (a : ℕ → Fin k → Fin k → ℝ)
    (hs : ∀ t < T, Measurable fun q : 𝒵 × (Fin L → Fin k → ℝ) => s t q.1 q.2)
    (hB : ∀ t < T, ∃ B, ∀ z P l b, |s t z P l b| ≤ B) {α : ℝ} (hα : 0 < α) {S : Matrix I I ℝ} (idx : Fin (T + 1) → Fin k → I)
    (hidx : ∀ i, ∃ t b, idx t b = i) (h0 : ∀ b i, S (idx 0 b) i = 0 ∧ S i (idx 0 b) = 0)
    (hrec : ∀ (t r : Fin T) b b', S (idx t.succ b) (idx r.succ b') =
      α * ∫ ω, ∑ l, sa s a t ω.1 (fun l b => ω.2 l (idx t.castSucc b)) l b * sa s a r ω.1 (fun l b => ω.2 l (idx r.castSucc b)) l b'
        ∂(ζ.prod (Measure.pi fun _ : Fin L => multivariateGaussian 0 S)))
    (C : Fin (T * k) → Fin (T * k) → ℝ)
    (h4 : ∀ (t r : Fin T) b b', ∑ j, Dc C t.succ b j * Dc C r.succ b' j =
        α * ∫ ω, ∑ l, sa s a t ω.1 (Pf (Dc C t.castSucc) ω) l b * sa s a r ω.1 (Pf (Dc C r.castSucc) ω) l b' ∂sampLaw ζ L (T * k)) :
    S.PosSemidef ∧ ∀ t r b b', S (idx t b) (idx r b') = ∑ j, Dc C t b j * Dc C r b' j := by
  set ν := ζ.prod (Measure.pi fun _ : Fin L => multivariateGaussian 0 S) with hν
  have hX : ∀ t, Measurable fun ω : 𝒵 × (Fin L → EuclideanSpace ℝ I) => (fun l b => ω.2 l (idx t b) : Fin L → Fin k → ℝ) := fun t => by fun_prop
  have hGm : ∀ (t : Fin T) l b, Measurable fun ω : 𝒵 × (Fin L → EuclideanSpace ℝ I) => sa s a t ω.1 (fun l b => ω.2 l (idx t.castSucc b)) l b := fun t l b =>
    (measurable_pi_apply b).comp ((measurable_pi_apply l).comp ((measurable_sa a (hs t t.2)).comp (measurable_fst.prodMk (hX t.castSucc))))
  have hG2 : ∀ (t : Fin T) l b, MemLp (fun ω => sa s a t ω.1 (fun l b => ω.2 l (idx t.castSucc b)) l b) 2 ν := fun t l b => by
    obtain ⟨B, hB⟩ := hB t t.2
    exact MemLp.of_bound (hGm t l b).aestronglyMeasurable _ (ae_of_all _ fun ω => sa_bdd a hB _ _ _ _)
  -- `S` is positive semidefinite
  have hPSD : S.PosSemidef := by
    choose tt bb htb using hidx
    -- the vector `G_i`
    let G : Fin (T + 1) → Fin k → 𝒵 × (Fin L → EuclideanSpace ℝ I) → Fin L → ℝ := fun t b ω l =>
      Fin.cases (motive := fun _ => ℝ) 0 (fun t => sa s a t ω.1 (fun l b => ω.2 l (idx t.castSucc b)) l b) t
    have hGl : ∀ t b l, MemLp (fun ω => G t b ω l) 2 ν := fun t b l => by
      refine Fin.cases ?_ (fun t => ?_) t
      · simp only [G, Fin.cases_zero]; exact MemLp.zero'
      · simp only [G, Fin.cases_succ]; exact hG2 t l b
    have hSG : ∀ t r b b', S (idx t b) (idx r b') = α * ∫ ω, ∑ l, G t b ω l * G r b' ω l ∂ν := fun t r b b' => by
      revert b b'
      refine Fin.cases ?_ (fun t => ?_) t
      · intro b b'; rw [(h0 b _).1]; simp [G]
      · refine Fin.cases ?_ (fun r => ?_) r
        · intro b b'; rw [(h0 b' _).2]; simp [G]
        · intro b b'; rw [hrec]; rfl
    have hS : ∀ i i', S i i' = α * ∫ ω, ∑ l, G (tt i) (bb i) ω l * G (tt i') (bb i') ω l ∂ν := fun i i' => by
      rw [← hSG, htb, htb]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i i'
      rw [Matrix.conjTranspose_apply, star_trivial, hS, hS]
      congr 2; funext ω; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · have : star x ⬝ᵥ S *ᵥ x = α * ∫ ω, ∑ l, (∑ i, x i * G (tt i) (bb i) ω l) ^ 2 ∂ν := by
        have h1 : ∀ i i' l, Integrable (fun ω => x i * x i' * (G (tt i) (bb i) ω l * G (tt i') (bb i') ω l)) ν := fun i i' l =>
          ((hGl _ _ l).integrable_mul (hGl _ _ l)).const_mul _
        have h2 : ∀ ω, ∑ l, (∑ i, x i * G (tt i) (bb i) ω l) ^ 2 = ∑ i, ∑ i', ∑ l, x i * x i' * (G (tt i) (bb i) ω l * G (tt i') (bb i') ω l) := fun ω => by
          rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [pow_two, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
        simp_rw [h2]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => integrable_finsetSum _ fun l _ => h1 i i' l, Finset.mul_sum]
        simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun i' _ => integrable_finsetSum _ fun l _ => h1 i i' l, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [hS, show (fun ω => ∑ l, x i * x i' * (G (tt i) (bb i) ω l * G (tt i') (bb i') ω l)) = fun ω => (x i * x i') * ∑ l, G (tt i) (bb i) ω l * G (tt i') (bb i') ω l from
          funext fun ω => (Finset.mul_sum _ _ _).symm, integral_const_mul]
        ring
      rw [this]
      exact mul_nonneg hα.le (integral_nonneg fun ω => Finset.sum_nonneg fun l _ => sq_nonneg _)
  have hDc0 : ∀ b j, Dc C (0 : Fin (T + 1)) b j = 0 := fun b j => rfl
  -- covariances agree
  have hcov : ∀ m : ℕ, ∀ t r : Fin (T + 1), t.val ≤ m → r.val ≤ m → ∀ b b', S (idx t b) (idx r b') = ∑ j, Dc C t b j * Dc C r b' j := by
    intro m
    induction m with
    | zero =>
      intro t r ht _ b b'
      have : t = 0 := Fin.ext (Nat.le_zero.1 ht)
      rw [this, (h0 b _).1]; simp [hDc0]
    | succ m ih =>
      intro t r
      refine Fin.cases ?_ (fun t => ?_) t
      · intro _ _ b b'; rw [(h0 b _).1]; simp [hDc0]
      · refine Fin.cases ?_ (fun r => ?_) r
        · intro _ _ b b'; rw [(h0 b' _).2]; simp [hDc0]
        · intro ht hr b b'
          have ht' : t.castSucc.val ≤ m := by simpa using ht
          have hr' : r.castSucc.val ≤ m := by simpa using hr
          rw [hrec, h4]
          congr 1
          let u : Bool → Fin (T + 1) := fun q => if q then t.castSucc else r.castSucc
          have hu : ∀ q, (u q).val ≤ m := fun q => by cases q <;> simp only [u, if_true, Bool.false_eq_true, if_false] <;> assumption
          have hφ : Measurable fun q : 𝒵 × (Fin L → Bool × Fin k → ℝ) =>
              ∑ l, sa s a t q.1 (fun l b => q.2 l (true, b)) l b * sa s a r q.1 (fun l b => q.2 l (false, b)) l b' := by
            refine Finset.measurable_sum _ fun l _ => Measurable.mul ?_ ?_
            · exact (measurable_pi_apply b).comp ((measurable_pi_apply l).comp ((measurable_sa a (hs t t.2)).comp (measurable_fst.prodMk (by fun_prop))))
            · exact (measurable_pi_apply b').comp ((measurable_pi_apply l).comp ((measurable_sa a (hs r r.2)).comp (measurable_fst.prodMk (by fun_prop))))
          exact law_eq ζ hPSD (fun q : Bool × Fin k => idx (u q.1) q.2) (fun q => Dc C (u q.1) q.2) (fun q q' => ih _ _ (hu _) (hu _) _ _) hφ
  refine ⟨hPSD, ?_⟩
  exact fun t r => hcov T _ _ (by omega) (by omega)

/-- **Matching with a given state-evolution array.** `S` is the covariance of one row of the iterates; `idx (t, b)` is the
coordinate of column `b` of `Pᵗ`. -/
theorem se_ach {s : ℕ → 𝒵 → (Fin L → Fin k → ℝ) → Fin L → Fin k → ℝ} (a : ℕ → Fin k → Fin k → ℝ) (hT : 0 < T)
    (hs : ∀ t < T, Measurable fun q : 𝒵 × (Fin L → Fin k → ℝ) => s t q.1 q.2)
    (hB : ∀ t < T, ∃ B, ∀ z P l b, |s t z P l b| ≤ B) {α : ℝ} (hα : 0 < α) {S : Matrix I I ℝ} (idx : Fin (T + 1) → Fin k → I)
    (hidx : ∀ i, ∃ t b, idx t b = i) (h0 : ∀ b i, S (idx 0 b) i = 0 ∧ S i (idx 0 b) = 0)
    (hrec : ∀ (t r : Fin T) b b', S (idx t.succ b) (idx r.succ b') =
      α * ∫ ω, ∑ l, sa s a t ω.1 (fun l b => ω.2 l (idx t.castSucc b)) l b * sa s a r ω.1 (fun l b => ω.2 l (idx r.castSucc b)) l b'
        ∂(ζ.prod (Measure.pi fun _ : Fin L => multivariateGaussian 0 S))) :
    ∃ (J : ℕ) (V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) (e : Fin J → ℝ) (C : Fin k → Fin J → ℝ), OrthoFam ζ V e ∧
      (∀ φ : 𝒵 × (Fin L → Fin k → ℝ) → ℝ, Measurable φ → ∫ ω, φ (ω.1, idealF V (√α)⁻¹ C ω) ∂sampLaw ζ L J =
        ∫ ω, φ (ω.1, fun l b => sa s a (T - 1) ω.1 (fun l b => ω.2 l (idx ⟨T - 1, by omega⟩ b)) l b + ω.2 l (idx (Fin.last T) b))
          ∂(ζ.prod (Measure.pi fun _ : Fin L => multivariateGaussian 0 S))) ∧
      ∑ b, ∑ j, C b j ^ 2 = ∑ b, S (idx (Fin.last T) b) (idx (Fin.last T) b) := by
  -- the realisation
  have hs2 : ∀ (t : Fin T) (C : Fin (T * k) → Fin (T * k) → ℝ) l b, MemLp (fun ω => sa s a t ω.1 (Pf (Dc C t.castSucc) ω) l b) 2 (sampLaw ζ L (T * k)) := fun t C l b => by
    obtain ⟨B, hB⟩ := hB t t.2
    refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) _ (ae_of_all _ fun ω => sa_bdd a hB _ _ _ _)
    exact (measurable_pi_apply b).comp ((measurable_pi_apply l).comp ((measurable_sa a (hs t t.2)).comp (measurable_fst.prodMk (measurable_Pf _))))
  obtain ⟨V, e, C, hV, h3, h4⟩ := se_core a hs hs2 hα
  obtain ⟨hPSD, hcov⟩ := se_identify (ζ := ζ) a hs hB hα idx hidx h0 hrec C h4
  -- conclusion
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have hlast : (Fin.last T').succ = Fin.last (T' + 1) := rfl
  refine ⟨(T' + 1) * k, V, e, fun b => C (ix (T' + 1) k (Fin.last T', b)), hV, fun φ hφ => ?_, ?_⟩
  · have hψ : Measurable fun q : 𝒵 × (Fin L → Bool × Fin k → ℝ) => φ (q.1, fun l b => sa s a T' q.1 (fun l b => q.2 l (true, b)) l b + q.2 l (false, b)) := by
      refine hφ.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => Measurable.add ?_ (by fun_prop)))
      exact (measurable_pi_apply b).comp ((measurable_pi_apply l).comp ((measurable_sa a (hs T' (Nat.lt_succ_self _))).comp (measurable_fst.prodMk (by fun_prop))))
    let u : Bool → Fin (T' + 1 + 1) := fun q => if q then (Fin.last T').castSucc else Fin.last (T' + 1)
    have h5 := law_eq (L := L) ζ hPSD (fun q : Bool × Fin k => idx (u q.1) q.2) (fun q => Dc C (u q.1) q.2)
      (fun q q' => hcov _ _ _ _) hψ
    refine Eq.trans (integral_congr_ae ?_) h5.symm
    filter_upwards [h3 (Fin.last T')] with ω hω
    rw [hω]; rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [hcov _ _]
    exact Finset.sum_congr rfl fun j _ => pow_two _

end SE

end Explore

end GaussianComparison.Attention
