import GaussianComparison.Attention.AmpK
import GaussianComparison.Attention.AmpUB

/-! Existence and uniqueness of the finite state evolution, including singular covariances. -/
open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
noncomputable section
namespace GaussianComparison.Attention
open Explore
set_option maxHeartbeats 1600000

namespace Explore
variable {𝒵 : Type} [MeasurableSpace 𝒵] {ζ : Measure 𝒵} [IsProbabilityMeasure ζ]
  {I : Type} [Fintype I] [DecidableEq I] {L k T : ℕ}

theorem se_solution {s : ℕ → 𝒵 → (Fin L → Fin k → ℝ) → Fin L → Fin k → ℝ} (a : ℕ → Fin k → Fin k → ℝ)
    (hs : ∀ t < T, Measurable fun q : 𝒵 × (Fin L → Fin k → ℝ) => s t q.1 q.2)
    (hB : ∀ t < T, ∃ B, ∀ z P l b, |s t z P l b| ≤ B) {α : ℝ} (hα : 0 < α) (idx : Fin (T + 1) → Fin k → I)
    (hidx : ∀ i, ∃ t b, idx t b = i)
    (time : I → Fin (T + 1)) (col : I → Fin k)
    (ht : ∀ t b, time (idx t b) = t) (hb : ∀ t b, col (idx t b) = b) :
    ∃! S : Matrix I I ℝ, (∀ b i, S (idx 0 b) i = 0 ∧ S i (idx 0 b) = 0) ∧
      ∀ (t r : Fin T) b b', S (idx t.succ b) (idx r.succ b') =
      α * ∫ ω, ∑ l, sa s a t ω.1 (fun l b => ω.2 l (idx t.castSucc b)) l b * sa s a r ω.1 (fun l b => ω.2 l (idx r.castSucc b)) l b'
        ∂(ζ.prod (Measure.pi fun _ : Fin L => multivariateGaussian 0 S)) := by
  have hs2 : ∀ (t : Fin T) (C : Fin (T * k) → Fin (T * k) → ℝ) l b, MemLp (fun ω => sa s a t ω.1 (Pf (Dc C t.castSucc) ω) l b) 2 (sampLaw ζ L (T * k)) := fun t C l b => by
    obtain ⟨B, hB⟩ := hB t t.2
    refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) _ (ae_of_all _ fun ω => sa_bdd a hB _ _ _ _)
    exact (measurable_pi_apply b).comp ((measurable_pi_apply l).comp ((measurable_sa a (hs t t.2)).comp (measurable_fst.prodMk (measurable_Pf _))))
  obtain ⟨V, e, C, hV, h3, h4⟩ := se_core a hs hs2 hα
  let D : Matrix I (Fin (T * k)) ℝ := Matrix.of fun i => Dc C (time i) (col i)
  let S := D * D.conjTranspose
  have hp : S.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose D
  have hcov : ∀ t r b b', S (idx t b) (idx r b') = ∑ j, Dc C t b j * Dc C r b' j := by
    intro t r b b'
    simp [S, D, Matrix.mul_apply, Function.swap, ht, hb]
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro b i
    obtain ⟨r, c, rfl⟩ := hidx i
    simp [hcov, Dc]
  · intro t r b b'
    rw [hcov, h4]
    congr 1
    let u : Bool → Fin (T + 1) := fun q => if q then t.castSucc else r.castSucc
    have hφ : Measurable fun q : 𝒵 × (Fin L → Bool × Fin k → ℝ) =>
        ∑ l, sa s a t q.1 (fun l b => q.2 l (true, b)) l b * sa s a r q.1 (fun l b => q.2 l (false, b)) l b' := by
      refine Finset.measurable_sum _ fun l _ => Measurable.mul ?_ ?_
      · exact (measurable_pi_apply b).comp ((measurable_pi_apply l).comp ((measurable_sa a (hs t t.2)).comp (measurable_fst.prodMk (by fun_prop))))
      · exact (measurable_pi_apply b').comp ((measurable_pi_apply l).comp ((measurable_sa a (hs r r.2)).comp (measurable_fst.prodMk (by fun_prop))))
    exact (law_eq ζ hp (fun q : Bool × Fin k => idx (u q.1) q.2)
      (fun q => Dc C (u q.1) q.2) (fun q q' => hcov _ _ _ _) hφ).symm
  · intro S' h
    have hc := (se_identify (ζ := ζ) a hs hB hα idx hidx h.1 h.2 C h4).2
    ext i j
    obtain ⟨t, b, rfl⟩ := hidx i
    obtain ⟨r, b', rfl⟩ := hidx j
    rw [hc, hcov]

end Explore

theorem isSE_unique {α : ℝ} (hα : 0 < α) (T : ℕ) (a : ℕ → ℝ) (s : ℕ → (Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hsm : ∀ t < T, Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) => s t q.1 q.2)) (hsb : ∀ t < T, ∃ B, ∀ p z l, |s t p z l| ≤ B) :
    ∃! K, IsSE α T K a s := by
  let s' : ℕ → (Fin 2 × Fin 2 → ℝ) → (Fin 2 → Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun t z P l _ => s t (fun l => P l 0) z l
  let a' : ℕ → Fin 1 → Fin 1 → ℝ := fun t _ _ => a t
  have hs' : ∀ t < T, Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ) => s' t q.1 q.2 := fun t ht => by
    have h1 : Measurable fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ) => ((fun l => q.2 l 0 : Fin 2 → ℝ), q.1) := by fun_prop
    exact measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun _ => (measurable_pi_apply l).comp ((hsm t ht).comp h1)
  have hB : ∀ t < T, ∃ B, ∀ z P l b, |s' t z P l b| ≤ B := fun t ht => by
    obtain ⟨B, hB⟩ := hsb t ht
    exact ⟨B, fun z P l b => hB _ _ _⟩
  have hsa : ∀ t z (Q : Fin 2 → Fin 1 → ℝ) l b, sa s' a' t z Q l b = s t (fun l => Q l 0) z l * a t := fun t z Q l b => by
    simp [sa, s', a']
  obtain ⟨K, h, hu⟩ := se_solution (ζ := zLaw) a' hs' hB hα (fun t _ => t)
    (fun i => ⟨i, 0, rfl⟩) id (fun _ => 0) (fun _ _ => rfl) (fun _ b => Subsingleton.elim _ b)
  have heq : ∀ (K : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) (t r : Fin T) (b b' : Fin 1),
      α * ∫ ω, ∑ l, sa s' a' t ω.1 (fun l _ => ω.2 l t.castSucc) l b * sa s' a' r ω.1 (fun l _ => ω.2 l r.castSucc) l b'
        ∂(zLaw.prod (Measure.pi fun _ : Fin 2 => multivariateGaussian 0 K)) =
      α * a t * a r * ∫ ω, ∑ l, s t (Pat ω.2 t.castSucc) ω.1 l * s r (Pat ω.2 r.castSucc) ω.1 l ∂seLaw T K := by
    intro K t r b b'
    simp only [hsa]
    have h1 : ∀ ω : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin (T + 1))),
        ∑ l, s t (fun l => ω.2 l t.castSucc) ω.1 l * a t * (s r (fun l => ω.2 l r.castSucc) ω.1 l * a r) =
          (a t * a r) * ∑ l, s t (Pat ω.2 t.castSucc) ω.1 l * s r (Pat ω.2 r.castSucc) ω.1 l := fun ω => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      change s t (Pat ω.2 t.castSucc) ω.1 l * a t * (s r (Pat ω.2 r.castSucc) ω.1 l * a r) = _; ring
    simp_rw [h1]
    rw [integral_const_mul]
    unfold seLaw; ring
  exact ⟨K, ⟨h.1 0, fun t r => (h.2 t r 0 0).trans (heq K t r 0 0)⟩,
    fun K' h' => hu K' ⟨fun _ => h'.1, fun t r b b' => (h'.2 t r).trans (heq K' t r b b').symm⟩⟩

variable (M : GenModel)

theorem isSEk_unique {α : ℝ} (hα : 0 < α) (T : ℕ) (a : ℕ → Matrix (Fin M.k) (Fin M.k) ℝ)
    (s : ℕ → Matrix (Fin M.L) (Fin M.k) ℝ → (Fin M.L × Fin M.s → ℝ) → Matrix (Fin M.L) (Fin M.k) ℝ)
    (hsm : ∀ t < T, Measurable (fun q : (Fin M.L → Fin M.k → ℝ) × (Fin M.L × Fin M.s → ℝ) => fun l b => s t (Matrix.of q.1) q.2 l b))
    (hsb : ∀ t < T, ∃ B, ∀ Pm z l b, |s t Pm z l b| ≤ B) :
    ∃! K, IsSEk M α T K a s := by
  let s' : ℕ → (Fin M.L × Fin M.s → ℝ) → (Fin M.L → Fin M.k → ℝ) → Fin M.L → Fin M.k → ℝ := fun t z P l b => s t (Matrix.of P) z l b
  let a' : ℕ → Fin M.k → Fin M.k → ℝ := fun t c b => a t c b
  have hs' : ∀ t < T, Measurable fun q : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → Fin M.k → ℝ) => s' t q.1 q.2 := fun t ht =>
    (hsm t ht).comp measurable_swap
  have hB : ∀ t < T, ∃ B, ∀ z P l b, |s' t z P l b| ≤ B := fun t ht => by
    obtain ⟨B, hB⟩ := hsb t ht
    exact ⟨B, fun z P l b => hB _ _ _ _⟩
  obtain ⟨S, h, hu⟩ := se_solution (ζ := gaussV (E := Fin M.L × Fin M.s) 1) a' hs' hB hα
    (fun t b => (t,b)) (fun i => ⟨i.1,i.2,rfl⟩) Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl)
  let K := fun t r => Matrix.of fun b b' => S (t,b) (r,b')
  have heq : ∀ (K : Fin (T + 1) → Fin (T + 1) → Matrix (Fin M.k) (Fin M.k) ℝ) (t r : Fin T) b b',
      (α • ((a t)ᵀ * Matrix.of (fun i j => ∫ ω, ((s t (PatK M ω.2 t.castSucc) ω.1)ᵀ *
        s r (PatK M ω.2 r.castSucc) ω.1) i j ∂seLawK M T K) * a r)) b b' =
      α * ∫ ω, ∑ l, sa s' a' t ω.1 (fun l b => ω.2 l (t.castSucc, b)) l b * sa s' a' r ω.1 (fun l b => ω.2 l (r.castSucc, b)) l b'
        ∂((gaussV (E := Fin M.L × Fin M.s) 1).prod (Measure.pi fun _ : Fin M.L => multivariateGaussian 0 (bigCov K))) := by
    intro K t r b b'
    have : IsProbabilityMeasure (seLawK M T K) := by unfold seLawK; infer_instance
    have hPm : ∀ t : Fin (T + 1), Measurable fun ω : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)) =>
        (fun l b => ω.2 l (t, b) : Fin M.L → Fin M.k → ℝ) := fun t => by fun_prop
    have hm : ∀ (t : Fin T) l c, Measurable fun ω : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)) =>
        s t (PatK M ω.2 t.castSucc) ω.1 l c := fun t l c =>
      (measurable_pi_apply c).comp ((measurable_pi_apply l).comp ((hs' t t.2).comp (measurable_fst.prodMk (hPm t.castSucc))))
    have hi : ∀ l c c', Integrable (fun ω : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)) =>
        s t (PatK M ω.2 t.castSucc) ω.1 l c * s r (PatK M ω.2 r.castSucc) ω.1 l c') (seLawK M T K) := fun l c c' => by
      obtain ⟨B, hB⟩ := hsb t t.2
      obtain ⟨B', hB'⟩ := hsb r r.2
      refine Integrable.of_bound ((hm t l c).mul (hm r l c')).aestronglyMeasurable (B * B') (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB _ _ _ _) (hB' _ _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hB (PatK M ω.2 t.castSucc) ω.1 l c))
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    congr 1
    have h2 : ∀ ω : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)),
        ∑ l, sa s' a' t ω.1 (fun l b => ω.2 l (t.castSucc, b)) l b * sa s' a' r ω.1 (fun l b => ω.2 l (r.castSucc, b)) l b' =
        ∑ c', ∑ c, (a t c b * a r c' b') * ∑ l, s t (PatK M ω.2 t.castSucc) ω.1 l c * s r (PatK M ω.2 r.castSucc) ω.1 l c' := fun ω => by
      have h4 : ∀ l, sa s' a' t ω.1 (fun l b => ω.2 l (t.castSucc, b)) l b * sa s' a' r ω.1 (fun l b => ω.2 l (r.castSucc, b)) l b' =
          ∑ c', ∑ c, (a t c b * a r c' b') * (s t (PatK M ω.2 t.castSucc) ω.1 l c * s r (PatK M ω.2 r.castSucc) ω.1 l c') := fun l => by
        unfold sa
        rw [Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
        change s t (PatK M ω.2 t.castSucc) ω.1 l c * a t c b * (s r (PatK M ω.2 r.castSucc) ω.1 l c' * a r c' b') = _; ring
      rw [Finset.sum_congr rfl fun l _ => h4 l, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    simp_rw [h2]
    have h3 : ∀ c' c, Integrable (fun ω : (Fin M.L × Fin M.s → ℝ) × (Fin M.L → EuclideanSpace ℝ (Fin (T + 1) × Fin M.k)) =>
        (a t c b * a r c' b') * ∑ l, s t (PatK M ω.2 t.castSucc) ω.1 l c * s r (PatK M ω.2 r.castSucc) ω.1 l c') (seLawK M T K) := fun c' c =>
      (integrable_finsetSum _ fun l _ => hi l c c').const_mul _
    change _ = ∫ ω, _ ∂seLawK M T K
    rw [integral_finsetSum _ fun c' _ => integrable_finsetSum _ fun c _ => h3 c' c]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [integral_finsetSum _ fun c _ => h3 c' c, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul, Matrix.transpose_apply, Matrix.of_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    ring
  refine ⟨K, ⟨fun t => ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · ext b b'; exact (h.1 b (t,b')).1
  · ext b b'; exact (h.1 b' (t,b)).2
  · intro t r
    ext b b'
    exact (h.2 t r b b').trans (heq K t r b b').symm
  · intro K' h'
    have he := hu (bigCov K') ⟨fun b i => ⟨by simp [bigCov, (h'.1 i.1).1], by simp [bigCov, (h'.1 i.1).2]⟩,
      fun t r b b' => (congrFun (congrFun (h'.2 t r) b) b').trans (heq K' t r b b')⟩
    funext t r
    ext b b'
    exact congrFun (congrFun he (t,b)) (r,b')

end GaussianComparison.Attention
