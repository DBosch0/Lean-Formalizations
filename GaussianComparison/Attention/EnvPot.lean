/-
Paper IV, `app:lb`, Steps 5–6: the Moreau envelope and the Gordon potential.

**Status: proved.** The envelope is bounded, monotone in `Λ` and Lipschitz in `w`; the potential of `def:potential` is
bounded below near each point by a bracket with one fixed `β > 0` (`br_near`), and the infimum over `Λ` is controlled by a
finite grid (`grid_inf`).
-/
import GaussianComparison.Attention.AchAttn
import GaussianComparison.Attention.GordonLag

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory

noncomputable section

namespace GaussianComparison.Attention

open Explore

variable (P : Params)

/-- `min_h [g(h, h*) + Λ|h − w|²]`. -/
def env (Λ : ℝ) (hs w : Fin 2 → ℝ) : ℝ := sInf (Set.range fun h : Fin 2 → ℝ => gLoss P h hs + Λ * ∑ l, (h l - w l) ^ 2)

lemma env_term_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs w h : Fin 2 → ℝ) : 0 ≤ gLoss P h hs + Λ * ∑ l, (h l - w l) ^ 2 :=
  add_nonneg (gLoss_nonneg P _ _) (mul_nonneg hΛ (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma env_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs w h : Fin 2 → ℝ) : env P Λ hs w ≤ gLoss P h hs + Λ * ∑ l, (h l - w l) ^ 2 :=
  csInf_le ⟨0, by rintro _ ⟨h, rfl⟩; exact env_term_nonneg P hΛ hs w h⟩ ⟨h, rfl⟩

lemma le_env {Λ a : ℝ} {hs w : Fin 2 → ℝ} (h : ∀ h, a ≤ gLoss P h hs + Λ * ∑ l, (h l - w l) ^ 2) : a ≤ env P Λ hs w :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)

lemma env_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs w : Fin 2 → ℝ) : 0 ≤ env P Λ hs w := le_env P fun h => env_term_nonneg P hΛ hs w h

lemma env_le_loss {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs w : Fin 2 → ℝ) : env P Λ hs w ≤ gLoss P w hs := by
  simpa using env_le P hΛ hs w w

lemma env_le_two {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs w : Fin 2 → ℝ) : env P Λ hs w ≤ 2 * P.σ ^ 2 := (env_le_loss P hΛ hs w).trans (gLoss_le P _ _)

lemma env_mono {Λ Λ' : ℝ} (hΛ : 0 ≤ Λ) (h : Λ ≤ Λ') (hs w : Fin 2 → ℝ) : env P Λ hs w ≤ env P Λ' hs w :=
  le_env P fun x => (env_le P hΛ hs w x).trans (by
    have : 0 ≤ ∑ l, (x l - w l) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith)

/-- The Lipschitz constant of the envelope. -/
def envL (Λ : ℝ) : ℝ := 3 * (√(2 * P.σ ^ 2) * √Λ)

lemma envL_nonneg (Λ : ℝ) : 0 ≤ envL P Λ := by unfold envL; positivity

lemma env_lip_aux {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs w w' : Fin 2 → ℝ) :
    env P Λ hs w' ≤ env P Λ hs w + envL P Λ * √(∑ l, (w l - w' l) ^ 2) := by
  rw [← sub_le_iff_le_add]
  refine le_env P fun h => ?_
  rw [sub_le_iff_le_add]
  set a := √(2 * P.σ ^ 2) with ha
  set k := √Λ with hk
  set δ := √(∑ l, (w l - w' l) ^ 2) with hδ
  set s := √(∑ l, (h l - w l) ^ 2) with hs'
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 2 * P.σ ^ 2 := Real.sq_sqrt (by positivity)
  have hk2 : k ^ 2 = Λ := Real.sq_sqrt hΛ
  have hδ2 : δ ^ 2 = ∑ l, (w l - w' l) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hs2 : s ^ 2 = ∑ l, (h l - w l) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hg := gLoss_nonneg P h hs
  have hL : envL P Λ * δ = 3 * (a * (k * δ)) := by unfold envL; ring
  rw [hL, ← hs2]
  have e0 : Λ * s ^ 2 = k ^ 2 * s ^ 2 := by rw [hk2]
  have e1 : 0 ≤ k ^ 2 * s ^ 2 := by positivity
  have hkδ : 0 ≤ k * δ := by positivity
  have hks : 0 ≤ k * s := by positivity
  have hakδ : 0 ≤ a * (k * δ) := by positivity
  rcases le_total a (k * s) with h1 | h1
  · have := env_le_two P hΛ hs w'
    have h2 : a ^ 2 ≤ (k * s) ^ 2 := by gcongr
    have h3 : (k * s) ^ 2 = k ^ 2 * s ^ 2 := by ring
    linarith
  rcases le_total a (k * δ) with h2 | h2
  · have := env_le_two P hΛ hs w'
    have h3 : a * a ≤ a * (k * δ) := mul_le_mul_of_nonneg_left h2 ha0
    have h4 : a ^ 2 = a * a := by ring
    linarith
  have hcs : ∑ l, (h l - w' l) ^ 2 ≤ s ^ 2 + 2 * (s * δ) + δ ^ 2 := by
    have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun l => h l - w l) (fun l => w l - w' l)
    have h4 : ∑ l, (h l - w' l) ^ 2 = ∑ l, (h l - w l) ^ 2 + 2 * ∑ l, (h l - w l) * (w l - w' l) + ∑ l, (w l - w' l) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h4, ← hs2, ← hδ2]
    linarith
  refine (env_le P hΛ hs w' h).trans ?_
  have h5 := mul_le_mul_of_nonneg_left hcs hΛ
  have h6 : (k * s) * (k * δ) ≤ a * (k * δ) := mul_le_mul_of_nonneg_right h1 hkδ
  have h7 : (k * δ) * (k * δ) ≤ a * (k * δ) := mul_le_mul_of_nonneg_right h2 hkδ
  have h8 : Λ * (s ^ 2 + 2 * (s * δ) + δ ^ 2) = k ^ 2 * s ^ 2 + 2 * ((k * s) * (k * δ)) + (k * δ) * (k * δ) := by rw [← hk2]; ring
  linarith

lemma env_lip {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs w w' : Fin 2 → ℝ) :
    |env P Λ hs w - env P Λ hs w'| ≤ envL P Λ * √(∑ l, (w l - w' l) ^ 2) := by
  have h1 := env_lip_aux P hΛ hs w w'
  have h2 := env_lip_aux P hΛ hs w' w
  have h3 : ∑ l, (w' l - w l) ^ 2 = ∑ l, (w l - w' l) ^ 2 := Finset.sum_congr rfl fun _ _ => by ring
  rw [h3] at h2
  rw [abs_le]; constructor <;> linarith

lemma measurable_env {Λ : ℝ} (hΛ : 0 ≤ Λ) : Measurable fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => env P Λ q.1 q.2 := by
  refine measurable_of_Iio fun c => ?_
  have h : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => env P Λ q.1 q.2) ⁻¹' Set.Iio c =
      ⋃ h : Fin 2 → ℝ, {q | gLoss P h q.1 + Λ * ∑ l, (h l - q.2 l) ^ 2 < c} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hq
      obtain ⟨_, ⟨h, rfl⟩, hh⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hq
      exact ⟨h, hh⟩
    · rintro ⟨h, hh⟩; exact (env_le P hΛ _ _ h).trans_lt hh
  rw [h]
  refine (isOpen_iUnion fun h => isOpen_lt ?_ continuous_const).measurableSet
  have h1 : Continuous fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (h, q.1) := by fun_prop
  have h2 : Continuous fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P h q.1 :=
    Continuous.comp (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P p.1 p.2) (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (h, q.1)) (continuous_gLoss P) h1
  exact h2.add (by fun_prop)

/-! ### The averaged envelope -/

/-- The noise of one sample: `(z, h)`. -/
abbrev Xi := (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ)

/-- The law of `(z, h)`. -/
abbrev xiLaw : Measure Xi := zLaw.prod (gaussV (E := Fin 2) 1)

/-- The Gaussian field `w` with `h` separate from `z`; `p = (θ', m, ρ)`, `ρ = √Q_w`. -/
def wp (p : ℝ × ℝ × ℝ) (ξ : Xi) : Fin 2 → ℝ := fun l => bvec P p.1 p.2.1 ξ.1 l + p.2.2 * ξ.2 l

/-- The envelope at one sample. -/
def eS (Λ : ℝ) (p : ℝ × ℝ × ℝ) (ξ : Xi) : ℝ := env P Λ (hstar P ξ.1) (wp P p ξ)

/-- Its mean. -/
def Me (Λ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := ∫ ξ, eS P Λ p ξ ∂xiLaw

/-- The random Lipschitz constant in `p`. -/
def eLip (Λ : ℝ) (ξ : Xi) : ℝ := envL P Λ * ∑ l, (1 + P.σ * |ξ.1 (0, l)| + P.σ * |ξ.1 (1, l)| + |ξ.2 l|)

lemma eLip_nonneg (Λ : ℝ) (ξ : Xi) : 0 ≤ eLip P Λ ξ := by
  have := envL_nonneg P Λ
  have := P.hσ
  unfold eLip; positivity

lemma eS_lip {Λ : ℝ} (hΛ : 0 ≤ Λ) (p p' : ℝ × ℝ × ℝ) (ξ : Xi) : |eS P Λ p ξ - eS P Λ p' ξ| ≤ eLip P Λ ξ * dist p p' := by
  refine (env_lip P hΛ _ _ _).trans ?_
  unfold eLip; rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (envL_nonneg P Λ)
  have hσ := P.hσ
  have d1 : |p.1 - p'.1| ≤ dist p p' := by rw [← Real.dist_eq]; exact le_max_left _ _
  have d2 : |p.2.1 - p'.2.1| ≤ dist p p' := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have d3 : |p.2.2 - p'.2.2| ≤ dist p p' := by rw [← Real.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hl : ∀ l, |wp P p ξ l - wp P p' ξ l| ≤ (1 + P.σ * |ξ.1 (0, l)| + P.σ * |ξ.1 (1, l)| + |ξ.2 l|) * dist p p' := fun l => by
    have e : wp P p ξ l - wp P p' ξ l = (p.1 - p'.1) * (P.σ * ξ.1 (0, l)) + (p.2.1 - p'.2.1) * (P.σ * ξ.1 (1, l)) + (p.2.1 - p'.2.1) * piS l + (p.2.2 - p'.2.2) * ξ.2 l := by
      simp only [wp, bvec, hExpl]; ring
    have hπ : |piS l| = 1 := by unfold piS; split_ifs <;> simp
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    simp only [abs_mul, hπ, abs_of_pos hσ, mul_one]
    have a1 := mul_le_mul_of_nonneg_right d1 (show 0 ≤ P.σ * |ξ.1 (0, l)| by positivity)
    have a2 := mul_le_mul_of_nonneg_right d2 (show 0 ≤ P.σ * |ξ.1 (1, l)| by positivity)
    have a3 := mul_le_mul_of_nonneg_right d3 (abs_nonneg (ξ.2 l))
    linarith
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun l _ => hl l)
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  nlinarith [sq_abs (wp P p ξ 0 - wp P p' ξ 0), sq_abs (wp P p ξ 1 - wp P p' ξ 1), mul_nonneg (abs_nonneg (wp P p ξ 0 - wp P p' ξ 0)) (abs_nonneg (wp P p ξ 1 - wp P p' ξ 1))]

lemma measurable_eS {Λ : ℝ} (hΛ : 0 ≤ Λ) (p : ℝ × ℝ × ℝ) : Measurable (eS P Λ p) := by
  have h1 : Measurable fun ξ : Xi => hstar P ξ.1 := measurable_pi_iff.2 fun l => by unfold hstar; fun_prop
  have h2 : Measurable fun ξ : Xi => wp P p ξ := measurable_pi_iff.2 fun l => by unfold wp bvec hExpl; fun_prop
  exact Measurable.comp (g := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => env P Λ q.1 q.2) (f := fun ξ : Xi => (hstar P ξ.1, wp P p ξ)) (measurable_env P hΛ) (h1.prodMk h2)

lemma eS_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (p : ℝ × ℝ × ℝ) (ξ : Xi) : 0 ≤ eS P Λ p ξ := env_nonneg P hΛ _ _

lemma eS_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (p : ℝ × ℝ × ℝ) (ξ : Xi) : eS P Λ p ξ ≤ 2 * P.σ ^ 2 := env_le_two P hΛ _ _

lemma memLp_eS {Λ : ℝ} (hΛ : 0 ≤ Λ) (p : ℝ × ℝ × ℝ) : MemLp (eS P Λ p) 2 xiLaw :=
  MemLp.of_bound (measurable_eS P hΛ p).aestronglyMeasurable (2 * P.σ ^ 2) (ae_of_all _ fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (eS_nonneg P hΛ p ξ)]; exact eS_le P hΛ p ξ)

lemma integrable_eS {Λ : ℝ} (hΛ : 0 ≤ Λ) (p : ℝ × ℝ × ℝ) : Integrable (eS P Λ p) xiLaw := (memLp_eS P hΛ p).integrable one_le_two

lemma memLp_eLip (Λ : ℝ) : MemLp (eLip P Λ) 2 xiLaw := by
  have a : ∀ e : Fin 2 × Fin 2, MemLp (fun ξ : Xi => |ξ.1 e|) 2 xiLaw := fun e =>
    ((memLp_coord (E := Fin 2 × Fin 2) 1 e).comp_measurePreserving measurePreserving_fst).norm
  have b : ∀ l : Fin 2, MemLp (fun ξ : Xi => |ξ.2 l|) 2 xiLaw := fun l =>
    ((memLp_coord (E := Fin 2) 1 l).comp_measurePreserving measurePreserving_snd).norm
  have c : ∀ l : Fin 2, MemLp (fun ξ : Xi => 1 + P.σ * |ξ.1 (0, l)| + P.σ * |ξ.1 (1, l)| + |ξ.2 l|) 2 xiLaw := fun l =>
    (((memLp_const 1).add ((a (0, l)).const_mul P.σ)).add ((a (1, l)).const_mul P.σ)).add (b l)
  exact (memLp_finsetSum Finset.univ fun l _ => c l).const_mul _

lemma Me_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (p : ℝ × ℝ × ℝ) : 0 ≤ Me P Λ p := integral_nonneg fun ξ => eS_nonneg P hΛ p ξ

lemma Me_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (p : ℝ × ℝ × ℝ) : Me P Λ p ≤ 2 * P.σ ^ 2 := by
  have h := integral_mono (integrable_eS P hΛ p) (integrable_const (2 * P.σ ^ 2)) fun ξ => eS_le P hΛ p ξ
  simpa [Me] using h

lemma Me_lip {Λ : ℝ} (hΛ : 0 ≤ Λ) (p p' : ℝ × ℝ × ℝ) : |Me P Λ p - Me P Λ p'| ≤ (∫ ξ, eLip P Λ ξ ∂xiLaw) * dist p p' := by
  unfold Me
  rw [← integral_sub (integrable_eS P hΛ p) (integrable_eS P hΛ p')]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_mul_const]
  exact integral_mono ((integrable_eS P hΛ p).sub (integrable_eS P hΛ p')).abs (((memLp_eLip P Λ).integrable one_le_two).mul_const _) fun ξ => eS_lip P hΛ p p' ξ

lemma continuous_Me {Λ : ℝ} (hΛ : 0 ≤ Λ) : Continuous (Me P Λ) := by
  set L := ∫ ξ, eLip P Λ ξ ∂xiLaw
  have hL : 0 ≤ L := integral_nonneg fun ξ => eLip_nonneg P Λ ξ
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun p p' => by rw [Real.dist_eq]; exact Me_lip P hΛ p p').continuous

/-- Rotation of `(z₂, h)`: the averaged envelope is `M_Λ` of `def:potential`. -/
lemma Me_eq {Λ : ℝ} (hΛ : 0 ≤ Λ) (th m : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : Me P Λ (th, m, ρ) = Menv P Λ th m (ρ ^ 2) := by
  have hσ := P.hσ
  set s := √(P.σ ^ 2 * m ^ 2 + ρ ^ 2) with hs
  have hs2 : s ^ 2 = P.σ ^ 2 * m ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  have hw : ∀ z l, wvec P th m (ρ ^ 2) z l = piS l * m + P.σ * th * z (0, l) + s * z (1, l) := fun z l => by
    have e1 : qC P th m (ρ ^ 2) - thC P th ^ 2 / P.σ ^ 2 = P.σ ^ 2 * m ^ 2 + ρ ^ 2 := by unfold qC thC; field_simp; ring
    unfold wvec; rw [e1, ← hs]; unfold thC; field_simp
  -- the rotation
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ s * a = P.σ * m ∧ s * b = ρ := by
    rcases eq_or_ne s 0 with h0 | h0
    · refine ⟨1, 0, by norm_num, ?_, ?_⟩
      · rw [h0] at hs2 ⊢; have : (P.σ * m) ^ 2 = 0 := by nlinarith [sq_nonneg (P.σ * m), sq_nonneg ρ]
        rw [zero_mul]; exact (pow_eq_zero_iff two_ne_zero |>.1 this).symm
      · rw [h0] at hs2 ⊢; have : ρ ^ 2 = 0 := by nlinarith [sq_nonneg (P.σ * m), sq_nonneg ρ]
        rw [zero_mul]; exact (pow_eq_zero_iff two_ne_zero |>.1 this).symm
    · refine ⟨P.σ * m / s, ρ / s, ?_, by field_simp, by field_simp⟩
      field_simp; rw [hs2]
  let T : Matrix (Fin 2 × Fin 2) ((Fin 2 × Fin 2) ⊕ Fin 2) ℝ := fun x y =>
    Sum.elim (fun y => if x = y then (if x.1 = 0 then 1 else a) else 0) (fun y => if x.1 = 0 then 0 else if x.2 = y then b else 0) y
  have tl : ∀ x y, T x (Sum.inl y) = if x = y then (if x.1 = 0 then 1 else a) else 0 := fun _ _ => rfl
  have tr : ∀ x y, T x (Sum.inr y) = if x.1 = 0 then 0 else if x.2 = y then b else 0 := fun _ _ => rfl
  have hT : T * Tᵀ = 1 := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply, tl, tr, Fintype.sum_prod_type, Fin.sum_univ_two]
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> simp [Matrix.one_apply] <;> nlinarith
  have hmp := (GaussianComparison.Limit.measurePreserving_lin T hT).comp (measurePreserving_sumPiEquivProdPi_symm (fun _ : (Fin 2 × Fin 2) ⊕ Fin 2 => gaussianReal 0 1))
  have hφ : Measurable fun z : Fin 2 × Fin 2 → ℝ => env P Λ (hstar P z) (wvec P th m (ρ ^ 2) z) := by
    have h1 : Measurable fun z : Fin 2 × Fin 2 → ℝ => hstar P z := measurable_pi_iff.2 fun l => by unfold hstar; fun_prop
    have h2 : Measurable fun z : Fin 2 × Fin 2 → ℝ => wvec P th m (ρ ^ 2) z := measurable_pi_iff.2 fun l => by unfold wvec; fun_prop
    exact Measurable.comp (g := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => env P Λ q.1 q.2) (f := fun z => (hstar P z, wvec P th m (ρ ^ 2) z)) (measurable_env P hΛ) (h1.prodMk h2)
  have hint := integral_map (μ := xiLaw) hmp.measurable.aemeasurable (f := fun z => env P Λ (hstar P z) (wvec P th m (ρ ^ 2) z)) hφ.aestronglyMeasurable
  have hme := hmp.map_eq
  rw [show Menv P Λ th m (ρ ^ 2) = ∫ z, env P Λ (hstar P z) (wvec P th m (ρ ^ 2) z) ∂zLaw from rfl]
  have hme' : ∫ z, env P Λ (hstar P z) (wvec P th m (ρ ^ 2) z) ∂zLaw = ∫ z, env P Λ (hstar P z) (wvec P th m (ρ ^ 2) z) ∂(xiLaw.map
      ((fun x : (Fin 2 × Fin 2) ⊕ Fin 2 → ℝ => T *ᵥ x) ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin 2 × Fin 2) ⊕ Fin 2 => ℝ).symm)) :=
    congrArg (fun μ : Measure (Fin 2 × Fin 2 → ℝ) => ∫ z, env P Λ (hstar P z) (wvec P th m (ρ ^ 2) z) ∂μ) hme.symm
  refine Eq.trans ?_ (hme'.trans hint).symm
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have hval : ∀ x : Fin 2 × Fin 2, ((fun x : (Fin 2 × Fin 2) ⊕ Fin 2 → ℝ => T *ᵥ x) ∘ (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin 2 × Fin 2) ⊕ Fin 2 => ℝ).symm) ξ x =
      (if x.1 = 0 then 1 else a) * ξ.1 x + (if x.1 = 0 then 0 else b * ξ.2 x.2) := fun x => by
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, tl, tr]
    have e1 : ∀ x, (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin 2 × Fin 2) ⊕ Fin 2 => ℝ).symm ξ (Sum.inl x) = ξ.1 x := fun x => rfl
    have e2 : ∀ x, (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin 2 × Fin 2) ⊕ Fin 2 => ℝ).symm ξ (Sum.inr x) = ξ.2 x := fun x => rfl
    simp only [e1, e2]
    congr 1
    · simp
    · by_cases h : x.1 = 0 <;> simp [h]
  change env P Λ (hstar P ξ.1) (wp P (th, m, ρ) ξ) = env P Λ (hstar P _) (wvec P th m (ρ ^ 2) _)
  congr 1
  · funext l; unfold hstar; rw [hval]; simp
  · funext l; rw [hw, hval, hval]
    simp only [wp, bvec, hExpl, ← hb]
    simp only [if_true, one_mul, add_zero, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
    linear_combination (-(ξ.1 (1, l))) * ha

end GaussianComparison.Attention
