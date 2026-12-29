/-
Paper V, `app:cavity`, `lem:cavconc`: the free energy of the cavity system fluctuates by `O(√p)` (`H_dev`), jointly over the
cascade, the Gaussian array and the Poisson number of rows.

* over the cascade: `Hl_dev`;
* over the array, at a fixed number of rows: the Gaussian Poincaré inequality (`gauss_dev`);
* over the number of rows: one more row changes the mean by `O(1)` (`casc_fresh`), and `E|n − N| ≤ √N`.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavTree
import GaussianComparison.Cascade.CavPois

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-! ### Rows -/

/-- The coefficients of `(y_i(R))_a`. -/
def yc (B : CavB k m) (s : ℝ) {p : ℕ} (c : Fin p → Fin m) (i : ℕ) (a : Fin k) : (ℕ × ℕ) →₀ ℝ :=
  ∑ j : Fin p, Finsupp.single (i, (j : ℕ)) (s * B.V (c j) a)

lemma y_eq (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) (i : ℕ) (a : Fin k) : B.y s g c i a = lc g (yc B s c i a) := by
  unfold yc CavB.y
  rw [map_sum]
  simp only [lc_single, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma yc_dot (c c' : Fin p → Fin m) (i i' : ℕ) (a a' : Fin k) :
    lc (yc B s c i a) (yc B s c' i' a') = if i = i' then s ^ 2 * ∑ j, B.V (c j) a * B.V (c' j) a' else 0 := by
  unfold yc
  rw [map_sum]
  simp only [lc_single, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : i = i'
  · subst h
    simp only [true_and, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun j' _ hj => by rw [if_neg (fun h => hj (Fin.ext h))]) (by simp), if_pos rfl]; ring
  · simp [h]

/-- The exponential moments of the norm of a Gaussian vector. -/
lemma exp_norm {J : Type} [Countable J] (f : Fin k → J →₀ ℝ) {v x : ℝ} (hv : ∀ a, lc (f a) (f a) ≤ v) :
    Integrable (fun ξ : J → ℝ => exp (|x| * ‖fun a => lc ξ (f a)‖)) (gInf J) ∧
      ∫ ξ : J → ℝ, exp (|x| * ‖fun a => lc ξ (f a)‖) ∂gInf J ≤ 1 + k * (2 * exp (x ^ 2 * v / 2)) := by
  have h1 := fun a => lc_exp (f a) (s := |x|) (hv a)
  have hb : ∀ ξ : J → ℝ, exp (|x| * ‖fun a => lc ξ (f a)‖) ≤ 1 + ∑ a, exp (|x| * |lc ξ (f a)|) := fun ξ => by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · have : (fun a => lc ξ (f a)) = 0 := funext fun a => hk.elim a
      rw [this]; simp
    · obtain ⟨a, ha⟩ := Finite.exists_max fun a => |lc ξ (f a)|
      have h2 : ‖fun a => lc ξ (f a)‖ ≤ |lc ξ (f a)| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 ha
      have h3 := Finset.single_le_sum (f := fun a => exp (|x| * |lc ξ (f a)|)) (fun _ _ => (exp_pos _).le) (mem_univ a)
      have h4 := exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 (abs_nonneg x))
      linarith
  have i1 : Integrable (fun ξ : J → ℝ => 1 + ∑ a, exp (|x| * |lc ξ (f a)|)) (gInf J) :=
    (integrable_const (1 : ℝ)).add (integrable_finsetSum univ (f := fun a (ξ : J → ℝ) => exp (|x| * |lc ξ (f a)|)) fun a _ => (h1 a).1)
  have i0 : Integrable (fun ξ : J → ℝ => exp (|x| * ‖fun a => lc ξ (f a)‖)) (gInf J) := by
    refine i1.mono' ?_ (Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hb ξ)
    have : Measurable fun ξ : J → ℝ => fun a => lc ξ (f a) := measurable_pi_iff.2 fun a => measurable_lc _
    exact ((this.norm.const_mul _).exp).aestronglyMeasurable
  refine ⟨i0, (integral_mono i0 i1 hb).trans ?_⟩
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun a _ => (h1 a).1), integral_finsetSum _ fun a _ => (h1 a).1]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine add_le_add le_rfl ((Finset.sum_le_sum fun a _ => (h1 a).2).trans (le_of_eq ?_))
  simp [sq_abs]

/-- The scale is at most `p^{−1/2}`. -/
def SOK (s : ℝ) (p : ℕ) : Prop := s ^ 2 * p ≤ 1

lemma yc_le (hB : B.OK) (hs : SOK s p) (c : Fin p → Fin m) (i : ℕ) (a : Fin k) : lc (yc B s c i a) (yc B s c i a) ≤ 1 := by
  rw [yc_dot, if_pos rfl]
  refine le_trans (mul_le_mul_of_nonneg_left (b := ∑ j, B.V (c j) a * B.V (c j) a) (c := (p : ℝ)) ?_ (sq_nonneg s)) hs
  refine (Finset.sum_le_sum fun j _ => ?_).trans (le_of_eq (by simp : ∑ _j : Fin p, (1 : ℝ) = p))
  have := abs_le.1 (V_abs hB (c j) a); nlinarith

lemma y_norm (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) (i : ℕ) : B.y s g c i = fun a => lc g (yc B s c i a) := funext fun a => y_eq g c i a

/-- The constant for one row. -/
def Crow (B : CavB k m) : ℝ := exp (B.lam * |B.u 0|) * (1 + k * (2 * exp ((B.lam * B.L) ^ 2 * 1 / 2)))

lemma u_le (hB : B.OK) (y : Fin k → ℝ) : |B.u y| ≤ |B.u 0| + B.L * ‖y‖ := by
  have := hB.hu.t1 0 y; rw [zero_add] at this
  have := abs_sub_abs_le_abs_sub (B.u y) (B.u 0); linarith

lemma row_exp (hB : B.OK) (hs : SOK s p) (c : Fin p → Fin m) (i : ℕ) :
    Integrable (fun g : ℕ × ℕ → ℝ => exp |(-B.lam * B.u (B.y s g c i))|) (gInf (ℕ × ℕ)) ∧
      ∫ g : ℕ × ℕ → ℝ, exp |(-B.lam * B.u (B.y s g c i))| ∂gInf (ℕ × ℕ) ≤ Crow B := by
  obtain ⟨i1, h1⟩ := exp_norm (fun a => yc B s c i a) (v := 1) (x := B.lam * B.L) fun a => yc_le hB hs c i a
  have hl := hB.hlam
  have hL := hB.hu.L0
  have hb : ∀ g : ℕ × ℕ → ℝ, exp |(-B.lam * B.u (B.y s g c i))| ≤
      exp (B.lam * |B.u 0|) * exp (|B.lam * B.L| * ‖fun a => lc g (yc B s c i a)‖) := fun g => by
    rw [← exp_add, abs_mul, abs_neg, abs_of_pos hl, abs_of_nonneg (mul_nonneg hl.le hL), ← y_norm]
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (u_le hB (B.y s g c i)) hl.le
    linarith
  have hm : Measurable fun g : ℕ × ℕ → ℝ => exp |(-B.lam * B.u (B.y s g c i))| :=
    (((hB.hu.cont.measurable.comp (measurable_y B s c i)).const_mul _).abs).exp
  have i2 : Integrable (fun g : ℕ × ℕ → ℝ => exp |(-B.lam * B.u (B.y s g c i))|) (gInf (ℕ × ℕ)) :=
    (i1.const_mul _).mono' hm.aestronglyMeasurable (Eventually.of_forall fun g => by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact hb g)
  refine ⟨i2, (integral_mono i2 (i1.const_mul _) hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le

/-! ### The free energy -/

instance muP_prob' [hB : Fact B.OK] : IsProbabilityMeasure (muP p B.μ) := muP_prob hB.out.hV p

/-- The part of the exponent that does not depend on the marks. -/
def hBx (B : CavB k m) (r : ℕ) (z : ZPar k m t) (s : ℝ) (x : ℕ × (ℕ × ℕ → ℝ)) (c : Fin p → Fin m) : ℝ := B.en s x c + B.Dd r z c

lemma H_eq (x : ℕ × (ℕ × ℕ → ℝ)) : B.H r T z s (p := p) x = Hl (hBx B r z s x) (B.wf r T z) := rfl

/-- The free energy given `(n, g)`. -/
def Fx (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (x : ℕ × (ℕ × ℕ → ℝ)) : ℝ :=
  casc (r := r) (Pg (CI k p T)) (lfE (muP p B.μ) (B.H r T z s (p := p) x))

/-- The free energy `E log 𝒵`. -/
def Fe (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) : ℝ := ∫ x, Fx B r T z s p x ∂B.Q p

section Dev

variable [hB : Fact B.OK] (hr : 1 ≤ r)
include hr

lemma meas_hBx (c : Fin p → Fin m) : Measurable fun x => hBx B r z s x c := (measurable_en hB.out s c).add_const _

lemma meas_Fx : Measurable (Fx B r T z s p) := meas_casc (r := r) hr (fun c => meas_hBx hr c) (B.wf r T z)

/-- The free energy is Lipschitz in the energy. -/
lemma Fx_lip {x x' : ℕ × (ℕ × ℕ → ℝ)} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ c : Fin p → Fin m, |B.en s x' c - B.en s x c| ≤ δ) :
    |Fx B r T z s p x' - Fx B r T z s p x| ≤ δ := by
  have h := casc_move (r := r) (π₀ := muP p B.μ) hr (hBx B r z s x) (hBx B r z s x') (B.wf r T z) (B.wf r T z) hδ0 (v := 0)
    (fun c => by simp only [hBx, add_sub_add_right_eq_sub]; exact hδ c) le_rfl (fun c c' => by simp [cvl]) fun c c' => by simp [cvl]
  simpa [Fx, H_eq] using h

omit hr in
lemma en_lip (hs : SOK s p) (n : ℕ) (g g' : ℕ × ℕ → ℝ) (c : Fin p → Fin m) : |B.en s (n, g') c - B.en s (n, g) c| ≤
    B.lam * B.L * √n * √(∑ i : Fin n, ∑ j : Fin p, (g' (i, j) - g (i, j)) ^ 2) := by
  have hl := hB.out.hlam
  have hL := hB.out.hu.L0
  have e : B.en s (n, g') c - B.en s (n, g) c = -B.lam * ∑ i : Fin n, (B.u (B.y s g' c i) - B.u (B.y s g c i)) := by
    simp only [CavB.en, ← Finset.sum_range fun i => B.u (B.y s g' c i), ← Finset.sum_range fun i => B.u (B.y s g c i),
      Finset.sum_sub_distrib]; ring
  have h1 : ∀ i : ℕ, ‖B.y s g' c i - B.y s g c i‖ ≤ √(∑ j : Fin p, (g' (i, j) - g (i, j)) ^ 2) := fun i => by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
    have e1 : (B.y s g' c i - B.y s g c i) a = s * ∑ j : Fin p, (g' (i, j) - g (i, j)) * B.V (c j) a := by
      simp only [CavB.y, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]; ring
    rw [Real.norm_eq_abs, e1]
    refine Real.abs_le_sqrt ?_
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j : Fin p => g' (i, j) - g (i, j)) fun j => B.V (c j) a
    have h3 : ∑ j : Fin p, B.V (c j) a ^ 2 ≤ p := by
      refine (Finset.sum_le_sum fun j _ => ?_).trans (le_of_eq (by simp : ∑ _j : Fin p, (1 : ℝ) = p))
      have := abs_le.1 (V_abs hB.out (c j) a); nlinarith
    have h4 : 0 ≤ ∑ j : Fin p, (g' (i, j) - g (i, j)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow]
    calc _ ≤ s ^ 2 * ((∑ j : Fin p, (g' (i, j) - g (i, j)) ^ 2) * p) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 h4)) (sq_nonneg s)
      _ = (s ^ 2 * p) * ∑ j : Fin p, (g' (i, j) - g (i, j)) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_left h4 hs
  have h2 : |∑ i : Fin n, (B.u (B.y s g' c i) - B.u (B.y s g c i))| ≤
      B.L * ∑ i : Fin n, √(∑ j : Fin p, (g' (i, j) - g (i, j)) ^ 2) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have := hB.out.hu.t1 (B.y s g c i) (B.y s g' c i - B.y s g c i)
    rw [add_sub_cancel] at this
    exact this.trans (mul_le_mul_of_nonneg_left (h1 i) hL)
  have h3 : ∑ i : Fin n, √(∑ j : Fin p, (g' (i, j) - g (i, j)) ^ 2) ≤ √n * √(∑ i : Fin n, ∑ j : Fin p, (g' (i, j) - g (i, j)) ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    refine Real.le_sqrt_of_sq_le ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) fun i => √(∑ j : Fin p, (g' (i, j) - g (i, j)) ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [e, abs_mul, abs_neg, abs_of_pos hl]
  calc _ ≤ B.lam * (B.L * (√n * √(∑ i : Fin n, ∑ j : Fin p, (g' (i, j) - g (i, j)) ^ 2))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hL)) hl.le
    _ = _ := by ring

/-- The mean free energy at `n` rows. -/
def Mn (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p n : ℕ) : ℝ := ∫ g, Fx B r T z s p (n, g) ∂gInf (ℕ × ℕ)

/-- Fluctuations over the array. -/
lemma dev_g (hs : SOK s p) (n : ℕ) : Integrable (fun g => |Fx B r T z s p (n, g) - Mn B r T z s p n|) (gInf (ℕ × ℕ)) ∧
    ∫ g, |Fx B r T z s p (n, g) - Mn B r T z s p n| ∂gInf (ℕ × ℕ) ≤ 4 * (B.lam * B.L * √n) := by
  classical
  let f : Fin n × Fin p → ℕ × ℕ := fun q => (q.1, q.2)
  have hf : Function.Injective f := fun q q' h => by
    simp only [f, Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have mp : MeasurePreserving (fun (ξ : ℕ × ℕ → ℝ) (j : Fin n × Fin p) => ξ (f j)) (gInf (ℕ × ℕ)) (gaussV (E := Fin n × Fin p) 1) := by
    have := gInf_inj hf; rwa [gInf_fin (I := Fin n × Fin p)] at this
  let ex : (Fin n × Fin p → ℝ) → ℕ × ℕ → ℝ := fun ζ q => if h : q.1 < n ∧ q.2 < p then ζ (⟨q.1, h.1⟩, ⟨q.2, h.2⟩) else 0
  have hex : ∀ ζ (i : Fin n) (j : Fin p), ex ζ (i, j) = ζ (i, j) := fun ζ i j => by simp [ex]
  have mex : Measurable ex := measurable_pi_iff.2 fun q => by
    by_cases h : q.1 < n ∧ q.2 < p
    · simp only [ex, h, dif_pos, and_self]; exact measurable_pi_apply _
    · simp only [ex, h, dif_neg, not_false_eq_true]; exact measurable_const
  set F' : (Fin n × Fin p → ℝ) → ℝ := fun ζ => Fx B r T z s p (n, ex ζ)
  have mF' : Measurable F' := (meas_Fx hr).comp (measurable_const.prodMk mex)
  have eF : ∀ g : ℕ × ℕ → ℝ, Fx B r T z s p (n, g) = F' fun q => g (f q) := fun g => by
    have h := Fx_lip (B := B) (r := r) (T := T) (z := z) (s := s) (p := p) hr (x := (n, g)) (x' := (n, ex fun q => g (f q))) le_rfl fun c => by
      refine (en_lip hs n g _ c).trans (le_of_eq ?_)
      have : ∑ i : Fin n, ∑ j : Fin p, (ex (fun q => g (f q)) (i, j) - g (i, j)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          have := hex (fun q => g (f q)) i j
          rw [this]; simp [f]
      rw [this]; simp
    have := abs_nonpos_iff.1 h
    simp only [F']; linarith
  have hl := hB.out.hlam
  have hL := hB.out.hu.L0
  have h := gauss_dev mF' (K := B.lam * B.L * √n) (by positivity) fun x y => by
    refine (Fx_lip hr (by positivity) fun c => en_lip hs n (ex y) (ex x) c).trans (le_of_eq ?_)
    simp only [hex, Fintype.sum_prod_type]
  have eM : Mn B r T z s p n = ∫ y, F' y ∂gaussV (E := Fin n × Fin p) 1 := by
    unfold Mn; simp only [eF]; exact mp_int mp mF'.aestronglyMeasurable
  simp only [eF, eM]
  have m1 : Measurable fun ζ => |F' ζ - ∫ y, F' y ∂gaussV (E := Fin n × Fin p) 1| := (mF'.sub_const _).abs
  exact ⟨(mp.integrable_comp m1.aestronglyMeasurable).2 h.1, (mp_int mp m1.aestronglyMeasurable).trans_le h.2⟩

lemma Fx_int (hs : SOK s p) (n : ℕ) : Integrable (fun g => Fx B r T z s p (n, g)) (gInf (ℕ × ℕ)) := by
  have h := (dev_g (B := B) (r := r) (T := T) (z := z) hr hs n).1
  have m1 : Measurable fun g => Fx B r T z s p (n, g) := (meas_Fx hr).comp (measurable_const.prodMk measurable_id)
  have h2 : Integrable (fun g => Fx B r T z s p (n, g) - Mn B r T z s p n) (gInf (ℕ × ℕ)) :=
    (integrable_norm_iff (m1.sub_const _).aestronglyMeasurable).1 h
  exact (h2.add (integrable_const (Mn B r T z s p n))).congr (Eventually.of_forall fun g => by simp)

/-- One more row. -/
lemma Mn_succ (hs : SOK s p) (n : ℕ) : |Mn B r T z s p (n + 1) - Mn B r T z s p n| ≤ Crow B := by
  classical
  have mp := mp_swap (J := ℕ × ℕ) fun q => q.1 = n
  set sw : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) → ℕ × ℕ → ℝ := fun q j => if j.1 = n then q.2 j else q.1 j
  have mp' : MeasurePreserving sw ((gInf (ℕ × ℕ)).prod (gInf (ℕ × ℕ))) (gInf (ℕ × ℕ)) := mp
  have key := fun g : ℕ × ℕ → ℝ => casc_fresh (r := r) (π₀ := muP p B.μ) hr (Q' := gInf (ℕ × ℕ)) (hBx B r z s (n, g)) (B.wf r T z)
    (w := fun g' c => -B.lam * B.u (B.y s g' c n)) (fun c => (hB.out.hu.cont.measurable.comp (measurable_y B s c n)).const_mul _)
    (fun c => (row_exp hB.out hs c n).1) fun c => (row_exp hB.out hs c n).2
  have ye : ∀ (g g' : ℕ × ℕ → ℝ) (c : Fin p → Fin m) (i : ℕ), B.y s (sw (g, g')) c i = if i = n then B.y s g' c i else B.y s g c i :=
    fun g g' c i => by
      unfold CavB.y
      split_ifs with h <;> simp only [sw, h, if_true, if_false]
  have e1 : ∀ g g' : ℕ × ℕ → ℝ, casc (r := r) (Pg (CI k p T)) (lfE (muP p B.μ)
      (Hl (fun c => hBx B r z s (n, g) c + -B.lam * B.u (B.y s g' c n)) (B.wf r T z))) = Fx B r T z s p (n + 1, sw (g, g')) := fun g g' => by
    unfold Fx; rw [H_eq]
    congr 3; funext c
    simp only [hBx, CavB.en, Finset.sum_range_succ, ye, if_true]
    have : ∑ i ∈ range n, B.u (if i = n then B.y s g' c i else B.y s g c i) = ∑ i ∈ range n, B.u (B.y s g c i) :=
      Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.mem_range.1 hi).ne]
    rw [this]; ring
  simp only [e1] at key
  have i1 := Fx_int (B := B) (r := r) (T := T) (z := z) hr hs (n + 1)
  have i2 : Integrable (fun q : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) => Fx B r T z s p (n + 1, sw q)) ((gInf (ℕ × ℕ)).prod (gInf (ℕ × ℕ))) :=
    (mp'.integrable_comp i1.1).2 i1
  have e2 : Mn B r T z s p (n + 1) = ∫ g, ∫ g', Fx B r T z s p (n + 1, sw (g, g')) ∂gInf (ℕ × ℕ) ∂gInf (ℕ × ℕ) := by
    unfold Mn; rw [← mp_int mp' i1.1, integral_prod _ i2]
  have i0 := Fx_int (B := B) (r := r) (T := T) (z := z) hr hs n
  rw [e2, Mn, ← integral_sub i2.integral_prod_left i0]
  exact abs_int_le fun g => (key g).2

lemma Mn_lip (hs : SOK s p) (n n' : ℕ) : |Mn B r T z s p n - Mn B r T z s p n'| ≤ Crow B * |(n : ℝ) - n'| := by
  have h : ∀ n d : ℕ, |Mn B r T z s p (n + d) - Mn B r T z s p n| ≤ Crow B * d := fun n d => by
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := Mn_succ (B := B) (r := r) (T := T) (z := z) hr hs (n + d)
      have h2 := abs_sub_le (Mn B r T z s p (n + (d + 1))) (Mn B r T z s p (n + d)) (Mn B r T z s p n)
      rw [← add_assoc] at h2 ⊢
      push_cast; linarith
  rcases le_total n n' with hn | hn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [abs_sub_comm]; refine (h n d).trans (le_of_eq ?_)
    push_cast; rw [sub_add_cancel_left, abs_neg, Nat.abs_cast]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine (h n' d).trans (le_of_eq ?_)
    push_cast; rw [add_sub_cancel_left, Nat.abs_cast]

/-- `z` is bounded by `3`. -/
def Z3 (z : ZPar k m t) : Prop := ∀ i, |z i| ≤ 3

omit hB hr in
lemma tp_sq (p : ℕ) : CavB.tp p ^ 2 = (p : ℝ) ^ (3 / 4 : ℝ) := by
  unfold CavB.tp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num

omit hB hr in
lemma pow34_le {p : ℕ} (hp : 0 < p) : (p : ℝ) ^ (3 / 4 : ℝ) ≤ p := by
  have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
  calc _ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    _ = p := Real.rpow_one _

omit hr in
lemma VV_abs (c c' : Fin p → Fin m) : |∑ j, B.V (c j) ⬝ᵥ B.V (c' j)| ≤ p := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => dot_le_one (hB.out.hU _) (hB.out.hU _)).trans ?_)
  simp

omit hB hr in
lemma Jinc_le (r b : ℕ) : Jinc r b 0 ≤ 1 := by
  have hd := dl_pos r
  have hd1 : dl r ≤ 1 := by unfold dl; exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  simp only [Jinc, if_true, sub_zero, Nat.cast_zero, zero_add, one_mul]
  exact pow_le_one₀ hd.le hd1

omit hr in
/-- The size of the coefficients at the root. -/
lemma wf0_le (hp : 0 < p) (hz : Z3 z) (c : Fin p → Fin m) :
    ∑ i, B.wf r T z c 0 i ^ 2 ≤ (B.lam ^ 2 * B.α + 9 * Fintype.card (Dir k × Fin t)) * p := by
  have h := wf_dot hB.out r T z c c 0
  simp only [← pow_two (B.wf r T z c 0 _)] at h
  rw [h, tp_sq, add_mul]
  have hc := hB.out.hc
  have hα := hB.out.hα
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine add_le_add ?_ ?_
  · have h1 := (abs_le.1 (VV_abs (B := B) c c)).2
    have h2 : B.c * inc r 0 ≤ 1 := by simp only [inc, if_true, mul_one]; exact hc.2
    have h3 : 0 ≤ B.c * inc r 0 := mul_nonneg hc.1.le (inc_nonneg r 0)
    have h5 : 0 ≤ B.lam ^ 2 * B.α := by positivity
    calc _ = B.lam ^ 2 * B.α * (B.c * inc r 0 * ∑ j, B.V (c j) ⬝ᵥ B.V (c j)) := by ring
      _ ≤ B.lam ^ 2 * B.α * (1 * p) := mul_le_mul_of_nonneg_left (mul_le_mul h2 h1
          (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _) zero_le_one) h5
      _ = _ := by ring
  · have h1 : ∑ e : Dir k × Fin t, z (.inr e) ^ 2 * (Jinc r (T e.2).b0 0 * B.Kr e.1 c c ^ (T e.2).a0) ≤
        9 * Fintype.card (Dir k × Fin t) := by
      refine (Finset.sum_le_sum (g := fun _ => (9 : ℝ)) fun e _ => ?_).trans (le_of_eq (by simp [mul_comm]))
      rw [Kr_self hB.out e.1 hp, one_pow, mul_one]
      have h2 := abs_le.1 (hz (.inr e))
      have h3 : z (.inr e) ^ 2 ≤ 9 := by nlinarith
      exact (mul_le_mul h3 (Jinc_le r _) (Jinc_nonneg _ _ _) (by norm_num)).trans (by norm_num)
    calc _ ≤ (p : ℝ) ^ (3 / 4 : ℝ) * (9 * Fintype.card (Dir k × Fin t)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ p * (9 * Fintype.card (Dir k × Fin t)) := mul_le_mul_of_nonneg_right (pow34_le hp) (by positivity)
      _ = _ := by ring

omit hB hr in
lemma N_eq (hB : B.OK) (p : ℕ) : ((B.α * p).toNNReal : ℝ) = B.α * p := Real.coe_toNNReal _ (mul_nonneg hB.hα.le (Nat.cast_nonneg p))

/-- Fluctuations over the number of rows. -/
lemma dev_n (hs : SOK s p) : Integrable (fun n => |Mn B r T z s p n - ∫ n', Mn B r T z s p n' ∂poissonMeasure (B.α * p).toNNReal|)
      (poissonMeasure (B.α * p).toNNReal) ∧
    ∫ n, |Mn B r T z s p n - ∫ n', Mn B r T z s p n' ∂poissonMeasure (B.α * p).toNNReal| ∂poissonMeasure (B.α * p).toNNReal ≤
      2 * Crow B * √(B.α * p) := by
  set N := (B.α * p).toNNReal
  have eN : (N : ℝ) = B.α * p := N_eq hB.out p
  set M := Mn B r T z s p
  have hC : 0 ≤ Crow B := by unfold Crow; positivity
  obtain ⟨i0, h0⟩ := pois_dev (N := N)
  obtain ⟨i1, -⟩ := pois_mom (N := N)
  have mm : ∀ f : ℕ → ℝ, AEStronglyMeasurable f (poissonMeasure N) := fun f => (measurable_of_countable f).aestronglyMeasurable
  have hM : ∀ n, |M n| ≤ |M 0| + Crow B * n := fun n => by
    have h1 := Mn_lip (B := B) (r := r) (T := T) (z := z) hr hs n 0
    simp only [Nat.cast_zero, sub_zero, Nat.abs_cast] at h1
    have := abs_sub_abs_le_abs_sub (M n) (M 0); simp only [M] at *; linarith
  have iM : Integrable M (poissonMeasure N) := ((integrable_const _).add (i1.const_mul _)).mono' (mm _) (Eventually.of_forall hM)
  set D := ∫ n, |(n : ℝ) - N| ∂poissonMeasure N
  have hb : ∀ n, |M n - ∫ n', M n' ∂poissonMeasure N| ≤ Crow B * |(n : ℝ) - N| + Crow B * D := fun n => by
    have e : M n - ∫ n', M n' ∂poissonMeasure N = ∫ n', (M n - M n') ∂poissonMeasure N := by
      rw [integral_sub (integrable_const _) iM]; simp
    have i3 : Integrable (fun n' : ℕ => Crow B * |(n : ℝ) - N| + Crow B * |(n' : ℝ) - N|) (poissonMeasure N) :=
      (integrable_const _).add (i0.const_mul _)
    rw [e]
    refine (abs_integral_le_integral_abs).trans ((integral_mono ((integrable_const _).sub iM).abs i3 fun n' => ?_).trans (le_of_eq ?_))
    · refine (Mn_lip (B := B) (r := r) (T := T) (z := z) hr hs n n').trans ?_
      have := abs_sub_le (n : ℝ) N n'
      rw [abs_sub_comm (N : ℝ) n'] at this
      have := mul_le_mul_of_nonneg_left this hC
      linarith
    · rw [integral_add (integrable_const _) (i0.const_mul _), integral_const_mul (Crow B) fun a : ℕ => |(a : ℝ) - N|]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
  have i4 : Integrable (fun n : ℕ => Crow B * |(n : ℝ) - N| + Crow B * D) (poissonMeasure N) := (i0.const_mul _).add (integrable_const _)
  have i5 : Integrable (fun n => |M n - ∫ n', M n' ∂poissonMeasure N|) (poissonMeasure N) := (iM.sub (integrable_const _)).abs
  refine ⟨i5, (integral_mono i5 i4 hb).trans ?_⟩
  rw [integral_add (i0.const_mul _) (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← eN]
  have := mul_le_mul_of_nonneg_left h0 hC
  simp only [D] at *; linarith

omit hr in
/-- **`lem:cavconc`, the free energy**: the fluctuations are `O(√p)`, uniformly in the perturbation parameters. -/
theorem H_dev (B : CavB k m) [hB : Fact B.OK] {r : ℕ} (hr : 1 ≤ r) (T : Fin t → DIdx) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℕ} {s : ℝ} {z : ZPar k m t}, 0 < p → SOK s p → Z3 z →
    Integrable (Fx B r T z s p) (B.Q p) ∧
    Integrable (fun q : (ℕ × (ℕ × ℕ → ℝ)) × TX (CI k p T) => |logZT (muP p B.μ) (B.H r T z s q.1) q.2 - Fe B r T z s p|)
      ((B.Q p).prod (treeLaw (Pg (CI k p T)))) ∧
    ∫ q : (ℕ × (ℕ × ℕ → ℝ)) × TX (CI k p T), |logZT (muP p B.μ) (B.H r T z s q.1) q.2 - Fe B r T z s p|
      ∂(B.Q p).prod (treeLaw (Pg (CI k p T))) ≤ C * √p := by
  obtain ⟨cc, hcc0, hcc⟩ := Hl_dev
  set A := B.lam ^ 2 * B.α + 9 * Fintype.card (Dir k × Fin t) with hA
  have hl := hB.out.hlam
  have hL := hB.out.hu.L0
  have hα := hB.out.hα
  have hA0 : 0 ≤ A := by positivity
  have hC : 0 ≤ Crow B := by unfold Crow; positivity
  refine ⟨cc r + 4 * √A + (4 * (B.lam * B.L) * √B.α + 2 * Crow B * √B.α), by have := hcc0 r; positivity, fun {p s z} hp hs hz => ?_⟩
  have hp1 : (1 : ℝ) ≤ √p := Real.one_le_sqrt.2 (by exact_mod_cast hp)
  set N := (B.α * p).toNNReal
  have eN : (N : ℝ) = B.α * p := N_eq hB.out p
  have hN : (0 : ℝ) < N := by rw [eN]; exact mul_pos hα (by exact_mod_cast hp)
  have sN : √(N : ℝ) = √B.α * √p := by rw [eN, Real.sqrt_mul hα.le]
  obtain ⟨i1, e1, -⟩ := pois_mom (N := N)
  -- over the array and the number of rows
  have mF : Measurable (Fx B r T z s p) := meas_Fx hr
  have mM : Measurable (Mn B r T z s p) := measurable_of_countable _
  have ia : Integrable (fun n : ℕ => 4 * (B.lam * B.L) * ((√N)⁻¹ * n / 2 + √N / 2)) (poissonMeasure N) :=
    ((((i1.const_mul (√(N : ℝ))⁻¹).div_const 2)).add (integrable_const _)).const_mul _
  have hsq := Real.sqrt_pos.2 hN
  have d1 := dev_chain (P := poissonMeasure N) (Q := gInf (ℕ × ℕ)) mF mM ia (A := 4 * (B.lam * B.L) * √N) (le_of_eq (by
      rw [integral_const_mul, integral_add ((i1.const_mul (√(N : ℝ))⁻¹).div_const 2) (integrable_const _), integral_div,
        integral_const_mul, e1]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have := Real.mul_self_sqrt hN.le
      have h2 : (√(N : ℝ))⁻¹ * N = √N := by rw [inv_mul_eq_iff_eq_mul₀ hsq.ne', this]
      rw [h2]; ring))
    (fun n => ⟨(dev_g hr hs n).1, (dev_g hr hs n).2.trans (by
      have h1 : √(n : ℝ) ≤ (√N)⁻¹ * n / 2 + √N / 2 := by
        have h2 : 0 ≤ (√(n : ℝ) - √N) ^ 2 := sq_nonneg _
        have h3 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
        have h4 := Real.sq_sqrt hN.le
        rw [inv_mul_eq_div, div_div, div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
        nlinarith
      calc 4 * (B.lam * B.L * √n) = 4 * (B.lam * B.L) * √n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity))⟩) (dev_n hr hs)
  have iF : Integrable (Fx B r T z s p) (B.Q p) := by
    have h2 := (integrable_norm_iff (mF.sub_const _).aestronglyMeasurable).1 d1.1
    exact (h2.add (integrable_const (∫ n', Mn B r T z s p n' ∂poissonMeasure N))).congr (Eventually.of_forall fun g => sub_add_cancel _ _)
  have eF : ∫ n', Mn B r T z s p n' ∂poissonMeasure N = Fe B r T z s p := by
    unfold Fe CavB.Q; rw [integral_prod _ iF]; rfl
  rw [eF] at d1
  -- over the tree
  have d2 := dev_chain (P := B.Q p) (Q := treeLaw (Pg (CI k p T)))
    (f := fun q => logZT (muP p B.μ) (B.H r T z s q.1) q.2)
    (meas_logZT (r := r) (π₀ := muP p B.μ) (fun c => meas_hBx hr c) (B.wf r T z)) mF
    (a := fun _ => cc r + 4 * √(A * p)) (integrable_const _) (A := cc r + 4 * √(A * p)) (le_of_eq (by
      rw [integral_const, probReal_univ, one_smul]))
    (fun x => hcc (π₀ := muP p B.μ) hr (hBx B r z s x) (B.wf r T z) (Real.sqrt_nonneg _) fun c => by
      rw [Real.sq_sqrt (by positivity)]; exact wf0_le hp hz c) ⟨d1.1, d1.2⟩
  refine ⟨iF, d2.1, d2.2.trans ?_⟩
  rw [sN, eN] at *
  rw [Real.sqrt_mul hA0, Real.sqrt_mul hα.le]
  have := mul_le_mul_of_nonneg_left hp1 (hcc0 r)
  nlinarith

end Dev

end GaussianComparison.Cascade.Cav
