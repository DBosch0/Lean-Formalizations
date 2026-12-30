import GaussianComparison.Quant.Whiten
import GaussianComparison.Quant.Dither

/-! Arbitrary finite menus of regressions on the same Gaussian calibration matrix. -/
namespace GaussianComparison.Quant.Finite
open MeasureTheory Matrix GaussianComparison.Gauss
open GaussianComparison.Cascade GaussianComparison.Static
open GaussianComparison.Quant.Projection Whiten
open ProbabilityTheory (IdentDistrib)
noncomputable section
variable {p n k r : ℕ}

/-- Column zero of the selected factor is the response. -/
def block (C : KM p) (f : Fin (k+1) → Fin p) : Design p (k+1) :=
  fun ij => C ij.1 (f ij.2)

def d (C : KM p) (f : Fin (k+1) → Fin p) :=
  rss (Schur.rest (block C f)) (Schur.first (block C f))

def residual (C : KM p) (f : Fin (k+1) → Fin p) (g : Design n p) :=
  let x := block C f
  rss (rows (Xof (Schur.rest x)) g) (Xof g *ᵥ Schur.first x)

def population (C : KM p) (f : Fin (k+1) → Fin p) (g : Design n p) :=
  let x := block C f
  test (Schur.rest x) (Schur.first x)
    (beta (rows (Xof (Schur.rest x)) g) (Xof g *ᵥ Schur.first x))

theorem laws {C : KM p} (hc : (Cᵀ * C).PosDef) {f : Fin (k+1) → Fin p}
    (hf : Function.Injective f) (hn : k+r = n) :
    0 < d C f ∧
    IdentDistrib (fun g => residual C f g / d C f) Chi.stat (design n p) (gaussPi r) ∧
    IdentDistrib (fun g => population C f g / d C f - 1) Pivots.ratio
      (design n p) (Pivots.law k (r+1)) := by
  have hs : Function.Injective (fun i : Fin k => f i.succ) :=
    fun _ _ he => Fin.succ_inj.mp (hf he)
  exact correlated hn (Schur.rest (block C f)) (Schur.first (block C f))
    (hc.submatrix hs) (by
      have he : frame (Schur.first (block C f)) (Xof (Schur.rest (block C f))) =
          C.submatrix id f := by
        ext i j
        cases j using Fin.cases <;> rfl
      rw [he]
      exact hc.submatrix hf)

variable {I : Type*} [Fintype I] {K R : I → ℕ}
  {C : KM p} {F : (i : I) → Fin (K i+1) → Fin p}

def score (C : KM p) (f : Fin (k+1) → Fin p) (r : ℕ) (g : Design n p) :=
  residual C f g / r * ((n-1:ℝ)/(r-1))

theorem select (hc : (Cᵀ * C).PosDef) (hf : ∀ i, Function.Injective (F i))
    {h : ℕ} (hh : 1 < h) (hr : ∀ i, h ≤ R i) (hn : ∀ i, K i+R i = n)
    (hn' : h ≤ n) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    (design n p).real {g | ∃ P Q : Finset I,
      (∑ i ∈ P, score C (F i) (R i) g) ≤ (∑ i ∈ Q, score C (F i) (R i) g) ∧
      ((1+u)/(1-u))^3*((h+1:ℝ)/(h-1))*(∑ i ∈ Q, population C (F i) g) <
      ∑ i ∈ P, population C (F i) g} ≤ 6*Fintype.card I*Real.exp (-(h*u^2/8)) := by
  have L (i : I) := laws hc (hf i) (hn i)
  have a (i : I) (g : Design n p) :
      d C (F i)*((n-1:ℝ)/(R i-1))*(residual C (F i) g/d C (F i)/R i) =
        score C (F i) (R i) g := by
    have hd := (L i).1
    unfold score
    rw [mul_comm (d C _),mul_assoc,← mul_div_assoc,mul_div_cancel₀ _ hd.ne',mul_comm]
  have b (i : I) (g : Design n p) :
      d C (F i)*(1+(population C (F i) g/d C (F i)-1)) = population C (F i) g := by
    rw [add_sub_cancel, mul_div_cancel₀ _ (L i).1.ne']
  have hb := Pivots.selection_bound hh hr hn hu hu' (fun i => (L i).2.1)
    (fun i => (L i).2.2) (fun i => (L i).1.le) hn'
  simp_rw [a,b] at hb
  exact hb

theorem means (hc : (Cᵀ * C).PosDef) (hf : ∀ i, Function.Injective (F i))
    (hr : ∀ i, 1 < R i) (hn : ∀ i, K i+R i = n) (scale : ℝ) :
    (∫ g, scale * ∑ i, population C (F i) g ∂design n p) =
      scale * ∑ i, d C (F i) * (n-1) / (R i-1) ∧
    (∫ g, scale * ∑ i, score C (F i) (R i) g ∂design n p) =
      scale * ∑ i, d C (F i) * (n-1) / (R i-1) ∧
    (∫ g, scale * ∑ i, residual C (F i) g / n ∂design n p) =
      scale * ∑ i, d C (F i) * R i / n := by
  have L (i : I) := laws hc (hf i) (hn i)
  have err (i : I) := Pivots.mean_ratio (K i) (R i+1) (Nat.succ_lt_succ (hr i))
  let X := fun i (g : Design n p) => residual C (F i) g / d C (F i)
  let Y := fun i (g : Design n p) => population C (F i) g / d C (F i) - 1
  have hi (i : I) : Integrable (X i) (design n p) :=
    (L i).2.1.integrable_iff.mpr (Chi.mean _).1
  have hj (i : I) : Integrable (Y i) (design n p) :=
    (L i).2.2.integrable_iff.mpr (err i).1
  have hx (i : I) : ∫ g, X i g ∂design n p = R i :=
    (L i).2.1.integral_eq.trans (Chi.mean _).2
  have hy (i : I) : ∫ g, Y i g ∂design n p = K i / ((R i:ℝ)-1) := by
    refine (L i).2.2.integral_eq.trans ((err i).2.trans ?_)
    rw [Nat.cast_add,Nat.cast_one]; ring
  have hp (i : I) (g : Design n p) :
      population C (F i) g = d C (F i) * (1+Y i g) := by
    unfold Y
    rw [add_sub_cancel,mul_div_cancel₀ _ (L i).1.ne']
  have hq (i : I) (g : Design n p) : residual C (F i) g = d C (F i)*X i g :=
    (mul_div_cancel₀ _ (L i).1.ne').symm
  simp_rw [hp,score,hq]
  refine ⟨?_,?_,?_⟩
  · rw [integral_const_mul,integral_finsetSum (f := fun i g => d C (F i) * (1+Y i g)) _ fun i _ =>
      ((integrable_const _).add (hj i)).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,integral_add (integrable_const _) (hj i),
      integral_const,probReal_univ,one_smul,hy,← hn i,Nat.cast_add]
    have h : 0 < (R i:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hr i)
    field_simp
    ring
  · rw [integral_const_mul,integral_finsetSum _ fun i _ =>
      (((hi i).const_mul _).div_const _).mul_const _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const,integral_div,integral_const_mul,hx,mul_div_cancel_right₀,
      ← mul_div_assoc]
    exact_mod_cast (show R i ≠ 0 by have := hr i; omega)
  · rw [integral_const_mul,integral_finsetSum _ fun i _ => ((hi i).const_mul _).div_const _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_div,integral_const_mul,hx]

/-- When C = Aᵀ, later columns of C span all later noise coordinates. -/
theorem suffix (hc : (Cᵀ * C).PosDef) (ht : ∀ i j, i < j → C i j = 0)
    (hd : ∀ i, 0 < C i i) {f : Fin (k+1) → Fin p} (hf : Function.Injective f)
    (hs : ∀ j, f 0 < j ↔ ∃ a : Fin k, f a.succ = j) :
    d C f = C (f 0) (f 0) ^ 2 := by
  classical
  let x := Schur.rest (block C f)
  let z := Schur.first (block C f)
  let w := z - Xof x *ᵥ beta x z
  have hx : ((Xof x)ᵀ * Xof x).PosDef :=
    hc.submatrix (e:=fun a : Fin k => f a.succ) (fun _ _ h => Fin.succ_inj.mp (hf h))
  have hw : (Xof x)ᵀ *ᵥ w = 0 := Whiten.normal x z hx
  have hlow (i : Fin p) (hi : i ≤ f 0) : w i = C i (f 0) := by
    change C i (f 0) - (∑ j : Fin k, C i (f j.succ)*beta x z j) = _
    rw [Finset.sum_eq_zero,sub_zero]
    intro j _
    rw [ht i _ (hi.trans_lt ((hs _).mpr ⟨j,rfl⟩)),zero_mul]
  have hhigh (i : Fin p) (hi : f 0 < i) : w i = 0 := by
    by_contra he
    let S := Finset.univ.filter fun j => f 0 < j ∧ w j ≠ 0
    have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,he⟩⟩
    let j := S.max' hS
    have hj := (Finset.mem_filter.mp (S.max'_mem hS)).2
    obtain ⟨a,ha⟩ := (hs j).mp hj.1
    have e : ∑ l, C l (f a.succ) * w l = 0 := congrFun hw a
    rw [ha,Finset.sum_eq_single j] at e
    · exact (mul_ne_zero (hd j).ne' hj.2) e
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h|h
      · rw [ht l j h,zero_mul]
      · by_cases h0 : w l = 0
        · rw [h0,mul_zero]
        · exact (not_lt.mpr (Finset.le_max' S l (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,hj.1.trans h,h0⟩)) h).elim
    · simp
  change (∑ i, w i ^ 2) = _
  rw [Finset.sum_eq_single (f 0),hlow _ le_rfl]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h|h
    · rw [hlow i h.le,ht _ _ h]; norm_num
    · rw [hhigh _ h]; norm_num
  · simp

def impulse (C : KM p) (f : Fin (k+1) → Fin p) (g : Design n p) : Fin p → ℝ :=
  let x := block C f
  let b := beta (rows (Xof (Schur.rest x)) g) (Xof g *ᵥ Schur.first x)
  Pi.single (f 0) 1 - ∑ j, Pi.single (f j.succ) (b j)

theorem impulse_losses (C : KM p) (f : Fin (k+1) → Fin p) (g : Design n p) :
    Chi.stat (C *ᵥ impulse C f g) = population C f g ∧
    Chi.stat ((Xof g * C) *ᵥ impulse C f g) = residual C f g := by
  let x := block C f
  let b := beta (rows (Xof (Schur.rest x)) g) (Xof g *ᵥ Schur.first x)
  have he : C *ᵥ impulse C f g = Schur.first x - Xof (Schur.rest x) *ᵥ b := by
    unfold impulse
    simp only [mulVec_sub,mulVec_sum,mulVec_single]
    funext i
    simp [Finset.sum_apply,mulVec,dotProduct,x,b,Schur.first,Schur.rest,block,Xof,mul_comm]
  rw [← mulVec_mulVec,he,mulVec_sub,mulVec_mulVec]
  exact ⟨rfl,rfl⟩

theorem trace (M : KM p) (D : Mat n p) :
    (Mᵀ * (Dᵀ * D) * M).trace = ∑ i, Chi.stat (D *ᵥ M.col i) := by
  rw [← Matrix.mul_assoc,← transpose_mul,Matrix.mul_assoc]
  exact Finset.sum_congr rfl fun i _ => by
    change ∑ j, (D * M) j i * (D * M) j i = _
    simp [Chi.stat,mulVec,dotProduct,Matrix.mul_apply,pow_two]

open Dither in
theorem conditional {K : Fin (p+1) → ℕ}
    (C : KM (p+1)) (F : (i : Fin (p+1)) → Fin (K i+1) → Fin (p+1))
    (hf : ∀ i, F i 0 = i) (hl : ∀ i (j : Fin (K i)), i < F i j.succ)
    (g : Design n (p+1)) (δ : ℝ) (hd : 0 < δ) (w : Fin (p+1) → ℝ)
    (A : Fin (p+1) → Draw p → ℝ)
    (step : ∀ i z, A i z = w i + ∑ j ∈ Finset.Iio i, impulse C (F j) g i * innovation δ A j z) :
    let e := fun z i => δ * (round ((A i z + δ*z i)/δ) : ℝ) - δ*z i - w i
    let X := Xof g * C
    (∫ z, (e z) ⬝ᵥ ((Cᵀ * C) *ᵥ e z) ∂law p) = δ^2/12 * ∑ i, population C (F i) g ∧
    (∫ z, (e z) ⬝ᵥ ((Xᵀ * X) *ᵥ e z) ∂law p) = δ^2/12 * ∑ i, residual C (F i) g := by
  intro e X
  let M : KM (p+1) := Matrix.of fun i j => impulse C (F j) g i
  have h (i j : Fin (p+1)) (hij : i ≤ j) : M i j = if i = j then 1 else 0 := by
    have hn (a : Fin (K j)) : i ≠ F j a.succ := (hij.trans_lt (hl j a)).ne
    simp [M,impulse,Pi.single_apply,Finset.sum_apply,hf,hn]
  have hm : ∀ i, M i i = 1 := fun i => by rw [h i i le_rfl,ite_eq_left rfl]
  have ht : ∀ i j, i < j → M i j = 0 := fun i j h' => by rw [h i j h'.le,ite_eq_right h'.ne]
  constructor
  · rw [risk δ hd w M _ hm ht A step, trace]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => (impulse_losses C (F i) g).1)
  · rw [risk δ hd w M _ hm ht A step, trace]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => (impulse_losses C (F i) g).2)

end
end GaussianComparison.Quant.Finite
