import GaussianComparison.Quant.GapMoment

namespace GaussianComparison.Quant.GapRate
open Rotation Gap GapMoment HaarPath MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
variable {b : Params} {A : Input b} {μ : Measure (Mat A)} {i : ℕ} {H : ℝ}

def diff (A : Input b) (i : ℕ) (O : Mat A) := fit A (V A O) A.n-fit A (V A O) i
def U (A : Input b) (μ : Measure (Mat A)) (i : ℕ) := ∫ O, diff A i O ∂μ

variable (h : Limit.IsHaarO A.n μ)
include h

theorem integrable (hi : i ≤ A.n) : Integrable (diff A i) μ :=
  (losses h le_rfl).1.sub (losses h hi).1

theorem nonneg (hi : i ≤ A.n) : ∀ᵐ O ∂μ, 0 ≤ diff A i O := by
  filter_upwards [h.supp] with O ho
  have hc := (comparison (frame A.e A.m ho A.data.top A.data.init le_rfl) hi).1
  exact nonneg_of_mul_nonneg_right ((mul_nonneg b.pos.le (sq_nonneg _)).trans hc)
    (by exact_mod_cast A.pos)

theorem initial : U A μ 0 ≤ 2*bound b := by
  have := h.prob
  have hi := Nat.zero_le A.n
  refine (integral_mono_ae (integrable h hi) (integrable_const (2*bound b)) ?_).trans_eq
    (by simp)
  filter_upwards [h.supp] with O ho
  have hf (i) (hi : i ≤ A.n) := abs_le.mp
    (basic (frame A.e A.m ho A.data.top A.data.init hi) hi).1
  unfold diff V
  linarith [(hf 0 hi).1,(hf A.n le_rfl).2]

theorem step (hi : i < A.n) (hh : 0 < H) (hb : ∀ x, A.m.H x x ≤ H*‖x‖^2) :
    (b.a/H)/((A.n-i:ℕ):ℝ) *
      (max 0 (√(U A μ i) - 2*b.B*√(H/A.n)*√(A.n-i:ℕ)))^2 ≤ U A μ i-U A μ (i+1) := by
  have hp : (0:ℝ) < A.n := by exact_mod_cast A.pos
  have hd : (0:ℝ) < (A.n-i:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  have := h.prob
  obtain ⟨hx,hy,hz,hr⟩ := lp h hi
  refine RootTail.increment b.pos hh hp hd ((abs_nonneg _).trans (b.bound 0))
    hx hy hz (h.supp.mono fun _ ho => last ho hi) (moment h hi hz) hr
    (Filter.Eventually.of_forall fun O => ?_) ?_ ?_
  · rw [Gap.residual,abs_sub_comm]
    have hh' := b.bound (proj A (V A O) i)
    have ht := abs_sub_le (proj A (V A O) i) (b.f (proj A (V A O) i)) 0
    simp only [sub_zero] at ht
    exact ht.trans (add_le_add_right hh' _)

  · rw [← integral_const_mul]
    refine integral_mono_ae (integrable h hi.le) (hx.integrable_sq.const_mul _) ?_
    filter_upwards [h.supp] with O ho
    change diff A i O ≤ _ * length A (V A O) i ^ 2
    rw [length,div_pow,sq_sqrt hd.le,show H*((A.n-i:ℕ):ℝ)/A.n*(‖target A (V A O) A.n-target A (V A O) i‖^2/((A.n-i:ℕ):ℝ)) =
      H*‖target A (V A O) A.n-target A (V A O) i‖^2/A.n by field_simp]
    rw [le_div_iff₀ hp,mul_comm,diff,gap (frame A.e A.m ho A.data.top A.data.init le_rfl) hi.le]
    exact hb _
  rw [← integral_const_mul,U,U,← integral_sub (integrable h hi.le) (integrable h hi)]
  refine integral_mono_ae (hr.integrable_sq.const_mul _)
    ((integrable h hi.le).sub (integrable h hi)) ?_
  filter_upwards [h.supp] with O ho
  simp only [diff,sub_sub_sub_cancel_left]
  exact increment (frame A.e A.m ho A.data.top A.data.init hi)


def cost (b : Params) (H : ℝ) :=
  (√(2*bound b)+2*(b.a/H)*(2*b.B*√H)/(1-b.a/H))^2

theorem rate (hi : i ≤ A.n) (hh : b.a < H) (hb : ∀ x, A.m.H x x ≤ H*‖x‖^2) :
    U A μ i ≤ cost b H * ((((A.n-i:ℕ):ℝ)+1)/(A.n+1:ℝ))^(b.a/H) := by
  have hp : (0:ℝ) < A.n := by exact_mod_cast A.pos
  have hH := b.pos.trans hh
  have hm := (abs_nonneg _).trans (b.bound 0)
  have hr := div_pos b.pos hH
  have hs := (div_lt_one hH).mpr hh
  let g := 2*b.B*√(H/A.n)
  let c := 2*(b.a/H)*g/(1-b.a/H)
  have hg : 0 ≤ g := by unfold g; positivity
  have hc : 0 ≤ c := div_nonneg (by positivity) (sub_nonneg.mpr hs.le)
  have he : c*√(A.n:ℝ) = 2*(b.a/H)*(2*b.B*√H)/(1-b.a/H) := by
    unfold c g
    rw [sqrt_div hH.le]
    have ht := sqrt_pos.mpr hp
    field_simp
  have hl := RootTail.iterate (fun k => U A μ (A.n-k)) (Nat.sub_le A.n i)
    hr hs hg (c:=c) rfl
    (fun k _ => integral_nonneg_of_ae (nonneg h (Nat.sub_le ..))) (by
      intro k hk
      have ht := step h (i:=A.n-(k+1)) (by omega) hH hb
      rw [show A.n-(A.n-(k+1)) = k+1 by omega,show A.n-(k+1)+1 = A.n-k by omega,
        Nat.cast_succ] at ht
      exact ht)
  rw [Nat.sub_sub_self hi,Nat.sub_self] at hl
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold cost
  rw [← he]
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left (sqrt_le_sqrt (initial h)) _) _

theorem fitRate (hi : i ≤ A.n) (hh : b.a < H) (hb : ∀ x, A.m.H x x ≤ H*‖x‖^2) :
    (∫ O, |fit A (V A O) A.n-fit A (V A O) i| ∂μ) ≤
      cost b H * ((((A.n-i:ℕ):ℝ)+1)/(A.n+1:ℝ))^(b.a/H) :=
  le_trans (le_of_eq (integral_congr_ae ((nonneg h hi).mono
    (fun _ ho => abs_of_nonneg ho)))) (rate h hi hh hb)

open ProbabilityTheory

theorem testRate (hi : i ≤ A.n) (hh : b.a < H) (hb : ∀ x, A.m.H x x ≤ H*‖x‖^2) :
    (∫ O, |test A (V A O) A.n-test A (V A O) i| ∂μ) ≤
      2*C b*b.H/√b.a * √(cost b H) * ((((A.n-i:ℕ):ℝ)+1)/(A.n+1:ℝ))^(b.a/H/2) := by
  have := h.prob
  let f := fun O => √(diff A i O)
  have he : (fun O => f O^2) =ᵐ[μ] diff A i :=
    (nonneg h hi).mono fun _ ho => sq_sqrt ho
  have hl : MemLp f 2 μ := (memLp_two_iff_integrable_sq
    (continuous_sqrt.comp_aestronglyMeasurable (integrable h hi).aestronglyMeasurable)).mpr
      ((integrable h hi).congr he.symm)
  have hv := variance_nonneg f μ
  rw [variance_eq_sub hl] at hv
  simp only [Pi.pow_apply,integral_congr_ae he] at hv
  have h1 : (∫ O, f O ∂μ) ≤ √(U A μ i) := le_sqrt_of_sq_le (sub_nonneg.mp hv)
  have hc := zero_lt_one.trans_le b.large
  have h2 : 0 ≤ 2*C b*b.H/√b.a := by unfold C; positivity
  refine (integral_mono_ae (((losses h le_rfl).2.sub (losses h hi).2).abs)
    ((hl.integrable (by norm_num)).const_mul (2*C b*b.H/√b.a))
    (h.supp.mono fun _ ho => (comparison (frame A.e A.m ho A.data.top A.data.init
      le_rfl) hi).2)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h1.trans (sqrt_le_sqrt (rate h hi hh hb))) h2).trans_eq ?_
  rw [sqrt_mul (show 0 ≤ cost b H from sq_nonneg _),mul_assoc,Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
  ring_nf
end
end GaussianComparison.Quant.GapRate
