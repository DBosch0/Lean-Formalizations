/- A finite-size lower tail at the moving aspect ratio. -/
import GaussianComparison.Limit.EdgeTest
import GaussianComparison.Limit.RootCond
import GaussianComparison.Limit.HierCodeFin
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

private theorem norm_upper {d m : ℕ} (f : Fin m → Fin d) (hf : Function.Injective f)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :
    (gaussPi d).real {g | (1+δ)*√m ≤ enrm (fun i => g (f i))} ≤ exp (-(m:ℝ)*δ^2/16) := by
  let S := {v : Fin m → ℝ | (1+δ)*√m ≤ enrm v}
  have hm : MeasurableSet S := measurableSet_le measurable_const continuous_enrm.measurable
  have he := (HierCode.mp_comp_inj (gaussianReal 0 1) hf).measure_preimage hm.nullMeasurableSet
  change (gaussPi d).real ((fun g i => g (f i)) ⁻¹' S) ≤ _
  rw [measureReal_def,he]
  have h := wchi_upper (fun _ : Fin m => (1:ℝ)) (fun _ => zero_le_one)
    (s:=δ/8) (t:=m*δ) (by positivity) (fun _ => by linarith)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul,one_pow] at h
  refine (measureReal_mono (μ:=gaussPi m) (s₁:=S) ?_).trans (h.trans (exp_le_exp.mpr (le_of_eq (by ring))))
  intro v hv
  change (1+δ)*√m ≤ enrm v at hv
  change (m:ℝ)+m*δ ≤ ∑ j, v j ^ 2
  have hh := pow_le_pow_left₀ (by positivity) hv 2
  rw [mul_pow,sq_sqrt (by positivity),enrm_sq] at hh
  linarith [show 0 ≤ (m:ℝ)*δ by positivity,show 0 ≤ (m:ℝ)*δ^2 by positivity]

private theorem norm_lower {d m : ℕ} (f : Fin m → Fin d) (hf : Function.Injective f)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :
    (gaussPi d).real {g | enrm (fun i => g (f i)) ≤ (1-δ)*√m} ≤ exp (-(m:ℝ)*δ^2/16) := by
  let S := {v : Fin m → ℝ | enrm v ≤ (1-δ)*√m}
  have hm : MeasurableSet S := measurableSet_le continuous_enrm.measurable measurable_const
  have he := (HierCode.mp_comp_inj (gaussianReal 0 1) hf).measure_preimage hm.nullMeasurableSet
  change (gaussPi d).real ((fun g i => g (f i)) ⁻¹' S) ≤ _
  rw [measureReal_def,he]
  have h := wchi_lower (fun _ : Fin m => (1:ℝ)) (fun _ => zero_le_one)
    (s:=δ/8) (t:=m*δ) (by positivity)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul,one_pow] at h
  refine (measureReal_mono (μ:=gaussPi m) (s₁:=S) ?_).trans (h.trans (exp_le_exp.mpr ?_))
  · intro v hv
    change enrm v ≤ (1-δ)*√m at hv
    change ∑ j, v j ^ 2 ≤ (m:ℝ)-m*δ
    have hh := pow_le_pow_left₀ (enrm_nonneg _) hv 2
    rw [mul_pow,sq_sqrt (by positivity),enrm_sq] at hh
    linarith [mul_nonneg (show 0 ≤ (m:ℝ)*δ by positivity) (sub_nonneg.mpr hd1)]
  · linarith [show 0 ≤ (m:ℝ)*δ^2 by positivity]

theorem low_gordon (hn : p ≤ n) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :
    (Xlaw n p).real {X | √(low X) < aspect n p - δ*(aspect n p+2)} ≤
    4 * exp (-(p:ℝ)*δ^2/16) := by
  have hp := NeZero.pos p
  have hp' : 0 < √(p:ℝ) := sqrt_pos.mpr (by exact_mod_cast hp)
  let c := (1-δ)*√n - (1+δ)*√p
  have hc : (aspect n p - δ*(aspect n p+2))*√p = c := by
    unfold aspect c; rw [sqrt_div (by positivity)]; field_simp; ring
  rw [Xlaw_real_eq hp (measurableSet_lt continuous_low.sqrt.measurable measurable_const)]
  refine le_trans (measureReal_mono ?_) ((gordon_smin hp c).trans ?_)
  · intro x hx
    let X := draw (n:=n) (p:=p) x
    change √(low X) < aspect n p - δ*(aspect n p+2) at hx
    refine ⟨dir X,?_,?_⟩
    · change enrm (dir X) = 1
      have hh := dir_unit X
      rw [dotProduct,← enrm_mul_self] at hh
      nlinarith [enrm_nonneg (dir X)]
    have he : √(low X) = enrm (X *ᵥ dir X) := by
      rw [← attained]; simp [enrm,dotProduct,pow_two]
    rw [he,show X *ᵥ dir X = Ridge.Xc (Tg x) *ᵥ dir X from rfl,enrm_Xc_Tg,inv_mul_lt_iff₀ hp',
      mul_comm,hc] at hx
    exact hx
  have h1 := norm_lower (ih (n:=n) p) (injective_ih n p) hd hd1
  have h2 := norm_upper (ig n (p:=p)) (injective_ig n p) hd hd1
  have h3 := h1.trans (exp_le_exp.mpr (show -(n:ℝ)*δ^2/16 ≤ -(p:ℝ)*δ^2/16 by
    linarith [mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ n by exact_mod_cast hn) (sq_nonneg δ)]))
  have hu := (measureReal_union_le _ _).trans (add_le_add h3 h2)
  rw [← two_mul] at hu
  rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans hu) (by norm_num)
  intro x hx
  by_contra ht
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_le] at ht
  change enrm (hB p x) - enrm (gB n x) ≤ c at hx
  unfold c at hx
  unfold hB gB at hx
  linarith [ht.1,ht.2]
end GaussianComparison.Limit.Edge
