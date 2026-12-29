/- Apply the a.e. Stein formula in the original matrix coordinates. -/
import GaussianComparison.Limit.EdgeStein
import GaussianComparison.Limit.EdgeGrowth
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ
local notation "Noise" => Fin (n*p+p+n+1) → ℝ

def draw (g : Noise) : MatX := Ridge.Xc (Tg g)

omit [NeZero p] in
theorem draw_apply (g : Noise) (i : Fin n) (j : Fin p) :
    draw g i j = (√p)⁻¹*g (iG i j) := by simp [draw,Ridge.Xc,Tg]

theorem draw_lip : LipschitzWith 1 (draw (n:=n) (p:=p)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  intro i j
  rw [Matrix.sub_apply,draw_apply,draw_apply,← mul_sub]
  have hp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have hh : (√p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hp)
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (norm_le_pi_norm (x-y) (iG i j))

theorem draw_meas : MeasurePreserving draw (gaussPi (n*p+p+n+1)) (Xlaw n p) := by
  rw [Xlaw_eq_map n p (NeZero.pos _)]
  exact ((show MeasurePreserving (XcEquiv n p (NeZero.pos _)) (Ridge.Pg (Fin n) (Fin p))
    ((Ridge.Pg (Fin n) (Fin p)).map (XcEquiv n p (NeZero.pos _))) from
      ⟨(XcEquiv n p (NeZero.pos _)).measurable,rfl⟩).comp mp_Tg)

omit [NeZero p] in
theorem draw_shift (g : Noise) (i : Fin n) (j : Fin p) (s : ℝ) :
    draw (g+s • Pi.single (iG i j) 1) =
      draw g+s • ((√p)⁻¹ • Matrix.single i j (1:ℝ)) := by
  ext a b
  have he : iG a b = iG i j ↔ (a,b) = (i,j) :=
    ⟨fun h => @iG_injective' n p (a,b) (i,j) h,by rintro h; cases h; rfl⟩
  simp [draw_apply,Pi.single_apply,Matrix.single,he,mul_add,eq_comm,mul_comm]

theorem draw_bound (g : Noise) : ‖draw g‖ ≤ size g := by
  have hh := draw_lip.norm_sub_le g (0:Noise)
  have he : draw (0:Noise) = 0 := by ext; simp [draw_apply]
  rw [he,sub_zero,sub_zero,NNReal.coe_one,one_mul] at hh
  exact hh.trans ((pi_norm_le_iff_of_nonneg (size_nn g)).mpr fun i => by
    rw [Real.norm_eq_abs]; exact size_dom g i)

def obs (t : ℝ) (i : Fin n) (j : Fin p) (g : Noise) := field t (draw g) i j

theorem obs_bound {t : ℝ} (ht : 0 < t) (i : Fin n) (j : Fin p) (g : Noise) :
    |obs t i j g| ≤ (p*(p*t⁻¹))*exp (size g) := by
  rw [obs,← Real.norm_eq_abs]
  refine (Matrix.norm_apply_le_norm _).trans ((field_bound ht _).trans ?_)
  rw [mul_assoc (p:ℝ) (p*t⁻¹),mul_comm (p*t⁻¹) (exp _)]
  have he : ‖draw g‖ ≤ exp (size g) := (draw_bound g).trans (by linarith [Real.add_one_le_exp (size g)])
  gcongr

theorem obs_lip {t : ℝ} (ht : 0 < t) (i : Fin n) (j : Fin p) (g : Noise) :
    LipschitzOnWith (Real.nnabs (lip n p t * exp (2*size g)))
      (fun s : ℝ => obs t i j (g+s • Pi.single (iG i j) 1)) (Set.Ioo (-1) 1) := by
  let e : Noise := Pi.single (iG i j) 1
  have he : ‖e‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k; simp [e,Pi.single_apply]; split <;> simp
  have hb (s : ℝ) (hs : s ∈ Set.Ioo (-1) 1) : ‖draw (g+s • e)‖ ≤ exp (size g) := by
    have hh := draw_lip.norm_sub_le (g+s • e) g
    simp only [add_sub_cancel_left,NNReal.coe_one,one_mul,norm_smul,Real.norm_eq_abs] at hh
    have hs' : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
    have hu := hh.trans ((mul_le_of_le_one_left (norm_nonneg _) hs').trans he)
    linarith [norm_le_norm_sub_add (draw (g+s • e)) (draw g),draw_bound g,Real.add_one_le_exp (size g)]
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb'
  rw [dist_eq_norm,dist_eq_norm,Real.coe_nnabs,obs,obs,← Matrix.sub_apply]
  have hv : 1 ≤ exp (size g) := Real.one_le_exp_iff.mpr (size_nn g)
  have hh := draw_lip.norm_sub_le (g+a • e) (g+b • e)
  rw [NNReal.coe_one,one_mul,add_sub_add_left_eq_sub,← sub_smul,norm_smul] at hh
  have hd := hh.trans (mul_le_of_le_one_right (norm_nonneg _) he)
  refine (Matrix.norm_apply_le_norm _).trans ((field_lip ht hv (hb b hb') (hb a ha)).trans ?_)
  rw [two_mul,exp_add,pow_two]
  exact mul_le_mul (le_abs_self _) hd (norm_nonneg _) (abs_nonneg _)
end GaussianComparison.Limit.Edge
