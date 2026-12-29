import Mathlib
namespace GaussianComparison.Attention.Shortcut
open Complex Real Set Filter Topology
noncomputable section

def meshBox (c : ℝ) := Icc (c-1/128) (c+1/128) ×ℂ Icc (-1/10) (1/10)
def meshPhase (c : ℝ) (z : ℂ) :=
  Complex.exp (((c:ℂ)-z)*64*(2*Real.pi*I))
def meshQuot (f : ℂ → ℂ) (c : ℝ) (z : ℂ) :=
  -(dslope f (c:ℂ) z / dslope (meshPhase c) (c:ℂ) z)

theorem mesh_center (c : ℝ) : meshBox c ∈ 𝓝 (c:ℂ) := by
  have hr := continuous_re.continuousAt (x := (c:ℂ))
  have hi := continuous_im.continuousAt (x := (c:ℂ))
  exact inter_mem (hr.preimage_mem_nhds (Icc_mem_nhds (by simp) (by simp)))
    (hi.preimage_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)))

theorem mesh_unique {c : ℝ} {z : ℂ} (hz : z ∈ meshBox c) (he : meshPhase c z = 1) :
    z = c := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hp : (2*Real.pi*I:ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hh := mul_right_cancel₀ hp hn
  have hi := congrArg Complex.re hh
  simp at hi
  have h₁ : (-1:ℤ) < n := by
    exact_mod_cast (show (-1:ℝ) < (n:ℝ) by linarith [hz.1.2])
  have h₂ : n < (1:ℤ) := by
    exact_mod_cast (show (n:ℝ) < 1 by linarith [hz.1.1])
  rw [show n = 0 by omega,Int.cast_zero] at hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by norm_num))).symm

theorem phase_slope {c : ℝ} {z : ℂ} (hz : z ∈ meshBox c) :
    dslope (meshPhase c) (c:ℂ) z ≠ 0 := by
  by_cases he : z = (c:ℂ)
  · subst z
    rw [dslope_same]
    have hd := ((((hasDerivAt_id' (c:ℂ)).const_sub (c:ℂ)).mul_const 64).mul_const
      (2*Real.pi*I)).cexp
    rw [show deriv (meshPhase c) (c:ℂ) = _ from hd.deriv]
    simp [Real.pi_ne_zero]
  · rw [dslope_of_ne _ he,slope_def_field,show meshPhase c c = 1 by simp [meshPhase]]
    exact div_ne_zero (sub_ne_zero.mpr (fun h => he (mesh_unique hz h))) (sub_ne_zero.mpr he)

theorem mesh_analytic {c : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (meshBox c)) :
    DifferentiableOn ℂ (meshQuot f c) (meshBox c) := by
  have hm := (Complex.differentiableOn_dslope (mesh_center c)).mpr hf
  have hn : DifferentiableOn ℂ (meshPhase c) (meshBox c) := by unfold meshPhase; fun_prop
  exact (hm.div ((Complex.differentiableOn_dslope (mesh_center c)).mpr hn)
    (fun _ hz => phase_slope hz)).neg

theorem mesh_value (f : ℂ → ℂ) {c : ℝ} {z : ℂ} (he : z ≠ c) :
    meshQuot f c z = (f z-f c)/(1-meshPhase c z) := by
  rw [meshQuot,dslope_of_ne _ he,dslope_of_ne _ he,slope_def_field,slope_def_field,
    show meshPhase c c = 1 by simp [meshPhase],div_div_div_cancel_right₀ (sub_ne_zero.mpr he),
    ← div_neg,neg_sub]
end
end GaussianComparison.Attention.Shortcut
