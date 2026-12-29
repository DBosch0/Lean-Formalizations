import GaussianComparison.Cascade.CavUpper
open Real MeasureTheory Matrix Filter Topology ContinuousLinearMap
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Bridge
open scoped MatrixOrder Matrix.Norms.Elementwise Convolution
noncomputable section
namespace GaussianComparison.Cascade.Cav
open TinExt TinLip
variable {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

private lemma conv_lip_aux {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] ℝ →L[ℝ] Y) {R : E → X} (hr : HasCompactSupport R) (hc' : Continuous R)
    {φ : E → ℝ} {L : ℝ} (hl : 0 ≤ L) (hp : IsLip φ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖(R ⋆[A, volume] φ) x - (R ⋆[A, volume] φ) y‖ ≤ C * ‖x - y‖ := by
  have hi : Integrable (fun t => ‖R t‖) := hc'.norm.integrable_of_hasCompactSupport hr.norm
  have hi' x : Integrable fun t => A (R t) (φ (x-t)) :=
    hr.convolutionExists_left A hc' (hp.cont hl).locallyIntegrable x
  refine ⟨(∫ t, ‖R t‖) * (‖A‖ * L), mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity), fun x y => ?_⟩
  simp only [convolution_def]
  rw [ ← integral_sub (hi' x) (hi' y), mul_assoc, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ((hi' x).sub (hi' y)).norm (hi.mul_const _) fun t => ?_)
  rw [← map_sub]
  refine ((A (R t)).le_opNorm _).trans ?_
  rw [Real.norm_eq_abs]
  have h := hp (x-t) (y-t)
  rw [sub_sub_sub_cancel_right] at h
  exact (mul_le_mul (A.le_opNorm _) h (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma deriv_conv_lip {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A₀ : X →L[ℝ] ℝ →L[ℝ] Y) {R : E → X} (hr : HasCompactSupport R) (hc : ContDiff ℝ 1 R)
    {φ : E → ℝ} {L : ℝ} (hl : 0 ≤ L) (hp : IsLip φ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖fderiv ℝ (R ⋆[A₀, volume] φ) x - fderiv ℝ (R ⋆[A₀, volume] φ) y‖ ≤ C * ‖x - y‖ := by
  let A := A₀.precompL E
  have hc' := hc.continuous_fderiv (by norm_num)
  have he : fderiv ℝ (R ⋆[A₀, volume] φ) = fderiv ℝ R ⋆[A, volume] φ := by
    funext x
    exact (hr.hasFDerivAt_convolution_left A₀ hc (hp.cont hl).locallyIntegrable x).fderiv
  rw [he]
  exact conv_lip_aux A (hr.fderiv ℝ) hc' hl hp

private lemma hess_lip {φ : E → ℝ} {L δ : ℝ} (hd : 0 < δ) (hl : 0 ≤ L) (hp : IsLip φ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖fderiv ℝ (molD φ δ) x - fderiv ℝ (molD φ δ) y‖ ≤ C * ‖x - y‖ := by
  let R := fderiv ℝ (rhoD (K := Fin k) δ)
  let A₀ : (E →L[ℝ] ℝ) →L[ℝ] ℝ →L[ℝ] E →L[ℝ] ℝ := (lsmul ℝ ℝ).precompL E
  have hr : HasCompactSupport R := (hcs_rhoD hd).fderiv ℝ
  have hc : ContDiff ℝ 1 R := (contDiff_rhoD (n := 2)).fderiv_right (by norm_num)
  exact deriv_conv_lip A₀ hr hc hl hp

private lemma rem_line {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    {b d C : ℝ} (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, |g t - b - t*d| ≤ C) :
    |f 1 - f 0 - b - 1/2*d| ≤ C := by
  have hd (t : ℝ) : HasDerivAt (fun x => f x - x*b - x^2*(d/2)) (g t - b - t*d) t := by
    convert ((hf t).sub ((hasDerivAt_id' t).mul_const b)).sub (((hasDerivAt_id' t).pow 2).mul_const (d/2)) using 1
    ring
  have h' := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (hd t).hasDerivWithinAt)
    (C := C) fun t ht => by rw [Real.norm_eq_abs]; exact h t ht
  rw [Real.norm_eq_abs] at h'
  convert h' using 2
  ring

set_option maxHeartbeats 800000 in
theorem moll_U3 {φ : E → ℝ} {L δ : ℝ} (hd : 0 < δ) (hl : 0 ≤ L) (hp : IsLip φ L) :
    ∃ C, U3 (uS φ δ) (gS φ δ) (TinExt.GS φ δ) C := by
  obtain ⟨M,hM,hess⟩ := hess_lip hd hl hp
  let H := GaussianComparison.Bridge.cK (Fin k) * L / δ
  have hH : 0 ≤ H := by unfold H; have := GaussianComparison.Bridge.cK_nonneg (K := Fin k); positivity
  let K := ‖eL k‖
  have hK : 0 ≤ K := norm_nonneg _
  let C := L + H + L*K + H*K^2 + M*K^3
  have md := contDiff_molD hd hl hp
  have line (y v : Fin k → ℝ) (s : ℝ) :
      HasDerivAt (fun t : ℝ => uS φ δ (y+t • v)) (molD φ δ (eL k (y+s • v)) (eL k v)) s := by
    have h : HasDerivAt (fun t : ℝ => y+t • v) v s := by simpa using ((hasDerivAt_id s).smul_const v).const_add y
    exact ((hasFDerivAt_molF hd hl hp _).comp _ (eL k).hasFDerivAt).comp_hasDerivAt s h
  have shift (y v : Fin k → ℝ) (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
      ‖eL k (y+s • v) - eL k y‖ ≤ K * ‖v‖ := by
    rw [map_add, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans ((eL k).le_opNorm _)
  have dot (y v : Fin k → ℝ) : gS φ δ y ⬝ᵥ v = molD φ δ (eL k y) (eL k v) := by
    rw [← dotL_apply]; exact congrArg (fun l : (Fin k → ℝ) →L[ℝ] ℝ => l v) (comp_eL (molD φ δ (eL k y))).symm
  refine ⟨C, by unfold C; positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun i => (md.continuous.comp (eL k).continuous).clm_apply continuous_const
  · have hc := md.continuous_fderiv (by norm_num)
    exact continuous_pi fun i => continuous_pi fun j =>
      ((hc.comp (eL k).continuous).clm_apply continuous_const).clm_apply continuous_const
  · intro y a
    refine ((molD φ δ (eL k y)).le_opNorm _).trans ?_
    rw [norm_single_one, mul_one]
    exact (norm_molD_le hd hl hp _).trans (by unfold C; linarith [show 0 ≤ H+L*K+H*K^2+M*K^3 by positivity])
  · intro y a b
    unfold TinExt.GS; rw [Matrix.of_apply]
    refine ((fderiv ℝ (molD φ δ) (eL k y) (EuclideanSpace.single b 1)).le_opNorm _).trans ?_
    rw [norm_single_one, mul_one]
    refine ((fderiv ℝ (molD φ δ) (eL k y)).le_opNorm _).trans ?_
    rw [norm_single_one, mul_one]
    exact (norm_fderiv_molD_le hd hl hp _).trans (show H ≤ C by unfold C; linarith [show 0 ≤ L*K + H*K^2 + M*K^3 by positivity])
  · intro y v
    refine (molF_lip hd hl hp _ _).trans ?_
    rw [map_add, add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left ((eL k).le_opNorm v) hl).trans (by rw [← mul_assoc]; gcongr; change L*K ≤ C; unfold C; linarith [show 0 ≤ H*K^2 + M*K^3 by positivity])
  · intro y v
    rw [dot]
    have h := rem_line (line y v) (b := molD φ δ (eL k y) (eL k v)) (d := 0) (C := C*‖v‖^2) (by
      intro t ht
      rw [mul_zero, sub_zero, ← ContinuousLinearMap.sub_apply]
      refine (le_opNorm _ _).trans ((mul_le_mul ((molD_lip hd hl hp _ _).trans (mul_le_mul_of_nonneg_left (shift y v t ht) hH))
        ((eL k).le_opNorm v) (norm_nonneg _) (by positivity)).trans ?_)
      change H * (K * ‖v‖) * (K * ‖v‖) ≤ _
      ring_nf
      unfold C; nlinarith [show 0 ≤ (L+H+L*K+M*K^3)*‖v‖^2 by positivity])
    simpa using h
  · intro y v
    rw [dot]
    let w := eL k v
    let F := fderiv ℝ (molD φ δ)
    have hq : v ⬝ᵥ (TinExt.GS φ δ y *ᵥ v) = F (eL k y) w w := by
      simp only [w, eL_eq_sum, map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, TinExt.GS, Matrix.of_apply, mulVec, dotProduct, F, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [hq]
    have h := rem_line (line y v) (b := molD φ δ (eL k y) w) (d := F (eL k y) w w) (C := C*‖v‖^3) (by
      intro t ht
      have hd' (s : ℝ) : HasDerivAt (fun z : ℝ => molD φ δ (eL k (y+z • v)) w - z * (F (eL k y) w w))
          ((F (eL k (y+s • v)) - F (eL k y)) w w) s := by
        have h : HasDerivAt (fun z : ℝ => y+z • v) v s := by simpa using ((hasDerivAt_id s).smul_const v).const_add y
        have h' := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp _
          (((md.differentiable (by norm_num) _).hasFDerivAt).comp (y+s • v) (eL k).hasFDerivAt)).comp_hasDerivAt s h
        simpa [Function.comp_def, F, w, Pi.sub_def] using h'.sub ((hasDerivAt_id' s).mul_const (F (eL k y) w w))
      have hh := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
        (fun s _ => (hd' s).hasDerivWithinAt) (C := C*‖v‖^3) (by
          intro s hs
          refine (le_opNorm _ _).trans ?_
          have h1 := (hess _ _).trans (mul_le_mul_of_nonneg_left (shift y v s hs) hM)
          have h2 := (le_opNorm (F (eL k (y+s • v)) - F (eL k y)) w).trans (mul_le_mul h1 ((eL k).le_opNorm v) (norm_nonneg _) (by positivity))
          refine (mul_le_mul h2 ((eL k).le_opNorm v) (norm_nonneg _) (by positivity)).trans ?_
          change M*(K*‖v‖)*(K*‖v‖)*(K*‖v‖) ≤ _
          unfold C; nlinarith [show 0 ≤ (L+H+L*K+H*K^2)*‖v‖^3 by positivity]) t ⟨ht.1,ht.2.le⟩
      simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at hh
      rw [sub_right_comm]
      exact hh.trans (mul_le_of_le_one_right (by unfold C; positivity) ht.2.le))
    simpa [w] using h

end GaussianComparison.Cascade.Cav
