import GaussianComparison.Cascade.CavGrad
import GaussianComparison.Cascade.CavMoll
open Real MeasureTheory Matrix Filter Topology Finset
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Bridge
open scoped MatrixOrder Matrix.Norms.Elementwise NNReal
noncomputable section
namespace GaussianComparison.Cascade.Cav
open TinExt TinLip
variable {k : ℕ} {H : KM k} {T δ : ℝ} {c : ℝ≥0}

def rad (H : KM k) := ∑ a, ∑ b, |msq H a b|
def truncM (H : KM k) := 1 + k * ((4 + 8 * rad H ^ 2) * rad H ^ 2)

private lemma tr_local {r s b : ℝ} (ht : 0 ≤ T) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrb : r ≤ b) (hsb : s ≤ b) :
    |hTr T r - hTr T s| ≤ min T b * |r-s| := by
  rcases le_total T b with h|h
  · rw [min_eq_left h]; exact hTr_lip ht hr hs
  rw [min_eq_right h]
  unfold hTr
  rw [if_pos (hrb.trans h), if_pos (hsb.trans h)]
  have he : r^2/2 - s^2/2 = ((r+s)/2)*(r-s) := by ring
  rw [he, abs_mul, abs_of_nonneg (show 0 ≤ (r+s)/2 by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private lemma tr_nonneg {r : ℝ} (ht : 0 ≤ T) (hr : 0 ≤ r) : 0 ≤ hTr T r := by
  simpa [show hTr T 0 = 0 by simp [hTr,ht]] using (hTr_mono_lip ht le_rfl hr).1

private lemma tr_sq {r R : ℝ} (ht : 0 ≤ T) (hr : 0 ≤ r) (hR : 0 ≤ R) (hd : δ ∈ Set.Ioc (0 : ℝ) 1) :
    (min T (r+2*R*δ))^2 ≤ (4+8*R^2)*(hTr T r + δ) := by
  have h0 := hd.1
  have h1 := tr_nonneg ht hr
  have h2 : (min T r)^2 ≤ 2*hTr T r := by
    by_cases h : r ≤ T
    · rw [min_eq_right h,hTr,if_pos h]; linarith
    · rw [min_eq_left (le_of_not_ge h),hTr,if_neg h]; nlinarith
  have hm : min T (r+2*R*δ) ≤ min T r + 2*R*δ := by
    rw [← min_add_add_right]; exact min_le_min (le_add_of_nonneg_right (by positivity)) le_rfl
  have h3 := pow_le_pow_left₀ (le_min ht (by positivity)) hm 2
  have h4 : δ^2 ≤ δ := by nlinarith [hd.2]
  nlinarith only [h2,h3,sq_nonneg (min T r - 2*R*δ),mul_le_mul_of_nonneg_left h4 (sq_nonneg R),
    show 0 ≤ R^2*hTr T r by positivity, h0]

private lemma tr_grad (hH : H.PosSemidef) (ht : 0 ≤ T) (hu : LipschitzWith c (uTr H T))
    (hd : 0 < δ) (y : Fin k → ℝ) (i : Fin k) :
    |gS (liftU (uTr H T)) δ y i| ≤ min T (√(qfH H y)+2*rad H*δ) * rad H := by
  let v : Fin k → ℝ := Pi.single i 1
  have hR : 0 ≤ rad H := by unfold rad; positivity
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h1 := (moll_grad hu hd y).comp_hasDerivAt_of_eq 0 hline (by simp)
  have h2 := HasDerivAt.le_of_lip' h1 (C := min T (√(qfH H y)+2*rad H*δ) * rad H)
    (mul_nonneg (le_min ht (by positivity)) hR) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with t ht'
      simp only [Function.comp_apply, zero_smul, add_zero, sub_zero, Real.norm_eq_abs]
      have htv : ‖t • v‖ ≤ δ := by
        have htb := (Metric.mem_ball.mp ht').le
        simpa [Real.dist_eq, v, norm_smul, Pi.norm_single] using htb
      refine moll_diff hu hd y (t • v) fun z hz => ?_
      have hz' : ‖WithLp.ofLp z‖ ≤ δ := by
        refine (pi_norm_le_iff_of_nonneg hd.le).2 fun a => ?_
        exact (PiLp.norm_apply_le z a).trans (rhoD_supp hd hz).le
      have hh (x : Fin k → ℝ) (hx : ‖x-y‖ ≤ δ+δ) : √(qfH H x) ≤ √(qfH H y)+2*rad H*δ := by
        have h := (abs_le.mp (sqrt_qfH_lip hH x y)).2
        change _ ≤ rad H * ‖x-y‖ at h
        linarith only [h,mul_le_mul_of_nonneg_left hx hR]
      have ha := hh (y-WithLp.ofLp z+t • v) (by
        rw [show y-WithLp.ofLp z+t • v-y = t • v-WithLp.ofLp z by abel]
        exact (norm_sub_le _ _).trans (add_le_add htv hz'))
      have hb := hh (y-WithLp.ofLp z) (by rw [sub_right_comm,sub_self,zero_sub,norm_neg]; linarith)
      have hdif := sqrt_qfH_lip hH (y-WithLp.ofLp z+t • v) (y-WithLp.ofLp z)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, show ‖v‖ = 1 by simp [v, Pi.norm_single], mul_one] at hdif
      rw [mul_assoc]
      exact (tr_local ht (sqrt_nonneg _) (sqrt_nonneg _) ha hb).trans
        (mul_le_mul_of_nonneg_left hdif (le_min ht (by positivity))))
  simpa [v] using h2

private lemma shift_U3 {u : (Fin k → ℝ) → ℝ} {g : (Fin k → ℝ) → Fin k → ℝ}
    {A : (Fin k → ℝ) → KM k} {D : ℝ} (h : U3 u g A D) (b : ℝ) : U3 (fun y => u y + b) g A D :=
  ⟨h.L0,h.cG,h.cH,h.bG,h.bH,fun y v => by simpa using h.t1 y v,
    fun y v => by simpa using h.t2 y v,fun y v => by simpa using h.t3 y v⟩

/-- Smooth approximations of the Huber loss with a gradient estimate independent of the cutoff. -/
theorem trunc_smooth (hH : H.PosSemidef) (ht : 0 ≤ T) {η : ℝ} (he : 0 < η) :
    ∃ u G A D, U3 (k := k) u G A D ∧ (∀ y, |u y - uTr H T y| ≤ η) ∧
      (∀ y, 0 ≤ u y) ∧ (∀ y, G y ⬝ᵥ G y ≤ truncM H * u y) := by
  obtain ⟨c,hu⟩ := uTr_lip hH ht
  let δ := min 1 (η / (2*c+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hde : (2*(c : ℝ)+1)*δ ≤ η := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨D,h⟩ := moll_U3 hd c.2 (liftU_lip hu)
  let u := fun y => uS (liftU (uTr H T)) δ y + (c+1)*δ
  have hcl (y) : uTr H T y + δ ≤ u y ∧ |u y - uTr H T y| ≤ η := by
    have hc : |uS (liftU (uTr H T)) δ y - uTr H T y| ≤ c*δ := uS_close hd c.2 (liftU_lip hu) _
    unfold u; rw [abs_le]; obtain ⟨h1,h2⟩ := abs_le.mp hc
    constructor
    · linarith
    · constructor <;> linarith
  have h0 (y) : 0 ≤ u y := (add_nonneg (tr_nonneg ht (sqrt_nonneg _)) hd.le).trans (hcl y).1
  refine ⟨u,_,_,D,shift_U3 h _, fun y => (hcl y).2,h0,fun y => ?_⟩
  have hR : 0 ≤ rad H := by unfold rad; positivity
  have hb := (tr_sq (r := √(qfH H y)) ht (sqrt_nonneg _) hR ⟨hd,hd1⟩).trans
    (mul_le_mul_of_nonneg_left (hcl y).1 (by positivity))
  let g := gS (liftU (uTr H T)) δ y
  have hgi (i) : g i * g i ≤ (4+8*rad H^2)*u y*rad H^2 := by
    rw [← pow_two,← sq_abs]
    have hi := pow_le_pow_left₀ (abs_nonneg _) (tr_grad hH ht hu hd y i) 2
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have hh := sum_le_sum (s := univ) (fun i _ => hgi i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change ∑ i, g i*g i ≤ truncM H*u y
  unfold truncM
  linarith only [hh,h0 y]
end GaussianComparison.Cascade.Cav
