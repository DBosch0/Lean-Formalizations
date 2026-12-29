/- Almost-sure simplicity for the original Gaussian matrix law. -/
import GaussianComparison.Limit.EdgeSimple
open MeasureTheory Real Filter Topology Set Finset Matrix ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
variable {n p : ℕ}

private theorem slices {m : ℕ} (a : Fin m → ℝ) (P : (Fin m → ℝ) → Prop)
    (hm : MeasurableSet {x | P x}) (h : ∀ x, ∀ᵐ t : ℝ ∂volume, P (a+t • x)) :
    ∀ᵐ x ∂gaussPi m, P x := by
  have hh : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Fin m → ℝ ∂volume, P (a+t • x) :=
    (Measure.ae_ae_comm (p:=fun x t => P (a+t • x))
      (hm.preimage (show Measurable (fun z : (Fin m → ℝ) × ℝ => a+z.2 • z.1) by fun_prop))).mp
      (ae_of_all _ h)
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t,ht,ht'⟩ := (hn.and hh).exists
  have hs := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht)).ae ht'
  have hu := (quasiMeasurePreserving_add_left volume (-a)).ae hs
  have hv : gaussPi m = (volume : Measure (Fin m → ℝ)).withDensity
      (fun x => ∏ r, gaussianPDF 0 1 (x r)) :=
    gaussPi_var_withDensity (fun _ : Fin m => (1 : NNReal)) (fun _ => one_ne_zero)
  rw [hv]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hu] with x hx
  simpa [smul_smul,ht] using hx

theorem momentDet_ae (hp : 0 < p) (hn : p ≤ n) :
    ∀ᵐ X ∂Xlaw n p, momentDet (Xᵀ * X) ≠ 0 := by
  obtain ⟨Y,hy⟩ := simple_example hn
  obtain ⟨G,hG⟩ := (XcEquiv n p hp).surjective Y
  rw [XcEquiv_apply] at hG
  obtain ⟨a,ha⟩ := (iG_injective' (n:=n) (p:=p)).surjective_comp_right G
  have ha' : Ridge.Xc (Tg a) = Y := congrArg Ridge.Xc ha |>.trans hG
  have hm : MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ | momentDet (Xᵀ * X) = 0} :=
    measurableSet_eq_fun continuous_momentDet.measurable measurable_const
  rw [ae_iff]
  simp only [not_not]
  rw [Xlaw_apply n p hp]
  refine Eq.trans ((mp_Tg (n:=n) (p:=p)).measure_preimage ((measurable_Xc n p hm).nullMeasurableSet)).symm ?_
  let F := fun x => Ridge.Xc (Tg (n:=n) (p:=p) x)
  have h : ∀ᵐ x ∂gaussPi _, momentDet ((F x)ᵀ * F x) ≠ 0 := by
    refine slices a _ ?_ fun x => ?_
    · exact ((mp_Tg (n:=n) (p:=p)).measurable (measurable_Xc n p hm)).compl
    have hl (t : ℝ) : F (a + t • x) = Y + t • F x := by
      rw [← ha']
      ext i j
      simp [F,Ridge.Xc,Tg]
      ring
    simp_rw [hl]
    exact momentDet_line Y (F x) hy
  rw [ae_iff] at h
  simp only [not_not] at h
  exact h

theorem simple_dW_ae {α : ℝ} (ha : 0 < α) (hp : 0 < p) (hn : p ≤ n) :
    ∀ᵐ X ∂Xlaw n p, Function.Injective (dW α X) := by
  filter_upwards [momentDet_ae hp hn] with X h
  exact fun _ _ he => simple_of_momentDet X h (div_left_inj₀ ha.ne' |>.mp he)

theorem bottom_simple (hp : 0 < p) (hn : p ≤ n) {α : ℝ} (ha : 0 < α) :
    ∀ᵐ X ∂Xlaw n p, ∃ i, ∀ k, k ≠ i → dW α X i < dW α X k := by
  filter_upwards [simple_dW_ae ha hp hn] with X h
  obtain ⟨i,_,hi⟩ := exists_min_image univ (dW α X) ⟨⟨0,hp⟩,mem_univ _⟩
  exact ⟨i,fun k hk => (hi k (mem_univ k)).lt_of_ne (h.ne (Ne.symm hk))⟩
end GaussianComparison.Limit
