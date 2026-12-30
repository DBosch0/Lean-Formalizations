import GaussianComparison.Quant.ShiftFeature

/-! Limits of the five scalar fields through bounded bilinear forms. -/
namespace GaussianComparison.Quant.FeatureLimit
open ShiftFeature Filter Metric Set Topology
noncomputable section
variable {a M : ℝ}

abbrev Form (a : ℝ) := Space a →ₗ[ℂ] Space a →ₗ[ℂ] ℂ
def Bounded (L : Form a) (M : ℝ) := ∀ x y, ‖L x y‖ ≤ M*‖x‖*‖y‖
def field (L : Form a) (z y : ℂ) := L (feature a z) (feature a y)

theorem analytic {L : Form a} (h : Bounded L M) (ha : 0 < a)
    {z y : ℂ} (hz : z ∈ region a) (hy : y ∈ region a) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => field L p.1 p.2) (z,y) := by
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => (feature a p.1,feature a p.2)) (z,y) :=
    ((ShiftFeature.analytic ha hz).comp (x:=(z,y)) (f:=Prod.fst) analyticAt_fst).prod
      ((ShiftFeature.analytic ha hy).comp (x:=(z,y)) (f:=Prod.snd) analyticAt_snd)
  exact ((L.mkContinuous₂ M h).analyticAt_bilinear _).comp h1

theorem size {L : Form a} (h : Bounded L M) (hm : 0 ≤ M) (ha : 0 < a)
    {z y : ℂ} (hz : z ∈ region a) (hy : y ∈ region a) :
    ‖field L z y‖ ≤ M*(2*(1+‖z‖))*(2*(1+‖y‖)) := by
  exact (h _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (ShiftFeature.size ha hz) hm)
    (ShiftFeature.size ha hy) (norm_nonneg _) (by positivity))

theorem limit (L : ℕ → Form a) (h : ∀ n, Bounded (L n) M) :
    ∃ A : Form a, Bounded A M ∧ ∀ x y,
      Tendsto (fun n => L n x y) (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) (𝓝 (A x y)) := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hh (x y : Space a) := (isCompact_closedBall (0:ℂ) (M*‖x‖*‖y‖)).ultrafilter_le_nhds
    (u.map (fun n => L n x y)) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact Eventually.of_forall fun n => mem_closedBall.mpr (by rw [dist_zero_right]; exact h n x y))
  choose g hg ht using hh
  have hd (x y) : Tendsto (fun n => L n x y) (↑u : Filter ℕ) (𝓝 (g x y)) :=
    by rw [Tendsto,← Ultrafilter.coe_map]; exact ht _ _
  refine ⟨LinearMap.mk₂ ℂ g ?_ ?_ ?_ ?_,fun x y => ?_,hd⟩
  · intro x y z
    exact tendsto_nhds_unique (hd _ _) (by simpa only [map_add,LinearMap.add_apply] using (hd x z).add (hd y z))
  · intro c x y
    exact tendsto_nhds_unique (hd _ _) (by simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul] using (hd x y).const_mul c)
  · intro x y z
    exact tendsto_nhds_unique (hd _ _) (by simpa only [map_add] using (hd x y).add (hd x z))
  · intro c x y
    exact tendsto_nhds_unique (hd _ _) (by simpa only [map_smul,smul_eq_mul] using (hd x y).const_mul c)
  change ‖g x y‖ ≤ M*‖x‖*‖y‖
  simpa only [mem_closedBall,dist_zero_right] using hg x y

theorem extension {L : ℕ → Form a} (h : ∀ n, Bounded (L n) M)
    {X : ℝ → ℝ → ℂ}
    (hx : ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), Tendsto (fun n => field (L n) z y) atTop (𝓝 (X z y))) :
    ∃ A : Form a, Bounded A M ∧ ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), field A z y = X z y := by
  obtain ⟨A,ha,ht⟩ := limit L h
  exact ⟨A,ha,fun z hz y hy => tendsto_nhds_unique (ht _ _)
    ((hx z hz y hy).mono_left (Ultrafilter.of_le _))⟩
end
end GaussianComparison.Quant.FeatureLimit
