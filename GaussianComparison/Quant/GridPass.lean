import GaussianComparison.Quant.GridLimit
import GaussianComparison.Quant.PathExtract

namespace GaussianComparison.Quant.GridPass
open GridClock GridIntegral GridLimit FieldDiscs StepGeometry Set Filter Topology Real Moving
open MeasureTheory FeatureState FieldCompact
noncomputable section
variable {p : ℕ → ℕ} {U t : ℝ} {j : Tag} {X g : ℕ → ℕ → ℝ}

theorem integral (hp : Tendsto p atTop atTop) (ht : t ∈ Icc 0 U)
    (hb : GridLimit.Bounded p U g) (he : Errors p U j X g)
    {x y : ℂ} {G : ℝ → ℂ}
    (hx : Tendsto (fun n => (X n 0:ℂ)) atTop (𝓝 x))
    (hy : Tendsto (fun n => (X n (index (p n) t):ℂ)) atTop (𝓝 y))
    (hg : ∀ u ∈ Icc 0 t,
      Tendsto (fun n => (g n (index (p n) u):ℂ)) atTop (𝓝 (G u))) :
    y-x = ∫ u in (0:ℝ)..t, G u := by
  have hi := interpolation hp (ht.1.trans ht.2) hb he
  obtain ⟨C,_,hC⟩ := hb
  have h1 : Tendsto (fun n => (primitive (g n) (p n) t:ℂ)) atTop
      (𝓝 (∫ u in (0:ℝ)..t, G u)) := by
    simp only [primitive,← intervalIntegral.integral_ofReal]
    simp only [intervalIntegral.integral_of_le ht.1]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrableOn_const (μ:=volume) (s:=Ioc 0 t) (C:=C) measure_Ioc_lt_top.ne) ?_
    · exact Eventually.of_forall fun n => (Complex.continuous_ofReal.measurable.comp
        ((measurable_of_countable (g n)).comp (GridClock.mono (p n)).measurable)).aestronglyMeasurable
    · filter_upwards [hC] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact hn _ (GridClock.mono _ (hu.2.trans ht.2))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hg u ⟨hu.1.le,hu.2⟩
  refine tendsto_nhds_unique ((hy.sub hx).congr_dist ?_) h1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hi _ (half_pos hε)] with n hn
  have h2 := hn t ht
  simp only [Real.dist_eq] at h2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_eq_norm_sub,
    ← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sub_sub]
  exact h2.trans_lt (half_lt_self hε)

variable {Y g' : ℕ → ℕ → Values}
def path (p : ℕ → ℕ) (Y : ℕ → ℕ → Values) (n : ℕ) (t : Icc (0:ℝ) U) :=
  Y n (index (p n) t)

def Good (p : ℕ → ℕ) (Y g : ℕ → ℕ → Values) (U : ℝ) :=
  ∀ j q, let F := fun X : ℕ → ℕ → Values => fun n i => atPair (X n i) j (test q)
    ; GridLimit.Bounded p U (F g) ∧ Errors p U j (F Y) (F g)

theorem control (hp : Tendsto p atTop atTop) (hU : 0 ≤ U) (hg : Good p Y g' U) :
    Controlled (path (U:=U) p Y) :=
  fun j q => approx (X:=fun n i => atPair (Y n i) j (test q)) (g:=fun n i => atPair (g' n i) j (test q)) (j:=j) hp hU (hg j q).1 (hg j q).2

theorem subseq (hg : Good p Y g' U) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Good (p ∘ φ) (Y ∘ φ) (g' ∘ φ) U := by
  intro j q
  obtain ⟨⟨C,hC,hb⟩,he⟩ := hg j q
  exact ⟨⟨C,hC,hφ.eventually hb⟩,fun ε hε => hφ.eventually (he ε hε)⟩

end
end GaussianComparison.Quant.GridPass
