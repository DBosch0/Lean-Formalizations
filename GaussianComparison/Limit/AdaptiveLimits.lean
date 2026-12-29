import GaussianComparison.Limit.HierAdUp

open Filter Topology
namespace GaussianComparison.Limit
noncomputable section

/-- Fixed-mesh entropy condition in the temperature convention of the paper. -/
theorem adaptive_entropy {β : ℕ → ℝ} {n : ℕ → ℕ} (d : ℝ)
    (h : Tendsto (fun j => β j / (n j : ℝ)) atTop atTop) :
    Tendsto (fun j => n j * Real.log (3 / d) / β j) atTop (𝓝 0) := by
  simpa only [Function.comp_def, inv_div, div_mul_eq_mul_div, zero_mul] using
    (tendsto_inv_atTop_zero.comp h).mul_const (Real.log (3 / d))

def adaptiveSup (α γ A u κ : ℝ) :=
  sSup {v | ∃ b ∈ Set.Icc (0:ℝ) 1, v = Pclosed α γ A u b κ}

/-- Apply the fixed-mesh conclusion with covariance upper bound zero, first
taking the mesh to zero and then the outer inverse temperature down to κ. -/
theorem adaptive_vanishing {v : ℕ → ℝ} {α γ A u κ : ℝ}
    (h : ∀ᶠ l in 𝓝[>] κ, ∀ᶠ d in 𝓝[>] (0:ℝ),
      LimsupLe v (adaptiveSup α γ A u κ + κ * 0 / 2 + (1 + (A+u)) * (l - κ) + 2*d)) :
    LimsupLe v (adaptiveSup α γ A u κ) := by
  intro ε he
  have ht : Tendsto (fun l => (1 + (A+u)) * (l - κ)) (𝓝[>] κ) (𝓝 0) := by
    simpa using (((continuous_id.tendsto κ).sub_const κ).const_mul (1 + (A+u))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi κ))
  obtain ⟨l,hl,hl'⟩ := (h.and (ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity)))).exists
  obtain ⟨d,hd,hd'⟩ := (hl.and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < ε/6 by positivity))))).exists
  filter_upwards [hd (ε/3) (by positivity)] with j hj
  have h1 : d < ε/6 := hd'.2
  change (1 + (A+u)) * (l - κ) < ε/3 at hl'
  linarith

/-- Optimize over all nonnegative tilts, including zero variance. -/
theorem adaptive_infimum {v : ℕ → ℝ} {α γ κ : ℝ}
    (h : ∀ A u : ℝ, 0 ≤ A → 0 ≤ u → LimsupLe v (adaptiveSup α γ A u κ)) :
    LimsupLe v (sInf {z | ∃ A u : ℝ, 0 ≤ A ∧ 0 ≤ u ∧ z = adaptiveSup α γ A u κ}) := by
  let S := {z | ∃ A u : ℝ, 0 ≤ A ∧ 0 ≤ u ∧ z = adaptiveSup α γ A u κ}
  have hn : S.Nonempty := ⟨_,0,0,le_rfl,le_rfl,rfl⟩
  intro ε he
  by_cases hb : BddBelow S
  · obtain ⟨_,⟨A,u,ha,hu,rfl⟩,hz⟩ := exists_lt_of_csInf_lt hn
      (show sInf S < sInf S + ε/2 by linarith)
    filter_upwards [h A u ha hu (ε/2) (by positivity)] with j hj
    change v j ≤ sInf S + ε
    linarith
  · obtain ⟨z,hz,hlt⟩ := not_bddBelow_iff.mp hb (sInf S)
    obtain ⟨A,u,ha,hu,rfl⟩ := hz
    filter_upwards [h A u ha hu ε he] with j hj
    exact hj.trans (add_le_add_left hlt.le _)
end
end GaussianComparison.Limit
