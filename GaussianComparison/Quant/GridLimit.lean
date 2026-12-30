import GaussianComparison.Quant.GridIntegral

namespace GaussianComparison.Quant.GridLimit
open GridClock GridIntegral FieldDiscs StepGeometry Set Filter Topology Real Moving
noncomputable section
variable {p : ℕ → ℕ} {U : ℝ} {j : Tag} {X g : ℕ → ℕ → ℝ}

def Errors (p : ℕ → ℕ) (U : ℝ) (j : Tag) (X g : ℕ → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i ≤ index (p n) U,
    |X n i-X n 0-∑ k ∈ Finset.range i, g n k / clock (p n-k) j| ≤ ε

def Bounded (p : ℕ → ℕ) (U : ℝ) (g : ℕ → ℕ → ℝ) :=
  ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ i ≤ index (p n) U, |g n i| ≤ C

theorem scales (hp : Tendsto p atTop atTop) :
    Moves (fun n (t : Icc (0:ℝ) U) => ((scale (p n) t:ℝ):ℂ))
      (fun t => (exp (-t.val):ℂ)) := by
  refine of_uniform (Metric.tendstoUniformly_iff.mpr ?_) (by fun_prop)
  intro ε he
  filter_upwards [hp.eventually (eventually_gt_atTop 0),
    (tendsto_one_div_atTop_nhds_zero_nat.comp hp).eventually (gt_mem_nhds he)] with n hn ht
  intro t
  rw [dist_comm,dist_eq_norm_sub,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm_sub]
  exact (close hn t.property.1).trans_lt ht

theorem interpolation (hp : Tendsto p atTop atTop) (hU : 0 ≤ U)
    (hb : Bounded p U g) (he : Errors p U j X g) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) U,
      dist (X n (index (p n) t)) (X n 0 + primitive (g n) (p n) t) ≤ ε := by
  obtain ⟨C,hc,hg⟩ := hb
  have ht := (grows U hU).comp hp
  have hh : Tendsto (fun n => (p n - (index (p n) U + 1))) atTop atTop :=
    tendsto_atTop.2 fun d => (ht.eventually (eventually_ge_atTop (d+1))).mono
      fun n hn => by change d+1 ≤ p n-index (p n) U at hn; omega
  have hv : Tendsto (fun n => 2*C/((p n - (index (p n) U+1):ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hh)
  intro ε hε
  filter_upwards [hg,he _ (half_pos hε),hv.eventually (gt_mem_nhds (half_pos hε)),
    hh.eventually (eventually_gt_atTop 0)] with n hn h1 h2 h3
  intro t h
  have h4 := remainder (g n) j hc.le (by omega : index (p n) U + 1 < p n) hn h.1 h.2
  rw [Real.dist_eq,← sub_sub]
  exact (abs_sub_le _ _ _).trans ((add_le_add (h1 _ (GridClock.mono _ h.2))
    ((abs_sub_comm ..).le.trans h4)).trans (by linarith))

theorem approx (hp : Tendsto p atTop atTop) (hU : 0 ≤ U)
    (hb : Bounded p U g) (he : Errors p U j X g) :
    ∃ (C : ℝ) (D : ℕ → Icc (0:ℝ) U → ℝ), 0 < C ∧
    (∀ n u v, dist (D n u) (D n v) ≤ C*dist u v) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Icc (0:ℝ) U, dist (X n (index (p n) u)) (D n u) ≤ ε := by
  obtain ⟨C,hc,hg⟩ := hb
  classical
  let good := fun n => ∀ i ≤ index (p n) U, |g n i| ≤ C
  refine ⟨C,fun n t => if good n then X n 0+primitive (g n) (p n) t else 0,hc,?_,?_⟩
  · intro n u v
    dsimp only
    split
    · next hn =>
      rw [dist_add_left]
      exact lip _ _ hn u.property.2 v.property.2
    rw [dist_self]; positivity
  intro ε hε
  filter_upwards [hg,interpolation hp hU ⟨C,hc,hg⟩ he ε hε] with n hn ht
  exact fun u => by rw [ite_eq_left (show good n from hn)]; exact ht _ u.property

end
end GaussianComparison.Quant.GridLimit
