import GaussianComparison.Attention.ShortcutDesign

/-! Paper VII, Theorem 6.4. A finite-sample upper bound on late exit. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory Real Module Filter
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- A test vector in an approximate two-dimensional Krylov space.
The definition uses no spectral data or trajectory. -/
def RayleighTest (M : E →ₗ[ℝ] E) (v : E) (a : ℝ) : Prop :=
  ∃ (y : E) (K D H δ r t : ℝ), 1.05375 < K ∧ 0 < H ∧
    (∀ x, ‖M x‖ ≤ K*‖x‖) ∧
    1.05375*‖y‖^2 + (K-1.05375)*D^2 ≤ ⟪y,M y⟫_ℝ ∧
    ‖y - (r • v + t • M v)‖ ≤ δ ∧ |r| + |t| * K ≤ H ∧ a*H+δ ≤ D

def lateExit (v x : E) (d ρ b : ℝ) (T : ℕ) (X : TrainingPairs E n) : Prop :=
  ∀ k ≤ T, ‖(update (offData v d X) ρ 0)^[k] x‖ < b/√d

def failedTest (v : E) (d ρ B a : ℝ) (X : TrainingPairs E n) : Prop :=
  ¬ (DesignBound (offData v d X) B ∧ RayleighTest (offOperator v d ρ X) v a)

variable [FiniteDimensional ℝ E]

theorem RayleighTest.mass {M : E →ₗ[ℝ] E} {v : E} {a : ℝ} (ht : RayleighTest M v a)
    (h : M.IsSymmetric) : a ≤ ‖highPart h 1.05375 v‖ := by
  obtain ⟨y,K,D,H,δ,r,t,hK,hH,hM,hy,he,ht,hd⟩ := ht
  exact le_trans ((le_div_iff₀ hH).mpr (by linarith))
    (rayleigh_observation h hK hM hH hy he ht)

set_option maxRecDepth 4096 in
theorem design_exit {v x : E} {A B b d ρ a ε K : ℝ} {T : ℕ} {X : TrainingPairs E n}
    (hd : 0 < d) (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : (n:ℝ) ≤ A*d)
    (hb : 0 < b) (ha : 0 < a) (hK : 0 < K)
    (hs : 21*(A^2*B^3)*b^2 < 0.0001) (hs' : (A^2*B^3)*b^2 ≤ 0.00005*(a/K))
    (hT : b/√d ≤ 1.0536^T * (a*ε)) (h : DesignBound (offData v d X) B)
    (hx : ‖x‖ ≤ K*ε) (hp : a*ε ≤ ‖offProjection v d ρ 1.05375 X x‖) :
    ¬ lateExit v x d ρ b T X := by
  let w := fun k : ℕ => (update (offData v d X) ρ 0)^[k] x
  have he : (A^2*B^3*d)*(b/√d)^2 = A^2*B^3*b^2 := by
    rw [div_pow,sq_sqrt hd.le]
    field_simp
  have hsym := off_symmetric v d ρ X
  have hstep (i) : ‖w (i+1) - offOperator v d ρ X (w i)‖ ≤
      (A^2*B^3)*d*‖w i‖^2*‖w i‖ := by
    unfold w
    rw [Function.iterate_succ_apply']
    exact off_remainder hd hB hA hn h ρ _
  have h₁ : 21*(A^2*B^3*d)*(b/√d)^2 < 0.0001 := by
    rw [mul_assoc,he,← mul_assoc]
    exact hs
  have hp0 : a*ε ≤ ‖highPart hsym 1.05375 (w 0)‖ := by
    unfold offProjection at hp
    simpa only [w,Function.iterate_zero_apply] using hp
  have h₂ : a/K * ‖w 0‖ ≤ ‖offProjection v d ρ 1.05375 X (w 0)‖ := by
    apply le_trans (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ a/K))
    rw [← mul_assoc,div_mul_cancel₀ _ hK.ne']
    exact hp
  unfold offProjection at h₂
  have h₃ : b/√d ≤ 1.0536^T * ‖highPart hsym 1.05375 (w 0)‖ :=
    hT.trans (mul_le_mul_of_nonneg_left hp0 (by positivity))
  obtain ⟨k,hk,hex⟩ := observed_exit (T := T) (A := fun y => ‖highPart hsym 1.05375 y‖) (w := w) (M := offOperator v d ρ X)
    (fun u z => (hsym u z).symm) (by positivity) (by positivity) h₁ (fun i _ => hstep i)
    (high_norm hsym 1.05375) (projection_step _ (high_norm hsym _)
      (high_expansion hsym (by norm_num : (0:ℝ) ≤ 1.05375))) (by positivity : 0 < a/K)
    (he.le.trans hs') h₂ h₃
  exact fun hlate => (hlate k hk).not_ge hex


variable [MeasurableSpace E] [BorelSpace E]

theorem late_exit_probability {v u : E} {A B b d ρ c a ε K : ℝ} {T : ℕ}
    (hv : ‖v‖ = 1) (hu : ⟪v,u⟫_ℝ = 0) (hd : 0 < d) (hd' : 1 < (finrank ℝ E : ℝ))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : (n:ℝ) ≤ A*d)
    (hb : 0 < b) (ha : 0 < a) (hc : 0 < c) (hK : 0 < K) (he : 0 ≤ ε)
    (hs : 21*(A^2*B^3)*b^2 < 0.0001)
    (hs' : (A^2*B^3)*b^2 ≤ 0.00005*((c*a^2/2)/K))
    (hT : b/√d ≤ 1.0536^T * ((c*a^2/2)*ε)) (hx : ‖c • v + u‖ ≤ K) :
    (sampleLaw (tokenLaw E) n).real {X | lateExit v (ε • (c • v + u)) d ρ b T X} ≤
      (sampleLaw (tokenLaw E) n).real {X | failedTest v d ρ B a X} +
      ‖u‖^2 / (((finrank ℝ E:ℝ)-1)*c^2*a^4) := by
  have hp := gaussian_initial_failure n d ρ 1.05375 hv hu hc ha he hd'
  refine le_trans (measureReal_mono ?_)
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hp))
  intro X hlate
  by_cases hbad : failedTest v d ρ B a X
  · exact Or.inl hbad
  obtain ⟨hD,hR⟩ := not_not.mp hbad
  refine Or.inr ⟨hR.mass (off_symmetric v d ρ X),lt_of_not_ge (fun hgood => ?_)⟩
  have hnorm : ‖ε • (c • v + u)‖ ≤ K*ε := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he,mul_comm]
    exact mul_le_mul_of_nonneg_right hx he
  exact design_exit hd hA hB hn hb (by positivity) hK hs hs' hT hD hnorm hgood hlate


open Topology

theorem gaussian_escape_of_tests {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)]
    [∀ d, InnerProductSpace ℝ (F d)] [∀ d, FiniteDimensional ℝ (F d)]
    [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
    {v u : ∀ d, F d} {N : ℕ → ℕ} {ρ : ℕ → ℝ} {A B b p a c K : ℝ}
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, ‖v d‖ = 1 ∧ ⟪v d,u d⟫_ℝ = 0 ∧ ‖u d‖ ≤ K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : ∀ᶠ d in atTop, (N d:ℝ) ≤ A*d)
    (hp : 1/2 < p) (hb : 0 < b) (ha : 0 < a) (hc : 0 < c) (hK : 0 ≤ K)
    (hs : 21*(A^2*B^3)*b^2 < 0.0001)
    (hs' : (A^2*B^3)*b^2 ≤ 0.00005*((c*a^2/2)/(c+K)))
    (ht : Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | failedTest (v d) d (ρ d) B a X}) atTop (𝓝 0)) :
    Tendsto (fun d => (sampleLaw (tokenLaw (F d)) (N d)).real
      {X | lateExit (v d) ((d:ℝ)^(-p) • (c • v d + u d)) d (ρ d) b (escapeTimeBound p d) X})
        atTop (𝓝 0) := by
  have hsub : Tendsto (fun d : ℕ => (d:ℝ)-1) atTop atTop := by
    apply tendsto_atTop.2
    intro y
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (y+1))]
      with i hi using (le_sub_iff_add_le.mpr hi)
  have hden : Tendsto (fun d : ℕ => ((d:ℝ)-1)*c^2*a^4) atTop atTop :=
    (hsub.atTop_mul_const (by positivity)).atTop_mul_const
      (by positivity)
  have herr := (tendsto_const_nhds (x := K^2)).div_atTop hden
  have hlim := ht.add herr
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun d => measureReal_nonneg)) ?_
  have htime := tendsto_natCast_atTop_atTop.eventually
    (escape_scale hb (show 0 < c*a^2/2 by positivity) hp)
  filter_upwards [hd,hv,hn,htime,eventually_gt_atTop 1] with d hdim hvec hsize hT hd'
  have hd1 : (1:ℝ) < d := by exact_mod_cast hd'
  have hd0 : (0:ℝ) < d := by linarith
  obtain ⟨hv',hu',hk⟩ := hvec
  have hnorm : ‖c • v d + u d‖ ≤ c+K := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,hv',mul_one,Real.norm_eq_abs,abs_of_pos hc]
    exact add_le_add le_rfl hk
  have he := late_exit_probability (ρ := ρ d) hv' hu' hd0 (by rw [hdim]; exact hd1)
    hA hB hsize hb ha hc (by positivity : 0 < c+K)
    (by positivity : 0 ≤ (d:ℝ)^(-p)) hs hs' hT hnorm
  rw [hdim] at he
  exact he.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hk 2) (by have := sub_pos.mpr hd1; positivity)))

end
end GaussianComparison.Attention.Shortcut
