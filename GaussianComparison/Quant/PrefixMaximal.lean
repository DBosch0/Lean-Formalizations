import GaussianComparison.Quant.PrefixError

namespace GaussianComparison.Quant.PrefixMaximal
open PrefixError HaarPath HaarSpace HaarMaximal StepGeometry StepEstimate FieldDiscs Variational
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {i k p : ℕ} {H W B A u δ ε a : ℝ}
    {η : Measure (Matrix (Fin p) (Fin p) ℝ)}
    (e : OrthonormalBasis (Fin p) ℝ E) {m : MetricData E} {T : E →ₗ[ℝ] E}
    {f : ℝ → ℝ} {grid : Finset ℝ} (j : Tag) {z t : ℝ}

theorem clockBound (hd : 2 ≤ p-i) (ha : (p:ℝ)/(p-i:ℕ) ≤ A) :
    0 < clock (p-i) j ∧ (clock (p-i) j)⁻¹ ≤ 2*A/p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hd' : (2:ℝ) ≤ (p-i:ℕ) := by exact_mod_cast hd
  have h0 : 0 < ((p-i:ℕ):ℝ) := by linarith
  have h1 : ((p-i:ℕ):ℝ)/2 ≤ clock (p-i) j := by cases j <;> simp [clock] <;> linarith
  have h2 := (half_pos h0).trans_le h1
  refine ⟨h2,(inv_anti₀ (half_pos h0) h1).trans ?_⟩
  rw [inv_div,div_le_div_iff₀ h0 hp]
  linarith [(div_le_iff₀ h0).mp ha]

theorem ratio (hi : i ≤ k) (hk : k+2 ≤ p) (ha : (p:ℝ)/(p-k:ℕ) ≤ A) :
    (p:ℝ)/(p-i:ℕ) ≤ A :=
  le_trans (div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast (show 0 < p-k by omega))
    (by exact_mod_cast Nat.sub_le_sub_left hi p)) ha

theorem maximal (h : Data m T p f grid H W B) (hη : Limit.IsHaarO p η)
    (hk : k+2 ≤ p) (ha : (p:ℝ)/(p-k:ℕ) ≤ A) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hu : 0 < u) (hu' : u < 1) (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hb : ∀ d ≥ p-k, (cost m.a H W B A j z t).bias (StepCost.args d grid.card u) ≤ δ) :
    η.real {O | ∃ i ≤ k, ε < |error m T p f j z t i (dirs e O)|} ≤
      (4*A*ε*δ+(2*A)^2*HaarError.bound (cost m.a H W B A j z t).second/p)/ε^2 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hA : 0 < A := lt_of_lt_of_le (div_pos hp
    (by exact_mod_cast (show 0 < p-k by omega))) ha
  let C := HaarError.bound (cost m.a H W B A j z t).second
  have hc : 0 ≤ C := by unfold C HaarError.bound; positivity
  refine (HaarError.maximal e _ hη (show k ≤ p by omega)
    (PrefixError.measurable m T p f j z t h.mono.measurable)
    (PrefixError.history m T p f j z t) (fun v => by simp [PrefixError.error])
    (C:=(2*A/p)^2*C) (b:=2*A/p*δ) ?_ he (by positivity) (by positivity)).trans ?_
  swap
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hk' : (k:ℝ) ≤ p := by exact_mod_cast (show k ≤ p by omega)
    refine (mul_le_mul_of_nonneg_right hk' (by positivity)).trans_eq ?_
    change _ = 4*A*ε*δ+(2*A)^2*C/p
    field_simp
    ring
  intro i hi O hO
  have hi' : i < p := by omega
  have hs := sample j e h hi' (by omega) hO (ratio hi.le hk ha) hu hu' hz ht
  obtain ⟨hr,hr'⟩ := clockBound j (by omega : 2 ≤ p-i) (ratio hi.le hk ha)
  unfold inc
  simp only [revealStep]
  exact HaarError.rescale hs hr (hb _ (by omega)) hd' hr'


theorem threshold (c : StepCost.Cost) (N : ℕ) (hA : 0 < A)
    {r : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ u ∈ Set.Ioo (0:ℝ) 1, ∃ δ ∈ Set.Ioc (0:ℝ) 1,
    (∀ d ≥ D, c.bias (StepCost.args d N u) ≤ δ) ∧
    ∀ n : ℕ, D ≤ n → (4*A*ε*δ+(2*A)^2*HaarError.bound c.second/n)/ε^2 < r := by
  let δ := min 1 (r*ε/(8*A))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨u,hu,ht⟩ := StepCost.small c N hd
  have h1 : 4*A*ε*δ/ε^2 < r := by
    have hδ : δ*(8*A) ≤ r*ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hδ he.le,show 0 < r*ε^2 by positivity]
  have h2 : Tendsto (fun n : ℕ => (2*A)^2*HaarError.bound c.second/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 := (h2.const_add (4*A*ε*δ)).div_const (ε^2)
  rw [add_zero] at h3
  obtain ⟨D,hD⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and
    (ht.and (h3.eventually (gt_mem_nhds h1))))
  exact ⟨D,(hD D le_rfl).1,u,hu,δ,⟨hd,min_le_left ..⟩,fun d hd => (hD d hd).2.1.le,
    fun n hn => (hD n hn).2.2⟩

theorem uniform (a H W B : ℝ) (grid : Finset ℝ) (hA : 0 < A)
    (hz : 0 ≤ z) (ht : 0 ≤ t) {r : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ D : ℕ, ∀ {p k : ℕ}, D ≤ p-k → (p:ℝ)/(p-k:ℕ) ≤ A →
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis (Fin p) ℝ E)
        {m : MetricData E} {T : E →ₗ[ℝ] E} {f : ℝ → ℝ}, m.a = a →
        Data m T p f grid H W B → ∀ {η : Measure (Matrix (Fin p) (Fin p) ℝ)}, Limit.IsHaarO p η →
          η.real {O | ∃ i ≤ k, ε < |error m T p f j z t i (dirs e O)|} < r := by
  obtain ⟨D,hD,u,hu,δ,hδ,hb,hn⟩ := threshold (cost a H W B A j z t) grid.card hA hr he
  refine ⟨D,?_⟩
  intro p k hk ha E _ _ _ _ _ e m T f hm h η hη
  subst a
  exact (maximal e j h hη (by omega) ha hz ht hu.1 hu.2 he hδ.1 hδ.2
    (fun d hd => hb d (by omega))).trans_lt (hn p (by omega))

theorem bounded (h : Data m T p f grid H W B) (hi : i < p) (hd : 2 ≤ p-i)
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (ha : (p:ℝ)/(p-i:ℕ) ≤ A) (hz : 0 ≤ z) (ht : 0 ≤ t) (hu : 0 < u) (hu' : u < 1) :
    |prediction m T p f j z t i (dirs e O)| ≤ 1+(cost m.a H W B A j z t).second+
      (cost m.a H W B A j z t).bias (StepCost.args (p-i) grid.card u) :=
  Estimate.target (sample j e h hi hd hO ha hu hu' hz ht)

end
end GaussianComparison.Quant.PrefixMaximal
