/-
Paper IV, `app:lbk`: the local theorem. Near a point `(Θ₀, Q₀)` the total loss is, with probability tending to one, at least
`n (−√(L/α) tr(Ξ^{1/2}Q₀Ξ^{1/2})^{1/2} + inf_Λ[…] − ε)`.

**Status: proved**.
-/
import GaussianComparison.Attention.KLocal

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped MatrixOrder

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Static GaussianComparison.Gauss Explore
open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

namespace KLin

lemma tendsto_biUnion0 {ι : Type*} {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)] (F : Finset ι) {A : ι → ∀ j, Set (Ω j)}
    (h : ∀ i ∈ F, Tendsto (fun j => (μ j).real (A i j)) atTop (𝓝 0)) : Tendsto (fun j => (μ j).real (⋃ i ∈ F, A i j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => ∑ i ∈ F, (μ j).real (A i j)) atTop (𝓝 0) := by simpa using tendsto_finsetSum F h
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_biUnion_finset_le _ _) h1

lemma tendsto_union0 {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)] {A B : ∀ j, Set (Ω j)}
    (hA : Tendsto (fun j => (μ j).real (A j)) atTop (𝓝 0)) (hB : Tendsto (fun j => (μ j).real (B j)) atTop (𝓝 0)) : Tendsto (fun j => (μ j).real (A j ∪ B j)) atTop (𝓝 0) := by
  have h1 := hA.add hB
  rw [add_zero] at h1
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun j => measureReal_union_le _ _) h1

/-- Two events of small probability leave a point. -/
lemma exists_good {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {A B : Set Ω} (hA : ν.real A < 1 / 2) (hB : ν.real B < 1 / 2) : ∃ ω, ω ∉ A ∧ ω ∉ B := by
  by_contra h
  push Not at h
  have : (Set.univ : Set Ω) ⊆ A ∪ B := fun ω _ => by
    by_cases ha : ω ∈ A
    · exact Or.inl ha
    · exact Or.inr (h ω ha)
  have h1 := (measureReal_mono this (measure_ne_top ν _)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h1; linarith

variable (M : GenModel)

/-- The sizes of the local problem. -/
lemma loc_sizes {α : ℝ} (hα : 0 < α) (k : ℕ) {n q : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hρ : Tendsto (fun j => (q j : ℝ) / n j) atTop (𝓝 α⁻¹)) :
    Tendsto (fun j => ((n j * M.L : ℕ) : ℝ) / ((q j + k : ℕ) : ℝ)) atTop (𝓝 (M.L * α)) ∧
    (∀ r > 0, ∀ᶠ j in atTop, √(((n j * M.L : ℕ) : ℝ) * ((q j + k : ℕ) : ℝ)) ≤ n j * (√((M.L : ℝ) / α) + r)) ∧
    ∀ᶠ j in atTop, ((q j + k : ℕ) : ℝ) ≤ (α⁻¹ + 1) * ((n j * M.L : ℕ) : ℝ) := by
  have hL : (0 : ℝ) < M.L := Nat.cast_pos.2 M.hL
  have hL1 : (1 : ℝ) ≤ M.L := by exact_mod_cast M.hL
  have hnr : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h1 : Tendsto (fun j => ((q j + k : ℕ) : ℝ) / n j) atTop (𝓝 α⁻¹) := by
    have h := hρ.add (hnr.const_div_atTop (k : ℝ))
    rw [add_zero] at h
    exact h.congr fun j => by push_cast; rw [add_div]
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · have h2 := (h1.inv₀ (by positivity)).const_mul (M.L : ℝ)
    rw [inv_inv] at h2
    exact h2.congr fun j => by rw [inv_div]; push_cast; ring
  · have h2 : Tendsto (fun j => √((M.L : ℝ) * (((q j + k : ℕ) : ℝ) / n j))) atTop (𝓝 (√((M.L : ℝ) / α))) := by
      have := (h1.const_mul (M.L : ℝ)).sqrt
      rwa [← div_eq_mul_inv] at this
    filter_upwards [h2.eventually (gt_mem_nhds (show √((M.L : ℝ) / α) < √((M.L : ℝ) / α) + r by linarith)), hn.eventually_gt_atTop 0] with j h3 h4
    have hnj : (0 : ℝ) < n j := Nat.cast_pos.2 h4
    have e : ((n j * M.L : ℕ) : ℝ) * ((q j + k : ℕ) : ℝ) = (n j : ℝ) ^ 2 * ((M.L : ℝ) * (((q j + k : ℕ) : ℝ) / n j)) := by push_cast; field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnj.le]
    exact mul_le_mul_of_nonneg_left h3.le hnj.le
  · filter_upwards [h1.eventually (gt_mem_nhds (show α⁻¹ < α⁻¹ + 1 by linarith)), hn.eventually_gt_atTop 0] with j h3 h4
    have hnj : (0 : ℝ) < n j := Nat.cast_pos.2 h4
    have h5 := ((div_lt_iff₀ hnj).1 h3).le
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    push_cast; nlinarith

/-- The event on which the auxiliary bound may fail. -/
def Saux (F : Finset (Matrix (Fin M.k) (Fin M.k) ℝ)) (Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ) (Q0 : Matrix (Fin M.k) (Fin M.k) ℝ) (r t ε0 : ℝ) (n p : ℕ) :
    Set ((Fin n → Fin M.L × Fin M.s → ℝ) × (Noise (n * M.L) p M.k → ℝ)) :=
  ((⋃ ab ∈ (Finset.univ : Finset (Fin M.k × Fin M.k)), {x | r < |(cg (p : ℝ) (gam x.2) (gam x.2)) ab.1 ab.2 - (1 : Matrix (Fin M.k) (Fin M.k) ℝ) ab.1 ab.2|}) ∪
    {x | t * √((n * M.L : ℕ) : ℝ) < nF (hh x.2)}) ∪
    ⋃ Λ ∈ F, {x | ε0 < |(n : ℝ)⁻¹ * ∑ μ, envK M Λ (HsK M (x.1 μ)) (Wbar M Θ0 Q0 (x.1 μ) (zet x.2 μ)) - MenvK M Λ Θ0 Q0|}

lemma measurable_Saux {F : Finset (Matrix (Fin M.k) (Fin M.k) ℝ)} (hF : ∀ Λ ∈ F, Λ.PosDef) (Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ) (Q0 : Matrix (Fin M.k) (Fin M.k) ℝ) (r t ε0 : ℝ) (n p : ℕ) :
    MeasurableSet (Saux M F Θ0 Q0 r t ε0 n p) := by
  refine ((Finset.measurableSet_biUnion _ fun ab _ => ?_).union ?_).union (Finset.measurableSet_biUnion _ fun Λ hΛ => ?_)
  · refine measurableSet_lt measurable_const ?_
    simp only [cg, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, gam]
    fun_prop
  · refine measurableSet_lt measurable_const ?_
    unfold nF frob hh
    fun_prop
  · refine measurableSet_lt measurable_const (Measurable.abs (Measurable.sub_const (Measurable.const_mul ?_ _) _))
    have hm := measurable_envZ M (hF Λ hΛ) Θ0 Q0
    generalize hG : (fun zζ : (Fin M.L × Fin M.s → ℝ) × (Fin M.L × Fin M.k → ℝ) => envK M Λ (HsK M zζ.1) (Wbar M Θ0 Q0 zζ.1 zζ.2)) = G at hm
    have hG' : ∀ a b, envK M Λ (HsK M a) (Wbar M Θ0 Q0 a b) = G (a, b) := fun a b => congrFun hG (a, b)
    simp only [hG']
    refine Finset.measurable_sum _ fun μ _ => ?_
    exact hm.comp (f := fun x : (Fin n → Fin M.L × Fin M.s → ℝ) × (Noise (n * M.L) p M.k → ℝ) => (x.1 μ, zet x.2 μ)) (((measurable_pi_apply μ).comp measurable_fst).prodMk (by unfold zet; fun_prop))

lemma Saux_prob {F : Finset (Matrix (Fin M.k) (Fin M.k) ℝ)} (hF : ∀ Λ ∈ F, Λ.PosDef) (Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ) (Q0 : Matrix (Fin M.k) (Fin M.k) ℝ) {r t ε0 : ℝ} (hr : 0 < r) (hε0 : 0 < ε0)
    {n p : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hh0 : Tendsto (fun j => (gaussV (E := Noise (n j * M.L) (p j) M.k) 1).real {ω | t * √((n j * M.L : ℕ) : ℝ) < nF (hh ω)}) atTop (𝓝 0)) :
    Tendsto (fun j => ((zL M (n j)).prod (gaussV (E := Noise (n j * M.L) (p j) M.k) 1)).real (Saux M F Θ0 Q0 r t ε0 (n j) (p j))) atTop (𝓝 0) := by
  have hs : ∀ j (A : Set (Noise (n j * M.L) (p j) M.k → ℝ)), ((zL M (n j)).prod (gaussV (E := Noise (n j * M.L) (p j) M.k) 1)).real (Prod.snd ⁻¹' A) ≤ (gaussV (E := Noise (n j * M.L) (p j) M.k) 1).real A := fun j A => by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have hmp := measurePreserving_snd (μ := zL M (n j)) (ν := gaussV (E := Noise (n j * M.L) (p j) M.k) 1)
    have := Measure.le_map_apply (μ := (zL M (n j)).prod (gaussV (E := Noise (n j * M.L) (p j) M.k) 1)) hmp.measurable.aemeasurable A
    rwa [hmp.map_eq] at this
  refine tendsto_union0 (tendsto_union0 (tendsto_biUnion0 _ fun ab _ => ?_) ?_) (tendsto_biUnion0 F fun Λ hΛ => env_event M (hF Λ hΛ) Θ0 Q0 hn p ε0 hε0)
  · exact squeeze_zero (fun _ => measureReal_nonneg) (fun j => hs j {ω | r < |(cg (p j : ℝ) (gam ω) (gam ω)) ab.1 ab.2 - (1 : Matrix (Fin M.k) (Fin M.k) ℝ) ab.1 ab.2|})
      (gram_event M.k (fun j => n j * M.L) hp ab.1 ab.2 r hr)
  · exact squeeze_zero (fun _ => measureReal_nonneg) (fun j => hs j _) hh0

/-- The selection of the first `q` columns of the noise. -/
def selG {n q : ℕ} (ω : Noise (n * M.L) (q + M.k) M.k → ℝ) : (Fin n × Fin M.L) × Fin q → ℝ := fun e => ω (Sum.inl (finProdFinEquiv e.1, Fin.castAdd M.k e.2))

lemma mp_selG (n q : ℕ) : MeasurePreserving (selG M (n := n) (q := q)) (gaussV 1) (gaussV 1) :=
  mp_sel' (e := fun e : (Fin n × Fin M.L) × Fin q => (Sum.inl (finProdFinEquiv e.1, Fin.castAdd M.k e.2) : Noise (n * M.L) (q + M.k) M.k)) fun x y h => by
    simp only [Sum.inl.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.castAdd_inj] at h
    exact Prod.ext h.1 h.2

lemma Gm_selG {n q : ℕ} (ω : Noise (n * M.L) (q + M.k) M.k → ℝ) : Gm (selG M ω) = GT ω := by
  ext i j
  show ω (Sum.inl (finProdFinEquiv (finProdFinEquiv.symm i), _)) = _
  rw [Equiv.apply_symm_apply]; rfl

lemma CS_zero {n : ℕ} (z : Fin n → Fin M.L × Fin M.s → ℝ) : CS M z 0 = 0 := by
  ext i b; simp [CS, stk, Cz]

lemma nF_entry {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i j, |A i j| ≤ δ) : nF A ≤ √((a : ℝ) * b) * δ := by
  unfold nF
  rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  simp only [frob, ← pow_two]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sq_le_sq' (neg_le_of_abs_le (h i j)) (le_of_abs_le (h i j))).trans (le_of_eq ?_)
  simp; ring

/-- **The local theorem.** -/
theorem local_lb {α : ℝ} (hα : 0 < α) {Ξ Q0 : Matrix (Fin M.k) (Fin M.k) ℝ} (hΞ : Ξ.PosDef) (hQ0 : Q0.PosSemidef) (Θ0 : Matrix (Fin M.s) (Fin M.k) ℝ)
    {n q : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hq : Tendsto q atTop atTop) (hρ : Tendsto (fun j => (q j : ℝ) / n j) atTop (𝓝 α⁻¹)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Tendsto (fun j => ((zL M (n j)).prod (gaussV (E := (Fin (n j) × Fin M.L) × Fin (q j)) 1)).real
      (BadL M δ Θ0 Q0 (n j * (-√((M.L : ℝ) / α) * tS Ξ Q0 + I0 M Ξ Θ0 Q0 - ε)))) atTop (𝓝 0) := by
  classical
  set κ := √((M.L : ℝ) / α) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hLr : (0 : ℝ) < M.L := Nat.cast_pos.2 M.hL
  set N : ℕ → ℕ := fun j => n j * M.L with hNdef
  set p : ℕ → ℕ := fun j => q j + M.k with hpdef
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right _ M.hL) hn
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_right _ _) hq
  have hp0 : ∀ᶠ j in atTop, 0 < p j := hp.eventually_gt_atTop 0
  obtain ⟨hs1, hs2, hs3⟩ := loc_sizes M hα M.k hn hρ
  -- the constants
  obtain ⟨t, ht, hE1, hE2⟩ := norm_events M.k (show 0 ≤ α⁻¹ + 1 by positivity) hN hp0 hs3
  obtain ⟨Ca, hCa, hAn⟩ := An_event M hn
  have htrQ : 0 ≤ trace Q0 := hQ0.trace_nonneg
  have htrΞ : 0 ≤ trace Ξ := hΞ.posSemidef.trace_nonneg
  set rQ := √(trace Q0 + M.k)
  have hrQ : 0 ≤ rQ := Real.sqrt_nonneg _
  set Cu := t * rQ + 1
  have hCu : 0 ≤ Cu := by positivity
  set c1 := 2 * κ + 3 + 2 * M.L
  have hc1 : 0 < c1 := by positivity
  set ε0 := ε / (4 * c1)
  have hε0 : 0 < ε0 := by positivity
  obtain ⟨F, hF, r, hr, haux⟩ := aux_ge M (α := α) hΞ hQ0 Θ0 hε0 ht hCu
  set sΞ := √(trace Ξ)
  have hsΞ : 0 ≤ sΞ := Real.sqrt_nonneg _
  set tb := t * √(M.k : ℝ)
  have htb : 0 ≤ tb := by positivity
  set η := ε / (8 * (M.L * sΞ * tb + 1))
  have hη : 0 < η := by positivity
  set εr := min (r / 2) (η ^ 2)
  have hεr : 0 < εr := lt_min (by positivity) (by positivity)
  have hεrη : √εr ≤ η := Real.sqrt_le_iff.2 ⟨hη.le, min_le_right _ _⟩
  set τ := min 1 (ε / (8 * (M.L * sΞ + 1)))
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  set m0 := √Ca * √((M.s : ℝ) * M.k)
  have hm0 : 0 ≤ m0 := by positivity
  set δ := min (min 1 (r / 2)) (τ / (m0 + 1))
  have hδ : 0 < δ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : εr + δ ≤ r := by
    have h1 : εr ≤ r / 2 := min_le_left _ _
    have h2 : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδτ : m0 * δ ≤ τ := by
    have h1 : δ * (m0 + 1) ≤ τ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  set ε1 := ε / (12 * M.L)
  have hε1 : 0 < ε1 := by positivity
  have hbudget : c1 * ε0 + M.L * (3 * ε1) + M.L * (sΞ * (√εr * tb + τ)) ≤ ε := by
    have e1 : c1 * ε0 = ε / 4 := by simp only [ε0]; field_simp
    have e2 : M.L * (3 * ε1) = ε / 4 := by simp only [ε1]; field_simp; norm_num
    have e3 : (M.L * sΞ * tb) * √εr ≤ ε / 8 := by
      have h1 : (M.L * sΞ * tb) * √εr ≤ (M.L * sΞ * tb) * η := mul_le_mul_of_nonneg_left hεrη (by positivity)
      have h2 : (M.L * sΞ * tb + 1) * η = ε / 8 := by simp only [η]; field_simp
      nlinarith
    have e4 : (M.L * sΞ) * τ ≤ ε / 8 := by
      have h1 : τ * (8 * (M.L * sΞ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
    nlinarith
  clear_value ε0 η τ ε1
  -- concentration and the shell comparison
  obtain ⟨Kb, hKb, hconc⟩ := val_conc M (Q0 := Q0) hΞ Θ0 (δ := δ) hεr hCu
  set Cc := Ca * nF Θ0 ^ 2
  have hCc : 0 ≤ Cc := by positivity
  have hshell := shell_uniform (α := M.L * α) (by positivity) (N := N) (p := p) (m := fun j => N j * M.k) hN hp0 hs1 hΞ
    (KRs_compact M.k Q0 εr δ) (KRs_pd hεr) (SRu := fun j => SRs M.k (N j) (p j) Q0 εr δ Cu)
    (hp0.mono fun j hj => SRs_compact M.k (N j) (p j) hj Q0 εr δ Cu) (hp0.mono fun j hj => SRs_nonempty M.k (N j) (p j) hQ0 hεr hδ.le (Nat.le_add_left _ _) hj)
    (fun j Ru h => h.1) (Cm := M.k + Cu)
    (fun j => by push_cast; nlinarith [mul_nonneg hCu (Nat.cast_nonneg (α := ℝ) (N j))])
    (fun j Ru h => by
      refine (Real.sqrt_le_sqrt h.2).trans ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCu]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) M.k]) (Real.sqrt_nonneg _))
    (K := Cu + √(trace Ξ) + |M.Kc| * √(3 * (1 + 4 * Cc + 4 * Cu ^ 2))) (by positivity) hε1
  set cc := ε1 ^ 2 / (2 * Kb ^ 2)
  have hcc : 0 < cc := by positivity
  have hexp := exp_to0 hN hcc
  have hSm := fun j => measurable_Saux M hF Θ0 Q0 r t ε0 (n j) (p j)
  have hSp := Saux_prob M hF Θ0 Q0 hr hε0 hn hp hE2
  refine ⟨δ, hδ, ?_⟩
  set tgt := -κ * tS Ξ Q0 + I0 M Ξ Θ0 Q0 with htgt
  -- the bound
  have hlim : Tendsto (fun j => ((zL M (n j)).real {z | Ca * n j < An M z} + 2 * ((zL M (n j)).prod (gaussV (E := Noise (N j) (p j) M.k) 1)).real (Saux M F Θ0 Q0 r t ε0 (n j) (p j))) +
      (2 * exp (-(cc * (N j : ℝ))) + (gaussV (E := Noise (N j) (p j) M.k) 1).real {ω | t * √(N j : ℝ) < opn (Xof fun e => ω (Sum.inl e))})) atTop (𝓝 0) := by
    simpa using (hAn.add (hSp.const_mul 2)).add (hexp.add hE1)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hn.eventually_gt_atTop 0, hq.eventually_gt_atTop 0, hN.eventually_ge_atTop M.k, hs2 r hr, hshell, hexp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with j hnj hqj hkN hratio hsh hex
  have hpj : 0 < p j := Nat.add_pos_left hqj _
  have hNj : 0 < N j := Nat.mul_pos hnj M.hL
  have hnr : (0 : ℝ) < n j := Nat.cast_pos.2 hnj
  have hNr : (0 : ℝ) < (N j : ℝ) := Nat.cast_pos.2 hNj
  have hNe : (N j : ℝ) = n j * M.L := by simp only [hNdef]; push_cast; ring
  have hnN : (n j : ℝ) ≤ N j := by exact_mod_cast Nat.le_mul_of_pos_right (n j) M.hL
  have hShne : (Sh (N j) Ξ).Nonempty := Sh_nonempty hkN hΞ.posSemidef
  have hSRne : (SRs M.k (N j) (p j) Q0 εr δ Cu).Nonempty := SRs_nonempty M.k (N j) (p j) hQ0 hεr hδ.le (Nat.le_add_left _ _) hpj
  obtain ⟨hZm, hZp⟩ := markov_section (zL M (n j)) (gaussV (E := Noise (N j) (p j) M.k) 1) (hSm j)
  set Z := {z | Ca * n j < An M z} ∪ {z | 1 / 2 ≤ (gaussV (E := Noise (N j) (p j) M.k) 1).real (Prod.mk z ⁻¹' (Saux M F Θ0 Q0 r t ε0 (n j) (p j)))} with hZdef
  have hZmeas : MeasurableSet Z := (measurableSet_lt measurable_const (measurable_An M (n j))).union hZm
  have hmp : MeasurePreserving (Prod.map id (selG M (n := n j) (q := q j))) ((zL M (n j)).prod (gaussV (E := Noise (N j) (p j) M.k) 1)) ((zL M (n j)).prod (gaussV (E := (Fin (n j) × Fin M.L) × Fin (q j)) 1)) :=
    (MeasurePreserving.id _).prod (mp_selG M (n j) (q j))
  set Bd := BadL M (n := n j) (p := q j) δ Θ0 Q0 (n j * (tgt - ε))
  have hBm : MeasurableSet Bd := measurableSet_BadL M δ Θ0 Q0 _
  rw [← hmp.measureReal_preimage hBm.nullMeasurableSet]
  refine (fubini_bad (zL M (n j)) (gaussV (E := Noise (N j) (p j) M.k) 1) (hmp.measurable hBm) hZmeas (ρ := 2 * exp (-(cc * (N j : ℝ))) + (gaussV (E := Noise (N j) (p j) M.k) 1).real {ω | t * √(N j : ℝ) < opn (Xof fun e => ω (Sum.inl e))})
    (by positivity) ?_).trans (add_le_add_left ((measureReal_union_le _ _).trans (add_le_add_right hZp _)) _)
  intro z hz
  have hz1 : An M z ≤ Ca * n j := not_lt.1 fun h => hz (Or.inl h)
  have hz2 : (gaussV (E := Noise (N j) (p j) M.k) 1).real (Prod.mk z ⁻¹' (Saux M F Θ0 Q0 r t ε0 (n j) (p j))) < 1 / 2 := not_le.1 fun h => hz (Or.inr h)
  obtain ⟨hb1, hb2, hcn⟩ := hconc hnj hpj hShne hSRne z
  obtain ⟨hcn1, hcn2⟩ := hcn ε1 hε1.le
  have hAs : √(An M z) ≤ √Ca * √(N j : ℝ) := by
    rw [← Real.sqrt_mul hCa]; exact Real.sqrt_le_sqrt (hz1.trans (mul_le_mul_of_nonneg_left hnN hCa))
  have hCSn : frob (CS M z Θ0) (CS M z Θ0) ≤ Cc * (N j : ℝ) := by
    have h1 := CS_sub_le M z Θ0 0
    rw [CS_zero, sub_zero, sub_zero] at h1
    rw [← nF_sq]
    refine (pow_le_pow_left₀ (nF_nonneg _) h1 2).trans ?_
    rw [mul_pow, Real.sq_sqrt (An_nonneg M z)]
    have := mul_le_mul_of_nonneg_right (hz1.trans (mul_le_mul_of_nonneg_left hnN hCa)) (sq_nonneg (nF Θ0))
    simp only [Cc]; linarith
  -- the mean of the auxiliary value
  have hEVs : n j * (tgt - c1 * ε0) - ε1 * N j ≤ EVs Ξ (SRs M.k (N j) (p j) Q0 εr δ Cu) (fL M z Θ0) := by
    obtain ⟨ω, hω1, hω2⟩ := exists_good hz2 (hcn2.trans_lt hex)
    have h1 : n j * (tgt - c1 * ε0) ≤ F2 M (p := p j) Ξ Q0 Θ0 εr δ Cu z ω := by
      obtain ⟨Mb, hMb⟩ := hb2 ω
      refine le_mmSet hSRne hMb ?_
      refine haux hεr hδr hnj hpj hkN hratio z ω (fun a b => ?_) ?_ fun Λ hΛ => ?_
      · refine not_lt.1 fun h => hω1 (Or.inl (Or.inl ?_))
        exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ (a, b))) h
      · exact not_lt.1 fun h => hω1 (Or.inl (Or.inr h))
      · have h : |(n j : ℝ)⁻¹ * ∑ μ, envK M Λ (HsK M (z μ)) (Wbar M Θ0 Q0 (z μ) (zet ω μ)) - MenvK M Λ Θ0 Q0| ≤ ε0 :=
          not_lt.1 fun h => hω1 (Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hΛ) h))
        have h2 := (abs_le.1 h).1
        have h3 : MenvK M Λ Θ0 Q0 - ε0 ≤ (n j : ℝ)⁻¹ * ∑ μ, envK M Λ (HsK M (z μ)) (Wbar M Θ0 Q0 (z μ) (zet ω μ)) := by linarith
        rwa [le_inv_mul_iff₀ hnr] at h3
    have h2 : |F2 M (p := p j) Ξ Q0 Θ0 εr δ Cu z ω - EVs Ξ (SRs M.k (N j) (p j) Q0 εr δ Cu) (fL M z Θ0)| < ε1 * N j := not_le.1 hω2
    have h3 := (abs_lt.1 h2).2
    linarith
  have hEV1 := hsh (fL M z Θ0) (fL_mod M hnj hCu hCc (fun Ru h => h.2) hCSn)
  -- the primary value
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add_left hcn1 _))
  by_contra hnot
  have hg1 : |F1 M (p := p j) Ξ Q0 Θ0 εr δ Cu z ω - EV1u (Sh (N j) Ξ) (SRs M.k (N j) (p j) Q0 εr δ Cu) (fL M z Θ0)| < ε1 * N j := not_le.1 fun h => hnot (Or.inl h)
  have hg2 : opn (Xof fun e => ω (Sum.inl e)) ≤ t * √(N j : ℝ) := not_lt.1 fun h => hnot (Or.inr h)
  obtain ⟨Θ, R, ⟨hΘ, hR⟩, hlt⟩ : (z, selG M ω) ∈ Bd := hω
  have hRn : nF R ≤ rQ := by
    refine Real.sqrt_le_sqrt ?_
    rw [frob_eq_trace]
    have h1 : trace (Rᵀ * R) ≤ trace Q0 + ∑ _i : Fin M.k, (1 : ℝ) := by
      simp only [trace, Matrix.diag, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by have := (abs_le.1 (hR i i)).2; linarith
    simpa using h1
  have hΘd : nF (CS M z Θ - CS M z Θ0) ≤ τ * √(N j : ℝ) := by
    have h2 : nF (Θ - Θ0) ≤ √((M.s : ℝ) * M.k) * δ := nF_entry hδ.le hΘ
    refine (CS_sub_le M z Θ Θ0).trans ((mul_le_mul hAs h2 (nF_nonneg _) (by positivity)).trans ?_)
    have h3 := mul_le_mul_of_nonneg_right hδτ (Real.sqrt_nonneg (N j : ℝ))
    calc _ = √Ca * √((M.s : ℝ) * M.k) * δ * √(N j : ℝ) := by ring
      _ ≤ _ := h3
  have hB : nF (GB ω) ≤ tb * √(N j : ℝ) := by
    refine (nF_GB_le ω).trans ((mul_le_mul_of_nonneg_right hg2 (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
    simp only [tb]; ring
  have hprim := prim_le M hnj hqj (Θ := Θ) hΞ.posSemidef (Q0 := Q0) (δ := δ) (Cu := Cu) hεr.le ht hτ.le ω R hR hRn hΘd hg2 hB (by simp only [Cu]; linarith) hShne (hb1 ω)
  have hlt' : GS M z (CS M z Θ + GT ω * R) < n j * (tgt - ε) := by rw [← Gm_selG]; exact hlt
  have hg3 := (abs_lt.1 hg1).1
  change F1 M (p := p j) Ξ Q0 Θ0 εr δ Cu z ω ≤ GS M z (CS M z Θ + GT ω * R) + (N j : ℝ) * (sΞ * (√εr * tb + τ)) at hprim
  have hbn := mul_le_mul_of_nonneg_left hbudget hnr.le
  rw [hNe] at hprim hg3 hEV1 hEVs
  have e : (n j : ℝ) * (c1 * ε0 + M.L * (3 * ε1) + M.L * (sΞ * (√εr * tb + τ))) = n j * (c1 * ε0) + 3 * (ε1 * (n j * M.L)) + n j * M.L * (sΞ * (√εr * tb + τ)) := by ring
  rw [e] at hbn
  rw [mul_sub] at hlt' hEVs
  linarith

end KLin

end GaussianComparison.Attention
