import GaussianComparison.Attention.ShortcutDelayPaths
import GaussianComparison.Attention.ShortcutDelayAssembly
namespace GaussianComparison.Attention.Shortcut
open Real Metric Filter Topology Module MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α C β ζ : ℝ} {U V H : ∀ d, F d}

theorem gaussian_paths (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (ha : 3.9 ≤ α) (hu : α ≤ 4) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hc : 1 ≤ C) (hp : 0 < β) (hb : β ≤ 0.0000000001) (hz : 2*β ≤ ζ)
    (U V H : ∀ d, F d) (r : ℕ → ℝ) :
    ∀ᶠ s in trainingFilter F N, PathTest s.2 (V s.1) (U s.1) (H s.1) (r s.1) C β ζ s.1 := by
  have hs : ∀ᶠ s in trainingFilter F N, SparseDesign (sampleDesign (V s.1) s.1 s.2) 0 :=
    (gaussian_sparse hd ha hu hN V).mono (fun _ h => h 0 (by simp))
  have ht : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto (fun d : ℕ => exp (-(d:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  rw [probable_event] at hs ⊢
  have hj := hs.add he
  rw [zero_add] at hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hj
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd,ht.eventually (eventually_ge_atTop 4),ratio_five hN hu,
    (ht.const_mul_atTop hp).eventually (eventually_ge_atTop 100),
    hN.eventually (lt_mem_nhds (by linarith : 1 < α))] with d hf hd' hu' hn hl
  exact path_failure (U d) (V d) (H d) (r d) hd' hf
    (by linarith [(lt_div_iff₀ (by linarith : (0:ℝ) < d)).mp hl]) (by linarith) hc hp hb hz hn

theorem gaussian_uniform (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (ha : 3.9 ≤ α) (hu : α ≤ 4) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hv : ∀ᶠ d in atTop, ‖V d‖ = 1 ∧ ‖U d‖ ≤ 1 ∧ ⟪U d,V d⟫_ℝ = 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (H : ∀ d, F d) (r : ℕ → ℝ),
      ∀ᶠ s in trainingFilter F N, UniformFresh (sampleDesign (V s.1) s.1 s.2)
        (U s.1) (V s.1) (H s.1) (r s.1) C δ s.1 := by
  obtain ⟨K,ζ,hk,hz,hs⟩ := gaussian_responsive hd ha hu hN hv
  let β := min (ζ/2) 0.0000000001
  have hp : 0 < β := lt_min (by positivity) (by norm_num)
  have hb : β ≤ 0.0000000001 := min_le_right _ _
  have hζ : 2*β ≤ ζ := by linarith [show β ≤ ζ/2 from min_le_left _ _]
  refine ⟨delayRate K β,β/100,by unfold delayRate; positivity,by positivity,?_⟩
  intro H r
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [hs,gaussian_paths hd ha hu hN hk hp hb hζ U V H r,
    hi.eventually (eventually_ge_atTop 4)] with s hr hj hf
  exact hj.uniform hb (by exact_mod_cast hf) hr

theorem UniformFresh.accumulate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n t : ℕ} {u v h : E} {r δ d : ℝ} {X : Fin n → Example E} {w : ℕ → E}
    (hf : UniformFresh X u v h r C δ d) (hw : FollowsGates X r u h w) (ht : (t:ℝ) ≤ δ*d) :
    novelty v w 0*exp (-C*radiusSum w (t+1)) ≤ novelty v w (t+1) ∧
      novelty v w (t+1) ≤ ‖w (t+1)-w t‖ := by
  refine ⟨?_,novelty_step _ _ _⟩
  have hs (j : ℕ) (hj : (j:ℝ) ≤ δ*d) :
      novelty v w j*exp (-C*runRadius w j^2) ≤ novelty v w (j+1) := by
    obtain ⟨g,hg,he⟩ := hw.2 j
    unfold novelty
    rw [he]
    exact hf w hw j hj g hg
  induction t with
  | zero => simpa [radiusSum] using hs 0 ht
  | succ t ih =>
    have hi := ih (le_trans (by simp) ht)
    unfold radiusSum
    rw [Finset.sum_range_succ,mul_add,exp_add,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans (hs _ ht)

theorem gaussian_delayed_entry {m c L : ℝ} (hm : 0 < m) (hc : 0 < c)
    (ha : 3.9 ≤ α) (hu : α ≤ 4) (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (hL : 2 ≤ L)
    (hh : ∀ᶠ d in atTop, ⟪U d,H d⟫_ℝ = m ∧ ⟪V d,H d⟫_ℝ = c ∧ ‖H d‖ ≤ L) :
    ∃ B : ℝ, 0 < B ∧ ∀ p M : ℝ, 0 < p → 160*p ≤ B → 0 < M →
      ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ s in trainingFilter F N,
        Delayed (sampleDesign (V s.1) s.1 s.2) (U s.1) ((s.1:ℝ)^(-p) • H s.1)
          (0.01/((N s.1:ℝ)/s.1)) b s.1 B M := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := gaussian_uniform (U := U) (V := V) hd ha hu hN
    (hv.mono fun _ h => ⟨h.unitV,h.unitU.le,h.orth⟩)
  let B := 1/(4*(1+C))
  have hB : 0 < B := by unfold B; positivity
  have h₁ : B ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*(1+C))).mpr (by linarith)
  have h₂ : C*B ≤ 1/4 := by
    unfold B
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨B,hB,?_⟩
  intro p M hp hpb hM
  have hi := gaussian_delay_reduction hm hc hC.le hδ hB h₁ hM hp hpb
    (by linarith) ha hu hd hv hN hL hh
  have hj := hf (fun d => (d:ℝ)^(-p) • H d) (fun d => 0.01/((N d:ℝ)/d))
  filter_upwards [hi] with b hb
  filter_upwards [hb,hj] with s hs ht
  exact hs ht.restrict
end
end GaussianComparison.Attention.Shortcut
