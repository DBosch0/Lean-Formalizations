/-
Paper V: continuity of cascade averages in a parameter (tools for `lem:cascade` (iv); no claim of the paper).

A family of leaves `L a`, eventually `K`-Lipschitz along a filter `F` with a countable basis, converges pointwise to
`L₀`. Then the recursion (`xrec_tendsto`), the weights (`lgW_tendsto`), the conditional averages (`dcond_tendsto`) and the
tilted averages (`tlt_tendsto`) converge, by dominated convergence. Everything here is proved.
-/
import GaussianComparison.Cascade.RecAvg

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianComparison.Cascade

variable {M : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {r : ℕ} {P : ℕ → Measure M} {A : Type*} {F : Filter A} [F.IsCountablyGenerated]
  {K : ℝ} {L : A → Branch M r → ℝ} {L₀ : Branch M r → ℝ}

lemma eventually_abs_le {X : A → ℝ} {x : ℝ} (h : Tendsto X F (𝓝 x)) : ∀ᶠ a in F, |X a| ≤ |x| + 1 :=
  (h.abs.eventually (gt_mem_nhds (lt_add_one |x|))).mono fun _ h => le_of_lt h

/-- Dominated convergence for `∫ e^{G_a} φ_a` under the law of a branch. -/
lemma integral_exp_tendsto (hP : ExpMom P) {G : A → Branch M r → ℝ} {G₀ : Branch M r → ℝ}
    (hG : ∀ᶠ a in F, LipB K (G a)) (hlim : ∀ ω, Tendsto (fun a => G a ω) F (𝓝 (G₀ ω)))
    {φ : A → Branch M r → ℝ} {φ₀ : Branch M r → ℝ} {C : ℝ} (hφ : ∀ᶠ a in F, Measurable (φ a) ∧ ∀ ω, |φ a ω| ≤ C)
    (hφl : ∀ ω, Tendsto (fun a => φ a ω) F (𝓝 (φ₀ ω))) :
    Tendsto (fun a => ∫ ω, Real.exp (G a ω) * φ a ω ∂brLaw P r) F (𝓝 (∫ ω, Real.exp (G₀ ω) * φ₀ ω ∂brLaw P r)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => Real.exp (|G₀ 0| + 1) * Real.exp (K * ∑ i, ‖ω i‖) * C) ?_ ?_
    (((integrable_exp_sum hP K).const_mul _).mul_const C) (Eventually.of_forall fun ω => ?_)
  · filter_upwards [hG, hφ] with a h1 h2
    exact ((Real.continuous_exp.comp h1.continuous).measurable.mul h2.1).aestronglyMeasurable
  · filter_upwards [hG, hφ, eventually_abs_le (hlim 0)] with a h1 h2 h3
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (h2.2 ω) (abs_nonneg _) (Real.exp_pos _).le
    linarith [h1.abs_le ω, le_abs_self (G a ω)]
  · exact ((Real.continuous_exp.tendsto _).comp (hlim ω)).mul (hφl ω)

/-- Every level of the recursion converges. -/
lemma xrec_tendsto (hK : 0 ≤ K) (hP : ExpMom P) (hL : ∀ᶠ a in F, LipB K (L a)) (hL₀ : LipB K L₀)
    (hlim : ∀ ω, Tendsto (fun a => L a ω) F (𝓝 (L₀ ω))) :
    ∀ m ≤ r, ∀ ω, Tendsto (fun a => Xrec P (L a) m ω) F (𝓝 (Xrec P L₀ m ω))
  | 0, _, ω => hlim ω
  | m + 1, hm, ω => by
      have ih := xrec_tendsto hK hP hL hL₀ hlim m (by omega)
      have hprob := hP.prob (r - m)
      simp only [Xrec]
      set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      set ζ := zt r (r - m)
      have hζ : 0 ≤ ζ := zt_nonneg _ _
      have hself : ∀ z, ∑ j, ‖Function.update ω i z j - Function.update ω i 0 j‖ = ‖z‖ := fun z => by
        rw [sum_norm_update_self, sub_zero]
      have hb : ∀ᶠ a in F, ∀ z, |Xrec P (L a) m (Function.update ω i z)| ≤
          |Xrec P L₀ m (Function.update ω i 0)| + 1 + K * ‖z‖ := by
        filter_upwards [hL, eventually_abs_le (ih (Function.update ω i 0))] with a h1 h2 z
        have h3 := (h1.xrec hK hP m (by omega)).abs_sub_le (Function.update ω i z) (Function.update ω i 0)
        rw [hself] at h3
        have := abs_sub_abs_le_abs_sub (Xrec P (L a) m (Function.update ω i z)) (Xrec P (L a) m (Function.update ω i 0))
        linarith
      set B := |Xrec P L₀ m (Function.update ω i 0)| + 1
      have hdom : Integrable (fun z => Real.exp (ζ * B) * Real.exp (ζ * K * ‖z‖)) (P (r - m)) :=
        (hP.exp (r - m) (ζ * K)).const_mul _
      have hle : ∀ {x : ℝ} {z : M}, |x| ≤ B + K * ‖z‖ → Real.exp (ζ * x) ≤ Real.exp (ζ * B) * Real.exp (ζ * K * ‖z‖) :=
        fun {x z} hx => by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left ((le_abs_self x).trans hx) hζ
          linarith
      have hmeas : ∀ᶠ a in F, AEStronglyMeasurable
          (fun z => Real.exp (ζ * Xrec P (L a) m (Function.update ω i z))) (P (r - m)) := by
        filter_upwards [hL] with a h1
        exact ((h1.xrec hK hP m (by omega)).integrable_exp_update hK hP ζ ω i (r - m)).aestronglyMeasurable
      have hint := tendsto_integral_filter_of_dominated_convergence _ hmeas
        (by filter_upwards [hb] with a h; exact Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle (h z)) hdom
        (Eventually.of_forall fun z => (Real.continuous_exp.tendsto _).comp ((ih (Function.update ω i z)).const_mul ζ))
      have hpos := integral_exp_pos ((hL₀.xrec hK hP m (by omega)).integrable_exp_update hK hP ζ ω i (r - m))
      exact ((Real.continuousAt_log hpos.ne').tendsto.comp hint).const_mul _

/-- The weights converge. -/
lemma lgW_tendsto (hK : 0 ≤ K) (hP : ExpMom P) (hL : ∀ᶠ a in F, LipB K (L a)) (hL₀ : LipB K L₀)
    (hlim : ∀ ω, Tendsto (fun a => L a ω) F (𝓝 (L₀ ω))) {I : Finset ℕ} (hI : I ⊆ Icc 1 r) (ω : Branch M r) :
    Tendsto (fun a => lgW P (L a) I ω) F (𝓝 (lgW P L₀ I ω)) := by
  refine tendsto_finsetSum _ fun i hi => ?_
  have := Finset.mem_Icc.1 (hI hi)
  exact ((xrec_tendsto hK hP hL hL₀ hlim (r - i) (by omega) ω).sub
    (xrec_tendsto hK hP hL hL₀ hlim (r - i + 1) (by omega) ω)).const_mul _

/-- Conditional averages converge. -/
lemma dcond_tendsto (hK : 0 ≤ K) (hP : ExpMom P) (hL : ∀ᶠ a in F, LipB K (L a)) (hL₀ : LipB K L₀)
    (hlim : ∀ ω, Tendsto (fun a => L a ω) F (𝓝 (L₀ ω))) {φ : A → Branch M r → ℝ} {φ₀ : Branch M r → ℝ} {C : ℝ}
    (hφ : ∀ᶠ a in F, Measurable (φ a) ∧ ∀ ω, |φ a ω| ≤ C) (hφl : ∀ ω, Tendsto (fun a => φ a ω) F (𝓝 (φ₀ ω)))
    (l : ℕ) (ω : Branch M r) :
    Tendsto (fun a => dcond P (L a) l (φ a) ω) F (𝓝 (dcond P L₀ l φ₀ ω)) := by
  have hm : Measurable fun ω' : Branch M r => spl ω ω' l := (measurable_glue _).comp measurable_prodMk_left
  simp only [dcond, prod_Wt]
  refine integral_exp_tendsto (K := KW r K) hP ?_
    (fun ω' => lgW_tendsto hK hP hL hL₀ hlim (Ioc_sub l r) (spl ω ω' l)) (C := C) ?_ fun ω' => hφl (spl ω ω' l)
  · filter_upwards [hL] with a h
    exact (lgW_lip hK hP h (Ioc_sub l r)).spl (KW_nonneg hK) ω l
  · filter_upwards [hφ] with a h
    exact ⟨h.1.comp hm, fun ω' => h.2 _⟩

/-- Tilted averages converge. -/
lemma tlt_tendsto (hK : 0 ≤ K) (hP : ExpMom P) (hL : ∀ᶠ a in F, LipB K (L a)) (hL₀ : LipB K L₀)
    (hlim : ∀ ω, Tendsto (fun a => L a ω) F (𝓝 (L₀ ω))) {φ : A → Branch M r → ℝ} {φ₀ : Branch M r → ℝ} {C : ℝ}
    (hφ : ∀ᶠ a in F, Measurable (φ a) ∧ ∀ ω, |φ a ω| ≤ C) (hφl : ∀ ω, Tendsto (fun a => φ a ω) F (𝓝 (φ₀ ω))) :
    Tendsto (fun a => tlt P (L a) (φ a)) F (𝓝 (tlt P L₀ φ₀)) := by
  simp only [tlt, prod_Wt]
  exact integral_exp_tendsto (K := KW r K) hP (hL.mono fun a h => lgW_lip hK hP h subset_rfl)
    (lgW_tendsto hK hP hL hL₀ hlim subset_rfl) hφ hφl

/-- The level averages of a Gram overlap converge if the leaf values and the Gibbs averages of the entries do. -/
lemma lev_gram_tendsto {S : Type*} [MeasurableSpace S] (hK : 0 ≤ K) (hP : ExpMom P) {π₀ : Measure S} (hπ₀ : π₀ ≠ 0)
    {H : A → Branch M r → S → ℝ} {H₀ : Branch M r → S → ℝ}
    (hint : ∀ᶠ a in F, ∀ ω, Integrable (fun s => Real.exp (H a ω s)) π₀)
    (hint₀ : ∀ ω, Integrable (fun s => Real.exp (H₀ ω s)) π₀)
    (hL : ∀ᶠ a in F, LipB K (lfE π₀ (H a))) (hL₀ : LipB K (lfE π₀ H₀))
    (hlim : ∀ ω, Tendsto (fun a => lfE π₀ (H a) ω) F (𝓝 (lfE π₀ H₀ ω))) {m k : ℕ} {C : ℝ} (c : ℝ)
    {f : A → Branch M r × S → Matrix (Fin m) (Fin k) ℝ} {f₀ : Branch M r × S → Matrix (Fin m) (Fin k) ℝ}
    (hf : ∀ᶠ a in F, ∀ u i, Nice π₀ (H a) C fun x => f a x u i) (hf₀ : ∀ u i, Nice π₀ H₀ C fun x => f₀ x u i)
    (hfl : ∀ u i ω, Tendsto (fun a => av π₀ (H a) (fun x => f a x u i) ω) F (𝓝 (av π₀ H₀ (fun x => f₀ x u i) ω)))
    {l : ℕ} (hl : l ≤ r) (i j : Fin k) :
    Tendsto (fun a => lev P π₀ (H a) l fun x y => c⁻¹ * ∑ u, f a x u i * f a y u j) F
      (𝓝 (lev P π₀ H₀ l fun x y => c⁻¹ * ∑ u, f₀ x u i * f₀ y u j)) := by
  let G : A → Branch M r → ℝ := fun a ω => c⁻¹ * ∑ u, dcond P (lfE π₀ (H a)) l (av π₀ (H a) fun x => f a x u i) ω *
    dcond P (lfE π₀ (H a)) l (av π₀ (H a) fun x => f a x u j) ω
  have e₀ : lev P π₀ H₀ l (fun x y => c⁻¹ * ∑ u, f₀ x u i * f₀ y u j) = tlt P (lfE π₀ H₀) fun ω =>
      c⁻¹ * ∑ u, dcond P (lfE π₀ H₀) l (av π₀ H₀ fun x => f₀ x u i) ω *
        dcond P (lfE π₀ H₀) l (av π₀ H₀ fun x => f₀ x u j) ω := by
    simp only [lev, condPair_gram hK hP hπ₀ hint₀ hL₀ hf₀, condB_eq, tlt]
  have e : ∀ᶠ a in F, tlt P (lfE π₀ (H a)) (G a) = lev P π₀ (H a) l fun x y => c⁻¹ * ∑ u, f a x u i * f a y u j := by
    filter_upwards [hint, hL, hf] with a h1 h2 h3
    simp only [lev, condPair_gram hK hP hπ₀ h1 h2 h3, condB_eq, tlt, G]
  rw [e₀]
  refine Tendsto.congr' e (tlt_tendsto hK hP hL hL₀ hlim (C := |c⁻¹| * ∑ _u : Fin m, C * C) ?_ fun ω => ?_)
  · filter_upwards [hint, hL, hf] with a h1 h2 h3
    have hm := fun u i => dcond_measurable hK hP h2 (h3 u i).meas l
    have hb := fun u i => dcond_bdd hK hP h2 (h3 u i).meas ((h3 u i).abs_av_le hπ₀ h1) hl
    refine ⟨(Finset.measurable_fun_sum _ fun u _ => (hm u i).mul (hm u j)).const_mul _, fun ω => ?_⟩
    simp only [G]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_))
      (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul (hb u i ω) (hb u j ω) (abs_nonneg _) ((abs_nonneg _).trans (hb u i ω))
  · have hd : ∀ u i, Tendsto (fun a => dcond P (lfE π₀ (H a)) l (av π₀ (H a) fun x => f a x u i) ω) F
        (𝓝 (dcond P (lfE π₀ H₀) l (av π₀ H₀ fun x => f₀ x u i) ω)) := fun u i =>
      dcond_tendsto hK hP hL hL₀ hlim (C := C) (by
        filter_upwards [hint, hf] with a h1 h3
        exact ⟨(h3 u i).meas, (h3 u i).abs_av_le hπ₀ h1⟩) (hfl u i) l ω
    exact (tendsto_finsetSum _ fun u _ => (hd u i).mul (hd u j)).const_mul _

/-- Gibbs averages at a leaf converge, if the exponents are bounded uniformly. -/
lemma av_tendsto {S : Type*} [MeasurableSpace S] {π₀ : Measure S} [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0)
    {h : A → S → ℝ} {h₀ : S → ℝ} {g : A → S → ℝ} {g₀ : S → ℝ} {B C : ℝ} (hm : ∀ᶠ a in F, AEStronglyMeasurable (h a) π₀)
    (hm₀ : AEStronglyMeasurable h₀ π₀) (hb : ∀ᶠ a in F, ∀ᵐ s ∂π₀, |h a s| ≤ B) (hb₀ : ∀ᵐ s ∂π₀, |h₀ s| ≤ B)
    (hl : ∀ᵐ s ∂π₀, Tendsto (fun a => h a s) F (𝓝 (h₀ s)))
    (hgm : ∀ᶠ a in F, AEStronglyMeasurable (g a) π₀) (hgb : ∀ᶠ a in F, ∀ᵐ s ∂π₀, |g a s| ≤ C)
    (hgl : ∀ᵐ s ∂π₀, Tendsto (fun a => g a s) F (𝓝 (g₀ s))) :
    Tendsto (fun a => log (∫ s, Real.exp (h a s) ∂π₀)) F (𝓝 (log (∫ s, Real.exp (h₀ s) ∂π₀))) ∧
      Tendsto (fun a => ∫ s, g a s ∂π₀.tilted (h a)) F (𝓝 (∫ s, g₀ s ∂π₀.tilted h₀)) := by
  have : NeZero π₀ := ⟨hπ₀⟩
  have hexp : ∀ {x : ℝ}, |x| ≤ B → Real.exp x ≤ Real.exp B := fun hx => Real.exp_le_exp.2 ((le_abs_self _).trans hx)
  have hi₀ : Integrable (fun s => Real.exp (h₀ s)) π₀ :=
    (integrable_const (Real.exp B)).mono' (Real.continuous_exp.comp_aestronglyMeasurable hm₀) (by
      filter_upwards [hb₀] with s hs
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexp hs)
  have hpos := integral_exp_pos hi₀
  have h1 : Tendsto (fun a => ∫ s, Real.exp (h a s) ∂π₀) F (𝓝 (∫ s, Real.exp (h₀ s) ∂π₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp B)
      (hm.mono fun a h => Real.continuous_exp.comp_aestronglyMeasurable h) ?_ (integrable_const _)
      (hl.mono fun s hs => (Real.continuous_exp.tendsto _).comp hs)
    filter_upwards [hb] with a ha
    filter_upwards [ha] with s hs
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexp hs
  have h2 : Tendsto (fun a => ∫ s, Real.exp (h a s) * g a s ∂π₀) F (𝓝 (∫ s, Real.exp (h₀ s) * g₀ s ∂π₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp B * C) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hm, hgm] with a ha hg
      exact (Real.continuous_exp.comp_aestronglyMeasurable ha).mul hg
    · filter_upwards [hb, hgb] with a ha hg
      filter_upwards [ha, hg] with s hs hs'
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hexp hs) hs' (abs_nonneg _) (Real.exp_pos _).le
    · filter_upwards [hl, hgl] with s hs hs'
      exact ((Real.continuous_exp.tendsto _).comp hs).mul hs'
  refine ⟨(Real.continuousAt_log hpos.ne').tendsto.comp h1, ?_⟩
  have e : ∀ (h g : S → ℝ), ∫ s, g s ∂π₀.tilted h = (∫ s, Real.exp (h s) ∂π₀)⁻¹ * ∫ s, Real.exp (h s) * g s ∂π₀ :=
    fun h g => by
      rw [integral_tilted, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [smul_eq_mul]; ring
  simp only [e]
  exact (h1.inv₀ hpos.ne').mul h2

end GaussianComparison.Cascade
