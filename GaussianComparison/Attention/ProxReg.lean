/-
Paper IV, `app:amp`: regularity of the proximal map and of the Moreau envelope.

**Status: proved.** Where the minimiser of `h ↦ g(h,h*) + Λ|h − w|²` is unique it is continuous in `(Λ, w)`
(`prox_tendsto`) and the envelope is differentiable in `(Λ, w)` (`env_hasFDerivAt`); for every `Λ > 0` the minimiser at
`w = b(z) + P`, `P ∼ N(0, Q I₂)`, `Q > 0`, is almost surely unique (`ae_unique`, by Rademacher's theorem).
-/
import GaussianComparison.Attention.Jump
import GaussianComparison.Attention.PotCover

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped NNReal

noncomputable section

namespace GaussianComparison.Attention

open Explore

variable (P : Params) {hhat : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- `h` is the only minimiser at `(Λ, w)`. -/
def Uniq (Λ : ℝ) (w hs h : Fin 2 → ℝ) : Prop := ∀ h', IsMinOn (proxObj P Λ w hs) Set.univ h' → h' = h

lemma env_le_prox {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs w h : Fin 2 → ℝ) : env P Λ hs w ≤ proxObj P Λ w hs h := env_le P hΛ hs w h

lemma env_eq_of_min {Λ : ℝ} (hΛ : 0 ≤ Λ) {w hs h : Fin 2 → ℝ} (hm : IsMinOn (proxObj P Λ w hs) Set.univ h) : env P Λ hs w = proxObj P Λ w hs h :=
  le_antisymm (env_le P hΛ hs w h) (le_env P fun h' => hm (Set.mem_univ h'))

lemma min_dist {Λ : ℝ} {w hs h : Fin 2 → ℝ} (hm : IsMinOn (proxObj P Λ w hs) Set.univ h) : Λ * ∑ l, (h l - w l) ^ 2 ≤ 2 * P.σ ^ 2 := by
  have h1 : proxObj P Λ w hs h ≤ proxObj P Λ w hs w := hm (Set.mem_univ w)
  unfold proxObj at h1
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero] at h1
  linarith [gLoss_nonneg P h hs, gLoss_le P w hs]

lemma continuous_proxObj (hs : Fin 2 → ℝ) : Continuous fun q : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) => proxObj P q.1.1 q.1.2 hs q.2 := by
  have h1 : Continuous fun q : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) => (q.2, hs) := by fun_prop
  have h2 : Continuous fun q : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) => gLoss P q.2 hs :=
    Continuous.comp (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P p.1 p.2) (f := fun q : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) => (q.2, hs)) (continuous_gLoss P) h1
  exact h2.add (by fun_prop)

lemma tendsto_proxObj {ι : Type*} {l : Filter ι} {Λk : ι → ℝ} {wk hk : ι → Fin 2 → ℝ} {Λ : ℝ} {w h : Fin 2 → ℝ} (hs : Fin 2 → ℝ)
    (hΛk : Tendsto Λk l (𝓝 Λ)) (hwk : Tendsto wk l (𝓝 w)) (hh : Tendsto hk l (𝓝 h)) :
    Tendsto (fun k => proxObj P (Λk k) (wk k) hs (hk k)) l (𝓝 (proxObj P Λ w hs h)) :=
  Tendsto.comp (g := fun q : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) => proxObj P q.1.1 q.1.2 hs q.2) (f := fun k => ((Λk k, wk k), hk k))
    ((continuous_proxObj P hs).tendsto ((Λ, w), h)) ((hΛk.prodMk_nhds hwk).prodMk_nhds hh)

/-- **Continuity of the minimiser where it is unique.** -/
lemma prox_tendsto {ι : Type*} {l : Filter ι} {Λk : ι → ℝ} {wk hk : ι → Fin 2 → ℝ} {Λ : ℝ} (hΛ : 0 < Λ) {w hs h : Fin 2 → ℝ}
    (hΛk : Tendsto Λk l (𝓝 Λ)) (hwk : Tendsto wk l (𝓝 w)) (hmin : ∀ᶠ k in l, IsMinOn (proxObj P (Λk k) (wk k) hs) Set.univ (hk k)) (hu : Uniq P Λ w hs h) :
    Tendsto hk l (𝓝 h) := by
  set R := ‖w‖ + 1 + (1 + 4 * P.σ ^ 2 / Λ) with hR
  have hR0 : 0 ≤ R := by positivity
  have hmem : ∀ᶠ k in l, hk k ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := by
    filter_upwards [hmin, hΛk.eventually (lt_mem_nhds (half_lt_self hΛ)), hwk.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))] with k h1 h2 h3
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0]
    intro i
    have h4 := min_dist P h1
    have h5 : (hk k i - wk k i) ^ 2 ≤ 4 * P.σ ^ 2 / Λ := by
      rw [le_div_iff₀ hΛ]
      have h6 : (hk k i - wk k i) ^ 2 ≤ ∑ l, (hk k l - wk k l) ^ 2 := Finset.single_le_sum (f := fun l => (hk k l - wk k l) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h7 := sq_nonneg (hk k i - wk k i)
      nlinarith
    have h8 : |hk k i - wk k i| ≤ 1 + 4 * P.σ ^ 2 / Λ := by
      have h0 : 0 ≤ 4 * P.σ ^ 2 / Λ := by positivity
      refine abs_le_of_sq_le_sq (h5.trans ?_) (by linarith)
      nlinarith
    have h9 := norm_le_pi_norm (wk k) i
    rw [Real.norm_eq_abs] at h9 ⊢
    have h10 : |hk k i| ≤ |hk k i - wk k i| + |wk k i| := by simpa using abs_add_le (hk k i - wk k i) (wk k i)
    linarith
  refine (isCompact_closedBall _ _).tendsto_nhds_of_unique_mapClusterPt hmem fun x _ hx => hu x ?_
  obtain ⟨U, hU, hUx⟩ := mapClusterPt_iff_ultrafilter.1 hx
  rw [isMinOn_univ_iff]
  intro h'
  have t1 : Tendsto (fun k => proxObj P (Λk k) (wk k) hs (hk k)) U (𝓝 (proxObj P Λ w hs x)) :=
    tendsto_proxObj P hs (hΛk.mono_left hU) (hwk.mono_left hU) hUx
  have t2 : Tendsto (fun k => proxObj P (Λk k) (wk k) hs h') U (𝓝 (proxObj P Λ w hs h')) :=
    tendsto_proxObj P hs (hΛk.mono_left hU) (hwk.mono_left hU) tendsto_const_nhds
  have t3 : ∀ᶠ k in (U : Filter ι), proxObj P (Λk k) (wk k) hs (hk k) ≤ proxObj P (Λk k) (wk k) hs h' :=
    (hmin.filter_mono hU).mono fun k hk => isMinOn_univ_iff.1 hk h'
  exact le_of_tendsto_of_tendsto t1 t2 t3

/-- The derivative of the envelope: `(dΛ, dw) ↦ |h − w|² dΛ + 2Λ⟨w − h, dw⟩`. -/
def envD (Λ : ℝ) (w h : Fin 2 → ℝ) : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (∑ l, (h l - w l) ^ 2) • ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ) +
    ∑ l, (2 * Λ * (w l - h l)) • ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)))

lemma envD_apply (Λ : ℝ) (w h : Fin 2 → ℝ) (v : ℝ × (Fin 2 → ℝ)) :
    envD Λ w h v = (∑ l, (h l - w l) ^ 2) * v.1 + ∑ l, 2 * Λ * (w l - h l) * v.2 l := by
  simp [envD]

attribute [local irreducible] env proxObj in
/-- **The envelope is differentiable where the minimiser is unique.** -/
lemma env_hasFDerivAt (hsel : ProxSel P hhat) {Λ : ℝ} (hΛ : 0 < Λ) {w hs h : Fin 2 → ℝ} (hm : IsMinOn (proxObj P Λ w hs) Set.univ h) (hu : Uniq P Λ w hs h) :
    HasFDerivAt (fun q : ℝ × (Fin 2 → ℝ) => env P q.1 hs q.2) (envD Λ w h) (Λ, w) := by
  set q0 : ℝ × (Fin 2 → ℝ) := (Λ, w) with hq0
  let Dl : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun q x => proxObj P q.1 q.2 hs x - proxObj P Λ w hs x
  let e : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun q x =>
    |∑ l, (x l - q.2 l) ^ 2 - ∑ l, (h l - w l) ^ 2| + ∑ l, |Λ * ((q.2 l - w l) - 2 * (x l - h l))|
  have hDl : ∀ q x, |Dl q x - envD Λ w h (q - q0)| ≤ e q x * ‖q - q0‖ := fun q x => by
    have e1 : Dl q x - envD Λ w h (q - q0) = (q.1 - Λ) * (∑ l, (x l - q.2 l) ^ 2 - ∑ l, (h l - w l) ^ 2) + ∑ l, (Λ * ((q.2 l - w l) - 2 * (x l - h l))) * (q.2 l - w l) := by
      simp only [Dl, envD_apply, proxObj, hq0, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Fin.sum_univ_two]; ring
    have n1 : |q.1 - Λ| ≤ ‖q - q0‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (q - q0)
    have n2 : ∀ l, |q.2 l - w l| ≤ ‖q - q0‖ := fun l => by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (q.2 - w) l).trans (norm_snd_le (q - q0))
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    simp only [e]; rw [add_mul, Finset.sum_mul]
    refine add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left n1 (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (n2 l) (abs_nonneg _)
  have hsm : ∀ {X : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ)}, Tendsto X (𝓝 q0) (𝓝 h) → Tendsto (fun q => e q (X q)) (𝓝 q0) (𝓝 0) := fun {X} hX => by
    have hc : Continuous fun p : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) => e p.1 p.2 := by simp only [e]; fun_prop
    have h1 := (hc.tendsto (q0, h)).comp (tendsto_id.prodMk_nhds hX)
    have h2 : e q0 h = 0 := by simp [e, hq0]
    simp only [h2] at h1
    exact h1
  have hfst : Tendsto (fun q : ℝ × (Fin 2 → ℝ) => q.1) (𝓝 q0) (𝓝 Λ) := continuous_fst.tendsto q0
  have hsnd : Tendsto (fun q : ℝ × (Fin 2 → ℝ) => q.2) (𝓝 q0) (𝓝 w) := continuous_snd.tendsto q0
  have hpos : ∀ᶠ q : ℝ × (Fin 2 → ℝ) in 𝓝 q0, 0 < q.1 := hfst.eventually (lt_mem_nhds hΛ)
  have hX := prox_tendsto P hΛ hfst hsnd (hs := hs) (hk := fun q => hhat q.1 q.2 hs) (hpos.mono fun q hq => hsel.isMin q.1 hq q.2 hs) hu
  have t1 := hsm (X := fun _ => h) tendsto_const_nhds
  have t2 := hsm hX
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hpos, t1.eventually (gt_mem_nhds hc), t2.eventually (gt_mem_nhds hc)] with q hq h1 h2
  have b0 := env_eq_of_min P hΛ.le hm
  have b1 : env P q.1 hs q.2 ≤ proxObj P q.1 q.2 hs h := env_le_prox P hq.le hs q.2 h
  have b2 : env P q.1 hs q.2 = proxObj P q.1 q.2 hs (hhat q.1 q.2 hs) := env_eq_of_min P hq.le (hsel.isMin q.1 hq q.2 hs)
  have b3 : env P Λ hs w ≤ proxObj P Λ w hs (hhat q.1 q.2 hs) := env_le_prox P hΛ.le hs w _
  have c1 := (abs_le.1 (hDl q h)).2
  have c2 := (abs_le.1 (hDl q (hhat q.1 q.2 hs))).1
  have hn := norm_nonneg (q - q0)
  have d1 := mul_le_mul_of_nonneg_right h1.le hn
  have d2 := mul_le_mul_of_nonneg_right h2.le hn
  simp only [Dl] at c1 c2
  have goal : |env P q.1 hs q.2 - env P Λ hs w - envD Λ w h (q - q0)| ≤ c * ‖q - q0‖ := by
    rw [abs_le]; constructor <;> linarith
  exact goal

/-! ### Uniqueness almost surely -/

lemma sqrt_sum_le (v : Fin 2 → ℝ) : √(∑ l, v l ^ 2) ≤ 2 * ‖v‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ l, v l ^ 2 ≤ ‖v‖ ^ 2 := fun l => by
    rw [← sq_abs, ← Real.norm_eq_abs]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v l) 2
  rw [Fin.sum_univ_two]; nlinarith [h 0, h 1, sq_nonneg ‖v‖]

lemma env_lipschitz {Λ : ℝ} (hΛ : 0 ≤ Λ) (hs : Fin 2 → ℝ) : LipschitzWith (Real.toNNReal (2 * envL P Λ)) (fun w => env P Λ hs w) :=
  LipschitzWith.of_dist_le_mul fun w w' => by
    have h0 := envL_nonneg P Λ
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    refine (env_lip P hΛ hs w w').trans ?_
    have := mul_le_mul_of_nonneg_left (sqrt_sum_le (w - w')) h0
    simp only [Pi.sub_apply] at this
    linarith

/-- At a differentiability point of the envelope the minimiser is unique. -/
lemma uniq_of_diff {Λ : ℝ} (hΛ : 0 < Λ) {hs w h : Fin 2 → ℝ} (hd : DifferentiableAt ℝ (fun w => env P Λ hs w) w) (hm : IsMinOn (proxObj P Λ w hs) Set.univ h) :
    Uniq P Λ w hs h := by
  have key : ∀ h', IsMinOn (proxObj P Λ w hs) Set.univ h' → ∀ i, fderiv ℝ (fun w => env P Λ hs w) w (Pi.single i 1) = 2 * Λ * (w i - h' i) := fun h' hm' i => by
    have h1 : HasFDerivAt (fun x : Fin 2 → ℝ => proxObj P Λ x hs h') (∑ l, (2 * Λ * (w l - h' l)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) l) w := by
      have h2 : ∀ l : Fin 2, HasFDerivAt (fun x : Fin 2 → ℝ => (h' l - x l) ^ 2) ((2 * (w l - h' l)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) l) w := fun l => by
        have h3 := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) l w).const_sub (h' l)).pow 2
        refine h3.congr_fderiv ?_
        ext v; simp; ring
      have h4 := ((HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => h2 l).const_mul Λ).const_add (gLoss P h' hs)
      refine h4.congr_fderiv ?_
      ext v; simp [Fin.sum_univ_two]; ring
    have h5 := h1.sub hd.hasFDerivAt
    have h6 : IsLocalMin (fun x : Fin 2 → ℝ => proxObj P Λ x hs h' - env P Λ hs x) w := by
      refine Eventually.of_forall fun x => ?_
      have a := env_eq_of_min P hΛ.le hm'
      have b : env P Λ hs x ≤ proxObj P Λ x hs h' := env_le P hΛ.le hs x h'
      simp only [a]; linarith
    have h7 := h6.hasFDerivAt_eq_zero h5
    have h8 := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) h7
    fin_cases i <;> simp [Fin.sum_univ_two] at h8 ⊢ <;> linarith
  intro h' hm'
  funext i
  have := (key h' hm' i).symm.trans (key h hm i)
  have h2 : 2 * Λ ≠ 0 := by positivity
  have h3 := mul_left_cancel₀ h2 this
  linarith

lemma gLoss_teacher_lip (h a b : Fin 2 → ℝ) : gLoss P h a ≤ gLoss P h b + 2 * P.σ ^ 2 * ∑ l, |Tm P a l l - Tm P b l l| := by
  have hσ := sq_nonneg P.σ
  have h1 : ∀ (t t' s : ℝ), 0 ≤ t ∧ t ≤ 1 → 0 ≤ t' ∧ t' ≤ 1 → 0 ≤ s ∧ s ≤ 1 → (t - s) ^ 2 ≤ (t' - s) ^ 2 + 2 * |t - t'| := fun t t' s ht ht' hs => by
    rcases abs_cases (t - t') with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
  have c1 := h1 _ _ (s1 h) (Tm_mem P a 0) (Tm_mem P b 0) ⟨logit_nonneg _, logit_le_one _⟩
  have c2 := h1 _ _ (s2 h) (Tm_mem P a 1) (Tm_mem P b 1) ⟨logit_nonneg _, logit_le_one _⟩
  unfold gLoss
  rw [Fin.sum_univ_two]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add c1 c2) hσ]

lemma env_teacher {Λ : ℝ} (hΛ : 0 ≤ Λ) (a b w : Fin 2 → ℝ) : env P Λ a w ≤ env P Λ b w + 2 * P.σ ^ 2 * ∑ l, |Tm P a l l - Tm P b l l| := by
  rw [← sub_le_iff_le_add]
  refine le_env P fun h => ?_
  have h1 := env_le P hΛ a w h
  have h2 := gLoss_teacher_lip P h a b
  linarith

lemma continuous_env {Λ : ℝ} (hΛ : 0 ≤ Λ) : Continuous fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => env P Λ q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  intro q0
  have hc : Continuous fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => 2 * P.σ ^ 2 * ∑ l, |Tm P q.1 l l - Tm P q0.1 l l| + 2 * envL P Λ * ‖q.2 - q0.2‖ := by
    have h1 : ∀ l, Continuous fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => |Tm P q.1 l l - Tm P q0.1 l l| := fun l => (((continuous_Tm P l).comp continuous_fst).sub continuous_const).abs
    exact (continuous_const.mul (continuous_finsetSum _ fun l _ => h1 l)).add (continuous_const.mul (continuous_snd.sub continuous_const).norm)
  have h0 := hc.tendsto q0
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, norm_zero, add_zero] at h0
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h0)
  rw [Real.dist_eq]
  have a1 := env_teacher P hΛ q.1 q0.1 q.2
  have a2 := env_teacher P hΛ q0.1 q.1 q.2
  simp only [abs_sub_comm (Tm P q0.1 _ _)] at a2
  have a3 := (env_lipschitz P hΛ q0.1).dist_le_mul q.2 q0.2
  rw [Real.coe_toNNReal _ (by have := envL_nonneg P Λ; positivity), Real.dist_eq, dist_eq_norm] at a3
  have a4 := abs_le.1 a3
  rw [abs_le]; constructor <;> linarith [a4.1, a4.2]

lemma gaussV_ac {v : ℝ≥0} (hv : v ≠ 0) : gaussV (E := Fin 2) v ≪ volume := by
  have h1 := (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal (0 : ℝ) v)).symm
  have h2 := (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))).symm
  have h3 : ((gaussianReal (0 : ℝ) v).prod (gaussianReal 0 v)) ≪ (volume : Measure ℝ).prod volume :=
    (gaussianReal_absolutelyContinuous 0 hv).prod (gaussianReal_absolutelyContinuous 0 hv)
  have h4 := h3.map h1.measurable
  rw [h1.map_eq] at h4
  have h5 := h2.map_eq
  exact h4.trans (by rw [show Measure.map _ ((volume : Measure ℝ).prod volume) = _ from h5]; exact Measure.AbsolutelyContinuous.rfl)

/-- **The minimiser is almost surely unique** at `w = b(z) + P`, `P ∼ N(0, Q I₂)`, `Q > 0`. -/
lemma ae_unique (th m : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ ω ∂(zLaw.prod (gaussV (E := Fin 2) v)), DifferentiableAt ℝ (fun w => env P Λ (hstar P ω.1) w) (wOf P th m ω) := by
  have hcont : Continuous (Function.uncurry fun (z : Fin 2 × Fin 2 → ℝ) (p : Fin 2 → ℝ) => env P Λ (hstar P z) (fun l => bvec P th m z l + p l)) := by
    have h1 : Continuous fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => (hstar P q.1, (fun l => bvec P th m q.1 l + q.2 l : Fin 2 → ℝ)) := by
      refine Continuous.prodMk (continuous_pi fun l => by unfold hstar; fun_prop) (continuous_pi fun l => by unfold bvec hExpl; fun_prop)
    exact Continuous.comp (g := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => env P Λ q.1 q.2) (f := fun q : (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ) => (hstar P q.1, (fun l => bvec P th m q.1 l + q.2 l : Fin 2 → ℝ))) (continuous_env P hΛ.le) h1
  have hmeas := measurableSet_of_differentiableAt_with_param (𝕜 := ℝ) hcont
  have hz : ∀ z : Fin 2 × Fin 2 → ℝ, ∀ᵐ p ∂gaussV (E := Fin 2) v, DifferentiableAt ℝ (fun p => env P Λ (hstar P z) (fun l => bvec P th m z l + p l)) p := fun z => by
    refine (gaussV_ac hv).ae_le ?_
    have hl : LipschitzWith (Real.toNNReal (2 * envL P Λ)) fun p : Fin 2 → ℝ => env P Λ (hstar P z) (fun l => bvec P th m z l + p l) :=
      LipschitzWith.of_dist_le_mul fun p p' => by
        refine ((env_lipschitz P hΛ.le (hstar P z)).dist_le_mul _ _).trans (le_of_eq ?_)
        congr 1; rw [dist_eq_norm, dist_eq_norm]; congr 1; funext l; simp
    exact hl.ae_differentiableAt_of_real
  have h1 : ∀ᵐ ω ∂(zLaw.prod (gaussV (E := Fin 2) v)), DifferentiableAt ℝ (fun p => env P Λ (hstar P ω.1) (fun l => bvec P th m ω.1 l + p l)) ω.2 := by
    rw [ae_iff]
    exact (Measure.measure_prod_null hmeas.compl).2 (ae_of_all _ fun z => ae_iff.1 (hz z))
  filter_upwards [h1] with ω hω
  have h2 : HasFDerivAt (fun w : Fin 2 → ℝ => (fun l => w l - bvec P th m ω.1 l : Fin 2 → ℝ)) (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) (wOf P th m ω) :=
    (hasFDerivAt_id _).sub_const (bvec P th m ω.1)
  have h3 : (fun l => wOf P th m ω l - bvec P th m ω.1 l) = ω.2 := by funext l; simp [wOf]
  have h4 := DifferentiableAt.comp (wOf P th m ω) (g := fun p => env P Λ (hstar P ω.1) (fun l => bvec P th m ω.1 l + p l))
    (f := fun w : Fin 2 → ℝ => (fun l => w l - bvec P th m ω.1 l : Fin 2 → ℝ)) (by rw [h3]; exact hω) h2.differentiableAt
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply, add_sub_cancel]

end GaussianComparison.Attention
