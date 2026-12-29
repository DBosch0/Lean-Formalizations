import GaussianComparison.Limit.HierAdUp
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.HierCode
variable {n p a M : ℕ} [NeZero a] [NeZero M]
local notation "I" => Fin a × Fin M
local notation "H" => HPath n p 1
local notation "D" => DNoise n p → ℝ
local notation "Φ" => Fin (1+1) → DNoise n p → I → ℝ

private lemma root_pair (base : I → ℝ) (φ : Φ) {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0)
    {κ : ℕ → ℝ} (hk : ∀ l, 1 ≤ l → l ≤ 1 → 0 < κ l) (F : I → I → ℝ) :
    let Y := fun η : H => Fnest β m (base + Lin φ η)
    let w := fun η : H => wt β m (base + Lin φ η)
    let q := fun ξ y => Wavg κ Y (fun η => w η y) 1 ξ
    cascTerm κ Y w 0 F =
      ∫ ξ, ∑ y, ∑ z, q ξ y * q ξ z * F y z ∂pathGauss n p 1 := by
  intro Y w q
  have hl := Fnest_Lin_lip hβ hm base φ
  have hv := V2_bdd base φ hβ hm hk (Nat.zero_le 1) F
  rw [← integral_Pi_V2 base φ hβ hm hk (Nat.zero_le 1)]
  simp only [PiF]
  rw [integral_Pi_eq (Kof_nonneg φ) hk hl (ExpB.of_bounded hv.1 hv.2)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  let C (y : I) := ∑ z, q ξ z * F y z
  have he (ζ : D) (z : I) : q (Function.update ξ (lev 1 0) ζ) z = q ξ z := by
    simp [q,Wavg_succ,Function.update_idem]
  have he' (ζ : D) : V2 base φ κ β m 0 F (Function.update ξ (lev 1 0) ζ) =
      ∑ y, C y * w (Function.update ξ (lev 1 0) ζ) y := by
    apply sum_congr rfl
    intro y _
    unfold C
    rw [Finset.sum_mul]
    refine sum_congr rfl fun z _ => ?_
    change w _ y * q (Function.update ξ (lev 1 0) ζ) z * F y z = _
    rw [he]; ring
  have hl' := Wavg_lin (Kof_nonneg φ) hk hl univ C (measurable_wt_Lin (β := β) (m := m) base φ)
    (a := fun _ => 1) (fun z η => abs_wt_le _ z) 1 le_rfl ξ
  refine Eq.trans ?_ (hl'.trans ?_)
  · rw [Wavg_succ,Wavg_succ]
    simp only [Wavg]
    simp_rw [he']
    rfl
  · apply sum_congr rfl
    intro y _
    unfold C
    rw [Finset.sum_mul]
    refine sum_congr rfl fun z _ => ?_
    change q ξ z * F y z * q ξ y = _
    ring

omit [NeZero a] [NeZero M] in
private lemma gram_pos (c : Fin M → Mat p 1) (q : I → ℝ) :
    0 ≤ ∑ y, ∑ z, q y * q z * (frob (c y.2) (c z.2) / p) := by
  simp only [frob, Finset.sum_div, Finset.mul_sum]
  have h (y z : I) (i : Fin p) (j : Fin 1) :
      q y * q z * (c y.2 i j * c z.2 i j / p) = (q y * c y.2 i j) * (q z * c z.2 i j) / p := by ring
  simp_rw [h]
  rw [show (∑ y, ∑ z, ∑ i, ∑ j, (q y * c y.2 i j) * (q z * c z.2 i j) / p) =
      ∑ i, ∑ j, ∑ y, ∑ z, (q y * c y.2 i j) * (q z * c z.2 i j) / p from by
        simp only [Fin.sum_univ_one]
        conv_lhs => arg 2; ext y; rw [sum_comm]
        rw [sum_comm]]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    exact div_nonneg (mul_self_nonneg _) (by positivity)

/-- The split-at-root overlap is the mean squared length of the tilted barycentre. -/
theorem root_range (NL : Fin a → Mat n 1) (c : Fin M → Mat p 1)
    {κ β lam : ℝ} (hk : 0 < κ) (hb : 0 < β) (hl : 0 < lam)
    (hc : ∀ i, sqn (c i) = p) (P : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (t : ℝ) :
    hT NL c (two 0 κ) β lam P t 0 (fun y z => frob (c y.2) (c z.2) / p) ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · apply integral_nonneg
    intro X
    simp only [Ufield_eqS]
    rw [root_pair _ _ hb.ne' (div_pos hl hb).ne' (two_pos' hk)]
    exact integral_nonneg fun ξ => gram_pos c _
  · by_cases hp : 0 < p
    · exact (abs_le.mp (hT_le NL c P t (two_pos' hk) hb hl (Nat.zero_le 1)
        (F := fun y z => frob (c y.2) (c z.2) / p) (fun y z => ov_le hp (hc _) (hc _)))).2
    · exact (abs_le.mp (hT_le NL c P t (two_pos' hk) hb hl (Nat.zero_le 1)
        (F := fun y z => frob (c y.2) (c z.2) / p) (C := 1) (by simp [Nat.eq_zero_of_not_pos hp]))).2

section Continuity
private lemma continuous_q {Ω : Type} [TopologicalSpace Ω] [FirstCountableTopology Ω]
    {base : Ω → Fin a × Fin M → ℝ} {φ : Ω → Fin (1+1) → DNoise n p → Fin a × Fin M → ℝ}
    {β m : ℝ} {κ : ℕ → ℝ}
    (hc : Continuous base) (hd : Continuous φ) (hb : β ≠ 0) (hm : m ≠ 0)
    (hk : ∀ l, 1 ≤ l → l ≤ 1 → 0 < κ l)
    (ξ : HPath n p 1) (i : (Fin a × Fin M)) :
    Continuous fun u => Wavg κ (fun η => Fnest β m (base u + Lin (φ u) η))
      (fun η => wt β m (base u + Lin (φ u) η) i) 1 ξ := by
  let d := lev 1 0
  let U (u : Ω) (η : HPath n p 1) := base u + Lin (φ u) η
  let Y (u : Ω) (η : HPath n p 1) := Fnest β m (U u η)
  have hcU (η : HPath n p 1) : Continuous fun u => U u η := by
    apply hc.add
    unfold Lin
    fun_prop
  have hcY (η : HPath n p 1) : Continuous fun u => Y u η :=
    continuous_iff_continuousAt.mpr fun u => (hasFDerivAt_Fnest β m (U u η) hb hm).continuousAt.comp (f := fun v => U v η) (hcU η).continuousAt
  have hK : Continuous fun u => Kof (φ u) := by unfold Kof; fun_prop
  have hl (u : Ω) : LipP (Kof (φ u)) (Y u) := Fnest_Lin_lip hb hm (base u) (φ u)
  let Z (u : Ω) (ζ : (DNoise n p → ℝ)) := exp (-κ 1 * Y u (Function.update ξ d ζ))
  have hk1 := hk 1 le_rfl le_rfl
  have aux (g : Ω → HPath n p 1 → ℝ) (hg : ∀ u, Continuous (g u)) (hg' : ∀ η, Continuous fun u => g u η)
      (hg1 : ∀ u η, |g u η| ≤ 1) :
      Continuous fun u => ∫ ζ, Z u ζ * g u (Function.update ξ d ζ) ∂dGauss n p := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    let c := -κ 1 * Y u (Function.update ξ d 0) + 1
    let k := Kof (φ u) + 1
    refine continuousAt_of_dominated (bound := fun ζ => exp c * exp (κ 1 * k * vn ζ))
      (Eventually.of_forall fun v => ?_) ?_ ((integrable_exp_vn _).const_mul _) (ae_of_all _ fun ζ => ?_)
    · exact (((continuous_exp.comp (continuous_const.mul ((hl v).continuous (Kof_nonneg _)))).mul
        (hg v)).comp (continuous_const.update d continuous_id)).aestronglyMeasurable
    · have h1 : ∀ᶠ v in 𝓝 u, -κ 1 * Y v (Function.update ξ d 0) < c :=
        ((continuous_const (y := -κ 1) |>.mul (hcY (Function.update ξ d 0))).tendsto u).eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [h1,(hK.tendsto u).eventually (gt_mem_nhds (lt_add_one _))] with v hv hv'
      refine ae_of_all _ fun ζ => ?_
      unfold Z
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),← exp_add]
      refine (mul_le_of_le_one_right (exp_pos _).le (hg1 _ _)).trans (exp_le_exp.mpr ?_)
      have h := hl v (Function.update ξ d ζ) (Function.update ξ d 0)
      rw [pd_update_zero] at h
      have hh := (abs_le.mp (h.trans (mul_le_mul_of_nonneg_right (show Kof (φ v) ≤ k from le_of_lt hv') (vn_nonneg _)))).1
      linarith only [hv,mul_le_mul_of_nonneg_left hh hk1.le]
    · exact ((continuous_exp.comp (continuous_const.mul (hcY (Function.update ξ d ζ)))).mul (hg' (Function.update ξ d ζ))).continuousAt
  have h1 := aux (fun _ _ => 1) (fun _ => continuous_const) (fun _ => continuous_const) (by simp)
  simp only [mul_one] at h1
  have h2 := aux (fun u η => wt β m (U u η) i)
    (fun u => (continuous_wt (β := β) (m := m) i).comp (continuous_const (y := base u) |>.add (continuous_Lin (φ u))))
    (fun η => (continuous_wt (β := β) (m := m) i).comp (hcU η)) (fun u η => abs_wt_le (β := β) (m := m) (U u η) i)
  simp only [Wavg,Trec,Nat.sub_zero]
  exact h2.div h1 fun u => (lev_pos (hl u) (Kof_nonneg (φ u)) hk1 d ξ).ne'

private lemma continuous_pair {Ω : Type} [TopologicalSpace Ω] [FirstCountableTopology Ω]
    {base : Ω → Fin a × Fin M → ℝ} {φ : Ω → Fin (1+1) → DNoise n p → Fin a × Fin M → ℝ}
    {β m : ℝ} {κ : ℕ → ℝ}
    (hc : Continuous base) (hd : Continuous φ) (hb : β ≠ 0) (hm : m ≠ 0)
    (hk : ∀ l, 1 ≤ l → l ≤ 1 → 0 < κ l)
    {F : Ω → (Fin a × Fin M) → (Fin a × Fin M) → ℝ} (hf : ∀ i j, Continuous fun u => F u i j) :
    Continuous fun u => cascTerm κ (fun ξ => Fnest β m (base u + Lin (φ u) ξ))
      (fun ξ => wt β m (base u + Lin (φ u) ξ)) 0 (F u) := by
  let q (u : Ω) (ξ : HPath n p 1) (i : (Fin a × Fin M)) := Wavg κ (fun η => Fnest β m (base u + Lin (φ u) η))
      (fun η => wt β m (base u + Lin (φ u) η) i) 1 ξ
  have hw (u : Ω) (i : (Fin a × Fin M)) : Measurable (fun ξ => q u ξ i) ∧ ∀ ξ, |q u ξ i| ≤ 1 :=
    Wavg_bdd (Kof_nonneg (φ u)) hk (Fnest_Lin_lip hb hm (base u) (φ u)) (measurable_wt_Lin (β := β) (m := m) (base u) (φ u) i)
      (fun η => abs_wt_le (β := β) (m := m) (base u + Lin (φ u) η) i) 1 le_rfl
  have hq (ξ : HPath n p 1) (i : (Fin a × Fin M)) : Continuous fun u => q u ξ i := continuous_q hc hd hb hm hk ξ i
  let B (u : Ω) := ∑ i, ∑ j, |F u i j|
  have hB : Continuous B := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hf i j).abs
  simp_rw [root_pair _ _ hb hm hk]
  refine continuous_iff_continuousAt.mpr fun u => continuousAt_of_dominated
    (bound := fun _ => B u + 1) (Eventually.of_forall fun v => ?_) ?_ (integrable_const _) (ae_of_all _ fun ξ => ?_)
  · exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((hw v i).1.mul (hw v j).1).mul_const _).aestronglyMeasurable
  · filter_upwards [(hB.tendsto u).eventually (gt_mem_nhds (lt_add_one _))] with v hv
    refine ae_of_all _ fun ξ => ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_of_lt hv)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right (abs_nonneg _) ((hw v j).2 ξ)).trans ((hw v i).2 ξ))
  · exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hq ξ i).mul (hq ξ j)).mul (hf i j)).continuousAt

/-- Joint continuity, including degenerate covariance increments. -/
theorem continuous_root {Ω : Type} [TopologicalSpace Ω] [FirstCountableTopology Ω]
    (NL : Fin a → Mat n 1) {c : Ω → Fin M → Mat p 1}
    (hcode : Continuous c) {t : Ω → ℝ} (ht : Continuous t)
    {P : Ω → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)} (hp : Continuous P)
    {k β lam : ℝ} (hk : 0 < k) (hb : 0 < β) (hl : 0 < lam) :
    Continuous fun u => hT NL (c u) (two 0 k) β lam (P u) (t u) 0
      (fun i j => frob (c u i.2) (c u j.2) / p) := by
  let F (u : Ω) (i j : (Fin a × Fin M)) := frob (c u i.2) (c u j.2) / p
  have hf (i j : (Fin a × Fin M)) : Continuous fun u => F u i j := by unfold F frob; fun_prop
  let B (u : Ω) := ∑ i, ∑ j, |F u i j|
  have hB : Continuous B := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hf i j).abs
  have hs (l : Fin 3) (i : ℕ) :
      Continuous fun u => √(incr (P u).1 (P u).2.1 (P u).2.2 l i) := by
    fin_cases l <;> simp [incr,prevV] <;> split_ifs <;> fun_prop
  have hd : Continuous fun u => phiS (r := 1) NL (c u)
      fun l i => √(incr (P u).1 (P u).2.1 (P u).2.2 l i) := by
    refine continuous_pi fun l => continuous_pi fun e => continuous_pi fun x => Continuous.mul ?_ (hs _ _)
    rcases e with q | q | q <;> simp only <;> fun_prop
  have hm := (div_pos hl hb).ne'
  unfold hT
  refine continuous_iff_continuousAt.mpr fun u => continuousAt_of_dominated
    (bound := fun _ => B u + 1) (Eventually.of_forall fun v => ?_) ?_ (integrable_const _) (ae_of_all _ fun X => ?_)
  · exact (integrable_hT NL (c v) (P v) (t v) (two_pos' hk) hb hl (Nat.zero_le 1) (F v)).aestronglyMeasurable
  · filter_upwards [(hB.tendsto u).eventually (gt_mem_nhds (lt_add_one _))] with v hv
    refine ae_of_all _ fun X => ?_
    simp only [Ufield_eqS, Real.norm_eq_abs]
    refine le_trans (cascTerm_le _ _ hb.ne' hm (two_pos' hk) (Nat.zero_le 1) ?_) (le_of_lt hv)
    intro i j
    exact (single_le_sum (f := fun z => |F v i z|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun y => ∑ z, |F v y z|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  · have hc' : Continuous fun u => baseG NL (c u) (fun _ _ => 0) (√(t u)) X := by
      unfold baseG uX frob
      simp only [Matrix.mul_apply]
      fun_prop
    simp only [Ufield_eqS]
    exact (continuous_pair hc' hd hb.ne' hm (two_pos' hk) hf).continuousAt
end Continuity
end GaussianComparison.Limit.HierCode
