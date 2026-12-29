/-
Paper III, `sec:allcodes`: `thm:spread` (spread codes, every rate), deterministic part.

**Status: proved** (no `sorry`).

Route (no Haar measure, no `cor:spectral`). The law of `X` is invariant under `X ↦ XO`, so the pair probability
`g_y(w₁, w₂) = P(X ∈ G, uᵀW'u ≤ y at u = w₁, w₂)` on an invariant event `G` depends only on the angle of `(w₁, w₂)`;
this replaces the Haar matrix `V` of `lem:pairangle` (`pairX`). On the spectral-edge event `|Xv|² ≤ λ|v|²` the
perturbation step needs no operator norm. The second moment is then `cor_restricted_finite` with the restricted
events `E_i = G` (`finite_EV`); this bounds `limsup E V₁/n` (`spread_mean_upper`), and Gaussian concentration
(`thm_secmom`) gives the upper tail. The lower tail is `prop:allcodes`(a).
-/
import GaussianComparison.Limit.AllCodes

open Finset Real MeasureTheory Matrix Filter Topology Set ProbabilityTheory
open scoped ENNReal
open GaussianComparison.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

/-- `I_q` is continuous on `(w'₋, 1)` (from `thm:twophase`; extracted from the proof of `sq_spec`). -/
lemma continuousOn_Iq {α : ℝ} (hα : 1 < α) : ContinuousOn (Iq α) (Set.Ioo (wm α) 1) := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hwm_pos : 0 < wm α := wm_pos hα
  have hue_pos : 0 < ue α := by rw [ue]; positivity
  have hcont_cs : ContinuousOn (cs α) (Set.Ioo (wm α) 1) := by
    have hus_cont : ContinuousOn (us α) (Set.Ioo (wm α) 1) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ => ue α) (Set.Ioo (wm α) 1)).inf
        (((continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (wm α) 1)).div
          continuousOn_id fun s hs => (lt_trans hwm_pos hs.1).ne').sub continuousOn_const)
    have hzu_cont : ContinuousOn (fun s => zu α (us α s)) (Set.Ioo (wm α) 1) := by
      have hpos : ∀ s ∈ Set.Ioo (wm α) 1, 0 < us α s := fun s hs => by
        rw [us]; exact lt_min hue_pos (sub_pos.2 ((one_lt_div (lt_trans hwm_pos hs.1)).2 hs.2))
      refine ContinuousOn.sub ?_ ?_
      · exact continuousOn_const.div (continuousOn_const.add hus_cont) fun s hs => (by linarith [hpos s hs] : 1 + us α s ≠ 0)
      · exact continuousOn_const.div (continuousOn_const.mul hus_cont) fun s hs => (mul_pos hα0 (hpos s hs)).ne'
    exact (continuousOn_const.mul hus_cont).mul (continuousOn_id.sub hzu_cont)
  have hcont_rhs : ContinuousOn (fun s => -(1 / 2) * log (cs α s) + Irate α (max s (1 - α ^ (-(1 / 2 : ℝ)))))
      (Set.Ioo (wm α) 1) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.mul (hcont_cs.log fun s hs => (lem_rootrep hα hs).1.ne')
    · have hmax_cont : ContinuousOn (fun s => max s (1 - α ^ (-(1 / 2 : ℝ)))) (Set.Ioo (wm α) 1) :=
        continuousOn_id.sup continuousOn_const
      have hmax_pos : ∀ s ∈ Set.Ioo (wm α) 1, 0 < max s (1 - α ^ (-(1 / 2 : ℝ))) := fun s hs =>
        lt_of_lt_of_le (lt_trans hwm_pos hs.1) (le_max_left _ _)
      exact continuousOn_const.mul ((hmax_cont.sub continuousOn_const).sub
        (hmax_cont.log fun s hs => (hmax_pos s hs).ne'))
  refine hcont_rhs.congr fun s hs => ?_
  have htw := (thm_twophase hα hs).2.1
  have hcs_le := (lem_rootrep hα hs).2.1
  rw [htw, Ccos, sq_sqrt (by linarith)]; ring_nf

section PairX

variable {n p : ℕ}

lemma quadF_Wprime_eq (α : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (u : Mat p 1) :
    quadF (Wprime α X) u = α⁻¹ * sqn (X * u) := by
  have e : uᵀ * (α⁻¹ • (Xᵀ * X)) * u = α⁻¹ • ((X * u)ᵀ * (X * u)) := by
    rw [Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  unfold quadF Wprime
  rw [e, Matrix.smul_apply, smul_eq_mul]
  simp only [sqn, frob, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]

lemma sqn_sub_sqn (X : Matrix (Fin n) (Fin p) ℝ) (a b : Mat p 1) :
    sqn (X * a) - sqn (X * b) = frob (X * (a - b)) (X * (a + b)) := by
  simp only [sqn, frob, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_apply, Matrix.add_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The perturbation bound on the spectral-edge event. -/
lemma abs_sqn_sub_le {X : Matrix (Fin n) (Fin p) ℝ} {lam : ℝ} (hX : ∀ v : Mat p 1, sqn (X * v) ≤ lam * sqn v)
    {a b : Mat p 1} (ha : sqn a = 1) (hb : sqn b = 1) :
    |sqn (X * a) - sqn (X * b)| ≤ 2 * lam * √(sqn (a - b)) := by
  rw [sqn_sub_sqn]
  have hlam : 0 ≤ lam := by
    have := hX a; rw [ha, mul_one] at this; exact le_trans (sqn_nonneg' _) this
  refine (abs_frob_le _ _).trans ?_
  have h1 : √(sqn (X * (a - b))) ≤ √lam * √(sqn (a - b)) := by
    rw [← Real.sqrt_mul hlam]; exact Real.sqrt_le_sqrt (hX _)
  have hab : sqn (a + b) ≤ 4 := by
    have hf := frob_sq_le a b
    rw [ha, hb] at hf
    have e : sqn (a + b) = sqn a + sqn b + 2 * frob a b := by
      simp only [sqn, frob, Matrix.add_apply, Fin.sum_univ_one, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [e, ha, hb]; nlinarith
  have h2 : √(sqn (X * (a + b))) ≤ √lam * 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul hlam]
    exact Real.sqrt_le_sqrt ((hX _).trans (mul_le_mul_of_nonneg_left hab hlam))
  have hsl := Real.mul_self_sqrt hlam
  calc √(sqn (X * (a - b))) * √(sqn (X * (a + b))) ≤ (√lam * √(sqn (a - b))) * (√lam * 2) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * (√lam * √lam) * √(sqn (a - b)) := by ring
    _ = 2 * lam * √(sqn (a - b)) := by rw [hsl]


set_option maxHeartbeats 2000000 in
/-- **Pairs at a fixed angle in the Gaussian model** (`lem:pairangle` with the Haar matrix replaced by the invariance
of the law of `X` under `X ↦ XO`). On an invariant event `G` on which `|Xv|² ≤ λ|v|²` and
`q_X(y + 4(λ/α)δ) ≤ b`, the pair probability at angle `θ` is at most `(κ_p/δ)(sin θ cos 2δ)^{−(p−2)} b²`. -/
lemma pairX (hp : 3 ≤ p) {α lam y δ θ b : ℝ} (hα : 0 < α) (G : Set (Matrix (Fin n) (Fin p) ℝ))
    (hGm : MeasurableSet G) (hGinv : ∀ O : Matrix (Fin p) (Fin p) ℝ, Oᵀ * O = 1 → ∀ X, X * O ∈ G ↔ X ∈ G)
    (hGb : ∀ X ∈ G, ∀ v : Mat p 1, sqn (X * v) ≤ lam * sqn v) (hb0 : 0 ≤ b)
    (hGq : ∀ X ∈ G, (unitUnif p).real {u | quadF (Wprime α X) u ≤ y + 4 * (lam / α) * δ} ≤ b)
    (u₁ u₂ : Mat p 1) (hu₁ : sqn u₁ = 1) (hu₂ : sqn u₂ = 1) (hθ : θ ∈ Ioo 0 π) (hang : frob u₁ u₂ = cos θ)
    (hδ : δ ∈ Ioo 0 (π / 8)) :
    (Xlaw n p).real {X | X ∈ G ∧ quadF (Wprime α X) u₁ ≤ y ∧ quadF (Wprime α X) u₂ ≤ y} ≤
      kappaP p / δ * (sin θ * cos (2 * δ)) ^ (-((p : ℝ) - 2)) * b ^ 2 := by
  set i0 : Fin p := ⟨0, by omega⟩
  set i1 : Fin p := ⟨1, by omega⟩
  set i2 : Fin p := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hp0 : 0 < p := by omega
  have hXp : IsProbabilityMeasure (Xlaw n p) := by unfold Xlaw; infer_instance
  set y' := y + 4 * (lam / α) * δ
  have hcq : ∀ w : Mat p 1, Continuous fun X : Matrix (Fin n) (Fin p) ℝ => quadF (Wprime α X) w := fun w => by
    unfold quadF Wprime; fun_prop
  have hset : ∀ (y : ℝ) (w₁ w₂ : Mat p 1), MeasurableSet
      {X : Matrix (Fin n) (Fin p) ℝ | X ∈ G ∧ quadF (Wprime α X) w₁ ≤ y ∧ quadF (Wprime α X) w₂ ≤ y} :=
    fun y w₁ w₂ => hGm.inter ((isClosed_le (hcq w₁) continuous_const).inter
      (isClosed_le (hcq w₂) continuous_const)).measurableSet
  set g : ℝ → Mat p 1 → Mat p 1 → ℝ≥0∞ := fun y w₁ w₂ =>
    Xlaw n p {X | X ∈ G ∧ quadF (Wprime α X) w₁ ≤ y ∧ quadF (Wprime α X) w₂ ≤ y}
  -- invariance
  have hinv : ∀ y w₁ w₂, ∀ O : Matrix (Fin p) (Fin p) ℝ, Oᵀ * O = 1 → g y (O * w₁) (O * w₂) = g y w₁ w₂ := by
    intro y w₁ w₂ O hO
    have hm : Measurable fun X : Matrix (Fin n) (Fin p) ℝ => X * O :=
      (continuous_id.matrix_mul continuous_const).measurable
    simp only [g]
    conv_rhs => rw [← Xlaw_map_mul_orth (n := n) hO]
    rw [Measure.map_apply hm (hset _ _ _)]
    congr 1; ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hGinv O hO X, quadF_Wprime_mul_orth]
  have hangle : ∀ y (w₁ w₂ : Mat p 1) c, sqn w₁ = 1 → sqn w₂ = 1 → frob w₁ w₂ = c → c ∈ Ioo (-1 : ℝ) 1 →
      g y w₁ w₂ = g y (bvec i0) (pairVec i0 i1 (arccos c)) := by
    intro y w₁ w₂ c h1 h2 hc hc1
    obtain ⟨O, hO, hO0, hO1⟩ := exists_SO_pair h01 h02 h12 h1 h2 hc hc1
    have hOo : Oᵀ * O = 1 :=
      (Matrix.mem_orthogonalGroup_iff' _ _).1 ((Matrix.mem_specialOrthogonalGroup_iff).1 hO).1
    rw [← hO0, ← hO1, hinv y _ _ O hOo]
  -- perturbation
  have hcmp : ∀ φ, |φ - θ| ≤ 2 * δ →
      g y (bvec i0) (pairVec i0 i1 θ) ≤ g y' (bvec i0) (pairVec i0 i1 φ) := by
    intro φ hφ
    refine measure_mono fun X ⟨hXG, hq1, hq2⟩ => ⟨hXG, ?_, ?_⟩
    · have : 0 ≤ 4 * (lam / α) * δ := by
        have hl : 0 ≤ lam := by
          have := hGb X hXG (bvec i0); rw [sqn_bvec] at this
          linarith [sqn_nonneg' (X * bvec i0)]
        have := hδ.1; positivity
      simp only [y']; linarith
    · have hd := abs_sqn_sub_le (hGb X hXG) (sqn_pairVec h01 φ) (sqn_pairVec h01 θ)
      have hdist : √(sqn (pairVec i0 i1 φ - pairVec i0 i1 θ)) ≤ 2 * δ := by
        calc √(sqn (pairVec i0 i1 φ - pairVec i0 i1 θ)) ≤ √((φ - θ) ^ 2) :=
              Real.sqrt_le_sqrt (sqn_pairVec_sub h01 φ θ)
          _ = |φ - θ| := Real.sqrt_sq_eq_abs _
          _ ≤ 2 * δ := hφ
      have hl : 0 ≤ lam := by
        have := hGb X hXG (bvec i0); rw [sqn_bvec] at this
        linarith [sqn_nonneg' (X * bvec i0)]
      rw [quadF_Wprime_eq] at hq2 ⊢
      have h3 := (abs_le.1 hd).2
      have h4 : sqn (X * pairVec i0 i1 φ) ≤ sqn (X * pairVec i0 i1 θ) + 2 * lam * (2 * δ) := by
        have := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2 * lam by positivity); linarith
      have hai : 0 < α⁻¹ := inv_pos.2 hα
      have := mul_le_mul_of_nonneg_left h4 hai.le
      simp only [y']
      have e : α⁻¹ * (2 * lam * (2 * δ)) = 4 * (lam / α) * δ := by field_simp; ring
      nlinarith
  -- `E g_{y'}(u, u') ≤ b²` for independent uniform `u`, `u'`
  have hμ : IsProbabilityMeasure (unitUnif p) := isProbabilityMeasure_unitUnif p
  set Sb : Set (Matrix (Fin n) (Fin p) ℝ × (Mat p 1 × Mat p 1)) :=
    {x | x.1 ∈ G ∧ quadF (Wprime α x.1) x.2.1 ≤ y' ∧ quadF (Wprime α x.1) x.2.2 ≤ y'}
  have hc1 : Continuous fun x : Matrix (Fin n) (Fin p) ℝ × (Mat p 1 × Mat p 1) => quadF (Wprime α x.1) x.2.1 := by
    unfold quadF Wprime; fun_prop
  have hc2 : Continuous fun x : Matrix (Fin n) (Fin p) ℝ × (Mat p 1 × Mat p 1) => quadF (Wprime α x.1) x.2.2 := by
    unfold quadF Wprime; fun_prop
  have hSb : MeasurableSet Sb :=
    (hGm.preimage measurable_fst).inter
      ((isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const)).measurableSet
  have hq1 : ((Xlaw n p).prod ((unitUnif p).prod (unitUnif p))) Sb ≤ ENNReal.ofReal b ^ 2 := by
    rw [Measure.prod_apply hSb]
    have h : ∀ X, ((unitUnif p).prod (unitUnif p)) (Prod.mk X ⁻¹' Sb) ≤ ENNReal.ofReal b ^ 2 := by
      intro X
      by_cases hX : X ∈ G
      · set A : Set (Mat p 1) := {u | quadF (Wprime α X) u ≤ y'}
        have hA : MeasurableSet A := (isClosed_le (continuous_quadF _) continuous_const).measurableSet
        have hpre : Prod.mk X ⁻¹' Sb = A ×ˢ A := by ext z; simp [Sb, A, hX]
        rw [hpre, Measure.prod_prod, ← pow_two]
        gcongr
        rw [← ENNReal.ofReal_toReal (measure_ne_top (unitUnif p) A)]
        exact ENNReal.ofReal_le_ofReal (hGq X hX)
      · have : Prod.mk X ⁻¹' Sb = ∅ := by ext z; simp [Sb, hX]
        rw [this, measure_empty]; exact bot_le
    calc ∫⁻ X, ((unitUnif p).prod (unitUnif p)) (Prod.mk X ⁻¹' Sb) ∂Xlaw n p ≤ ∫⁻ _, ENNReal.ofReal b ^ 2 ∂Xlaw n p :=
          lintegral_mono h
      _ = ENNReal.ofReal b ^ 2 := by rw [lintegral_const, measure_univ, mul_one]
  have hq2 : ((Xlaw n p).prod ((unitUnif p).prod (unitUnif p))) Sb = ∫⁻ z, g y' z.1 z.2 ∂((unitUnif p).prod (unitUnif p)) := by
    rw [Measure.prod_apply_symm hSb]; rfl
  -- the angle function
  set F : ℝ → ℝ≥0∞ := fun c => if c ∈ Ioo (-1 : ℝ) 1 then g y' (bvec i0) (pairVec i0 i1 (arccos c)) else 0
  have hFm : Measurable F := by
    have hT : MeasurableSet {x : ℝ × Matrix (Fin n) (Fin p) ℝ |
        x.2 ∈ G ∧ quadF (Wprime α x.2) (bvec i0) ≤ y' ∧ quadF (Wprime α x.2) (pairVec i0 i1 (arccos x.1)) ≤ y'} := by
      have k1 : Continuous fun x : ℝ × Matrix (Fin n) (Fin p) ℝ => quadF (Wprime α x.2) (bvec i0) := by
        unfold quadF Wprime; fun_prop
      have k2 : Continuous fun x : ℝ × Matrix (Fin n) (Fin p) ℝ =>
          quadF (Wprime α x.2) (pairVec i0 i1 (arccos x.1)) := by
        unfold quadF Wprime pairVec; have := continuous_arccos; fun_prop
      exact (hGm.preimage measurable_snd).inter
        ((isClosed_le k1 continuous_const).inter (isClosed_le k2 continuous_const)).measurableSet
    exact Measurable.ite measurableSet_Ioo (measurable_measure_prodMk_left hT) measurable_const
  have hge : ∀ᵐ z ∂((unitUnif p).prod (unitUnif p)), F (frob z.1 z.2) ≤ g y' z.1 z.2 := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := unitUnif p) (ν := unitUnif p)).ae (ae_sqn_unitUnif hp0)
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := unitUnif p) (ν := unitUnif p)).ae (ae_sqn_unitUnif hp0)
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [F]
    split_ifs with hc
    · exact (hangle y' z.1 z.2 _ hz1 hz2 rfl hc).symm.le
    · exact bot_le
  have hlow : (∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ ^ (p - 2)) * F (cos φ)) / Bsin (p - 1) ≤
      ENNReal.ofReal b ^ 2 := by
    rw [← lintegral_unit_pair (by omega) F hFm]
    exact (lintegral_mono_ae hge).trans (hq2 ▸ hq1)
  -- restrict to `J`
  obtain ⟨a, hJ, hJp⟩ := exists_J hθ hδ
  set s0 := sin θ * cos (2 * δ)
  have hs0 : 0 < s0 :=
    mul_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (cos_pos_of_mem_Ioo ⟨by linarith [hδ.1, pi_pos], by linarith [hδ.2, pi_pos]⟩)
  set Gv := g y u₁ u₂
  have hGθ : Gv = g y (bvec i0) (pairVec i0 i1 θ) := by
    have hc : cos θ ∈ Ioo (-1 : ℝ) 1 := by
      have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have h := sin_sq_add_cos_sq θ
      constructor <;> nlinarith
    show g y u₁ u₂ = _
    rw [hangle y u₁ u₂ _ hu₁ hu₂ hang hc, arccos_cos hθ.1.le hθ.2.le]
  have hint : ENNReal.ofReal δ * (ENNReal.ofReal (s0 ^ (p - 2)) * Gv) ≤
      ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ ^ (p - 2)) * F (cos φ) := by
    have hmeasI : Measurable fun φ : ℝ => ENNReal.ofReal (sin φ ^ (p - 2)) * F (cos φ) :=
      (by fun_prop : Measurable fun φ : ℝ => ENNReal.ofReal (sin φ ^ (p - 2))).mul
        (hFm.comp continuous_cos.measurable)
    calc ENNReal.ofReal δ * (ENNReal.ofReal (s0 ^ (p - 2)) * Gv) =
          ∫⁻ _ in Icc a (a + δ), ENNReal.ofReal (s0 ^ (p - 2)) * Gv := by
          rw [setLIntegral_const, Real.volume_Icc, mul_comm]; congr 2; ring
      _ ≤ ∫⁻ φ in Icc a (a + δ), ENNReal.ofReal (sin φ ^ (p - 2)) * F (cos φ) := by
          refine setLIntegral_mono hmeasI fun φ hφ => ?_
          obtain ⟨hφθ, hsφ⟩ := hJp φ hφ
          have hφ0 := hJ hφ
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs0.le hsφ _)) ?_
          · have hc : cos φ ∈ Ioo (-1 : ℝ) 1 := by
              have hs := sin_pos_of_pos_of_lt_pi hφ0.1 hφ0.2
              have h := sin_sq_add_cos_sq φ
              constructor <;> nlinarith
            simp only [F, hc, ite_true, arccos_cos hφ0.1.le hφ0.2.le]
            rw [hGθ]; exact hcmp φ hφθ
      _ ≤ _ := lintegral_mono_set hJ
  have hκ : Bsin (p - 1) = ENNReal.ofReal (kappaP p) := Bsin_eq_kappa (by omega)
  have hκpos : 0 < kappaP p := by
    have h := Bsin_ge (m := p - 1) (by omega)
    rw [hκ, show p - 1 + 1 = p by omega] at h
    have h0 : 0 < ENNReal.ofReal (1 / √(p : ℝ)) := ENNReal.ofReal_pos.2 (by positivity)
    exact ENNReal.ofReal_pos.1 (h0.trans_le h)
  have hmain : ENNReal.ofReal δ * (ENNReal.ofReal (s0 ^ (p - 2)) * Gv) ≤
      ENNReal.ofReal (kappaP p) * ENNReal.ofReal b ^ 2 := by
    have h := (ENNReal.div_le_div_right hint (Bsin (p - 1))).trans hlow
    rw [hκ, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hκpos).ne' ENNReal.ofReal_ne_top] at h
    convert h using 1; ring
  have hGt : Gv ≠ ⊤ := measure_ne_top _ _
  have hreal : δ * (s0 ^ (p - 2) * Gv.toReal) ≤ kappaP p * b ^ 2 := by
    have := ENNReal.toReal_mono (by finiteness) hmain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.1.le,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal hκpos.le,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hb0] at this
  have hpow : s0 ^ (-((p : ℝ) - 2)) = (s0 ^ (p - 2))⁻¹ := by
    rw [Real.rpow_neg hs0.le, show (p : ℝ) - 2 = ((p - 2 : ℕ) : ℝ) by push_cast [Nat.cast_sub (by omega : 2 ≤ p)]; ring,
      Real.rpow_natCast]
  show Gv.toReal ≤ _
  rw [hpow]
  have hd0 : 0 < δ * s0 ^ (p - 2) := mul_pos hδ.1 (pow_pos hs0 _)
  have : Gv.toReal ≤ kappaP p * b ^ 2 / (δ * s0 ^ (p - 2)) := by
    rw [le_div_iff₀ hd0]; linarith
  calc Gv.toReal ≤ kappaP p * b ^ 2 / (δ * s0 ^ (p - 2)) := this
    _ = _ := by field_simp

end PairX

/-! ### The good event -/

section Good

variable {n p : ℕ}

lemma sqn_mul_cv (X : Matrix (Fin n) (Fin p) ℝ) (v : Mat p 1) : sqn (X * v) = (X *ᵥ cv v) ⬝ᵥ (X *ᵥ cv v) := by
  simp [sqn, frob, cv, Matrix.mul_apply, mulVec, dotProduct]

/-- All eigenvalues of `XᵀX` at most `λ` gives `|Xv|² ≤ λ|v|²`. -/
lemma sqn_le_of_cntX {X : Matrix (Fin n) (Fin p) ℝ} {lam : ℝ} (h : cntX X lam = p) (v : Mat p 1) :
    sqn (X * v) ≤ lam * sqn v := by
  obtain ⟨E, hE, hv⟩ := exists_sub_cntX X lam
  have htop : E = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hE, h, Module.finrank_fin_fun])
  rw [sqn_mul_cv, sqn_eq_cv]
  exact hv _ (htop ▸ Submodule.mem_top)

lemma qprob_mul_orth (α : ℝ) {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (X : Matrix (Fin n) (Fin p) ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (unitUnif p).real {u | quadF (Wprime α (X * O)) u ∈ S} = (unitUnif p).real {u | quadF (Wprime α X) u ∈ S} := by
  have hm : MeasurableSet {u : Mat p 1 | quadF (Wprime α X) u ∈ S} := (continuous_quadF _).measurable hS
  simp_rw [quadF_Wprime_mul_orth]
  conv_rhs => rw [← unitUnif_map_orth hO]
  rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_mul_mat O) hm]; rfl

lemma sqn_orth_mul {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (v : Mat p 1) : sqn (O * v) = sqn v := by
  simpa using sqn_mul_orth hO v

/-- The good event: spectral edge `|Xv|² ≤ λ|v|²`, `q_X(s) ≥ a`, `q_X(s') ≤ b`. -/
def goodE (α lam s s' a b : ℝ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | (∀ v : Mat p 1, sqn (X * v) ≤ lam * sqn v) ∧ a ≤ (unitUnif p).real {u | quadF (Wprime α X) u ∈ Iic s} ∧
    (unitUnif p).real {u | quadF (Wprime α X) u ∈ Iic s'} ≤ b}

lemma goodE_inv (α lam s s' a b : ℝ) {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1)
    (X : Matrix (Fin n) (Fin p) ℝ) : X * O ∈ goodE α lam s s' a b ↔ X ∈ goodE α lam s s' a b := by
  have hOt : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  simp only [goodE, Set.mem_ofPred_eq, qprob_mul_orth α hO X measurableSet_Iic]
  refine and_congr_left fun _ => ⟨fun h v => ?_, fun h v => ?_⟩
  · have := h (Oᵀ * v)
    rwa [Matrix.mul_assoc, ← Matrix.mul_assoc O, hOt, Matrix.one_mul,
      sqn_orth_mul (by rw [Matrix.transpose_transpose]; exact hOt)] at this
  · rw [Matrix.mul_assoc]; exact (h _).trans_eq (by rw [sqn_orth_mul hO])

lemma isClosed_spec_edge (lam : ℝ) :
    IsClosed {X : Matrix (Fin n) (Fin p) ℝ | ∀ v : Mat p 1, sqn (X * v) ≤ lam * sqn v} := by
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun v => isClosed_le ?_ continuous_const
  unfold sqn frob; fun_prop

lemma measurableSet_goodE (α lam s s' a b : ℝ) : MeasurableSet (goodE (n := n) (p := p) α lam s s' a b) :=
  (isClosed_spec_edge lam).measurableSet.inter
    ((measurableSet_qge α a measurableSet_Iic).inter (measurableSet_qle α b measurableSet_Iic))

/-- One codeword on the good event: `a P(G) ≤ P(X ∈ G, uᵀW'u ≤ s) ≤ b`. -/
lemma single_bounds (hp : 0 < p) {α lam s s' a b : ℝ} (hss : s ≤ s') (ha : 0 ≤ a) (hb : 0 ≤ b)
    {R : Mat p 1} (hR : R ∈ shell p one1 (m := p)) :
    a * (Xlaw n p).real (goodE α lam s s' a b) ≤
        (Xlaw n p).real {X | X ∈ goodE α lam s s' a b ∧ quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R) ≤ s} ∧
      (Xlaw n p).real {X | X ∈ goodE α lam s s' a b ∧ quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R) ≤ s} ≤ b := by
  set G := goodE (n := n) (p := p) α lam s s' a b
  have hG : MeasurableSet G := measurableSet_goodE α lam s s' a b
  set S : Set (Matrix (Fin n) (Fin p) ℝ × Mat p 1) := {z | z.1 ∈ G ∧ quadF (Wprime α z.1) ((√(p : ℝ))⁻¹ • z.2) ≤ s}
  have hS : MeasurableSet S := (hG.preimage measurable_fst).inter
    (measurableSet_le (continuous_quadF_scaled α _).measurable measurable_const)
  have hinv : ∀ O : Matrix (Fin p) (Fin p) ℝ, Oᵀ * O = 1 → ∀ X R, (X * O, R) ∈ S ↔ (X, O * R) ∈ S := by
    intro O hO X R
    simp only [S, Set.mem_ofPred_eq, G, goodE_inv α lam s s' a b hO X, quadF_Wprime_mul_orth, Matrix.mul_smul]
  have heq := fixed_eq_rand (n := n) hp hS hinv hR
  have := isProbabilityMeasure_shellUnif p
  have := isProbabilityMeasure_unitUnif p
  set qX : Matrix (Fin n) (Fin p) ℝ → ℝ≥0∞ := fun X => unitUnif p {u | quadF (Wprime α X) u ∈ Iic s}
  have hslice : ∀ X, shellUnif p (Prod.mk X ⁻¹' S) = G.indicator qX X := by
    intro X
    by_cases hX : X ∈ G
    · have hm : MeasurableSet {u : Mat p 1 | quadF (Wprime α X) u ∈ Iic s} :=
        (continuous_quadF _).measurable measurableSet_Iic
      rw [Set.indicator_of_mem hX]
      show shellUnif p _ = unitUnif p {u | quadF (Wprime α X) u ∈ Iic s}
      unfold unitUnif
      rw [Measure.map_apply (measurable_smul_mat _) hm]
      congr 1; ext R; simp [S, hX]
    · rw [Set.indicator_of_notMem hX]
      have : Prod.mk X ⁻¹' S = ∅ := by ext R; simp [S, hX]
      rw [this, measure_empty]
  have hprod : ((Xlaw n p).prod (shellUnif p)) S = ∫⁻ X in G, qX X ∂Xlaw n p := by
    rw [Measure.prod_apply hS, ← lintegral_indicator hG]
    exact lintegral_congr fun X => hslice X
  have hEq : (Xlaw n p).real {X | X ∈ G ∧ quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R) ≤ s} =
      (∫⁻ X in G, qX X ∂Xlaw n p).toReal := by
    rw [measureReal_def, ← hprod, ← heq]; rfl
  have hqa : ∀ X ∈ G, ENNReal.ofReal a ≤ qX X := fun X hX => by
    show _ ≤ unitUnif p {u | quadF (Wprime α X) u ∈ Iic s}
    rw [← ENNReal.ofReal_toReal (measure_ne_top (unitUnif p) _)]
    exact ENNReal.ofReal_le_ofReal hX.2.1
  have hqb : ∀ X ∈ G, qX X ≤ ENNReal.ofReal b := fun X hX => by
    show unitUnif p {u | quadF (Wprime α X) u ∈ Iic s} ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top (unitUnif p) _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hX.2.2)
    exact measureReal_mono (fun u hu => le_trans (Set.mem_Iic.1 hu) hss) (measure_ne_top _ _)
  have hup : ∫⁻ X in G, qX X ∂Xlaw n p ≤ ENNReal.ofReal b := by
    calc ∫⁻ X in G, qX X ∂Xlaw n p ≤ ∫⁻ _ in G, ENNReal.ofReal b ∂Xlaw n p := setLIntegral_mono' hG hqb
      _ = ENNReal.ofReal b * (Xlaw n p) G := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal b * 1 := by gcongr; exact prob_le_one
      _ = _ := mul_one _
  have hlow : ENNReal.ofReal a * (Xlaw n p) G ≤ ∫⁻ X in G, qX X ∂Xlaw n p := by
    rw [← setLIntegral_const]; exact setLIntegral_mono' hG hqa
  have hfin : ∫⁻ X in G, qX X ∂Xlaw n p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  rw [hEq]
  refine ⟨?_, ENNReal.toReal_le_of_le_ofReal hb hup⟩
  have := ENNReal.toReal_mono hfin hlow
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at this

lemma sqn_unit_of_shell (hp : 0 < p) {R : Mat p 1} (hR : R ∈ shell p one1 (m := p)) :
    sqn ((√(p : ℝ))⁻¹ • R) = 1 := by
  have h := congrFun (congrFun (unit_of_shell hp hR) 0) 0
  simpa [sqn, frob, Matrix.mul_apply] using h

lemma frob_unit_of_shell (R R' : Mat p 1) :
    frob ((√(p : ℝ))⁻¹ • R) ((√(p : ℝ))⁻¹ • R') = frob R R' / p := by
  have hs : (√(p : ℝ))⁻¹ * (√(p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hs]; ring

lemma kappaP_le_pi (p : ℕ) : kappaP p ≤ π := by
  unfold kappaP
  calc ∫ φ in (0 : ℝ)..π, sin φ ^ (p - 2) ≤ ∫ _ in (0 : ℝ)..π, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on pi_pos.le ?_ intervalIntegrable_const fun φ hφ => ?_
        · exact (continuous_sin.pow _).intervalIntegrable _ _
        · exact pow_le_one₀ (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) (sin_le_one φ)
    _ = π := by simp

/-- The constant of the pair bound. -/
def Kpair (p : ℕ) (δ : ℝ) : ℝ := max 1 (π / δ * cos (2 * δ) ^ (-((p : ℝ) - 2)))

/-- **The pair bound** for two codewords on the shell: on the good event (with `s' = s + 4(λ/α)δ` and `bM ≥ 1`),
`P(X ∈ G, both quadratic forms ≤ s) ≤ K b² min{(1 − Γ²)^{−p/2}, M}`. -/
lemma pair_bound (hp : 3 ≤ p) {α lam s δ a b : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b) {M : ℕ} (hbM : 1 ≤ b * M)
    (hδ : δ ∈ Ioo 0 (π / 8)) {R R' : Mat p 1} (hR : R ∈ shell p one1 (m := p)) (hR' : R' ∈ shell p one1 (m := p)) :
    (Xlaw n p).real {X | X ∈ goodE α lam s (s + 4 * (lam / α) * δ) a b ∧
        quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R) ≤ s ∧ quadF (Wprime α X) ((√(p : ℝ))⁻¹ • R') ≤ s} ≤
      Kpair p δ * b ^ 2 * sigW p M (frob R R' / p) := by
  have hp0 : 0 < p := by omega
  set G := goodE (n := n) (p := p) α lam s (s + 4 * (lam / α) * δ) a b
  set u := (√(p : ℝ))⁻¹ • R
  set u' := (√(p : ℝ))⁻¹ • R'
  set Γ := frob R R' / p
  have hu : sqn u = 1 := sqn_unit_of_shell hp0 hR
  have hu' : sqn u' = 1 := sqn_unit_of_shell hp0 hR'
  have hΓ : frob u u' = Γ := frob_unit_of_shell R R'
  have hK1 : 1 ≤ Kpair p δ := le_max_left _ _
  have hss : s ≤ s + 4 * (lam / α) * δ := by
    have := hδ.1; have : 0 ≤ lam / α := div_nonneg hlam hα.le
    nlinarith
  have htriv : (Xlaw n p).real {X | X ∈ G ∧ quadF (Wprime α X) u ≤ s ∧ quadF (Wprime α X) u' ≤ s} ≤ b :=
    (measureReal_mono (s₁ := {X | X ∈ G ∧ quadF (Wprime α X) u ≤ s ∧ quadF (Wprime α X) u' ≤ s})
      (s₂ := {X | X ∈ G ∧ quadF (Wprime α X) u ≤ s})
      (fun X (hX : X ∈ G ∧ quadF (Wprime α X) u ≤ s ∧ quadF (Wprime α X) u' ≤ s) => ⟨hX.1, hX.2.1⟩)
      (measure_ne_top _ _)).trans (single_bounds hp0 hss ha hb hR).2
  have hKb : 0 ≤ Kpair p δ * b ^ 2 := mul_nonneg (zero_le_one.trans hK1) (sq_nonneg b)
  have hM' : (Xlaw n p).real {X | X ∈ G ∧ quadF (Wprime α X) u ≤ s ∧ quadF (Wprime α X) u' ≤ s} ≤
      Kpair p δ * b ^ 2 * M := by
    refine htriv.trans ?_
    calc b = b * 1 := (mul_one b).symm
      _ ≤ b * (b * M) := mul_le_mul_of_nonneg_left hbM hb
      _ = 1 * b ^ 2 * M := by ring
      _ ≤ Kpair p δ * b ^ 2 * M := by gcongr
  unfold sigW
  split_ifs with hΓ1
  · have hΓm : Γ ∈ Ioo (-1 : ℝ) 1 := by
      have := abs_lt.1 ((sq_lt_one_iff_abs_lt_one Γ).1 hΓ1)
      exact ⟨this.1, this.2⟩
    set θ := arccos Γ
    have hθ : θ ∈ Ioo 0 π := ⟨arccos_pos.2 hΓm.2, arccos_lt_pi.2 hΓm.1⟩
    have hcos : frob u u' = cos θ := by rw [hΓ, cos_arccos hΓm.1.le hΓm.2.le]
    have hP := pairX (n := n) hp hα G (measurableSet_goodE _ _ _ _ _ _)
      (fun O hO X => goodE_inv _ _ _ _ _ _ hO X) (fun X hX => hX.1) hb (fun X hX => hX.2.2) u u' hu hu' hθ hcos hδ
    have hsin : sin θ = √(1 - Γ ^ 2) := sin_arccos Γ
    have h1Γ : 0 < 1 - Γ ^ 2 := by linarith
    have hc2 : 0 < cos (2 * δ) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hδ.1, pi_pos], by linarith [hδ.2, pi_pos]⟩
    have hpow : (sin θ * cos (2 * δ)) ^ (-((p : ℝ) - 2)) ≤
        (1 - Γ ^ 2) ^ (-(p : ℝ) / 2) * cos (2 * δ) ^ (-((p : ℝ) - 2)) := by
      rw [Real.mul_rpow (by rw [hsin]; positivity) hc2.le, hsin, Real.sqrt_eq_rpow, ← Real.rpow_mul h1Γ.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine Real.rpow_le_rpow_of_exponent_ge h1Γ (by nlinarith [sq_nonneg Γ]) ?_
      linarith
    have hmain : (Xlaw n p).real {X | X ∈ G ∧ quadF (Wprime α X) u ≤ s ∧ quadF (Wprime α X) u' ≤ s} ≤
        Kpair p δ * b ^ 2 * (1 - Γ ^ 2) ^ (-(p : ℝ) / 2) := by
      refine hP.trans ?_
      have hk := kappaP_le_pi p
      have hk0 : 0 ≤ kappaP p := by
        unfold kappaP
        exact intervalIntegral.integral_nonneg pi_pos.le fun φ hφ =>
          pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _
      have hY : 0 ≤ (1 - Γ ^ 2) ^ (-(p : ℝ) / 2) := by positivity
      have hC : 0 ≤ cos (2 * δ) ^ (-((p : ℝ) - 2)) := by positivity
      calc kappaP p / δ * (sin θ * cos (2 * δ)) ^ (-((p : ℝ) - 2)) * b ^ 2
          ≤ π / δ * ((1 - Γ ^ 2) ^ (-(p : ℝ) / 2) * cos (2 * δ) ^ (-((p : ℝ) - 2))) * b ^ 2 := by
            have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
            refine mul_le_mul_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_right hk hδ.1.le) hpow
              (Real.rpow_nonneg (by positivity) _) (div_nonneg pi_pos.le hδ.1.le)) (sq_nonneg b)
        _ = (π / δ * cos (2 * δ) ^ (-((p : ℝ) - 2))) * b ^ 2 * (1 - Γ ^ 2) ^ (-(p : ℝ) / 2) := by ring
        _ ≤ Kpair p δ * b ^ 2 * (1 - Γ ^ 2) ^ (-(p : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg b)) hY
    rw [mul_min_of_nonneg _ _ hKb]
    exact le_min hmain hM'
  · exact hM'

end Good

end GaussianComparison.Limit

/-! ### The finite second-moment bound -/

namespace GaussianComparison.Limit

section Finite

variable {α γ : ℝ} {n p M : ℕ → ℕ} {code : ∀ j, Fin (M j) → Mat (p j) 1}

lemma phiR_le_iff (h : FixedCodes α γ n p M code) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (ω : Noise (n j) (p j) 1 → ℝ)
    (i : Fin (M j)) :
    PhiR (shell (n j) one1) (fun (_ : Mat (n j) 1) (_ : Mat (p j) 1) => (0 : ℝ)) (code j i) (Xc ω * code j i) ≤
        √((n j : ℝ) * (α * p j * s)) ↔
      quadF (Wprime α (Xc ω)) ((√(p j : ℝ))⁻¹ • code j i) ≤ s := by
  obtain ⟨hn, hp⟩ := h.sizes.pos j
  have hα0 : 0 < α := by linarith [h.hα]
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp
  rw [PhiR_shell_one1 hn, sqn_mul_eq_quadF hα0.ne' hp, Real.sqrt_le_sqrt_iff (by positivity)]
  constructor
  · intro hle
    have := le_of_mul_le_mul_left hle hn0
    exact le_of_mul_le_mul_left this (by positivity)
  · intro hle; gcongr

/-- The finite second-moment bound on the good event. -/
lemma finite_EV (h : FixedCodes α γ n p M code) (j : ℕ) (hp3 : 3 ≤ p j) {lam s δ a b : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (hδ : δ ∈ Ioo 0 (π / 8)) (ha : 0 < a) (hb : 0 ≤ b) (hbM : 1 ≤ b * M j)
    (hPG : 0 < (Xlaw (n j) (p j)).real (goodE α lam s (s + 4 * (lam / α) * δ) a b)) :
    ∫ ω, V1 (shell (n j) one1) (range (code j)) 0 ω ∂gam (n j) (p j) 1 ≤
      √((n j : ℝ) * (α * p j * s)) + √(2 * n j * log (1 / (M j * a *
        (Xlaw (n j) (p j)).real (goodE α lam s (s + 4 * (lam / α) * δ) a b)) +
        Kpair (p j) δ * b ^ 2 * (∑ i, ∑ i' ∈ univ.erase i, sigW (p j) (M j) (ovl (code j) i i')) /
          (M j * a * (Xlaw (n j) (p j)).real (goodE α lam s (s + 4 * (lam / α) * δ) a b)) ^ 2)) := by
  obtain ⟨hn, hp⟩ := h.sizes.pos j
  have hα0 : 0 < α := by linarith [h.hα]
  set G := goodE (n := n j) (p := p j) α lam s (s + 4 * (lam / α) * δ) a b
  set PG := (Xlaw (n j) (p j)).real G
  have hGm : MeasurableSet G := measurableSet_goodE _ _ _ _ _ _
  set x := √((n j : ℝ) * (α * p j * s)) with hx
  have hset : MeasurableSet G := hGm
  set Ev : Fin (M j) → Set (Matrix (Fin (n j)) (Fin (p j)) ℝ) := fun i =>
    {X | X ∈ G ∧ quadF (Wprime α X) ((√(p j : ℝ))⁻¹ • code j i) ≤ s}
  have hEvm : ∀ i, MeasurableSet (Ev i) := fun i => hGm.inter (measurableSet_le
    ((continuous_quadF_joint α).comp (continuous_id.prodMk
      (continuous_const (y := (√(p j : ℝ))⁻¹ • code j i)))).measurable measurable_const)
  have hss : s ≤ s + 4 * (lam / α) * δ := by
    have := hδ.1; have : 0 ≤ lam / α := div_nonneg hlam hα0.le
    nlinarith
  -- the first moment
  have hNn : NnE (shell (n j) one1) (code j) (fun _ _ => 0) (fun _ => G) x =
      ∑ i, (Xlaw (n j) (p j)).real (Ev i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← gam_real_Xc (k := 1) (hEvm i)]
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Ev, hx, phiR_le_iff h j hs]
    tauto
  have hNlow : (M j : ℝ) * a * PG ≤ NnE (shell (n j) one1) (code j) (fun _ _ => 0) (fun _ => G) x := by
    rw [hNn]
    calc (M j : ℝ) * a * PG = ∑ _i : Fin (M j), a * PG := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => (single_bounds hp hss ha.le hb (h.shell j i)).1
  have hMpos : (0 : ℝ) < M j := Nat.cast_pos.2 (h.hM j)
  have hN0 : 0 < (M j : ℝ) * a * PG := by positivity
  -- the second moment
  set S := ∑ i, ∑ i' ∈ univ.erase i, sigW (p j) (M j) (ovl (code j) i i')
  have hSn : SnE (shell (n j) one1) (code j) (fun _ _ => 0) (fun _ => G) x ≤
      NnE (shell (n j) one1) (code j) (fun _ _ => 0) (fun _ => G) x + Kpair (p j) δ * b ^ 2 * S := by
    rw [hNn]
    unfold SnE
    rw [show Kpair (p j) δ * b ^ 2 * S = ∑ i, ∑ i' ∈ univ.erase i,
        Kpair (p j) δ * b ^ 2 * sigW (p j) (M j) (ovl (code j) i i') by
      simp only [S, Finset.mul_sum], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hpair : ∀ i', (gam (n j) (p j) 1).real {ω |
        PhiR (shell (n j) one1) (fun _ _ => 0) (code j i) (Xc ω * code j i) ≤ x ∧ Xc ω ∈ G ∧
        PhiR (shell (n j) one1) (fun _ _ => 0) (code j i') (Xc ω * code j i') ≤ x ∧ Xc ω ∈ G} =
        (Xlaw (n j) (p j)).real {X | X ∈ G ∧ quadF (Wprime α X) ((√(p j : ℝ))⁻¹ • code j i) ≤ s ∧
          quadF (Wprime α X) ((√(p j : ℝ))⁻¹ • code j i') ≤ s} := by
      intro i'
      have hm : MeasurableSet {X : Matrix (Fin (n j)) (Fin (p j)) ℝ | X ∈ G ∧
          quadF (Wprime α X) ((√(p j : ℝ))⁻¹ • code j i) ≤ s ∧
          quadF (Wprime α X) ((√(p j : ℝ))⁻¹ • code j i') ≤ s} :=
        hGm.inter ((measurableSet_le ((continuous_quadF_joint α).comp (continuous_id.prodMk
          continuous_const)).measurable measurable_const).inter (measurableSet_le
          ((continuous_quadF_joint α).comp (continuous_id.prodMk continuous_const)).measurable measurable_const))
      rw [← gam_real_Xc (k := 1) hm]
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, hx, phiR_le_iff h j hs]
      tauto
    refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i' _ => ?_)
    · rw [hpair i]; congr 1; ext X; simp only [Ev, Set.mem_ofPred_eq]; tauto
    · rw [hpair i']
      exact pair_bound hp3 hα0 hlam ha.le hb hbM hδ (h.shell j i) (h.shell j i')
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => by
    unfold sigW; split_ifs
    · exact le_min (by positivity) (Nat.cast_nonneg _)
    · exact Nat.cast_nonneg _
  have hK0 : 0 ≤ Kpair (p j) δ := zero_le_one.trans (le_max_left _ _)
  set N := NnE (shell (n j) one1) (code j) (fun _ _ => 0) (fun _ => G) x with hNd
  have hNpos : 0 < N := hN0.trans_le hNlow
  have hratio : SnE (shell (n j) one1) (code j) (fun _ _ => 0) (fun _ => G) x / N ^ 2 ≤
      1 / ((M j : ℝ) * a * PG) + Kpair (p j) δ * b ^ 2 * S / ((M j : ℝ) * a * PG) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine hSn.trans ?_
    have h1 : N ≤ 1 / ((M j : ℝ) * a * PG) * N ^ 2 := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hN0]; nlinarith
    have h2 : Kpair (p j) δ * b ^ 2 * S ≤ Kpair (p j) δ * b ^ 2 * S / ((M j : ℝ) * a * PG) ^ 2 * N ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : ((M j : ℝ) * a * PG) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hN0.le hNlow 2
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have hmain := cor_restricted_finite (fixedCodes_setting h j) (fun _ => G) (fun _ => hGm) x hNpos
  refine hmain.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  rw [trace_one1, mul_one, mul_one]
  have hSpos : 0 < SnE (shell (n j) one1) (code j) (fun _ _ => 0) (fun _ => G) x / N ^ 2 := by
    refine div_pos ?_ (by positivity)
    refine lt_of_lt_of_le hNpos ?_
    rw [hNd]; unfold SnE NnE
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i' => (gam (n j) (p j) 1).real {ω |
      PhiR (shell (n j) one1) (fun _ _ => 0) (code j i) (Xc ω * code j i) ≤ x ∧ Xc ω ∈ G ∧
      PhiR (shell (n j) one1) (fun _ _ => 0) (code j i') (Xc ω * code j i') ≤ x ∧ Xc ω ∈ G})
      (fun _ _ => measureReal_nonneg) (Finset.mem_univ i))
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]; tauto
  have hn0 : (0 : ℝ) ≤ 2 * n j := by positivity
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hSpos hratio) hn0

/-- The good event has probability tending to one. -/
lemma probTo1_goodE {n p : ℕ → ℕ} (hα : 1 < α) (hs : Sizes α n p) {s ε s' : ℝ} (hε : 0 < ε)
    (hlo : wm α < s - 2 * ε) (hss' : s ≤ s') (hs'1 : s' ≤ 1) :
    Tendsto (fun j => (Xlaw (n j) (p j)).real (goodE α (α * (wp α + 1)) s s'
      (exp (-(p j) * (Iq α (s - ε) + ε))) (exp (-(p j) * (Iq α s' - ε))))) atTop (𝓝 1) := by
  have hwp := one_lt_wp hα
  have E1 := edge_up hα hs (δ := 1) one_pos
  have hr2 : s - ε ∈ Ioo (wm α) (wp α) := ⟨by linarith, by linarith⟩
  have E2 := probTo0_compl (fun j => measurableSet_qge α _ measurableSet_Icc) (qradial_b hα hs hr2 hε)
  have hr3 : s' ∈ Ioo (wm α) (wp α) := ⟨by linarith, by linarith⟩
  have E3 := probTo0_compl (fun j => measurableSet_qle α _ measurableSet_Iic) (qradial_a_low hα hs hr3 hs'1 hε)
  have hB := probTo0_union (probTo0_union E1 E2) E3
  have hGc : ProbTo0 (fun j => Xlaw (n j) (p j)) fun j => (goodE α (α * (wp α + 1)) s s'
      (exp (-(p j) * (Iq α (s - ε) + ε))) (exp (-(p j) * (Iq α s' - ε))))ᶜ := by
    refine probTo0_of_subset (Eventually.of_forall fun j => ?_) hB
    intro X hX
    by_contra hn
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    refine hX ⟨fun v => sqn_le_of_cntX h1 v, le_trans h2 ?_, h3⟩
    have := isProbabilityMeasure_unitUnif (p j)
    exact measureReal_mono (fun u hu => by
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Iic] at hu ⊢; linarith [hu.2]) (measure_ne_top _ _)
  have : ∀ j, (Xlaw (n j) (p j)).real (goodE α (α * (wp α + 1)) s s'
      (exp (-(p j) * (Iq α (s - ε) + ε))) (exp (-(p j) * (Iq α s' - ε)))) =
      1 - (Xlaw (n j) (p j)).real (goodE α (α * (wp α + 1)) s s'
      (exp (-(p j) * (Iq α (s - ε) + ε))) (exp (-(p j) * (Iq α s' - ε))))ᶜ := fun j => by
    rw [measureReal_compl (measurableSet_goodE _ _ _ _ _ _), probReal_univ]; ring
  simp_rw [this]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hGc

/-- `Σ_i Σ_{i' ≠ i} min{(1 − Γ²)^{−p/2}, M} ≤ M² e^{pε}` when `Σ_p ≤ ε` (or `M ≤ 1`). -/
lemma sum_sigW_le {p M : ℕ} (code : Fin M → Mat p 1) (hp : 0 < p) {ε : ℝ}
    (h : M ≤ 1 ∨ SigmaP code ≤ ε) :
    ∑ i, ∑ i' ∈ univ.erase i, sigW p M (ovl code i i') ≤ (M : ℝ) ^ 2 * exp (p * ε) := by
  set S := ∑ i, ∑ i' ∈ univ.erase i, sigW p M (ovl code i i')
  rcases h with h | h
  · have : S = 0 := Finset.sum_eq_zero fun i _ => by
      have hc : (univ.erase i).card = 0 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
      rw [Finset.card_eq_zero.1 hc, Finset.sum_empty]
    rw [this]; positivity
  · by_cases hS : S ≤ 0
    · exact hS.trans (by positivity)
    push Not at hS
    have hM : (0 : ℝ) < M := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; simp [S] at hS
      · exact Nat.cast_pos.2 h0
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
    unfold SigmaP at h
    rw [div_le_iff₀ hp0] at h
    have h2 := (Real.log_le_iff_le_exp (by positivity)).1 h
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at h2
    calc S ≤ exp (ε * p) * (M : ℝ) ^ 2 := h2
      _ = _ := by rw [mul_comm, mul_comm ε]

lemma sqrt_mul_div_self {n y : ℝ} (hn : 0 < n) (hy : 0 ≤ y) : √(n * y) / n = √(y / n) := by
  rw [show y / n = (n * y) / n ^ 2 by field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hn.le]

/-- The algebra of the logarithm in `finite_EV`. -/
lemma Q_bound {M a PG K b S X C₁ Z : ℝ} (hMa : 1 ≤ M * a * PG) (hPG : 1 / 2 ≤ PG) (ha : 0 < a) (hM : 0 < M)
    (hS : S ≤ M ^ 2 * X) (hK0 : 0 ≤ K) (hX : 0 ≤ X) (hkey : K * b ^ 2 * X ≤ C₁ * Z * a ^ 2) (hZ : 1 ≤ Z)
    (hC : 0 ≤ C₁) :
    1 / (M * a * PG) + K * b ^ 2 * S / (M * a * PG) ^ 2 ≤ (1 + 4 * C₁) * Z := by
  have hPG0 : 0 < PG := by linarith
  have hN : 0 < M * a * PG := by positivity
  have h1 : 1 / (M * a * PG) ≤ 1 := by rw [div_le_one hN]; exact hMa
  have h2 : K * b ^ 2 * S / (M * a * PG) ^ 2 ≤ 4 * C₁ * Z := by
    rw [div_le_iff₀ (by positivity)]
    calc K * b ^ 2 * S ≤ K * b ^ 2 * (M ^ 2 * X) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = M ^ 2 * (K * b ^ 2 * X) := by ring
      _ ≤ M ^ 2 * (C₁ * Z * a ^ 2) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = C₁ * Z * (M * a) ^ 2 * 1 := by ring
      _ ≤ C₁ * Z * (M * a) ^ 2 * (4 * PG ^ 2) := by
          refine mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = 4 * C₁ * Z * (M * a * PG) ^ 2 := by ring
  nlinarith

lemma Kpair_le (p : ℕ) {δ : ℝ} (hδ : δ ∈ Ioo 0 (π / 8)) :
    Kpair p δ ≤ max 1 (π / δ) * exp (p * -log (cos (2 * δ))) := by
  have hc : 0 < cos (2 * δ) := cos_pos_of_mem_Ioo ⟨by linarith [hδ.1, pi_pos], by linarith [hδ.2, pi_pos]⟩
  have hc1 : cos (2 * δ) ≤ 1 := cos_le_one _
  have hL : 0 ≤ -log (cos (2 * δ)) := neg_nonneg.2 (Real.log_nonpos hc.le hc1)
  have hE : 1 ≤ exp (p * -log (cos (2 * δ))) := Real.one_le_exp (by positivity)
  have hC1 : 1 ≤ max 1 (π / δ) := le_max_left _ _
  have hp2 : cos (2 * δ) ^ (-((p : ℝ) - 2)) ≤ exp (p * -log (cos (2 * δ))) := by
    rw [Real.rpow_def_of_pos hc]
    refine exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    nlinarith
  refine max_le (by nlinarith) ?_
  exact mul_le_mul (le_max_right _ _) hp2 (by positivity) (by positivity)

set_option maxHeartbeats 2000000 in
/-- **The mean upper bound** of `thm:spread`: `limsup E V₁/n ≤ √s_q` when `limsup Σ_p ≤ 0`. -/
theorem spread_mean_upper (h : FixedCodes α γ n p M code) (hSig : SigmaLimsupNonpos (p := p) code) {y : ℝ}
    (hy : √(sq α γ) < y) :
    ∀ᶠ j in atTop, (∫ ω, V1 (shell (n j) one1) (range (code j)) 0 ω ∂gam (n j) (p j) 1) / n j ≤ y := by
  have hα := h.hα
  have hγ := h.hγ
  have hs := h.sizes
  have hα0 : 0 < α := by linarith
  obtain ⟨hsI, -, -⟩ := sq_spec hα hγ
  have hwm0 := wm_pos hα
  have hwp := one_lt_wp hα
  have hsq0 : 0 ≤ sq α γ := le_trans hwm0.le hsI.1.le
  have hy0 : 0 < y := lt_of_le_of_lt (Real.sqrt_nonneg _) hy
  have hsy : sq α γ < y ^ 2 := by
    have := Real.sq_sqrt hsq0; nlinarith [Real.sqrt_nonneg (sq α γ)]
  -- the level `s`
  set s := (sq α γ + min (y ^ 2) 1) / 2
  have hmin : sq α γ < min (y ^ 2) 1 := lt_min hsy hsI.2
  have hs1 : sq α γ < s := by simp only [s]; linarith
  have hs2 : s < min (y ^ 2) 1 := by simp only [s]; linarith
  have hs_1 : s < 1 := lt_of_lt_of_le hs2 (min_le_right _ _)
  have hs_y : s < y ^ 2 := lt_of_lt_of_le hs2 (min_le_left _ _)
  have hs_wm : wm α < s := by linarith [hsI.1]
  have hs0 : 0 < s := by linarith
  have hIs : Iq α s < γ := Iq_lt_of_gt_sq hα hγ hs_1 hs1
  have hsqs : √s < y := by
    rw [show y = √(y ^ 2) by rw [Real.sqrt_sq hy0.le]]; exact Real.sqrt_lt_sqrt hs0.le hs_y
  set η := y - √s
  have hη : 0 < η := by simp only [η]; linarith
  set c₀ := min (α * η ^ 2 / 32) (γ - Iq α s)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by linarith)
  have hc₀1 : c₀ ≤ α * η ^ 2 / 32 := min_le_left _ _
  have hc₀2 : c₀ ≤ γ - Iq α s := min_le_right _ _
  -- continuity of `I_q` at `s`
  obtain ⟨ρ, hρ, hρI⟩ : ∃ ρ > 0, ∀ t, |t - s| < ρ → |Iq α t - Iq α s| < c₀ / 8 := by
    have hca := (continuousOn_Iq hα).continuousAt (isOpen_Ioo.mem_nhds ⟨hs_wm, hs_1⟩)
    obtain ⟨ρ, hρ, hh⟩ := Metric.continuousAt_iff.1 hca (c₀ / 8) (by positivity)
    exact ⟨ρ, hρ, fun t ht => by simpa [Real.dist_eq] using hh (by rwa [Real.dist_eq])⟩
  -- continuity of `−log cos 2δ` at `0`
  obtain ⟨ρ', hρ', hρL⟩ : ∃ ρ' > 0, ∀ δ, |δ| < ρ' → -log (cos (2 * δ)) < c₀ / 4 := by
    have hca : ContinuousAt (fun δ : ℝ => -log (cos (2 * δ))) 0 := by
      refine (ContinuousAt.log ?_ (by simp)).neg
      exact (continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
    obtain ⟨ρ', hρ', hh⟩ := Metric.continuousAt_iff.1 hca (c₀ / 4) (by positivity)
    refine ⟨ρ', hρ', fun δ hδ => ?_⟩
    have := hh (x := δ) (by rwa [Real.dist_eq, sub_zero])
    rw [Real.dist_eq] at this
    simp only [mul_zero, cos_zero, log_one, neg_zero, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  -- the parameters
  set lam := α * (wp α + 1)
  have hlam0 : 0 ≤ lam := by positivity
  have hlamα : lam / α = wp α + 1 := by simp only [lam]; field_simp
  have hw1 : 0 < wp α + 1 := by linarith
  set δ := min (min (ρ / (8 * (wp α + 1))) ((1 - s) / (8 * (wp α + 1)))) (min (ρ' / 2) (π / 16))
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (div_pos (by linarith) (by positivity)))
    (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ ρ / (8 * (wp α + 1)) := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (1 - s) / (8 * (wp α + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ ρ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ π / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hδI : δ ∈ Ioo 0 (π / 8) := ⟨hδ0, by linarith [pi_pos]⟩
  set s' := s + 4 * (lam / α) * δ
  have hs'eq : s' = s + 4 * (wp α + 1) * δ := by simp only [s', hlamα]
  have hd1 : 4 * (wp α + 1) * δ ≤ ρ / 2 := by
    have := mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 4 * (wp α + 1))
    rw [show 4 * (wp α + 1) * (ρ / (8 * (wp α + 1))) = ρ / 2 by field_simp; ring] at this; exact this
  have hd2 : 4 * (wp α + 1) * δ ≤ (1 - s) / 2 := by
    have := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 4 * (wp α + 1))
    rw [show 4 * (wp α + 1) * ((1 - s) / (8 * (wp α + 1))) = (1 - s) / 2 by field_simp; ring] at this
    exact this
  have hss' : s ≤ s' := by rw [hs'eq]; nlinarith
  have hs'1 : s' ≤ 1 := by rw [hs'eq]; linarith
  have hIs' : |Iq α s' - Iq α s| < c₀ / 8 := hρI s' (by
    rw [hs'eq, abs_of_nonneg (by nlinarith)]; linarith)
  have hL : -log (cos (2 * δ)) < c₀ / 4 := hρL δ (by rw [abs_of_pos hδ0]; linarith)
  set ε := min (min (c₀ / 20) (ρ / 2)) ((s - wm α) / 4)
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hε1 : ε ≤ c₀ / 20 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ (s - wm α) / 4 := min_le_right _ _
  have hlo : wm α < s - 2 * ε := by linarith
  have hIsε : |Iq α (s - ε) - Iq α s| < c₀ / 8 := hρI (s - ε) (by
    rw [show s - ε - s = -ε by ring, abs_neg, abs_of_pos hε0]; linarith)
  set C₁ := max 1 (π / δ)
  have hC₁ : 0 ≤ C₁ := le_trans zero_le_one (le_max_left _ _)
  set a : ℕ → ℝ := fun j => exp (-(p j) * (Iq α (s - ε) + ε))
  set b : ℕ → ℝ := fun j => exp (-(p j) * (Iq α s' - ε))
  set PG : ℕ → ℝ := fun j => (Xlaw (n j) (p j)).real (goodE α lam s s' (a j) (b j))
  -- the eventual facts
  have hPG := probTo1_goodE (n := n) (p := p) hα hs hε0 hlo hss' hs'1
  have F2 : ∀ᶠ j in atTop, 1 / 2 ≤ PG j := hPG.eventually (le_mem_nhds (by norm_num))
  have F1 : ∀ᶠ j in atTop, 3 ≤ p j := hs.tend.eventually_ge_atTop 3
  have hpR : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.tend
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_n_atTop hα0 hs
  have Fm : ∀ᶠ j in atTop, exp ((p j : ℝ) * (γ - ε)) ≤ M j := by
    have : ∀ᶠ j in atTop, γ - ε < log (M j) / p j := h.rate.eventually (lt_mem_nhds (by linarith))
    filter_upwards [this] with j hj
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 (hs.pos j).2
    have hM0 : (0 : ℝ) < M j := Nat.cast_pos.2 (h.hM j)
    rw [lt_div_iff₀ hp0] at hj
    calc exp ((p j : ℝ) * (γ - ε)) ≤ exp (log (M j)) := exp_le_exp.2 (by linarith)
      _ = M j := Real.exp_log hM0
  have hIs'le : Iq α s' ≤ Iq α s := Iq_anti_low hα hs_wm hss' hs'1
  have F3 : ∀ᶠ j in atTop, 1 ≤ b j * M j := by
    filter_upwards [Fm] with j hj
    calc (1 : ℝ) ≤ exp ((p j : ℝ) * (γ - Iq α s')) := Real.one_le_exp (by
          have : (0 : ℝ) ≤ p j := Nat.cast_nonneg _; nlinarith)
      _ = b j * exp ((p j : ℝ) * (γ - ε)) := by simp only [b]; rw [← Real.exp_add]; ring_nf
      _ ≤ b j * M j := mul_le_mul_of_nonneg_left hj (exp_pos _).le
  have Fp1 : ∀ᶠ j in atTop, 2 / c₀ ≤ (p j : ℝ) := hpR.eventually_ge_atTop _
  have F4 : ∀ᶠ j in atTop, 1 ≤ M j * a j * PG j := by
    filter_upwards [Fm, F2, Fp1] with j hj hj2 hj3
    have hp0 : (0 : ℝ) ≤ p j := Nat.cast_nonneg _
    have hgap : c₀ / 2 ≤ γ - ε - (Iq α (s - ε) + ε) := by
      have := (abs_lt.1 hIsε).2; linarith
    have hMa : exp ((p j : ℝ) * (c₀ / 2)) ≤ M j * a j := by
      calc exp ((p j : ℝ) * (c₀ / 2)) ≤ exp ((p j : ℝ) * (γ - ε) + -(p j) * (Iq α (s - ε) + ε)) :=
            exp_le_exp.2 (by nlinarith)
        _ = exp ((p j : ℝ) * (γ - ε)) * a j := by rw [Real.exp_add]
        _ ≤ M j * a j := mul_le_mul_of_nonneg_right hj (exp_pos _).le
    have h2 : 2 ≤ exp ((p j : ℝ) * (c₀ / 2)) := by
      have := Real.add_one_le_exp ((p j : ℝ) * (c₀ / 2))
      have : 1 ≤ (p j : ℝ) * (c₀ / 2) := by
        rw [div_le_iff₀ hc₀] at hj3; nlinarith
      linarith
    nlinarith
  have F5 : ∀ᶠ j in atTop, ∑ i, ∑ i' ∈ univ.erase i, sigW (p j) (M j) (ovl (code j) i i') ≤
      (M j : ℝ) ^ 2 * exp (p j * (c₀ / 20)) := by
    filter_upwards [hSig (c₀ / 20) (by positivity)] with j hj
    exact sum_sigW_le (code j) (hs.pos j).2 hj
  have F6 : ∀ᶠ j in atTop, √(α * p j * s / n j) ≤ √s + η / 4 := by
    have hlim : Tendsto (fun j => √(α * p j / n j * s)) atTop (𝓝 (√(1 * s))) :=
      ((scale_tendsto hα0 hs).mul_const s).sqrt
    rw [one_mul] at hlim
    filter_upwards [hlim.eventually (ge_mem_nhds (show √s < √s + η / 4 by linarith))] with j hj
    rw [show α * p j * s / n j = α * p j / n j * s by ring]; exact hj
  have F7 : ∀ᶠ j in atTop, (p j : ℝ) / n j ≤ 2 / α := by
    have : Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 (1 / α)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).div hs.ratio hα0.ne'
      refine this.congr fun j => ?_
      have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 (hs.pos j).2
      have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
      simp only [Pi.div_apply]
      field_simp
    exact this.eventually (ge_mem_nhds (by rw [div_lt_div_iff_of_pos_right hα0]; norm_num))
  have F8 : ∀ᶠ j in atTop, 2 * log (1 + 4 * C₁) / n j ≤ η ^ 2 / 8 := by
    have : Tendsto (fun j => 2 * log (1 + 4 * C₁) / (n j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnR
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [F1, F2, F3, F4, F5, F6, F7, F8] with j h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨hn, hp⟩ := hs.pos j
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hp
  have hPGpos : 0 < PG j := by linarith
  have ha0 : 0 < a j := exp_pos _
  have hb0 : 0 ≤ b j := (exp_pos _).le
  have hfin := finite_EV h j h1 hlam0 hs0.le hδI ha0 hb0 h3 hPGpos
  -- the bound on the logarithm
  set S := ∑ i, ∑ i' ∈ univ.erase i, sigW (p j) (M j) (ovl (code j) i i')
  set Z := exp ((p j : ℝ) * c₀)
  have hZ : 1 ≤ Z := Real.one_le_exp (by positivity)
  have hkey : Kpair (p j) δ * b j ^ 2 * exp (p j * (c₀ / 20)) ≤ C₁ * Z * a j ^ 2 := by
    have hK := Kpair_le (p j) hδI
    have hexp : exp ((p j : ℝ) * -log (cos (2 * δ))) * b j ^ 2 * exp (p j * (c₀ / 20)) ≤ Z * a j ^ 2 := by
      simp only [Z, a, b]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine exp_le_exp.2 ?_
      have e1 := (abs_lt.1 hIsε).2
      have e2 := (abs_lt.1 hIs').1
      push_cast
      nlinarith
    calc Kpair (p j) δ * b j ^ 2 * exp (p j * (c₀ / 20))
        ≤ C₁ * exp ((p j : ℝ) * -log (cos (2 * δ))) * b j ^ 2 * exp (p j * (c₀ / 20)) := by gcongr
      _ = C₁ * (exp ((p j : ℝ) * -log (cos (2 * δ))) * b j ^ 2 * exp (p j * (c₀ / 20))) := by ring
      _ ≤ C₁ * (Z * a j ^ 2) := mul_le_mul_of_nonneg_left hexp hC₁
      _ = C₁ * Z * a j ^ 2 := by ring
  have hQ := Q_bound h4 h2 ha0 (Nat.cast_pos.2 (h.hM j)) h5 (zero_le_one.trans (le_max_left _ _))
    (exp_pos _).le hkey hZ hC₁
  have hQpos : 0 < 1 / (M j * a j * PG j) + Kpair (p j) δ * b j ^ 2 * S / (M j * a j * PG j) ^ 2 := by
    have : 0 < M j * a j * PG j := by linarith
    have hK0 : 0 ≤ Kpair (p j) δ := zero_le_one.trans (le_max_left _ _)
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => by
      unfold sigW; split_ifs
      · exact le_min (by positivity) (Nat.cast_nonneg _)
      · exact Nat.cast_nonneg _
    positivity
  have hlog : log (1 / (M j * a j * PG j) + Kpair (p j) δ * b j ^ 2 * S / (M j * a j * PG j) ^ 2) ≤
      log (1 + 4 * C₁) + p j * c₀ := by
    refine (Real.log_le_log hQpos hQ).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]
  -- the final inequality
  rw [div_le_iff₀ hn0]
  refine hfin.trans ?_
  have hA : √((n j : ℝ) * (α * p j * s)) ≤ (√s + η / 4) * n j := by
    rw [← div_le_iff₀ hn0, sqrt_mul_div_self hn0 (by positivity)]; exact h6
  set Lg := log (1 / (M j * a j * PG j) + Kpair (p j) δ * b j ^ 2 * S / (M j * a j * PG j) ^ 2)
  have hB : √(2 * n j * Lg) ≤ η / 2 * n j := by
    rw [← div_le_iff₀ hn0]
    by_cases hLg : Lg ≤ 0
    · have : 2 * (n j : ℝ) * Lg ≤ 0 := by nlinarith
      rw [Real.sqrt_eq_zero'.2 this, zero_div]; positivity
    push Not at hLg
    rw [show 2 * (n j : ℝ) * Lg = n j * (2 * Lg) by ring, sqrt_mul_div_self hn0 (by positivity)]
    rw [show η / 2 = √((η / 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    have hpn : 2 * (p j * c₀) / n j ≤ η ^ 2 / 8 := by
      rw [show 2 * (p j * c₀) / n j = 2 * c₀ * (p j / n j) by ring]
      calc 2 * c₀ * ((p j : ℝ) / n j) ≤ 2 * c₀ * (2 / α) := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ ≤ 2 * (α * η ^ 2 / 32) * (2 / α) := by gcongr
        _ = η ^ 2 / 8 := by field_simp; ring
    calc 2 * Lg / n j ≤ 2 * (log (1 + 4 * C₁) + p j * c₀) / n j := by gcongr
      _ = 2 * log (1 + 4 * C₁) / n j + 2 * (p j * c₀) / n j := by ring
      _ ≤ η ^ 2 / 8 + η ^ 2 / 8 := add_le_add h8 hpn
      _ = (η / 2) ^ 2 := by ring
  have : (√s + η / 4) * n j + η / 2 * n j ≤ y * n j := by
    have : √s + η / 4 + η / 2 ≤ y := by simp only [η]; linarith
    nlinarith
  linarith

/-- **`thm:spread`** (spread codes, every rate), deterministic part: if `limsup_p Σ_p ≤ 0`, then `V₁/n → √s_q` in
probability and in `L¹`. -/
theorem thm_spread (h : FixedCodes α γ n p M code) (hSig : SigmaLimsupNonpos (p := p) code) :
    ConvProb (fun j => gam (n j) (p j) 1)
        (fun j ω => V1 (shell (n j) one1) (range (code j)) 0 ω / n j) (√(sq α γ)) ∧
      ConvL1 (fun j => gam (n j) (p j) 1)
        (fun j ω => V1 (shell (n j) one1) (range (code j)) 0 ω / n j) (√(sq α γ)) := by
  have hs := h.sizes
  have hα0 : 0 < α := by linarith [h.hα]
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_n_atTop hα0 hs
  set Y : ∀ j, (Noise (n j) (p j) 1 → ℝ) → ℝ := fun j ω => V1 (shell (n j) one1) (range (code j)) 0 ω / n j
  -- the upper tail, by concentration
  have hup : ∀ x > √(sq α γ), ProbTo0 (fun j => gam (n j) (p j) 1) fun j => {ω | x < Y j ω} := by
    intro x hx
    set y := (√(sq α γ) + x) / 2
    have hmean := spread_mean_upper h hSig (y := y) (by simp only [y]; linarith)
    have hd : 0 < x - y := by simp only [y]; linarith
    have hlim : Tendsto (fun j => exp (-((n j : ℝ) * ((x - y) ^ 2 / 2)))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact hnR.atTop_mul_const (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun j => measureReal_nonneg) ?_ hlim
    filter_upwards [hmean] with j hj
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    have hconc := ((thm_secmom (fixedCodes_setting h j)).1 ((x - y) * n j) (by positivity)).1
    have hc : trace (one1 : Matrix (Fin 1) (Fin 1) ℝ) * trace one1 = 1 := by simp [one1, Matrix.trace]
    simp only [hc, one_mul] at hconc
    rw [div_le_iff₀ hn0] at hj
    have hsub : {ω | x < Y j ω} ⊆ {ω | (x - y) * n j ≤ V1 (shell (n j) one1) (range (code j)) 0 ω -
        ∫ ω, V1 (shell (n j) one1) (range (code j)) 0 ω ∂gam (n j) (p j) 1} := by
      intro ω hω
      simp only [Y, Set.mem_ofPred_eq, lt_div_iff₀ hn0] at hω ⊢
      nlinarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hconc.trans_eq ?_)
    congr 1; field_simp
  -- the lower tail
  have hlow := (prop_allcodes_a h).1
  have hP : ConvProb (fun j => gam (n j) (p j) 1) Y (√(sq α γ)) := by
    refine convProb_of_tails (fun x hx => ?_) hup
    have h1 := hlow (√(sq α γ) - x) (sub_pos.2 hx)
    have heq : ∀ j, {ω | Y j ω ≤ x} =
        {ω | V1 (shell (n j) one1) (range (code j)) 0 ω ≤ (√(sq α γ) - (√(sq α γ) - x)) * n j} := by
      intro j; ext ω
      have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
      simp only [Y, Set.mem_ofPred_eq, sub_sub_cancel, div_le_iff₀ hn0]
    unfold ProbTo0; simp_rw [heq]; exact h1
  refine ⟨hP, ?_⟩
  -- `L¹`: dominated by `|XR₀|/√n`
  set i0 : ∀ j, Fin (M j) := fun j => ⟨0, h.hM j⟩
  set U : ∀ j, (Noise (n j) (p j) 1 → ℝ) → ℝ := fun j ω => √(sqn (Xc ω * code j (i0 j)) / n j)
  have hsq : ∀ j, Integrable (fun ω => sqn (Xc ω * code j (i0 j))) (gam (n j) (p j) 1) ∧
      ∫ ω, sqn (Xc ω * code j (i0 j)) ∂(gam (n j) (p j) 1) = n j :=
    fun j => sqn_Xc_code (hs.pos j).2 (h.shell j (i0 j))
  have hU2eq : ∀ j ω, U j ω ^ 2 = sqn (Xc ω * code j (i0 j)) / n j := fun j ω =>
    Real.sq_sqrt (div_nonneg (frob_self_nonneg _) (Nat.cast_nonneg _))
  have hUm : ∀ j, Measurable (U j) := fun j =>
    ((continuous_sqn_Xc_mul.comp (continuous_id.prodMk continuous_const)).div_const _).sqrt.measurable
  have hVint : ∀ j, Integrable (V1 (shell (n j) one1) (range (code j)) 0) (gam (n j) (p j) 1) := fun j => by
    have hset := fixedCodes_setting h j
    have hlip := V1_lipschitz (QL := one1) (QR := one1) (f := 0) hset.hn hset.hp hset.hM hset.ne hset.sub
      hset.hR ⟨0, fun _ _ _ => by simp⟩
    exact (GaussianComparison.Gauss.gaussian_conc_tail_gaussV (sqrt_nonneg _) hlip.2).2.1
  refine convL1_of_dom (U := U) (C2 := 1) hP (fun j => (hVint j).div_const _) (fun j => ?_) (fun j => ?_)
    (fun j => ?_) ?_
  · refine Integrable.mono' ((integrable_const (1 : ℝ)).add ((hsq j).1.div_const (n j : ℝ)))
      (hUm j).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h0 : 0 ≤ sqn (Xc ω * code j (i0 j)) / n j := div_nonneg (frob_self_nonneg _) (Nat.cast_nonneg _)
    have := Real.sq_sqrt h0
    show √(sqn (Xc ω * code j (i0 j)) / n j) ≤ 1 + sqn (Xc ω * code j (i0 j)) / n j
    nlinarith [Real.sqrt_nonneg (sqn (Xc ω * code j (i0 j)) / n j),
      sq_nonneg (√(sqn (Xc ω * code j (i0 j)) / n j) - 1 / 2)]
  · simp_rw [hU2eq]; exact (hsq j).1.div_const _
  · refine ae_of_all _ fun ω => ?_
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    have hV : V1 (shell (n j) one1) (range (code j)) 0 ω ≤ √((n j : ℝ) * sqn (Xc ω * code j (i0 j))) := by
      rw [V1_eq_sInf_range]
      refine (csInf_le (Set.finite_range _).bddBelow ⟨i0 j, rfl⟩).trans (le_of_eq ?_)
      exact PhiR_shell_one1 (hs.pos j).1 _ _
    have hV0 : 0 ≤ V1 (shell (n j) one1) (range (code j)) 0 ω := by
      rw [V1_eq_sInf_range]
      have : Nonempty (Fin (M j)) := ⟨i0 j⟩
      refine le_ciInf fun i => ?_
      exact (PhiR_shell_one1 (hs.pos j).1 _ _).symm ▸ Real.sqrt_nonneg _
    show |V1 (shell (n j) one1) (range (code j)) 0 ω / n j| ≤ U j ω
    rw [abs_of_nonneg (div_nonneg hV0 hn0.le), div_le_iff₀ hn0]
    refine hV.trans (le_of_eq ?_)
    simp only [U]
    rw [show (n j : ℝ) * sqn (Xc ω * code j (i0 j)) = (n j) ^ 2 * (sqn (Xc ω * code j (i0 j)) / n j) by
      field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le, mul_comm]
  · refine Eventually.of_forall fun j => le_of_eq ?_
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 (hs.pos j).1
    simp_rw [hU2eq]
    rw [integral_div, (hsq j).2, div_self hn0.ne']

end Finite

end GaussianComparison.Limit
