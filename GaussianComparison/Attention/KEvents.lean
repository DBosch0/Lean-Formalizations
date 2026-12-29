/-
Paper IV, `app:lbk`, Step 6: the high-probability events (operator norm, Gram matrix of `γ`, laws of large numbers for the
envelopes) and a Fubini bound for events that are controlled conditionally on `z`.

**Status: proved.**
-/
import GaussianComparison.Attention.KAux
import GaussianComparison.Attention.AchTools

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open scoped MatrixOrder

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Static GaussianComparison.Gauss Explore
open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

namespace KLin

lemma opn_le_nF {a b : ℕ} (W : Matrix (Fin a) (Fin b) ℝ) : GaussianComparison.Static.opn W ≤ nF W := by
  unfold GaussianComparison.Static.opn
  refine ContinuousLinearMap.opNorm_le_bound _ (nF_nonneg W) fun x => ?_
  have h : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W)) x‖ = √(∑ i, (W *ᵥ (WithLp.ofLp x)) i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  refine (le_of_eq h).trans ?_
  rw [EuclideanSpace.norm_eq]
  unfold nF
  rw [← Real.sqrt_mul (frob_nonneg' W)]
  refine Real.sqrt_le_sqrt ?_
  simp only [mulVec, dotProduct, frob, ← pow_two, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma opn_lip {a b : ℕ} (W W' : Matrix (Fin a) (Fin b) ℝ) : |GaussianComparison.Static.opn W - GaussianComparison.Static.opn W'| ≤ nF (W - W') := by
  refine le_trans ?_ (opn_le_nF (W - W'))
  unfold GaussianComparison.Static.opn
  rw [map_sub, map_sub]
  exact abs_norm_sub_norm_le _ _

lemma nF_sub_le {a b : ℕ} (W W' : Matrix (Fin a) (Fin b) ℝ) : |nF W - nF W'| ≤ nF (W - W') := by
  rw [abs_sub_le_iff]
  constructor
  · have := nF_add (W - W') W'; rw [sub_add_cancel] at this; linarith
  · have := nF_add (W' - W) W; rw [sub_add_cancel, ← nF_neg (W' - W), neg_sub] at this; linarith

/-- An injective selection of coordinates decreases the Euclidean norm. -/
lemma sel_norm {σ τ : Type} [Fintype σ] [Fintype τ] {e : τ → σ} (he : Function.Injective e) (x : σ → ℝ) : ∑ t, x (e t) ^ 2 ≤ ∑ s, x s ^ 2 := by
  classical
  rw [← Finset.sum_image (f := fun s => x s ^ 2) (s := univ) (g := e) fun _ _ _ _ h => he h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

lemma opn_noise_lip {N p k : ℕ} (x y : Noise N p k → ℝ) :
    |GaussianComparison.Static.opn (Xof fun e => x (Sum.inl e)) - GaussianComparison.Static.opn (Xof fun e => y (Sum.inl e))| ≤ 1 * √(∑ i, (x i - y i) ^ 2) := by
  rw [one_mul]
  refine (opn_lip _ _).trans (Real.sqrt_le_sqrt ?_)
  have h := sel_norm (e := (Sum.inl : Fin N × Fin p → Noise N p k)) Sum.inl_injective (fun i => x i - y i)
  rw [Fintype.sum_prod_type] at h
  simpa only [frob, Xof, Matrix.sub_apply, Matrix.of_apply, ← pow_two] using h

lemma hh_noise_lip {N p k : ℕ} (x y : Noise N p k → ℝ) : |nF (hh x) - nF (hh y)| ≤ 1 * √(∑ i, (x i - y i) ^ 2) := by
  rw [one_mul]
  refine (nF_sub_le _ _).trans (Real.sqrt_le_sqrt ?_)
  have h := sel_norm (e := fun e : Fin N × Fin k => (Sum.inr (Sum.inr e) : Noise N p k)) (fun _ _ h => by simpa using h) (fun i => x i - y i)
  rw [Fintype.sum_prod_type] at h
  simpa only [frob, hh, Matrix.sub_apply, ← pow_two] using h

/-- A Lipschitz function with mean `≤ t√N` is `≤ (t+1)√N` up to probability `2e^{−N/2}`. -/
lemma lip_tail {ι : Type} [Fintype ι] {F : (ι → ℝ) → ℝ} (hF : ∀ x y, |F x - F y| ≤ 1 * √(∑ i : ι, (x i - y i) ^ 2)) {N : ℕ} {t : ℝ}
    (hm : ∫ y, F y ∂(gaussV 1) ≤ t * √(N : ℝ)) : (gaussV (E := ι) 1).real {x | (t + 1) * √(N : ℝ) < F x} ≤ 2 * exp (-(N : ℝ) / 2) := by
  have h := lip_conc zero_le_one hF (Real.sqrt_nonneg (N : ℝ))
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h
  norm_num at h
  refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans h
  have hx : (t + 1) * √(N : ℝ) < F x := hx
  show √(N : ℝ) ≤ |F x - ∫ y, F y ∂(gaussV 1)|
  exact le_trans (by nlinarith) (le_abs_self _)

lemma exp_to0 {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {c : ℝ} (hc : 0 < c) : Tendsto (fun j => 2 * exp (-(c * (N j : ℝ)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => c * (N j : ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hc
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
  simpa using h2

/-- The operator norm and the norm of `h`. -/
lemma norm_events (k : ℕ) {a : ℝ} (ha : 0 ≤ a) {N p : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hp : ∀ᶠ j in atTop, 0 < p j) (hpa : ∀ᶠ j in atTop, (p j : ℝ) ≤ a * N j) :
    ∃ t, 0 ≤ t ∧ Tendsto (fun j => (gaussV (E := Noise (N j) (p j) k) 1).real {ω | t * √(N j : ℝ) < GaussianComparison.Static.opn (Xof fun e => ω (Sum.inl e))}) atTop (𝓝 0) ∧
      Tendsto (fun j => (gaussV (E := Noise (N j) (p j) k) 1).real {ω | t * √(N j : ℝ) < nF (hh ω)}) atTop (𝓝 0) := by
  have hg := gm_nonneg 1
  set t0 := √((32 * gm 1 + 1) * (1 + a)) + √(k + 1)
  have ht0 : 0 ≤ t0 := by positivity
  have hE := (exp_to0 hN (c := 1 / 2) (by norm_num)).congr fun j => by rw [show -(1 / 2 * (N j : ℝ)) = -(N j : ℝ) / 2 by ring]
  refine ⟨t0 + 1, by positivity, ?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hE
    filter_upwards [hp, hpa, hN.eventually_gt_atTop 0] with j h1 h2 h3
    refine lip_tail opn_noise_lip (t := t0) ((noise_expect (k := k) h3 h1).1.2.trans ?_)
    have hNr : (0 : ℝ) ≤ N j := Nat.cast_nonneg _
    have h4 : √((32 * gm 1 + 1) * ((N j : ℝ) + p j)) ≤ √((32 * gm 1 + 1) * (1 + a)) * √(N j : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]; apply Real.sqrt_le_sqrt; nlinarith
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    simp only [t0]; linarith [Real.sqrt_nonneg ((k : ℝ) + 1)]
  · refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hE
    filter_upwards [hp, hN.eventually_gt_atTop 0] with j h1 h3
    have h5 := (noise_expect (n := N j) (p := p j) (k := k) h3 h1).2.2.2
    refine lip_tail hh_noise_lip (t := t0) (h5.trans ?_)
    have hNr : (1 : ℝ) ≤ N j := by exact_mod_cast h3
    have h4 : √((N j : ℝ) * k + 1) ≤ √((k : ℝ) + 1) * √(N j : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]; apply Real.sqrt_le_sqrt; nlinarith
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    simp only [t0]; linarith [Real.sqrt_nonneg ((32 * gm 1 + 1) * (1 + a))]

lemma nF_GB_le {N p k : ℕ} (ω : Noise N (p + k) k → ℝ) : nF (GB ω) ≤ GaussianComparison.Static.opn (Xof fun e => ω (Sum.inl e)) * √(k : ℝ) := by
  set X := Xof fun e => ω (Sum.inl e)
  have h1 : ∀ b, ∑ i, (GB ω) i b ^ 2 ≤ GaussianComparison.Static.opn X ^ 2 := fun b => by
    let v : Fin (p + k) → ℝ := Pi.single (Fin.natAdd p b) 1
    have e1 : ∀ i, (X *ᵥ v) i = GB ω i b := fun i => by simp [v, X, GB, Xof]
    have e2 : ∑ j, v j ^ 2 = 1 := by simp [v, Pi.single_apply]
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (GaussianComparison.Static.norm_mulVec_le_opn X v) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), e2, Real.sqrt_one, mul_one] at h
    simpa only [e1] using h
  have h0 : 0 ≤ GaussianComparison.Static.opn X := norm_nonneg _
  unfold nF
  rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  simp only [frob, ← pow_two]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun b _ => h1 b).trans (le_of_eq ?_)
  simp; ring

/-- The Gram matrix of `γ`. -/
lemma gram_event (k : ℕ) (N : ℕ → ℕ) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (a b : Fin k) :
    ConvProb (fun j => gaussV (E := Noise (N j) (p j) k) 1) (fun j ω => (cg (p j : ℝ) (gam ω) (gam ω)) a b) ((1 : Matrix (Fin k) (Fin k) ℝ) a b) := by
  have h := lln_L1 (gaussV (E := Fin k) 1) hp (integrable_coord_mul (v := 1) a b)
  have hc : ∫ x : Fin k → ℝ, x a * x b ∂(gaussV 1) = (1 : Matrix (Fin k) (Fin k) ℝ) a b := by
    rw [cov_coord]; simp [Matrix.one_apply]
  rw [hc] at h
  have hsel : ∀ j, MeasurePreserving (fun (ω : Noise (N j) (p j) k → ℝ) (i : Fin (p j)) (a : Fin k) => ω (Sum.inr (Sum.inl (i, a)))) (gaussV 1) (Measure.pi fun _ : Fin (p j) => gaussV (E := Fin k) 1) := fun j =>
    (mp_curry (A := Fin (p j)) (B := Fin k)).comp (mp_sel' (σ := Noise (N j) (p j) k) (τ := Fin (p j) × Fin k) (e := fun e => Sum.inr (Sum.inl e)) (fun _ _ h => by simpa using h))
  have h2 := ConvProb.comp_mp (Y := fun j (x : Fin (p j) → Fin k → ℝ) => (p j : ℝ)⁻¹ * ∑ i, x i a * x i b) hsel (fun j => by fun_prop) h
  refine (congrArg (fun Y => ConvProb (fun j => gaussV (E := Noise (N j) (p j) k) 1) Y ((1 : Matrix (Fin k) (Fin k) ℝ) a b)) ?_).mp h2
  funext j ω
  simp only [cg, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, gam]

variable (M : GenModel)

/-- The law of `z`. -/
abbrev zL (n : ℕ) : Measure (Fin n → Fin M.L × Fin M.s → ℝ) := Measure.pi fun _ : Fin n => gaussV (E := Fin M.L × Fin M.s) 1

lemma measurable_envZ {Λ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΛ : Λ.PosDef) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (Q : Matrix (Fin M.k) (Fin M.k) ℝ) :
    Measurable fun zζ : (Fin M.L × Fin M.s → ℝ) × (Fin M.L × Fin M.k → ℝ) => envK M Λ (HsK M zζ.1) (Wbar M Θ Q zζ.1 zζ.2) := by
  have hW : Measurable fun zζ : (Fin M.L × Fin M.s → ℝ) × (Fin M.L × Fin M.k → ℝ) => Wbar M Θ Q zζ.1 zζ.2 := by
    refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun b => ?_
    simp only [Wbar, Cz, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply]
    fun_prop
  exact Measurable.comp (g := fun q : Matrix (Fin M.L) (Fin M.ks) ℝ × Matrix (Fin M.L) (Fin M.k) ℝ => envK M Λ q.1 q.2)
    (f := fun zζ : (Fin M.L × Fin M.s → ℝ) × (Fin M.L × Fin M.k → ℝ) => (HsK M zζ.1, Wbar M Θ Q zζ.1 zζ.2)) (measurable_envK hΛ.posSemidef)
    (((measurable_HsK M).comp measurable_fst).prodMk hW)

lemma mp_zet (n p : ℕ) : MeasurePreserving (fun (q : (Fin n → Fin M.L × Fin M.s → ℝ) × (Noise (n * M.L) p M.k → ℝ)) (μ : Fin n) => (q.1 μ, zet q.2 μ))
    ((zL M n).prod (gaussV 1)) (Measure.pi fun _ : Fin n => zkLaw M) := by
  have h1 : MeasurePreserving (fun (ω : Noise (n * M.L) p M.k → ℝ) (μ : Fin n) => zet ω μ) (gaussV 1) (Measure.pi fun _ : Fin n => gaussV (E := Fin M.L × Fin M.k) 1) :=
    (mp_curry (A := Fin n) (B := Fin M.L × Fin M.k)).comp (mp_sel' (σ := Noise (n * M.L) p M.k) (τ := Fin n × (Fin M.L × Fin M.k))
      (e := fun e => Sum.inr (Sum.inr (finProdFinEquiv (e.1, e.2.1), e.2.2))) (fun x y h => by
        simp only [Sum.inr.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
        exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)))
  have h2 := (MeasurePreserving.id (zL M n)).prod h1
  exact (measurePreserving_arrowProdEquivProdArrow (Fin M.L × Fin M.s → ℝ) (Fin M.L × Fin M.k → ℝ) (Fin n) (fun _ => gaussV (E := Fin M.L × Fin M.s) 1) (fun _ => gaussV (E := Fin M.L × Fin M.k) 1)).symm.comp h2

/-- The laws of large numbers for the envelopes. -/
lemma env_event {Λ : Matrix (Fin M.k) (Fin M.k) ℝ} (hΛ : Λ.PosDef) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) (Q : Matrix (Fin M.k) (Fin M.k) ℝ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (p : ℕ → ℕ) :
    ConvProb (fun j => (zL M (n j)).prod (gaussV (E := Noise (n j * M.L) (p j) M.k) 1))
      (fun j q => (n j : ℝ)⁻¹ * ∑ μ, envK M Λ (HsK M (q.1 μ)) (Wbar M Θ Q (q.1 μ) (zet q.2 μ))) (MenvK M Λ Θ Q) := by
  have hm := measurable_envZ M hΛ Θ Q
  have hb : ∀ q : (Fin M.L × Fin M.s → ℝ) × (Fin M.L × Fin M.k → ℝ), ‖envK M Λ (HsK M q.1) (Wbar M Θ Q q.1 q.2)‖ ≤ M.G := fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (envK_nonneg hΛ.posSemidef _ _)]; exact envK_le_G hΛ.posSemidef _ _
  rw [MenvK_eq]
  generalize hF : (fun zζ : (Fin M.L × Fin M.s → ℝ) × (Fin M.L × Fin M.k → ℝ) => envK M Λ (HsK M zζ.1) (Wbar M Θ Q zζ.1 zζ.2)) = F at hm ⊢
  have hF' : ∀ q, envK M Λ (HsK M q.1) (Wbar M Θ Q q.1 q.2) = F q := fun q => congrFun hF q
  simp only [hF'] at hb
  have hi : Integrable F (zkLaw M) := Integrable.of_bound hm.aestronglyMeasurable M.G (ae_of_all _ hb)
  have h := lln_L1 (zkLaw M) hn hi
  have h3 := ConvProb.comp_mp (Y := fun j (x : Fin (n j) → (Fin M.L × Fin M.s → ℝ) × (Fin M.L × Fin M.k → ℝ)) => (n j : ℝ)⁻¹ * ∑ μ, F (x μ)) (fun j => mp_zet M (n j) (p j))
    (fun j => (Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)).const_mul _) h
  refine (congrArg (fun Y => ConvProb (fun j => (zL M (n j)).prod (gaussV (E := Noise (n j * M.L) (p j) M.k) 1)) Y (∫ w, F w ∂zkLaw M)) ?_).mp h3
  funext j q
  exact congrArg _ (Finset.sum_congr rfl fun μ _ => (hF' (q.1 μ, zet q.2 μ)).symm)

/-- The design matrix of the low-dimensional part. -/
def Az (z : Fin M.L × Fin M.s → ℝ) : Matrix (Fin M.L) (Fin M.s) ℝ := fun l i => M.σ * z (l, i) + M.a l i

lemma Cz_eq (z : Fin M.L × Fin M.s → ℝ) (Θ : Matrix (Fin M.s) (Fin M.k) ℝ) : Cz M z Θ = Az M z * Θ := by
  ext l c; simp [Cz, Az, Matrix.mul_apply]

/-- `Σ_μ |σz_μ + a|²`. -/
def An {n : ℕ} (z : Fin n → Fin M.L × Fin M.s → ℝ) : ℝ := ∑ μ, frob (Az M (z μ)) (Az M (z μ))

lemma An_nonneg {n : ℕ} (z : Fin n → Fin M.L × Fin M.s → ℝ) : 0 ≤ An M z := Finset.sum_nonneg fun _ _ => frob_nonneg' _

lemma measurable_An (n : ℕ) : Measurable (An M (n := n)) := by unfold An frob Az; fun_prop

lemma CS_sub_le {n : ℕ} (z : Fin n → Fin M.L × Fin M.s → ℝ) (Θ Θ' : Matrix (Fin M.s) (Fin M.k) ℝ) : nF (CS M z Θ - CS M z Θ') ≤ √(An M z) * nF (Θ - Θ') := by
  conv_lhs => unfold nF
  unfold nF
  rw [← Real.sqrt_mul (An_nonneg M z)]
  refine Real.sqrt_le_sqrt ?_
  rw [frob_stack, An, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  have e : blk (CS M z Θ - CS M z Θ') μ = Az M (z μ) * (Θ - Θ') := by rw [blk_sub, CS, CS, blk_stk, blk_stk, Cz_eq, Cz_eq, Matrix.mul_sub]
  rw [e, ← nF_sq, ← nF_sq, ← nF_sq, ← mul_pow]
  exact pow_le_pow_left₀ (nF_nonneg _) (nF_mul _ _) 2

lemma An_event {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ Ca, 0 ≤ Ca ∧ Tendsto (fun j => (zL M (n j)).real {z | Ca * n j < An M z}) atTop (𝓝 0) := by
  have hi : Integrable (fun z : Fin M.L × Fin M.s → ℝ => frob (Az M z) (Az M z)) (gaussV 1) := by
    unfold frob Az
    refine integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => ?_
    have h : MemLp (fun z : Fin M.L × Fin M.s → ℝ => M.σ * z (l, i) + M.a l i) 2 (gaussV 1) := ((memLp_coord (E := Fin M.L × Fin M.s) 1 (l, i)).const_mul M.σ).add (memLp_const (M.a l i))
    exact h.integrable_mul h
  have h := lln_L1 (gaussV (E := Fin M.L × Fin M.s) 1) hn hi 1 one_pos
  set I := ∫ z, frob (Az M z) (Az M z) ∂(gaussV (E := Fin M.L × Fin M.s) 1)
  have hI : 0 ≤ I := integral_nonneg fun z => frob_nonneg' _
  refine ⟨I + 1, by positivity, ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [hn.eventually_gt_atTop 0] with j hj
  refine measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)
  have hz : (I + 1) * n j < An M z := hz
  have hnr : (0 : ℝ) < n j := Nat.cast_pos.2 hj
  show 1 < |(n j : ℝ)⁻¹ * An M z - I|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have : I + 1 < (n j : ℝ)⁻¹ * An M z := by rw [lt_inv_mul_iff₀ hnr]; linarith
  linarith

/-! ### Fubini -/

lemma fubini_bad {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (A × B)} (hS : MeasurableSet S) {Z : Set A} (hZ : MeasurableSet Z) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ a, a ∉ Z → ν.real (Prod.mk a ⁻¹' S) ≤ ρ) :
    (μ.prod ν).real S ≤ μ.real Z + ρ := by
  have h1 : (μ.prod ν) S ≤ μ Z + ENNReal.ofReal ρ := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ a, ν (Prod.mk a ⁻¹' S) ∂μ ≤ ∫⁻ a, (Z.indicator (fun _ => 1) a + ENNReal.ofReal ρ) ∂μ := by
          refine lintegral_mono fun a => ?_
          by_cases ha : a ∈ Z
          · rw [Set.indicator_of_mem ha]; exact prob_le_one.trans le_self_add
          · rw [Set.indicator_of_notMem ha, zero_add]
            exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hρ).2 (h a ha)
      _ = μ Z + ENNReal.ofReal ρ := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator hZ]; simp
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_add measureReal_nonneg hρ, ofReal_measureReal]

/-- Sections with large probability are rare. -/
lemma markov_section {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (A × B)} (hS : MeasurableSet S) :
    MeasurableSet {a | 1 / 2 ≤ ν.real (Prod.mk a ⁻¹' S)} ∧ μ.real {a | 1 / 2 ≤ ν.real (Prod.mk a ⁻¹' S)} ≤ 2 * (μ.prod ν).real S := by
  have hm : Measurable fun a => ν.real (Prod.mk a ⁻¹' S) := (measurable_measure_prodMk_left hS).ennreal_toReal
  have hi : Integrable (fun a => ν.real (Prod.mk a ⁻¹' S)) μ := Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine ⟨measurableSet_le measurable_const hm, ?_⟩
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun a => (measureReal_nonneg : 0 ≤ ν.real (Prod.mk a ⁻¹' S))) hi (1 / 2)
  have h2 : ∫ a, ν.real (Prod.mk a ⁻¹' S) ∂μ = (μ.prod ν).real S := by
    rw [measureReal_def, Measure.prod_apply hS, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => measureReal_nonneg) hm.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun a => ofReal_measureReal
  rw [h2] at h1
  change 1 / 2 * μ.real _ ≤ _ at h1
  linarith

end KLin

end GaussianComparison.Attention
