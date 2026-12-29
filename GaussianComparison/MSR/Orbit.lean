import GaussianComparison.MSR.LongTimeGD

open Finset RealInnerProductSpace GaussianComparison.Gauss MeasureTheory WithLp ProbabilityTheory Filter Topology Metric
open GaussianComparison.LongTime GaussianComparison.Bridge
open scoped ENNReal
noncomputable section
namespace GaussianComparison.MSR.GDPop
variable {D : GDPop} {q : ℕ → ℕ}

theorem orbit_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {η μ R : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hr : 0 ≤ 1 - η*μ)
    (w : ℕ → E) (F : E → E) (he : ∀ t, w (t+1) = w t - η • F (w t))
    (h0 : ‖F (w 0)‖ ≤ μ*R) (hc : ∀ t, ‖F (w (t+1))‖ ≤ (1-η*μ)*‖F (w t)‖) :
    ∃ z, Tendsto w atTop (𝓝 z) ∧ ∀ t, ‖w t - z‖ ≤ (1-η*μ)^t * R := by
  let r := 1-η*μ
  have h1 : r < 1 := sub_lt_self _ (mul_pos hη hμ)
  have hg (t : ℕ) : ‖F (w t)‖ ≤ r^t * (μ*R) := by
    induction t with
    | zero => simpa
    | succ t ih =>
      rw [pow_succ',mul_assoc]
      exact (hc t).trans (mul_le_mul_of_nonneg_left ih hr)
  have hd (t : ℕ) : dist (w t) (w (t+1)) ≤ (η*(μ*R))*r^t := by
    rw [dist_eq_norm,he,sub_sub_cancel,norm_smul,Real.norm_of_nonneg hη.le]
    exact (mul_le_mul_of_nonneg_left (hg t) hη.le).trans (le_of_eq (by ring))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ h1 hd)
  refine ⟨z,hz,fun t => ?_⟩
  have ht := dist_le_of_le_geometric_of_tendsto r _ h1 hd hz t
  rw [dist_eq_norm] at ht
  refine ht.trans (le_of_eq ?_)
  unfold r
  field_simp
  ring

theorem longtime_orbit (Z : D.SizesQ q) {T : ℕ} {μ ϱ : ℝ} (hμ : 0 < μ) (hϱ : 0 < ϱ)
    (hη : 0 < D.G.η) (hr0 : 0 ≤ 1 - D.G.η * μ)
    (hc : Tendsto (fun k => (D.Pq q k).real {ω | ¬ ∀ s : ℕ,
      ‖D.gΦ ω (D.wv ω (T + (s+1)))‖ ≤ (1-D.G.η*μ)*‖D.gΦ ω (D.wv ω (T+s))‖}) atTop (𝓝 0))
    (hg : √(D.gD2 T) < μ * ϱ) :
    ∃ Linf : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)),
      (∀ s, W2.W2 (D.lawPair (T + s)) Linf ≤ ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => (D.Pq q k).real {ω | ε < W2.W2 (D.empInf ω) Linf}) atTop (𝓝 0)) ∧
      ∀ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous ζ → ∀ C : ℝ, 0 ≤ C → (∀ x, |ζ x| ≤ C * (1 + ‖x‖ ^ 2)) →
        W2.ConvP (D.Pq q) (fun k ω => D.empInf ω) (Linf : Measure _) ζ ∧
        (∀ s, W2.ConvP (D.Pq q) (fun k ω => D.empPair (T + s) ω) (D.lawPair (T + s)) ζ) ∧
        Tendsto (fun s => ∫ x, ζ x ∂(D.lawPair (T + s))) atTop (𝓝 (∫ x, ζ x ∂(Linf : Measure _))) := by
  have := Z.neκ
  have := Z.neι
  have hGD : Tendsto (fun k => (D.Pq q k).real {ω | ¬ ∃ w,
      Tendsto (fun t => D.wv ω (T+t)) atTop (𝓝 w) ∧
      ∀ s : ℕ, ‖D.wv ω (T+s) - w‖ ≤ (1-D.G.η*μ)^s * (ϱ * √(q k))}) atTop (𝓝 0) := by
    have hsum := hc.add (grad_small Z hη hg)
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) hsum
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro ω hω
    by_contra hn
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hn
    apply hω
    refine orbit_tail hη hμ hr0 _ (D.gΦ ω) (fun t => ?_) ?_ hn.1
    · simp only [← Nat.add_assoc, wv_succ]
    · simpa only [Nat.add_zero,mul_assoc] using hn.2
  have hr1 : 1 - D.G.η * μ < 1 := by nlinarith [mul_pos hη hμ]
  have hcA : Antitone fun s : ℕ => ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ) := fun s s' hs =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hs) hϱ.le)
  have hc : Tendsto (fun s : ℕ => ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ϱ)
    simpa using h
  have hPr : ∀ s k (ω : Ωg (Fin (D.Nn (q k))) (Fin (q k))), IsProbabilityMeasure (D.empPair (T + s) ω) :=
    fun s k ω => empM_prob _
  have hPi : ∀ k (ω : Ωg (Fin (D.Nn (q k))) (Fin (q k))), IsProbabilityMeasure (D.empInf ω) :=
    fun k ω => empM_prob _
  have hmi : ∀ k (ω : Ωg (Fin (D.Nn (q k))) (Fin (q k))), Integrable (fun x => ‖x‖ ^ 2) (D.empInf ω) :=
    fun k ω => integrable_empM _ _
  have hm1 : ∀ s k (ω : Ωg (Fin (D.Nn (q k))) (Fin (q k))), ∫⁻ x, ‖x‖ₑ ^ 2 ∂(D.empPair (T + s) ω) ≠ ⊤ :=
    fun s k ω => lint_of_int (integrable_empM _ _)
  have h1 : ∀ s, Tendsto (fun k => (D.Pq q k).real {ω | ¬ W2.W2 (D.empPair (T + s) ω) (D.empInf ω) ≤
      ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)}) atTop (𝓝 0) := fun s => by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => measureReal_mono fun ω hω => ?_) hGD
    intro hcon
    obtain ⟨w, hlim, hrate⟩ := hcon
    refine hω (W2_pair_le (Z.pos k) ω (T + s) (by positivity) ?_)
    rw [winf_eq hlim, mul_assoc]
    exact hrate s
  have h2 : ∀ s, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => (D.Pq q k).real
      {ω | ε < W2.W2 (D.empPair (T + s) ω) (D.lawPair (T + s))}) atTop (𝓝 0) := fun s =>
    W2_of_W2sq (pair_w2 Z (T + s))
  obtain ⟨Linf, hb, hζ⟩ := W2.longtime_zeta (D.Pq q) (fun s k ω => D.empPair (T + s) ω) (fun k ω => D.empInf ω)
    hPr hPi hm1 (fun k ω => lint_of_int (hmi k ω)) (fun s => D.lawPair (T + s))
    (fun s => ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)) hcA ENNReal.ofReal_ne_top hc
    (lint_of_int (integrable_sq_lawPair _)) h1 h2
  obtain ⟨-, hB⟩ := W2.longtime_W2 (D.Pq q) (fun s k ω => D.empPair (T + s) ω) (fun k ω => D.empInf ω)
    hPr hPi (fun s => D.lawPair (T + s)) (fun s => ENNReal.ofReal ((1 - D.G.η * μ) ^ s * ϱ)) h1 h2
  refine ⟨Linf, hb, (hB Linf ?_ hc).2, hζ⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hb
end GaussianComparison.MSR.GDPop
