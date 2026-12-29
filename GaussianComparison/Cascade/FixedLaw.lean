import GaussianComparison.Cascade.ProductCor

/-! Paper V, fixed-type convexity. The one-site reference law in (1.3) of
Boursier, Chen, Ho, Issa and Mourrat is the constrained law itself.
Changing the reference law contributes a path-independent relative entropy. -/
open Filter Topology Finset Real MeasureTheory
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw

variable {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ ν : Fin m → ℝ}

theorem change_field (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (V : Fin m → Fin k → ℝ) (q : ℝ → KM k) (f : Fin m → ℝ) :
    psiF V μ f q = psiF V ν (fun i => f i + log (μ i / ν i)) q := by
  unfold psiF
  congr 1
  funext r
  unfold psiStep
  congr 2
  funext ω
  unfold lfE
  rw [integral_muM (fun i => (hμ i).le), integral_muM (fun i => (hν i).le)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold Hq
  rw [← add_assoc, exp_add _ (log _), exp_log (div_pos (hμ i) (hν i))]
  have := hν i
  field_simp

theorem change_law (hV : FinSet V μ) (hU : UnitV V) (hν : IntType ν)
    {q : ℝ → KM k} (hq : q ∈ QP k) :
    gnu V μ ν q = gnu V ν ν q + KLd ν μ := by
  have hN : FinSet V ν := ⟨hV.ne, hV.inj, hν.2, hν.1.2⟩
  have shift (f : Fin m → ℝ) :
      valF V μ ν q f = valF V ν ν q (fun i => f i + log (μ i / ν i)) + KLd ν μ := by
    unfold valF KLd
    rw [change_field hV.pos hν.2, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [log_div (hV.pos i).ne' (hν.2 i).ne', log_div (hν.2 i).ne' (hV.pos i).ne']
    ring
  refine le_antisymm (gnu_le fun f => ?_) ?_
  · change valF V μ ν q f ≤ _
    rw [shift]
    exact add_le_add_left (le_gnu hN hU hν.1 hq _) _
  · refine le_sub_iff_add_le.mp (gnu_le fun f => ?_)
    have h := le_gnu hV hU hν.1 hq (fun i => f i - log (μ i / ν i))
    apply le_sub_iff_add_le.mpr
    change valF V μ ν q _ ≤ _ at h
    rw [shift] at h
    simpa only [sub_add_cancel, valF] using h

/-- It suffices to prove the normalisation with reference measure ν. -/
theorem of_self (hV : FinSet V μ) (hU : UnitV V)
    (h : ∀ ν, IntType ν → ConvexOn ℝ (QP k) (gnu V ν ν)) : HypCtype V μ := by
  intro ν hν
  refine ⟨convex_QP, fun q hq q' hq' a b ha hb hab => ?_⟩
  rw [change_law hV hU hν (convex_QP hq hq' ha hb hab),
    change_law hV hU hν hq, change_law hV hU hν hq']
  have H := (h ν hν).2 hq hq' ha hb hab
  simp only [smul_eq_mul] at H ⊢
  linarith [congrArg (fun t => t * KLd ν μ) hab]

abbrev Grid (k : ℕ) := ℕ → KM k
abbrev Field (m : ℕ) := Fin m → ℝ
def line (a b : Grid k) (t : ℝ) := a + t • (b-a)
def val (V : Fin m → Fin k → ℝ) (μ : Field m) (ν : Field m) (r : ℕ) (a : Grid k) := gnu V μ ν (stp r a)

/-- The field correction may depend on the covariance segment and the base field. -/
def LocalVariation (V : Fin m → Fin k → ℝ) (μ : Field m) : Prop :=
  ∀ (r : ℕ) (a b : Grid k), PDT r a → PDT r b →
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ f : Field m, ∀ e : ℝ, 0 < e →
      ∃ (d : ℝ) (z : Field m), 0 < d ∧ d ≤ t ∧ t+d ≤ 1 ∧
        2 * psiStep V μ f r (line a b t) ≤
          psiStep V μ (f - z) r (line a b (t-d)) +
          psiStep V μ (f + z) r (line a b (t+d)) + e*d^2

private lemma dist_line (r : ℕ) (a b : Grid k) (s t : ℝ) :
    L1d (stp r (line a b s)) (stp r (line a b t)) =
      |s-t| * L1d (stp r (b-a)) 0 := by
  unfold L1d
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext x
  have eq : stp r (line a b s) x - stp r (line a b t) x = (s-t) • stp r (b-a) x := by
    simp only [stp,line,Pi.add_apply,Pi.smul_apply,sub_smul,add_sub_add_left_eq_sub]
  rw [eq,nF_smul,Pi.zero_apply,sub_zero]

variable {r : ℕ} {a b : Grid k} {ν : Field m}
variable (hV : FinSet V μ) (hU : UnitV V)
include hV hU
private lemma continuous_line (ha : PDT r a) (hb : PDT r b) (hν : IntType ν) :
    ContinuousOn (fun t => val V μ ν r (line a b t)) (Set.Icc 0 1) := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun s => |s-t| * L1d (stp r (b-a)) 0) (𝓝[Set.Icc 0 1] t) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Icc 0 1)
      (show Tendsto (fun s => s) (𝓝 t) (𝓝 t) from tendsto_id)).sub_const t).abs.mul_const (L1d (stp r (b-a)) 0)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.norm_eq_abs,← dist_line]
  exact gnu_lip hV hU hν.1 (stp_QP (ha.segment hb hs.1 hs.2).mono)
    (stp_QP (ha.segment hb ht.1 ht.2).mono)

private lemma chord (H : LocalVariation V μ) (ha : PDT r a) (hb : PDT r b) (hν : IntType ν)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    val V μ ν r (line a b u) ≤ (1-u)*val V μ ν r a + u*val V μ ν r b := by
  have eq0 : line a b 0 = a := by simp [line]
  have eq1 : line a b 1 = b := by simp [line]
  have h := chord_of_second_difference _ (continuous_line hV hU ha hb hν)
  rw [eq0,eq1] at h
  refine h ?_ u hu
  intro t ht e he
  have hm : MonoT r (line a b t) := (ha.segment hb ht.1.le ht.2.le).mono
  obtain ⟨f,hf⟩ := exists_Fstar hV hU (stp_QP hm) hν
  obtain ⟨d,z,hd,hl,hr,hdiff⟩ := H r a b ha hb t ht f e he
  refine ⟨d,hd,hl,hr,?_⟩
  have aux (q : Grid k) (hq : MonoT r q) (g : Field m) :
      psiStep V μ g r q + ∑ i, ν i * g i ≤ val V μ ν r q := by
    rw [← psiF_stp hV hU g hq]
    exact le_gnu hV hU hν.1 (stp_QP hq) _
  have l := aux (line a b (t-d)) (ha.segment hb (by linarith) (by linarith)).mono (f - z)
  have p := aux (line a b (t+d)) (ha.segment hb (by linarith) hr).mono (f + z)
  have eq : val V μ ν r (line a b t) = psiStep V μ f r (line a b t) + ∑ i, ν i * f i := by
    rw [val,gnu_eq_val hV hU (stp_QP hm) hν.1 hf,valF,psiF_stp hV hU _ hm]
  simp only [Pi.sub_apply,Pi.add_apply,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib] at l p
  linarith

private lemma val_rg (ha : MonoT r a) (hν : IntType ν) :
    Tendsto (fun i => val V μ ν r (rg (dl i) a)) atTop (𝓝 (val V μ ν r a)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := dl_tendsto.mul_const (L1d (stp r (etaT k)) 0)
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  rw [Real.norm_eq_abs]
  refine (gnu_lip hV hU hν.1 (stp_QP (rg_PDT ha (dl_pos i)).mono) (stp_QP ha)).trans_eq ?_
  unfold L1d
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext x
  simp only [stp,rg,Pi.add_apply,Pi.smul_apply,add_sub_cancel_left,Pi.zero_apply,sub_zero,
    nF_smul,abs_of_pos (dl_pos i)]

private lemma chord_grid_of (H : ∀ {r : ℕ} {a b : Grid k}, PDT r a → PDT r b →
    ∀ {ν : Field m}, IntType ν → ∀ u ∈ Set.Icc (0 : ℝ) 1,
    val V μ ν r (line a b u) ≤ (1-u)*val V μ ν r a + u*val V μ ν r b) (ha : MonoT r a) (hb : MonoT r b) (hν : IntType ν)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    val V μ ν r ((1-u) • a + u • b) ≤ (1-u)*val V μ ν r a + u*val V μ ν r b := by
  have hm := (ha.smul (sub_nonneg.mpr hu.2)).add (hb.smul hu.1)
  refine le_of_tendsto_of_tendsto (val_rg hV hU hm hν)
    (((val_rg hV hU ha hν).const_mul (1-u)).add ((val_rg hV hU hb hν).const_mul u)) (Eventually.of_forall fun i => ?_)
  have eq : rg (dl i) ((1-u) • a + u • b) = line (rg (dl i) a) (rg (dl i) b) u := by
    unfold rg line
    module
  dsimp only
  rw [eq]
  exact H (rg_PDT ha (dl_pos i)) (rg_PDT hb (dl_pos i)) hν u hu

private lemma val_smp (hν : IntType ν) {q : ℝ → KM k} (hq : q ∈ QP k) :
    Tendsto (fun i => val V μ ν i (smp i q)) atTop (𝓝 (gnu V μ ν q)) := by
  obtain ⟨T,hT⟩ := QP.wpath hq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := dl_tendsto.const_mul ((k : ℝ) * (T - trK (q 0)))
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  rw [Real.norm_eq_abs]
  exact (gnu_lip hV hU hν.1 (stp_QP (hT.monoT i)) hq).trans (L1d_smp_self hT i)

/-- The finite-grid test implies convexity for all bounded right-continuous
paths, including paths with singular increments. -/
theorem of_strict_grids (H : ∀ {r : ℕ} {a b : Grid k}, PDT r a → PDT r b →
    ∀ {ν : Field m}, IntType ν → ∀ u ∈ Set.Icc (0 : ℝ) 1,
    val V μ ν r (line a b u) ≤ (1-u)*val V μ ν r a + u*val V μ ν r b) : HypCtype V μ := by
  intro ν hν
  refine ⟨convex_QP, fun a ha b hb x y hx hy hxy => ?_⟩
  have hm := convex_QP ha hb hx hy hxy
  obtain ⟨_,hA⟩ := QP.wpath ha
  obtain ⟨_,hB⟩ := QP.wpath hb
  refine le_of_tendsto_of_tendsto (val_smp hV hU hν hm)
    (((val_smp hV hU hν ha).const_mul x).add ((val_smp hV hU hν hb).const_mul y)) (Eventually.of_forall fun i => ?_)
  have h := chord_grid_of hV hU H (hA.monoT i) (hB.monoT i) hν y ⟨hy,by linarith⟩
  rw [show 1-y = x by linarith] at h
  exact h

theorem of_variation (H : LocalVariation V μ) : HypCtype V μ :=
  of_strict_grids hV hU fun {_ _ _} ha hb {_} hν => chord hV hU H ha hb hν

end GaussianComparison.Cascade.FixedLaw
