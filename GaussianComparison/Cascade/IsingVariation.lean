import GaussianComparison.Cascade.TypeAllA

/-! A finite positive-increment criterion for constrained Ising convexity.
The field variation can be chosen separately at each point of the segment.
There is no need to differentiate a maximizer or take limits of its derivatives. -/
open Filter Topology Finset
noncomputable section
namespace GaussianComparison.Cascade

/-- A symmetric second difference test with an arbitrarily small quadratic error.
The radius can depend on both the point and the error tolerance. -/
theorem chord_of_second_difference (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ e : ℝ, 0 < e →
      ∃ d : ℝ, 0 < d ∧ d ≤ t ∧ t+d ≤ 1 ∧ 2*f t ≤ f (t-d) + f (t+d) + e*d^2)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : f u ≤ (1-u)*f 0 + u*f 1 := by
  by_contra! hbad
  let e := f u - ((1-u)*f 0 + u*f 1)
  have he : 0 < e := sub_pos.mpr hbad
  let g := fun t => f t - ((1-t)*f 0 + t*f 1) - e*t*(1-t)
  have hg : ContinuousOn g (Set.Icc 0 1) := by unfold g; fun_prop
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hu⟩ hg
  have hp : 0 < g t := by
    refine lt_of_lt_of_le ?_ (hm hu)
    change 0 < e - e*u*(1-u)
    nlinarith [mul_nonneg he.le (sq_nonneg (u-1/2))]
  have hi : t ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
    · rintro rfl; simp [g] at hp
    · rintro rfl; simp [g] at hp
  obtain ⟨d,hd,hl,hr,hf2⟩ := h t hi e he
  have h1 : g (t-d) ≤ g t := hm (show t-d ∈ Set.Icc (0:ℝ) 1 by constructor <;> linarith)
  have h2 : g (t+d) ≤ g t := hm (show t+d ∈ Set.Icc (0:ℝ) 1 by constructor <;> linarith)
  unfold g at h1 h2
  linarith [mul_pos he (sq_pos_of_pos hd)]

namespace Ising
abbrev Grid := ℕ → KM 1
abbrev Field := Fin 2 → ℝ
def line (a b : Grid) (t : ℝ) := a + t • (b-a)
def val (ν : Field) (r : ℕ) (a : Grid) := gnu Vpm mupm ν (stp r a)

/-- Only a scalar tilt on the positive spin is needed. The direction may
depend on the external field and on the two endpoint profiles. -/
def LocalVariation : Prop :=
  ∀ (r : ℕ) (a b : Grid), PDT r a → PDT r b →
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ f : Field, ∀ e : ℝ, 0 < e →
      ∃ d z : ℝ, 0 < d ∧ d ≤ t ∧ t+d ≤ 1 ∧
        2 * psiStep Vpm mupm f r (line a b t) ≤
          psiStep Vpm mupm (f - ![0,z]) r (line a b (t-d)) +
          psiStep Vpm mupm (f + ![0,z]) r (line a b (t+d)) + e*d^2

private lemma dist_line (r : ℕ) (a b : Grid) (s t : ℝ) :
    L1d (stp r (line a b s)) (stp r (line a b t)) =
      |s-t| * L1d (stp r (b-a)) 0 := by
  unfold L1d
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext x
  have eq : stp r (line a b s) x - stp r (line a b t) x = (s-t) • stp r (b-a) x := by
    simp only [stp,line,Pi.add_apply,Pi.smul_apply,sub_smul,add_sub_add_left_eq_sub]
  rw [eq,nF_smul,Pi.zero_apply,sub_zero]

variable {r : ℕ} {a b : Grid} {ν : Field}
private lemma continuous_line (ha : PDT r a) (hb : PDT r b) (hν : IntType ν) :
    ContinuousOn (fun t => val ν r (line a b t)) (Set.Icc 0 1) := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun s => |s-t| * L1d (stp r (b-a)) 0) (𝓝[Set.Icc 0 1] t) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Icc 0 1)
      (show Tendsto (fun s => s) (𝓝 t) (𝓝 t) from tendsto_id)).sub_const t).abs.mul_const (L1d (stp r (b-a)) 0)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.norm_eq_abs,← dist_line]
  exact gnu_lip finSet_pm unitV_pm hν.1 (stp_QP (ha.segment hb hs.1 hs.2).mono)
    (stp_QP (ha.segment hb ht.1 ht.2).mono)

lemma chord (H : LocalVariation) (ha : PDT r a) (hb : PDT r b) (hν : IntType ν)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    val ν r (line a b u) ≤ (1-u)*val ν r a + u*val ν r b := by
  have eq0 : line a b 0 = a := by simp [line]
  have eq1 : line a b 1 = b := by simp [line]
  have h := chord_of_second_difference _ (continuous_line ha hb hν)
  rw [eq0,eq1] at h
  refine h ?_ u hu
  intro t ht e he
  have hm : MonoT r (line a b t) := (ha.segment hb ht.1.le ht.2.le).mono
  obtain ⟨f,hf⟩ := exists_Fstar finSet_pm unitV_pm (stp_QP hm) hν
  obtain ⟨d,z,hd,hl,hr,hdiff⟩ := H r a b ha hb t ht f e he
  refine ⟨d,hd,hl,hr,?_⟩
  have aux (q : Grid) (hq : MonoT r q) (g : Field) :
      psiStep Vpm mupm g r q + ∑ i, ν i * g i ≤ val ν r q := by
    rw [← psiF_stp finSet_pm unitV_pm g hq]
    exact le_gnu finSet_pm unitV_pm hν.1 (stp_QP hq) _
  have l := aux (line a b (t-d)) (ha.segment hb (by linarith) (by linarith)).mono (f - ![0,z])
  have p := aux (line a b (t+d)) (ha.segment hb (by linarith) hr).mono (f + ![0,z])
  have eq : val ν r (line a b t) = psiStep Vpm mupm f r (line a b t) + ∑ i, ν i * f i := by
    rw [val,gnu_eq_val finSet_pm unitV_pm (stp_QP hm) hν.1 hf,valF,psiF_stp finSet_pm unitV_pm _ hm]
  simp only [Pi.sub_apply,Pi.add_apply,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib] at l p
  linarith

private lemma val_rg (ha : MonoT r a) (hν : IntType ν) :
    Tendsto (fun i => val ν r (rg (dl i) a)) atTop (𝓝 (val ν r a)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := dl_tendsto.mul_const (L1d (stp r (etaT 1)) 0)
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  rw [Real.norm_eq_abs]
  refine (gnu_lip finSet_pm unitV_pm hν.1 (stp_QP (rg_PDT ha (dl_pos i)).mono) (stp_QP ha)).trans_eq ?_
  unfold L1d
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext x
  simp only [stp,rg,Pi.add_apply,Pi.smul_apply,add_sub_cancel_left,Pi.zero_apply,sub_zero,
    nF_smul,abs_of_pos (dl_pos i)]

lemma chord_grid (H : LocalVariation) (ha : MonoT r a) (hb : MonoT r b) (hν : IntType ν)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    val ν r ((1-u) • a + u • b) ≤ (1-u)*val ν r a + u*val ν r b := by
  have hm := (ha.smul (sub_nonneg.mpr hu.2)).add (hb.smul hu.1)
  refine le_of_tendsto_of_tendsto (val_rg hm hν)
    (((val_rg ha hν).const_mul (1-u)).add ((val_rg hb hν).const_mul u)) (Eventually.of_forall fun i => ?_)
  have eq : rg (dl i) ((1-u) • a + u • b) = line (rg (dl i) a) (rg (dl i) b) u := by
    unfold rg line
    module
  dsimp only
  rw [eq]
  exact chord H (rg_PDT ha (dl_pos i)) (rg_PDT hb (dl_pos i)) hν u hu

lemma val_smp (hν : IntType ν) {q : ℝ → KM 1} (hq : q ∈ QP 1) :
    Tendsto (fun i => val ν i (smp i q)) atTop (𝓝 (gnu Vpm mupm ν q)) := by
  obtain ⟨T,hT⟩ := QP.wpath hq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := dl_tendsto.const_mul ((1 : ℕ) * (T - trK (q 0)))
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  rw [Real.norm_eq_abs]
  exact (gnu_lip finSet_pm unitV_pm hν.1 (stp_QP (hT.monoT i)) hq).trans (L1d_smp_self hT i)

end Ising

/-- The finite-grid test implies convexity for all bounded right-continuous
paths, including paths with singular increments. -/
theorem bmConvFact_of_localVariation (H : Ising.LocalVariation) : BMConvFact := by
  intro ν hν
  refine ⟨convex_QP, fun a ha b hb x y hx hy hxy => ?_⟩
  have hm := convex_QP ha hb hx hy hxy
  obtain ⟨_,hA⟩ := QP.wpath ha
  obtain ⟨_,hB⟩ := QP.wpath hb
  refine le_of_tendsto_of_tendsto (Ising.val_smp hν hm)
    (((Ising.val_smp hν ha).const_mul x).add ((Ising.val_smp hν hb).const_mul y)) (Eventually.of_forall fun i => ?_)
  have h := Ising.chord_grid H (hA.monoT i) (hB.monoT i) hν y ⟨hy,by linarith⟩
  rw [show 1-y = x by linarith] at h
  exact h

end GaussianComparison.Cascade
