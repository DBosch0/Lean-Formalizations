import GaussianComparison.Cascade.MatrixPoincare
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix

/-! Pass the box estimate to Lebesgue measure. -/
open MeasureTheory Matrix Finset Filter Topology
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw.Box
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J]
local notation "X" => J → ℝ
local notation "S" => C((X),ℝ)
local notation "V" => I → ℝ
local notation "M" => Matrix I I ℝ

private lemma positive {l r : ℝ} (hl : l ≤ r) {f : S} (hf : ∀ x, 0 ≤ f x)
    {is : List J} (hn : is.Nodup) (x : X) :
    0 ≤ integrate l r is f x ∧
    ENNReal.ofReal (integrate l r is f x) =
      lmarginal (fun _ : J => volume.restrict (Set.Ioc l r)) is.toFinset
        (fun x => ENNReal.ofReal (f x)) x := by
  induction is generalizing x with
  | nil => simp [integrate,hf]
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    let F (z : ℝ) := integrate l r is f (Function.update x i z)
    have hc : Continuous F := by
      apply (integrate l r is f).continuous.comp
      refine continuous_pi fun j => ?_
      by_cases he : j = i
      · subst j; simp; exact continuous_id
      · simp [Function.update_of_ne he]; exact continuous_const
    have h0 (z : ℝ) : 0 ≤ F z := (ih hn _).1
    have he : integrate l r (i::is) f x = ∫ z in Set.Ioc l r, F z :=
      intervalIntegral.integral_of_le hl
    rw [he,List.toFinset_cons,lmarginal_insert _ f.continuous.measurable.ennreal_ofReal
      (by simpa)]
    refine ⟨integral_nonneg h0,?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall h0)]
    exact lintegral_congr fun z => (ih hn _).2

private def region (n : ℕ) : Set (X) :=
  Set.univ.pi fun _ => Set.Ioc (-(n+1 : ℝ)) (n+1 : ℝ)

private lemma exhaust_pos {f : S} (hf : ∀ x, 0 ≤ f x) (hi : Integrable f) (x : X) :
    Tendsto (fun n : ℕ => integrate (-(n+1 : ℝ)) (n+1) univ.toList f x) atTop
      (𝓝 (∫ a, f a)) := by
  have hu : (⋃ n, region (J := J) n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨n,hn⟩ := exists_nat_gt ‖a‖
    refine Set.mem_iUnion.mpr ⟨n,fun j _ => ?_⟩
    have hj := abs_lt.mp ((Real.norm_eq_abs _).symm.le.trans_lt ((norm_le_pi_norm a j).trans_lt hn))
    exact ⟨by linarith [hj.1],by linarith [hj.2]⟩
  have hm : Monotone (region (J := J)) := by
    intro n m h a ha j hj
    exact Set.Ioc_subset_Ioc (by gcongr) (by gcongr) (ha j hj)
  have he := tendsto_setIntegral_of_monotone (s := region)
    (fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioc) hm hi.integrableOn
  rw [hu,setIntegral_univ] at he
  apply he.congr'
  filter_upwards with n
  obtain ⟨h0,h1⟩ := positive (show -(n+1 : ℝ) ≤ n+1 by linarith) hf univ.nodup_toList x
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf) h0).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hf),h1,
    region,show (volume : Measure (X)) = Measure.pi (fun _ => volume) from rfl,
    Measure.restrict_pi_pi, lintegral_eq_lmarginal_univ x,toList_toFinset]


theorem exhaust {f : S} (hi : Integrable f) (x : X) :
    Tendsto (fun n : ℕ => integrate (-(n+1 : ℝ)) (n+1) univ.toList f x) atTop
      (𝓝 (∫ a, f a)) := by
  let p : S := ⟨fun a => max (f a) 0, f.continuous.max continuous_const⟩
  have hp : Integrable p := hi.pos_part
  have hn : Integrable (⇑(p - f)) := hp.sub hi
  have h := (exhaust_pos (f := p) (fun _ => le_max_right _ _) hp x).sub
    (exhaust_pos (f := p-f) (fun _ => sub_nonneg.mpr (le_max_left _ _)) hn x)
  simp only [ContinuousMap.sub_apply, integral_sub hp hi,map_sub,sub_sub_cancel] at h
  exact h

omit [DecidableEq J] [DecidableEq I] in
private lemma mean_pos (G : I → I → S) (hp : ∀ x, (mat G x).PosDef)
    (hi : ∀ a b, Integrable (G a b)) :
    (Matrix.of fun i j => ∫ x, G i j x).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · ext i j
    simp only [conjTranspose_apply,of_apply,star_trivial]
    exact integral_congr_ae (Eventually.of_forall fun a => by
      simpa [mat] using congrArg (fun m : M => m i j) (hp a).isHermitian.eq)
  · intro v hv
    let q (x : X) := star v ⬝ᵥ mat G x *ᵥ v
    have hq (x : X) : 0 < q x := (hp x).dotProduct_mulVec_pos hv
    have cq : Continuous q := by
      simp only [q,dotProduct,mat,mulVec,of_apply]
      fun_prop
    have iq (i : I) : Integrable (fun x => star v i * (mat G x *ᵥ v) i) :=
      (integrable_finsetSum _ fun j _ => (hi i j).mul_const (v j)).const_mul _
    have h := integral_pos_of_integrable_nonneg_ne_zero cq
      (integrable_finsetSum _ fun i _ => iq i) (fun x => (hq x).le) (hq 0).ne'
    unfold q dotProduct at h
    rw [integral_finsetSum _ fun i _ => iq i] at h
    have e (i : I) : (∫ x, (mat G x *ᵥ v) i) =
        ((Matrix.of fun i j => ∫ x, G i j x) *ᵥ v) i := by
      simp only [mat,mulVec,dotProduct,of_apply]
      rw [integral_finsetSum _ fun j _ => (hi i j).mul_const (v j)]
      simp only [integral_mul_const]
    simp_rw [integral_const_mul,e] at h
    exact h

private lemma pass {A : ℕ → M} {B : ℕ → (V)} {T : M} {m : V}
    (pt : T.PosDef) (ha : Tendsto A atTop (𝓝 T)) (hm : Tendsto B atTop (𝓝 m))
    (pa : ∀ n, (A n).PosDef)
    {g : ℕ → ℝ} {y : ℝ} (hlim : Tendsto g atTop (𝓝 y))
    (hs : ∀ n, ∃ c : V, A n *ᵥ c = B n ∧ g n ≤ c ⬝ᵥ A n *ᵥ c) :
    ∃ c : V, T *ᵥ c = m ∧ y ≤ c ⬝ᵥ m := by
  have ht' : ContinuousAt Ring.inverse T.det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ pt.det_pos.ne'
  have htend : Tendsto (fun n => (A n)⁻¹) atTop (𝓝 T⁻¹) :=
    (continuousAt_matrix_inv T ht').tendsto.comp ha
  have hd : Tendsto (fun n => (A n)⁻¹ *ᵥ B n) atTop (𝓝 (T⁻¹ *ᵥ m)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine tendsto_finsetSum _ fun j _ => ?_
    have he : Continuous (fun U : M => U i j) := continuous_id.matrix_elem i j
    exact ((he.tendsto _).comp htend).mul (tendsto_pi_nhds.mp hm j)
  have hp : Tendsto (fun n => ((A n)⁻¹ *ᵥ B n) ⬝ᵥ B n) atTop (𝓝 ((T⁻¹ *ᵥ m) ⬝ᵥ m)) := by
    exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp hd i).mul (tendsto_pi_nhds.mp hm i)
  refine ⟨T⁻¹ *ᵥ m,?_,?_⟩
  · rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp pt.isUnit),one_mulVec]
  refine le_of_tendsto_of_tendsto hlim hp (Eventually.of_forall fun n => ?_)
  obtain ⟨c,hc,hle⟩ := hs n
  simp only [← hc, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (pa n).isUnit),
    one_mulVec]
  exact hle


/-- The same constant correction for all of Euclidean space. -/
theorem eliminate_volume (G : I → I → S) (H : J → I → I → S) (K : J → J → I → I → S)
    (hp : ∀ x, (mat G x).PosDef)
    (hg : ∀ j a b, Partial j (G a b) (H j a b))
    (hh : ∀ j k a b, Partial j (H k a b) (K j k a b))
    (b : I → S) (d : J → I → S) (h : S)
    (hb : ∀ j a, Partial j (b a) (d j a))
    (ht : Test G H K univ.toList b d h)
    (ig : ∀ a b, Integrable (G a b)) (ib : ∀ a, Integrable (b a)) (ih : Integrable h) :
    ∃ c : V, (Matrix.of fun i j => ∫ x, G i j x) *ᵥ c = (fun i => ∫ x, b i x) ∧
      (∫ x, h x) ≤ c ⬝ᵥ (fun i => ∫ x, b i x) := by
  let L (n : ℕ) := integrate (J := J) (-(n+1 : ℝ)) (n+1) univ.toList
  let A (n : ℕ) := mat (fun i j => L n (G i j)) 0
  let B (n : ℕ) (i : I) := L n (b i) 0
  let T := Matrix.of fun i j => ∫ x, G i j x
  let m (i : I) := ∫ x, b i x
  have pt : T.PosDef := mean_pos G hp ig
  have ha : Tendsto A atTop (𝓝 T) := by
    have hc : Continuous (fun g : I → I → ℝ => Matrix.of g) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    have ht' : Tendsto (fun n i j => L n (G i j) 0) atTop
        (𝓝 (fun i j => ∫ x, G i j x)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => exhaust (ig i j) 0
    exact (hc.tendsto _).comp ht'
  have hm : Tendsto B atTop (𝓝 m) := tendsto_pi_nhds.mpr fun i => exhaust (ib i) 0
  have hl (n : ℕ) : -(n+1 : ℝ) < n+1 := by linarith
  have pa (n : ℕ) : (A n).PosDef := pos hp (hl n) univ.toList 0
  exact pass pt ha hm pa (exhaust ih 0)
    (fun n => eliminate G H K (hl n) hp hg hh univ.nodup_toList b d h hb ht 0)
/-- Matrix-weighted Poincaré on Euclidean space. The hypothesis curv is the
contracted curvature inequality with the inverse written as a linear
system. -/
theorem poincare_volume
    (G : I → I → S) (H : J → I → I → S) (K : J → J → I → I → S)
    (hp : ∀ x, (mat G x).PosDef)
    (hg : ∀ j a b, Partial j (G a b) (H j a b))
    (hh : ∀ j k a b, Partial j (H k a b) (K j k a b))
    (hs : ∀ x j, (mat (H j) x).IsHermitian)
    (hm : ∀ x i j (u v : V), u ⬝ᵥ mat (K i j) x *ᵥ v = v ⬝ᵥ mat (K j i) x *ᵥ u)
    (s : Finset J)
    (curv : ∀ x (u : J → (V)) (w : V),
      mat G x *ᵥ w = ∑ j, mat (H j) x *ᵥ u j →
      (∑ j ∈ s, u j ⬝ᵥ mat G x *ᵥ u j) +
      (∑ j, ∑ k, u j ⬝ᵥ mat (K j k) x *ᵥ u k) ≤ w ⬝ᵥ mat G x *ᵥ w)
    (f : (X) → (V)) (df : J → (X) → (V))
    (cf : Continuous f) (cd : ∀ j, Continuous (df j))
    (hf : ∀ j (x : X) (t : ℝ), HasDerivAt (fun z => f (Function.update x j z))
      (df j (Function.update x j t)) t)
    (hz : ∀ j ∉ s, ∀ x, df j x = 0)
    (ig : ∀ i j, Integrable (G i j))
    (ib : ∀ i, Integrable (fun x => (mat G x *ᵥ f x) i))
    (ifv : Integrable fun x => f x ⬝ᵥ mat G x *ᵥ f x)
    (idv : ∀ j, Integrable fun x => df j x ⬝ᵥ mat G x *ᵥ df j x) :
    ∃ c : V, (∫ x, (f x - c) ⬝ᵥ mat G x *ᵥ (f x - c)) ≤
      ∑ j, ∫ x, df j x ⬝ᵥ mat G x *ᵥ df j x := by
  let b (i : I) : S := ⟨fun a => (mat G a *ᵥ f a) i, by
    simp only [mat,mulVec,dotProduct,of_apply]; fun_prop⟩
  let d (j : J) (i : I) : S :=
    ⟨fun a => (mat (H j) a *ᵥ f a + mat G a *ᵥ df j a) i, by
      simp only [mat,mulVec,dotProduct,of_apply,Pi.add_apply]; fun_prop⟩
  let h := energy G f cf - ∑ j, energy G (df j) (cd j)
  have hb (j : J) (i : I) : Partial j (b i) (d j i) := by
    intro a t
    exact hasDerivAt_pi.mp (Interval.mv (G := fun z => mat G (Function.update a j z))
      (H := mat (H j) (Function.update a j t)) (fun m n => hg j m n a t) (hf j a t)) i
  have ht : Test G H K univ.toList b d h := by
    refine test_of G H K hm univ.nodup_toList b d h ?_
    intro a u y hy
    simp only [toList_toFinset] at hy ⊢
    simp only [h,ContinuousMap.sub_apply,ContinuousMap.sum_apply,energy,ContinuousMap.coe_mk]
    exact square (hp a) (fun j => mat (H j) a) (hs a) (fun j k => mat (K j k) a)
      s (f a) (fun j => df j a) u y (fun j hj => hz j hj a) hy (curv a u)

  have ih : Integrable h := by
    change Integrable (fun x => h x)
    simp only [h,ContinuousMap.sub_apply,ContinuousMap.sum_apply,energy,ContinuousMap.coe_mk]
    exact ifv.sub (integrable_finsetSum _ fun j _ => idv j)
  obtain ⟨c,he,hle⟩ := eliminate_volume G H K hp hg hh b d h hb ht ig ib ih
  refine ⟨c,?_⟩
  let m := fun i => ∫ x, b i x
  have idot (u : (X) → (V)) (hu : ∀ i, Integrable fun x => u x i) :
      Integrable (fun x => c ⬝ᵥ u x) ∧
      (∫ x, c ⬝ᵥ u x) = c ⬝ᵥ (fun i => ∫ x, u x i) := by
    have ha (i : I) : Integrable fun x => c i * u x i := (hu i).const_mul _
    refine ⟨integrable_finsetSum _ (fun i _ => ha i),?_⟩
    unfold dotProduct
    rw [integral_finsetSum _ fun i _ => ha i]
    simp only [integral_const_mul]
  have im (i : I) : Integrable (fun x => (mat G x *ᵥ c) i) :=
    integrable_finsetSum _ fun j _ => (ig i j).mul_const (c j)
  have em : (fun i => ∫ x, (mat G x *ᵥ c) i) = m := by
    change _ = (fun i => ∫ x, b i x)
    rw [← he]
    funext i
    simp only [mat,mulVec,dotProduct,of_apply]
    rw [integral_finsetSum _ fun j _ => (ig i j).mul_const (c j)]
    simp only [integral_mul_const]
  obtain ⟨i1,e1⟩ := idot (fun x => mat G x *ᵥ f x) ib
  obtain ⟨i2,e2⟩ := idot (fun x => mat G x *ᵥ c) im
  rw [em] at e2
  have expand (x : X) : (f x - c) ⬝ᵥ mat G x *ᵥ (f x - c) =
      f x ⬝ᵥ mat G x *ᵥ f x - 2 * (c ⬝ᵥ mat G x *ᵥ f x) + c ⬝ᵥ mat G x *ᵥ c := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      symm _ (hp x).isHermitian (f x) c]
    ring
  simp_rw [expand]
  rw [integral_add (f := fun x => f x ⬝ᵥ mat G x *ᵥ f x - 2 * (c ⬝ᵥ mat G x *ᵥ f x)) (ifv.sub (i1.const_mul 2)) i2, integral_sub ifv (i1.const_mul 2),
    integral_const_mul,e1,e2]
  simp only [h, ContinuousMap.sub_apply, ContinuousMap.sum_apply,energy,ContinuousMap.coe_mk] at hle
  rw [integral_sub ifv (integrable_finsetSum _ fun j _ => idv j),
    integral_finsetSum _ fun j _ => idv j] at hle
  simp only [m,b,ContinuousMap.coe_mk] at hle ⊢
  linarith only [hle]
end GaussianComparison.Cascade.FixedLaw.Box
