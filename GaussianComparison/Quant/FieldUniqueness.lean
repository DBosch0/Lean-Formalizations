import GaussianComparison.Quant.ScaleUniqueness

/-! Uniqueness for indexed integral equations with a single loss of radius. -/
namespace GaussianComparison.Quant.FieldUniqueness
open Filter Set MeasureTheory ScaleUniqueness
noncomputable section
variable {I : Type*} {X F : ℝ → I → ℂ} {S : ℝ → Set I} {r R T C M : ℝ}

def size (S : ℝ → Set I) (X : ℝ → I → ℂ) (u t : ℝ) :=
  ⨆ i : S u, ‖X t i‖

structure Comparison (S : ℝ → Set I) (X F : ℝ → I → ℂ) (r R T C M : ℝ) : Prop where
  gap : r < R
  pos : 0 < C
  cap : 0 ≤ M
  bound : ∀ u ∈ Icc r R, ∀ t ∈ Icc 0 T, ∀ i ∈ S u, ‖X t i‖ ≤ M
  speed : ∀ u ∈ Icc r R, ∀ t ∈ Icc 0 T, ∀ i ∈ S u, ‖F t i‖ ≤ M
  integral : ∀ u ∈ Icc r R, ∀ i ∈ S u, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
    X b i-X a i = ∫ t in a..b, F t i
  loss : ∀ u ∈ Icc r R, ∀ v ∈ Icc r R, u < v → ∀ t ∈ Icc 0 T, ∀ i ∈ S u,
    ‖F t i‖ ≤ C/(v-u)*size S X v t
  extend : ∀ a ∈ Icc 0 T, size S X r a = 0 → ∀ u ∈ Icc r R, ∀ i ∈ S u, X a i = 0

variable (h : Comparison S X F r R T C M)
include h

theorem lower {u t : ℝ} (hu : u ∈ Icc r R) (ht : t ∈ Icc 0 T) {i : I} (hi : i ∈ S u) :
    ‖X t i‖ ≤ size S X u t := by
  have hb : BddAbove (Set.range fun j : S u => ‖X t j‖) := by
    refine ⟨M,?_⟩
    rintro _ ⟨j,rfl⟩
    exact h.bound u hu t ht j j.property
  exact le_ciSup (f:=fun j : S u => ‖X t j‖) hb ⟨i,hi⟩

theorem increment {u a b : ℝ} (hu : u ∈ Icc r R) (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) (hab : a ≤ b) {i : I} (hi : i ∈ S u) :
    ‖X b i-X a i‖ ≤ M*(b-a) := by
  rw [h.integral u hu i hi a ha b hb]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g:=fun _ => M) hab ?_
    intervalIntegrable_const).trans_eq ?_
  · filter_upwards with t ht
    exact h.speed u hu t ⟨ha.1.trans ht.1.le,ht.2.trans hb.2⟩ _ hi
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem continuous {u : ℝ} (hu : u ∈ Icc r R) : ContinuousOn (size S X u) (Icc 0 T) := by
  suffices LipschitzOnWith ⟨M,h.cap⟩ (size S X u) (Icc 0 T) from this.continuousOn
  have aux (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      size S X u b ≤ M*dist a b+size S X u a := by
    have hn : 0 ≤ size S X u a := Real.iSup_nonneg fun _ => norm_nonneg _
    have hm := h.cap
    apply Real.iSup_le _ (by positivity)
    intro i
    refine (norm_le_norm_sub_add (X b i) (X a i)).trans
      (add_le_add ?_ (lower h hu ha i.property))
    rw [Real.dist_eq]
    rcases le_total a b with hab|hab
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)]
      exact increment h hu ha hb hab i.property
    rw [norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact increment h hu hb ha hab i.property
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro a ha b hb
  rw [Real.dist_eq (size S X u a),abs_le]
  have he := aux b a hb ha
  rw [dist_comm] at he
  change - (M * dist a b) ≤ _ ∧ _ ≤ M * dist a b
  constructor <;> linarith [aux a b ha hb]

theorem unique (h0 : ∀ i ∈ S r, X 0 i = 0) (t : ℝ) (ht : t ∈ Icc 0 T)
    (u : ℝ) (hu : u ∈ Icc r R) (i : I) (hi : i ∈ S u) : X t i = 0 := by
  refine h.extend t ht (restart (D:=size S X) (M:=M) h.pos h.gap ?_ ?_ t ht) u hu i hi
  · exact le_antisymm (Real.iSup_le (fun j : S r => by rw [h0 j j.property,norm_zero])
      le_rfl) (Real.iSup_nonneg fun _ => norm_nonneg _)
  intro a ha he
  have he' := h.extend a ha he
  have hm : MapsTo (fun b => a+b) (Icc 0 (T-a)) (Icc 0 T) := by
    intro b hb
    exact ⟨add_nonneg ha.1 hb.1,by linarith [hb.2]⟩
  have hc (v) (hv : v ∈ Icc r R) :
      ContinuousOn (fun b => size S X v (a+b)) (Icc 0 (T-a)) :=
    (continuous h hv).comp (by fun_prop) hm
  refine ⟨h.gap,h.pos,h.cap,hc,fun v hv b hb =>
    ⟨Real.iSup_nonneg fun _ => norm_nonneg _,Real.iSup_le
      (fun j => h.bound v hv _ (hm hb) j j.property) h.cap⟩,?_⟩
  intro v hv w hw hvw b hb
  have hi' : IntervalIntegrable (fun s => size S X w (a+s)) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb.1]
    exact (hc w hw).mono (Icc_subset_Icc le_rfl hb.2)
  have hp : 0 ≤ C/(w-v) := div_nonneg h.pos.le (sub_nonneg.mpr hvw.le)
  apply Real.iSup_le
  · intro j
    have hj := h.integral v hv j j.property a ha _ (hm hb)
    rw [he' v hv j j.property,sub_zero] at hj
    rw [hj]
    have hshift := intervalIntegral.integral_comp_add_left (a:=0) (b:=b)
      (fun t => F t j) a
    rw [add_zero] at hshift
    rw [← hshift,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hb.1 ?_ (hi'.const_mul _)
    filter_upwards with s hs
    exact h.loss v hv w hw hvw _ (hm ⟨hs.1.le,hs.2.trans hb.2⟩) j j.property
  exact mul_nonneg hp (intervalIntegral.integral_nonneg hb.1
    (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _))

end
end GaussianComparison.Quant.FieldUniqueness
