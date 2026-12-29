import GaussianComparison.Cascade.IsingStep
/-! Approximate a convex observable of the mean from below by a finite
collection of supporting lines. Adding the next line from left to right
adds a positive multiple of a positive part. -/
open MeasureTheory Real Filter
noncomputable section
namespace GaussianComparison.Cascade.Ising

def call (t u : ℝ) := max (u-t) 0

inductive Portfolio : (ℝ → ℝ) → Prop
  | line (a b : ℝ) : Portfolio (fun u => a+b*u)
  | add {f : ℝ → ℝ} (hf : Portfolio f) (t b : ℝ) (hb : 0 ≤ b) :
    Portfolio (fun u => f u + b*call t u)

variable (Q : Profile)

private lemma support (s : ℝ) : ∃ a b : ℝ, |b| ≤ 2 ∧
    a+b*Q.m s = Q.v s ∧ ∀ t, a+b*Q.m t ≤ Q.v t := by
  obtain ⟨b,hb⟩ := Q.shape.support s
  have H (t : ℝ) : Q.v s - b*Q.m s + b*Q.m t ≤ Q.v t := by
    rcases le_total s t with h|h
    · have h' := (hb s t h).2 le_rfl; dsimp at h'; linarith
    have h' := (hb t s h).1 le_rfl; dsimp at h'; linarith
  refine ⟨Q.v s-b*Q.m s,b,abs_le.mpr ⟨?_,?_⟩,by ring,H⟩
  · have h := (abs_le.mp (Q.shape.inc (s-1) s (by linarith))).1
    dsimp at h
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (Q.strict (show s-1 < s by linarith)))
    linarith only [H (s-1),h]
  have h := (abs_le.mp (Q.shape.inc s (s+1) (by linarith))).2
  dsimp at h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (Q.strict (show s < s+1 by linarith)))
  linarith only [H (s+1),h]

private lemma combine {f : ℝ → ℝ} {a b c d t : ℝ} (hf : Portfolio f)
    (h : ∀ u, a+b*u ≤ f u) (ht : ∀ u, t ≤ u → f u = a+b*u)
    (hb : b ≤ d) (he : c+d*t ≤ a+b*t) :
    Portfolio (fun u => max (f u) (c+d*u)) := by
  have E (u : ℝ) : max (f u) (c+d*u) = f u + max ((c-a)+(d-b)*u) 0 := by
    rcases le_total u t with l|l
    · have e := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hb)
      rw [max_eq_left (by linarith [h u]),max_eq_right (by linarith),add_zero]
    rw [ht u l]; simp only [max_def] ; split_ifs <;> linarith
  rcases hb.eq_or_lt with e|e
  · have H : (fun u => max (f u) (c+d*u)) = f := by
      subst d
      funext u; exact max_eq_left (by linarith [h u])
    rwa [H]
  have H : (fun u => max (f u) (c+d*u)) =
      fun u => f u + (d-b)*call ((a-c)/(d-b)) u := by
    funext u
    rw [E,call,mul_max_of_nonneg _ _ (sub_nonneg.mpr hb),mul_zero,mul_sub,
      mul_div_cancel₀ _ (sub_pos.mpr e).ne']
    congr 2; ring
  rw [H]
  exact hf.add _ _ (sub_nonneg.mpr hb)

private lemma polygon (S : Finset ℝ) (hS : S.Nonempty) :
    ∃ (f : ℝ → ℝ) (s a b : ℝ), Portfolio f ∧ (∀ t, f (Q.m t) ≤ Q.v t) ∧
      (∀ w ∈ S, ∀ t, Q.v w - 2*|Q.m t-Q.m w| ≤ f (Q.m t)) ∧
      (∀ u, a+b*u ≤ f u) ∧ (∀ u, Q.m s ≤ u → f u = a+b*u) ∧ f (Q.m s) = Q.v s ∧ s ∈ S := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp at hS
  | insert w S hw ih =>
    obtain ⟨c,d,hd,he,H⟩ := support Q w
    have B (t) : Q.v w - 2*|Q.m t-Q.m w| ≤ c+d*Q.m t := by
      have h := (abs_le.mp (show |d*(Q.m t-Q.m w)| ≤ 2*|Q.m t-Q.m w| by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _))).1
      linarith
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨_,w,c,d,.line c d,H,by simpa using B,fun _ => le_rfl,fun _ _ => rfl,he,by simp⟩
    obtain ⟨f,s,a,b,hf,hU,hL,hA,hT,hs,hm⟩ := ih h
    have hsw := Q.strict (hw _ hm)
    have h1 := H s
    rw [← hs,hT _ le_rfl] at h1
    have h2 := hU w
    rw [← he,hT _ hsw.le] at h2
    have hb : b ≤ d := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hsw)
      linarith only [h1,h2]
    refine ⟨_,w,c,d,combine hf hA (t := Q.m s) hT hb h1,fun t => max_le (hU t) (H t),?_,
      fun _ => le_max_right _ _,?_,max_eq_right ((hU _).trans he.ge) |>.trans he,by simp⟩
    · intro u hu t
      rcases Finset.mem_insert.mp hu with rfl|e
      · exact (B t).trans (le_max_right _ _)
      exact (hL u e t).trans (le_max_left _ _)
    intro u hu
    apply max_eq_right
    rw [hT _ (hsw.le.trans hu)]
    linarith only [h2,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hb)]

theorem Profile.approx (ε : ℝ) (hε : 0 < ε) :
    ∃ f, Portfolio f ∧ ∀ t, f (Q.m t) ≤ Q.v t ∧ Q.v t ≤ f (Q.m t)+4*ε := by
  classical
  have h : TotallyBounded (Set.range Q.m) := by
    rw [Q.range_m]
    exact (isCompact_Icc (a := (-1:ℝ)) (b := 1)).totallyBounded.subset Set.Ioo_subset_Icc_self
  obtain ⟨S,hS,hf,hb⟩ := Metric.finite_approx_of_totallyBounded h ε hε
  let T := insert 0 (hf.toFinset.image (Function.invFun Q.m))
  obtain ⟨f,_,_,_,hp,hU,hL,_⟩ := polygon Q T ⟨0,by simp [T]⟩
  refine ⟨f,hp,fun t => ⟨hU t,?_⟩⟩
  obtain ⟨u,hu,hd⟩ := Set.mem_iUnion₂.mp (hb (Set.mem_range_self t))
  rw [Metric.mem_ball,Real.dist_eq] at hd
  let s := Function.invFun Q.m u
  have he : Q.m s = u := Function.invFun_eq (hS hu)
  have hl := hL s (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hu))) t
  rw [← he] at hd
  rcases le_total s t with l|l
  · have a := (abs_le.mp (Q.shape.inc s t l)).2
    dsimp at a; linarith [le_abs_self (Q.m t-Q.m s)]
  have a := (abs_le.mp (Q.shape.inc t s l)).1
  dsimp at a; linarith [neg_le_abs (Q.m t-Q.m s)]

variable {Q} {P : Profile} {μ ν : Measure Mark} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : Mark → ℝ}

private lemma call_int {f : Mark → ℝ} (hf : Integrable f μ) (k : ℝ) :
    Integrable (fun w => call k (f w)) μ := (hf.sub (integrable_const k)).sup (integrable_const 0)

private lemma compare_portfolio {f g : Mark → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    (he : ∫ w, f w ∂μ = ∫ w, g w ∂ν)
    (hc : ∀ k, (∫ w, call k (g w) ∂ν) ≤ ∫ w, call k (f w) ∂μ)
    {F : ℝ → ℝ} (h : Portfolio F) :
    Integrable (fun w => F (f w)) μ ∧ Integrable (fun w => F (g w)) ν ∧
    (∫ w, F (g w) ∂ν) ≤ ∫ w, F (f w) ∂μ := by
  induction h with
  | line a b =>
    refine ⟨(integrable_const _).add (hf.const_mul _),(integrable_const _).add (hg.const_mul _),?_⟩
    rw [integral_add (integrable_const _) (hg.const_mul _),integral_add (integrable_const _) (hf.const_mul _),
      integral_const_mul,integral_const_mul,he]
    simp
  | add h t b hb ih =>
    have u := (call_int hf t).const_mul b
    have v := (call_int hg t).const_mul b
    refine ⟨ih.1.add u,ih.2.1.add v,?_⟩
    rw [integral_add ih.2.1 v,integral_add ih.1 u,integral_const_mul,integral_const_mul]
    exact add_le_add ih.2.2 (mul_le_mul_of_nonneg_left (hc t) hb)

lemma Profile.integrable (P : Profile) (hX : Measurable X) :
    Integrable (fun w => P.m (X w)) μ ∧ Integrable (fun w => P.v (X w)) μ :=
  ⟨Integrable.of_bound (P.shape.meas.fst.comp hX).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (norm_eq_abs _).trans_le (P.bound _).1),
   Integrable.of_bound (P.shape.meas.snd.comp hX).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (norm_eq_abs _).trans_le (P.bound _).2)⟩

theorem Above.compare (h : Above P Q) (hX : Measurable X) (hY : Measurable Y)
    (he : ∫ w, P.m (X w) ∂μ = ∫ w, Q.m (Y w) ∂ν)
    (hc : ∀ k, (∫ w, call k (Q.m (Y w)) ∂ν) ≤ ∫ w, call k (P.m (X w)) ∂μ) :
    (∫ w, Q.v (Y w) ∂ν) ≤ ∫ w, P.v (X w) ∂μ := by
  by_contra! hbad
  let ε := ((∫ w, Q.v (Y w) ∂ν) - ∫ w, P.v (X w) ∂μ)/8
  obtain ⟨F,hF,hA⟩ := Q.approx ε (by unfold ε; linarith)
  obtain ⟨hf,hf'⟩ := P.integrable (μ := μ) hX
  obtain ⟨hg,hg'⟩ := Q.integrable (μ := ν) hY
  obtain ⟨u,v,b⟩ := compare_portfolio hf hg he hc hF
  have U := integral_mono u hf' (by
    intro w
    have e : P.m (X w) ∈ Set.range Q.m := by rw [Q.range_m,← P.range_m]; exact Set.mem_range_self _
    obtain ⟨t,ht⟩ := e
    dsimp; rw [← ht]
    exact (hA t).1.trans (h _ _ ht.symm))
  have V := integral_mono hg' (v.add (integrable_const (4*ε))) (fun w => (hA _).2)
  simp only [Pi.add_apply] at V
  rw [integral_add v (integrable_const _),integral_const,probReal_univ,one_smul] at V
  unfold ε at V
  linarith only [U,V,b,hbad]

def CallOrder : Prop :=
  ∀ (P Q : Profile), Cross P Q → ∀ σ z a b : ℝ, 0 ≤ σ → 0 ≤ z →
    P.finite σ z a → Q.finite σ z b →
    P.avg σ z P.m a = Q.avg σ z Q.m b → ∀ k,
      Q.avg σ z (fun t => call k (Q.m t)) b ≤ P.avg σ z (fun t => call k (P.m t)) a

theorem CallOrder.stepOrder (h : CallOrder) : StepOrder := by
  intro P Q hC hA σ z a b hσ hz hp hq he
  have := isProbabilityMeasure_tilted hp
  have := isProbabilityMeasure_tilted hq
  exact hA.compare (X := fun w => a+σ*w 0) (Y := fun w => b+σ*w 0)
    (by fun_prop) (by fun_prop) he (h P Q hC σ z a b hσ hz hp hq he)

end GaussianComparison.Cascade.Ising

namespace GaussianComparison.Cascade
theorem bmConvFact_of_callOrder (h : Ising.CallOrder) : BMConvFact :=
  bmConvFact_of_stepOrder h.stepOrder
end GaussianComparison.Cascade
