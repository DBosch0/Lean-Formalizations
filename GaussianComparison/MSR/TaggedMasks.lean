import GaussianComparison.MSR.Masks
import GaussianComparison.W2.Tagged

open MeasureTheory ProbabilityTheory Filter Topology Finset GaussianComparison.Gauss
open GaussianComparison.Bridge
noncomputable section
namespace GaussianComparison.MSR.MaskPop
open SGDPop
set_option linter.unusedSectionVars false
variable {M : ℕ}

private def bit (b : Bool) (x : ℝ) :=
  if b then max 0 (min 1 x) else 1 - max 0 (min 1 x)

private def gate (q : Pat M) (x : EuclideanSpace ℝ (TI M)) :=
  ∏ t, bit (q t) (x (Sum.inl t))

private lemma gc (q : Pat M) : Continuous (gate q) := by
  refine continuous_finsetProd _ fun t _ => ?_
  unfold bit
  split_ifs <;> fun_prop

private lemma gb (q : Pat M) (x) : gate q x ∈ Set.Icc (0:ℝ) 1 := by
  have b (v : Bool) (r : ℝ) : bit v r ∈ Set.Icc (0:ℝ) 1 := by
    have h := le_max_left (0:ℝ) (min 1 r)
    have h' := max_le zero_le_one (min_le_left (1:ℝ) r)
    cases v <;> simp only [bit,Set.mem_Icc,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith
  refine ⟨prod_nonneg fun _ _ => (b _ _).1,?_⟩
  calc gate q x ≤ ∏ _t : Fin M, (1:ℝ) := by
          unfold gate
          gcongr <;> first | exact fun _ _ => (b _ _).1 | exact (b _ _).2
       _ = 1 := by simp

private lemma gu (x : EuclideanSpace ℝ (TI M)) : ∑ q, gate q x = 1 := by
  unfold gate
  rw [← Fintype.prod_sum (fun t v => bit v (x (Sum.inl t)))]
  exact prod_eq_one fun t _ => by simp [bit]

private lemma gate_eq {x : EuclideanSpace ℝ (TI M)} {r : Pat M} (q : Pat M)
    (hx : ∀ t, x (Sum.inl t) = bv (r t)) :
    gate q x = if r = q then 1 else 0 := by
  have h (u v : Bool) : bit v (bv u) = if u = v then 1 else 0 := by
    cases u <;> cases v <;> norm_num [bit,bv]
  by_cases e : r = q
  · subst r; simp [gate,hx,h]
  rw [ite_eq_right e]
  obtain ⟨t,ht⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ t) (by simp [hx,h,ht])

private lemma dmft_gate (D : MaskPop) (πL πR : Measure (Pat M))
    [IsProbabilityMeasure πL] [IsProbabilityMeasure πR] (q : Pat M) :
    ∫ x, gate q x ∂(D.sgd πL πR).dmft = πR.real {q} := by
  let S := D.sgd πL πR
  have := D.pw
  have := S.pR
  have hm : Measurable fun p : Inp M × EuclideanSpace ℝ (SK M) => πs M (S.effR p.1 p.2) :=
    (πs M).continuous.measurable.comp
      (S.pop.FR.continuous_sol (-(S.pop.α • S.pop.fp.χL))).measurable
  rw [dmft_eq,integral_map hm.aemeasurable (gc q).aestronglyMeasurable]
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (SK M)) (S.α • S.pop.fp.QL)
  have he : ∀ᵐ p ∂S.PR.prod G, gate q (πs M (S.effR p.1 p.2)) =
      (if p.1.2 = q then 1 else 0) := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae S.noise_off.2] with p hp
    exact gate_eq q (fun t => S.eff_P p.1 hp t)
  rw [integral_congr_ae he]
  change ∫ p, (if p.1.2 = q then (1:ℝ) else 0) ∂(D.μw.prod πR).prod G = _
  rw [MeasureTheory.integral_fun_fst (f := fun x : ℝ × Pat M => if x.2 = q then (1:ℝ) else 0),MeasureTheory.integral_fun_snd (f := fun x : Pat M => if x = q then (1:ℝ) else 0),integral_fintype Integrable.of_finite]
  simp

section Single
open PopProb
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] (D : MaskPop) (N : Measure ((ι → Pat M) × (κ → Pat M)))
  [IsProbabilityMeasure N]

private abbrev Raw (ι κ : Type*) [Fintype ι] [Fintype κ] (M : ℕ) :=
  (((ι → Pat M) × (κ → Pat M)) × ((ι → ℝ) × (κ → ℝ))) × (Fin (NC ι κ (SK M) + 1) → ℝ)

private def raw := (N.prod ((Measure.pi fun _ : ι => D.μy).prod
  (Measure.pi fun _ : κ => D.μw))).prod (gaussPi (NC ι κ (SK M) + 1))

private def push (r : Raw ι κ M) := Ts (zip r.1,r.2)

private lemma mp_push : MeasurePreserving push (raw D N) (Ps ι κ (D.law N)) := by
  have := D.py
  have := D.pw
  have h : MeasurePreserving zip (N.prod ((Measure.pi fun _ : ι => D.μy).prod
      (Measure.pi fun _ : κ => D.μw))) (D.law N) := ⟨measurable_zip,rfl⟩
  exact (mp_Ts (D.law N)).comp (h.prod (MeasurePreserving.id _))

private lemma pull {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    {f : A → B} (h : MeasurePreserving f μ ν) {g : B → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma raw_gate (S : SGDPop M) (r : Raw ι κ M) (j : κ) (q : Pat M) :
    gate q (S.trv (push r) j) = if r.1.1.2 j = q then 1 else 0 := gate_eq q (fun _ => rfl)


set_option maxHeartbeats 900000 in
private lemma gated_swap (S : SGDPop M) (i j : κ) (q : Pat M)
    (g : (κ → EuclideanSpace ℝ (TI M)) → ℝ) (hg : Continuous g) :
    (∫ ω, gate q (S.trv ω i) * gate q (S.trv ω j) * g (S.trv ω) ∂Ps ι κ (D.law N)) =
    ∫ ω, gate q (S.trv ω i) * gate q (S.trv ω j) * g (S.trv ω ∘ Equiv.swap i j) ∂Ps ι κ (D.law N) := by
  have := D.py
  have := D.pw
  let σ := Equiv.swap i j
  let perm := fun r : Raw ι κ M =>
    ((r.1.1,(r.1.2.1,r.1.2.2 ∘ σ)),r.2 ∘ permC (K := SK M) (1 : Equiv.Perm ι) σ)
  have mp : MeasurePreserving perm (raw D N) (raw D N) :=
    ((MeasurePreserving.id N).prod ((MeasurePreserving.id _).prod (mp_comp_perm D.μw σ))).prod
      (mp_comp_perm _ (permC 1 σ))
  have h (ρ : Equiv.Perm κ) : Measurable fun ω : Ωs ι κ M =>
      gate q (S.trv ω i) * gate q (S.trv ω j) * g (S.trv ω ∘ ρ) :=
    ((((gc q).comp (S.continuous_trv i)).mul ((gc q).comp (S.continuous_trv j))).mul
      (hg.comp (continuous_pi fun r => S.continuous_trv (ρ r)))).measurable
  erw [← pull (mp_push D N) (h 1),← pull (mp_push D N) (h σ)]
  erw [← pull mp ((h 1).comp (mp_push D N).measurable)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  change gate q (S.trv (push (perm r)) i) * gate q (S.trv (push (perm r)) j) *
    g (S.trv (push (perm r))) = gate q (S.trv (push r) i) * gate q (S.trv (push r) j) *
    g (S.trv (push r) ∘ σ)
  simp only [raw_gate,perm]
  by_cases hi : r.1.1.2 i = q
  · by_cases hj : r.1.1.2 j = q
    · have eq : r.1.1.2 ∘ σ = r.1.1.2 := by
        ext k
        by_cases e : k = i
        · subst k; simp [σ,hi,hj]
        by_cases e' : k = j
        · subst k; simp [σ,hi,hj]
        rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne e e']
      have ee : push (perm r) = Ts (permΩ (1 : Equiv.Perm ι) σ (zip r.1,r.2)) := by
        have ez : (zip (perm r).1).2 = (zip r.1).2 ∘ σ := by
          funext k
          exact Prod.ext rfl (congrFun eq k).symm
        exact congrArg Ts (Prod.ext (Prod.ext rfl ez) rfl)
      have e : S.trv (push (perm r)) = S.trv (push r) ∘ σ := by
        funext k
        rw [ee,Function.comp_apply,push,trv_Ts,trv_Ts,S.pop.rows_perm]
        rfl
      rw [show S.trv (push ((r.1.1,(r.1.2.1,r.1.2.2 ∘ σ)),r.2 ∘ permC (K := SK M)
        (1 : Equiv.Perm ι) σ)) = _ from e]
    · simp [hj]
  · simp [hi]

private lemma gate_prob (S : SGDPop M) {m : ℕ} (e : Fin m → κ) (q : Fin m → Pat M) :
    (∫ ω, ∏ j, gate (q j) (S.trv ω (e j)) ∂Ps ι κ (D.law N)) =
    N.real {r | r.2 ∘ e = q} := by
  have := D.py
  have := D.pw
  let A := {r : (ι → Pat M) × (κ → Pat M) | r.2 ∘ e = q}
  have mp : MeasurePreserving (fun r : Raw ι κ M => r.1.1) (raw D N) N :=
    measurePreserving_fst.comp measurePreserving_fst
  have eq : N.real A = ∫ r, A.indicator (fun _ => (1:ℝ)) r.1.1 ∂raw D N := by
    erw [pull mp (measurable_const.indicator (Set.toFinite A).measurableSet),integral_indicator_one
      (Set.toFinite A).measurableSet]
  have hm : Measurable fun ω : Ωs ι κ M => ∏ j, gate (q j) (S.trv ω (e j)) :=
    Finset.measurable_prod _ fun j _ => ((gc _).comp (S.continuous_trv _)).measurable
  rw [← pull (mp_push D N) hm,eq]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [raw_gate,Set.indicator,A,Set.mem_ofPred_eq]
  split_ifs with h
  · exact prod_eq_one fun j _ => ite_eq_left (congrFun h j)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

end Single


variable {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (κ n)] [∀ n, Nonempty (ι n)] [∀ n, Nonempty (κ n)]
  {D : MaskPop} {πL πR : Measure (Pat M)} [IsProbabilityMeasure πL] [IsProbabilityMeasure πR]
  {N : ∀ n, Measure ((ι n → Pat M) × (κ n → Pat M))} [∀ n, IsProbabilityMeasure (N n)]

/-- The mask law can be arbitrary. Only the prescribed tuple of patterns has to
converge to independent draws, in addition to the two empirical frequency limits. -/
theorem masks_tagged (Z : SGDPop.Grow D.α ι κ) (hM : 0 < M) (hN : Freqs πL πR N)
    {m : ℕ} (e : ∀ n, Fin m → κ n) (he : ∀ n, Function.Injective (e n))
    (tags : ∀ q : Fin m → Pat M, Tendsto (fun n => (N n).real {r | r.2 ∘ e n = q})
      atTop (𝓝 (∏ j, πR.real {q j}))) :
    Tendsto (fun n => W2.tupPM (Ps (ι n) (κ n) (D.law (N n)))
      (fun ω j => (D.sgd πL πR).trv ω (e n j))) atTop (𝓝 (W2.piPM (D.sgd πL πR).dmft m)) := by
  let S := D.sgd πL πR
  refine W2.tagged_weak (Y := fun n (ω : Ωs (ι n) (κ n) M) => S.trv ω)
    (fun n i => (S.continuous_trv i).measurable) (Grow.sizes (D := S) Z hM).hp he
    (fun n => gated_swap D (N n) S) gc gb ?_ gu ?_
  · exact fun g hc hb => (masks_weak Z hM hN).1 g 1 hc.measurable hb (ae_of_all _ fun _ => hc.continuousAt)
  · intro q
    simp_rw [gate_prob, dmft_gate]
    exact tags q
end GaussianComparison.MSR.MaskPop

