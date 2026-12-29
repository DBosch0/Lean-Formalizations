import GaussianComparison.Cascade.IsingLevels

/-! Convexity from comparison of level averages at the largest height gap.
Clip positive gaps first, then reverse the profiles and clip again. -/
open Filter Topology Finset
noncomputable section
namespace GaussianComparison.Cascade.Ising

def ComparisonAt (r : ℕ) : Prop :=
  ∀ (ν : Field), IntType ν → ∀ (x y : ℕ → ℝ), x ∈ Mono1 r → y ∈ Mono1 r →
    ∀ i ≤ r, 0 < x i - y i → (∀ j ≤ r, x j - y j ≤ x i - y i) →
      level ν r y i ≤ level ν r x i

def LevelComparison : Prop := ∀ r, ComparisonAt r
variable {r : ℕ} {x y : ℕ → ℝ} {ν : Field}

def lo (x y : ℕ → ℝ) (t : ℝ) (i : ℕ) := min (x i) ((x i+y i+t)/2)
def hi (x y : ℕ → ℝ) (t : ℝ) (i : ℕ) := max (y i) ((x i+y i-t)/2)

lemma lo_mono (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) {t : ℝ} (ht : 0 ≤ t) :
    lo x y t ∈ Mono1 r := by
  refine ⟨le_min hx.1 (by linarith [hx.1,hy.1]),fun i h => min_le_min (hx.2 i h) ?_⟩
  linarith [hx.2 i h,hy.2 i h]

lemma hi_mono (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) (t : ℝ) : hi x y t ∈ Mono1 r := by
  refine ⟨hy.1.trans (le_max_left _ _),fun i h => max_le_max (hy.2 i h) ?_⟩
  linarith [hx.2 i h,hy.2 i h]

private lemma values {a b t : ℝ} (h : a-b ≤ t) :
    min a ((a+b+t)/2) = a ∧ max b ((a+b-t)/2) = b :=
  ⟨min_eq_left (by linarith),max_eq_left (by linarith)⟩

private lemma active {a b t : ℝ} (h : t ≤ a-b) :
    min a ((a+b+t)/2) = (a+b+t)/2 ∧ max b ((a+b-t)/2) = (a+b-t)/2 :=
  ⟨min_eq_right (by linarith),max_eq_right (by linarith)⟩

private lemma gap (x y : ℕ → ℝ) (t : ℝ) (i : ℕ) : lo x y t i - hi x y t i ≤ t := by
  unfold lo hi
  linarith [min_le_right (x i) ((x i+y i+t)/2),le_max_right (y i) ((x i+y i-t)/2)]

private lemma grid_eq {a b : ℕ → ℝ} (h : ∀ i ≤ r, a i = b i) : energy ν r a = energy ν r b := by
  have e : grid r a = grid r b := by
    funext i; simp only [grid,h _ (min_le_right i r)]
  rw [energy,energy,e]

private lemma local_segment (x y : ℕ → ℝ) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Set.Ioo 0 t, ∀ i ≤ r, x i-y i < t → x i-y i ≤ s := by
  have h : ∀ᶠ s in 𝓝[<] t, ∀ i ∈ range (r+1), x i-y i < t → x i-y i ≤ s := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    by_cases e : x i-y i < t
    · filter_upwards [Ioo_mem_nhdsLT e] with s hs using fun _ => hs.1.le
    exact Eventually.of_forall fun _ h => (e h).elim
  obtain ⟨s,hs,hh⟩ := (h.and (Ioo_mem_nhdsLT ht)).exists
  exact ⟨s,hh,fun i hi => hs i (mem_range.mpr (Nat.lt_succ_of_le hi))⟩

attribute [local irreducible] energy level
set_option maxHeartbeats 450000 in
private lemma clip_deriv (H : ComparisonAt r) (hν : IntType ν)
    (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) {s t : ℝ} (hs : s ∈ Set.Ioo 0 t)
    (he : ∀ i ≤ r, x i-y i < t → x i-y i ≤ s) :
    ∃ v : ℝ, v ≤ 0 ∧ HasDerivWithinAt (fun u : ℝ =>
      energy ν r (lo x y (t+u*(s-t))) + energy ν r (hi x y (t+u*(s-t)))) v (Set.Ici 0) 0 := by
  have ht := hs.1.trans hs.2
  have hl := derivative (lo_mono hx hy ht.le) (lo_mono hx hy hs.1.le) hν
  have hh := derivative (hi_mono hx hy t) (hi_mono hx hy s) hν
  have hsum := hl.add hh
  refine ⟨_, ?_, hsum.congr_of_eventuallyEq ?_ ?_⟩
  · rw [← mul_add,← sum_add_distrib]
    refine mul_nonpos_of_nonneg_of_nonpos (dl_pos _).le (sum_nonpos fun i hi' => ?_)
    have hi0 := Nat.le_of_lt_succ (mem_range.mp hi')
    rcases lt_or_ge (x i-y i) t with h|h
    · simp only [lo,hi,(values h.le).1,(values h.le).2,(values (he i hi0 h)).1,(values (he i hi0 h)).2]
      simp
    have e : lo x y t i - hi x y t i = t := by
      unfold lo hi; rw [(active h).1,(active h).2]; ring
    have hc := H ν hν _ _ (lo_mono hx hy ht.le) (hi_mono hx hy t) i hi0
      (by rw [e];exact ht) (fun j _ => (gap x y t j).trans_eq e.symm)
    have el : lo x y s i - lo x y t i = (s-t)/2 := by
      unfold lo; rw [(active h).1,(active (hs.2.le.trans h)).1]; ring
    have eh : hi x y s i - hi x y t i = -(s-t)/2 := by
      unfold hi; rw [(active h).2,(active (hs.2.le.trans h)).2]; ring
    rw [el,eh]
    linarith only [mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr hc)]
  filter_upwards [Ico_mem_nhdsGE (show (0:ℝ) < 1 by norm_num)] with u hu
  have hu1 : s ≤ t+u*(s-t) := by nlinarith [hu.2,hs.2]
  have hu2 : t+u*(s-t) ≤ t := by nlinarith [hu.1,hs.2]
  simp only [Pi.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply grid_eq
    intro i hi'
    unfold lo
    rcases lt_or_ge (x i-y i) t with h|h
    · rw [(values h.le).1,(values (he i hi' h)).1,(values ((he i hi' h).trans hu1)).1]; ring
    rw [(active h).1,(active (hs.2.le.trans h)).1,(active (hu2.trans h)).1]; ring
  · apply grid_eq
    intro i hi'
    unfold hi
    rcases lt_or_ge (x i-y i) t with h|h
    · rw [(values h.le).2,(values (he i hi' h)).2,(values ((he i hi' h).trans hu1)).2]; ring
    rw [(active h).2,(active (hs.2.le.trans h)).2,(active (hu2.trans h)).2]; ring

  · simp [Pi.add_apply]
lemma descent (f : ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn f (Set.Icc 0 T))
    (h : ∀ t ∈ Set.Ioc 0 T, ∃ s ∈ Set.Ioo 0 t, ∃ v : ℝ, v ≤ 0 ∧
      HasDerivWithinAt (fun u : ℝ => f (t+u*(s-t))) v (Set.Ici 0) 0) :
    f 0 ≤ f T := by
  by_contra! hbad
  let e := (f 0 - f T)/(2*T)
  have he : 0 < e := div_pos (by linarith) (by positivity)
  have heq : e*(2*T) = f 0 - f T := div_mul_cancel₀ _ (by positivity)
  let g := fun t => f t + e*t
  have hg : ContinuousOn g (Set.Icc 0 T) := hc.add (continuous_const.mul continuous_id).continuousOn
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,Set.left_mem_Icc.mpr hT.le⟩ hg
  have ht0 : 0 < t := by
    refine ht.1.lt_of_ne ?_
    rintro rfl
    have hh : g 0 ≤ g T := hm (Set.right_mem_Icc.mpr hT.le)
    unfold g at hh; linarith
  obtain ⟨s,hs,v,hv,hd⟩ := h t ⟨ht0,ht.2⟩
  have hd' : HasDerivWithinAt (fun u : ℝ => g (t+u*(s-t))) (v+e*(s-t)) (Set.Ici 0) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => e*(t+u*(s-t))) (e*(s-t)) 0 := by
      simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (s-t)).const_add t).const_mul e)
    exact hd.add h1.hasDerivWithinAt
  rw [← hasDerivWithinAt_Ioi_iff_Ici,hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi] at hd'
  have hn : 0 ≤ v+e*(s-t) := by
    refine ge_of_tendsto hd' ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with u hu
    have h1 : t+u*(s-t) ∈ Set.Icc (0:ℝ) T := by
      constructor
      · nlinarith [hu.2,hs.1,hs.2]
      · nlinarith [hu.1,hs.2,ht.2]
    rw [slope_def_field]
    simp only [zero_mul,add_zero,sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hm h1)) hu.1.le
  linarith [mul_neg_of_pos_of_neg he (sub_neg.mpr hs.2)]

theorem clip (H : ComparisonAt r) (hν : IntType ν) (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) :
    energy ν r (lo x y 0) + energy ν r (hi x y 0) ≤ energy ν r x + energy ν r y := by
  let T := 1 + ∑ i ∈ range (r+1), |x i-y i|
  have hT : 0 < T := by unfold T; positivity
  have hg (i : ℕ) (h : i ≤ r) : x i-y i ≤ T := by
    have h1 := single_le_sum (f := fun j => |x j-y j|) (s := range (r+1))
      (fun j _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le h))
    unfold T; linarith [le_abs_self (x i-y i)]
  have l : energy ν r (lo x y T) = energy ν r x := grid_eq fun i h => (values (hg i h)).1
  have p : energy ν r (hi x y T) = energy ν r y := grid_eq fun i h => (values (hg i h)).2
  rw [← l,← p]
  refine descent (fun t => energy ν r (lo x y t) + energy ν r (hi x y t)) hT ?_ ?_
  · exact (energy_cont (S := Set.Icc 0 T) (z := lo x y) (fun _ ht => lo_mono hx hy ht.1) (by intro i; unfold lo; fun_prop) hν).add
      (energy_cont (S := Set.Icc 0 T) (z := hi x y) (fun t _ => hi_mono hx hy t) (by intro i; unfold hi; fun_prop) hν)
  intro t ht
  obtain ⟨s,hs,he⟩ := local_segment x y r ht.1
  exact ⟨s,hs,clip_deriv H hν hx hy hs he⟩

theorem midpoint (H : ComparisonAt r) (hν : IntType ν) (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) :
    2 * energy ν r (fun i => (x i+y i)/2) ≤ energy ν r x + energy ν r y := by
  have h := clip H hν (hi_mono hx hy 0) (lo_mono hx hy le_rfl)
  have e : lo (hi x y 0) (lo x y 0) 0 = (fun i => (x i+y i)/2) ∧
      hi (hi x y 0) (lo x y 0) 0 = (fun i => (x i+y i)/2) := by
    constructor <;> funext i <;> simp only [lo,hi,add_zero,sub_zero] <;>
      simp only [min_def,max_def] <;> split_ifs <;> linarith
  rw [e.1,e.2,add_comm (energy ν r (hi x y 0))] at h
  rw [two_mul]
  exact h.trans (clip H hν hx hy)

lemma mono_line (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (fun i => (1-t)*x i+t*y i) ∈ Mono1 r :=
  ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1) (mul_nonneg ht.1 hy.1),
    fun i hi' => add_le_add (mul_le_mul_of_nonneg_left (hx.2 i hi') (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hy.2 i hi') ht.1)⟩

theorem interpolate (H : ComparisonAt r) (hν : IntType ν) (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    energy ν r (fun i => (1-t)*x i+t*y i) ≤ (1-t)*energy ν r x + t*energy ν r y := by
  let z := fun u i => (1-u)*x i+u*y i
  have hc := energy_cont (S := Set.Icc 0 1) (z := z) (fun _ hu => mono_line hx hy hu)
    (by intro i; unfold z; fun_prop) hν
  have h := chord_of_second_difference _ hc
  have h0 : z 0 = x := by funext i; simp [z]
  have h1 : z 1 = y := by funext i; simp [z]
  rw [h0,h1] at h
  refine h ?_ t ht
  intro u hu e he
  let d := min u (1-u)
  have hd : 0 < d := lt_min hu.1 (sub_pos.mpr hu.2)
  have hl : d ≤ u := min_le_left _ _
  have hr : u+d ≤ 1 := by linarith [show d ≤ 1-u from min_le_right _ _]
  have hm := midpoint H hν (mono_line hx hy (t := u-d) ⟨by linarith, by linarith⟩)
    (mono_line hx hy (t := u+d) ⟨by linarith, hr⟩)
  have eq : (fun i => (z (u-d) i + z (u+d) i)/2) = z u := by funext i; unfold z; ring
  change 2 * energy ν r (fun i => (z (u-d) i + z (u+d) i)/2) ≤ _ at hm
  rw [eq] at hm
  exact ⟨d,hd,hl,hr,hm.trans (le_add_of_nonneg_right (by positivity))⟩

end GaussianComparison.Cascade.Ising

namespace GaussianComparison.Cascade
open Ising

/-- It suffices to compare the two level averages at a largest positive
height gap, without taking any second derivatives. -/
theorem bmConvFact_of_levelComparison (H : LevelComparison) : BMConvFact := by
  intro ν hν
  refine ⟨convex_QP, fun a ha b hb x y hx hy hxy => ?_⟩
  have hm := convex_QP ha hb hx hy hxy
  obtain ⟨_,hA⟩ := QP.wpath ha
  obtain ⟨_,hB⟩ := QP.wpath hb
  obtain ⟨_,hM⟩ := QP.wpath hm
  refine le_of_tendsto_of_tendsto (val_smp hν hm)
    (((val_smp hν ha).const_mul x).add ((val_smp hν hb).const_mul y)) (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [← energy_eq ν (hM.monoT i),← energy_eq ν (hA.monoT i),← energy_eq ν (hB.monoT i)]
  have hs {q : Ising.Grid} (hq : MonoT i q) : (fun j => q j 0 0) ∈ Mono1 i :=
    ⟨psd_diag_nonneg hq.1 _,fun j hj => sub_nonneg.mp (psd_diag_nonneg (hq.2 j hj) 0)⟩
  have h := interpolate (H i) hν (hs (hA.monoT i)) (hs (hB.monoT i)) (t := y) ⟨hy,by linarith⟩
  rw [show 1-y = x by linarith] at h
  exact h

end GaussianComparison.Cascade
