import GaussianComparison.Cascade.IsingRectangle

/-! Convexity of the change in constrained energy as a function of the
target magnetization when the root variance vanishes. -/
open GaussianComparison.Static Filter Topology MeasureTheory Finset
noncomputable section
namespace GaussianComparison.Cascade.Ising
variable {r i j : ℕ} {x y : ℕ → ℝ} {a b c : ℝ}

def law (a : ℝ) : Field := ![(1-a)/2,(1+a)/2]
abbrev interior := Set.Ioo (-1:ℝ) 1
def fieldAt (x : ℕ → ℝ) (r : ℕ) (a : ℝ) := center (opt (law a) r x)
def cost (x : ℕ → ℝ) (r : ℕ) (a : ℝ) := energy (law a) r x

lemma law_int (ha : a ∈ interior) : IntType (law a) := by
  have p : ∀ i, 0 < law a i := by
    intro i; fin_cases i <;> simp [law] <;> linarith [ha.1,ha.2]
  exact ⟨⟨fun i => (p i).le,by simp [Fin.sum_univ_two,law]; ring⟩,p⟩

lemma centered (hx : x ∈ Mono1 r) (hz : x 0 = 0) (hi : i ≤ r)
    (C : Curve r i 0 (grid r x)) (ha : a ∈ interior) :
    C.m (fieldAt x r a) = a ∧ C.v (fieldAt x r a) = level (law a) r x i := by
  have := branch_prob r
  have e := root_mean (law_int ha) hx
  have f := root_level (law a) hx hi
  have hs : Same r (grid r x) (grid r x) := fun _ _ _ => rfl
  simp only [C.mean _ (mono_grid hx) hs,C.value (Nat.zero_le i) _ (mono_grid hx) hs,
    state_root,sd_zero,hz,Real.sqrt_zero,mul_zero,zero_mul,zero_add,integral_const,
    probReal_univ,one_smul] at e f
  refine ⟨e.trans ?_,f.symm⟩
  simp [law]; ring

lemma level_turn (hx : x ∈ Mono1 r) (hz : x 0 = 0) (hi : i ≤ r)
    (ha : a ∈ interior) (hc : c ∈ interior) (hab : a < b) (hbc : b < c) :
    0 ≤ (b-a)*(level (law c) r x i-level (law b) r x i) -
      (level (law b) r x i-level (law a) r x i)*(c-b) := by
  have hb : b ∈ interior := ⟨ha.1.trans hab,hbc.trans hc.2⟩
  obtain ⟨C⟩ := curve_exists (mono_grid hx) hi 0 (Nat.zero_le r)
  have A := centered hx hz hi C ha
  have B := centered hx hz hi C hb
  have D := centered hx hz hi C hc
  have M : Monotone C.m := C.shape.mono
  have h := C.shape.turn (fieldAt x r a) (fieldAt x r b) (fieldAt x r c)
    (M.reflect_lt (by rwa [A.1,B.1])).le (M.reflect_lt (by rwa [B.1,D.1])).le
  simpa only [area,A.1,A.2,B.1,B.2,D.1,D.2] using h

def gapCost (x y : ℕ → ℝ) (r : ℕ) (a : ℝ) := cost y r a - cost x r a

lemma gap_turn (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) (hz : x 0 = 0) (hz' : y 0 = 0)
    (hxy : ∀ k ≤ r, x k ≤ y k)
    (ha : a ∈ interior) (hc : c ∈ interior) (hab : a < b) (hbc : b < c) :
    0 ≤ (b-a)*(gapCost x y r c-gapCost x y r b) -
      (gapCost x y r b-gapCost x y r a)*(c-b) := by
  have hb : b ∈ interior := ⟨ha.1.trans hab,hbc.trans hc.2⟩
  let z := fun (t : ℝ) (k : ℕ) => (1-t)*x k+t*y k
  let f := fun t => (b-a)*(cost (z t) r c-cost (z t) r b) -
    (cost (z t) r b-cost (z t) r a)*(c-b)
  have Z (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : z t ∈ Mono1 r := mono_line hx hy h
  have C (u : ℝ) (hu : u ∈ interior) : ContinuousOn (fun t => cost (z t) r u) (Set.Icc 0 1) :=
    energy_cont Z (fun k => by unfold z; fun_prop) (law_int hu)
  suffices f 0 ≤ f 1 by
    have e : z 0 = x := by funext k; simp [z]
    have e' : z 1 = y := by funext k; simp [z]
    unfold f at this; rw [e,e'] at this
    unfold gapCost; linarith only [this]
  refine descent f one_pos (((C c hc).sub (C b hb)).const_mul _ |>.sub
    (((C b hb).sub (C a ha)).mul_const _)) ?_
  intro t ht
  have h := Z t ⟨ht.1.le,ht.2⟩
  have h' := Z (t/2) ⟨by linarith [ht.1],by linarith [ht.1,ht.2]⟩
  have D (u : ℝ) (hu : u ∈ interior) := derivative h h' (law_int hu)
  have E (w : ℝ) : (fun k => z t k + w * (z (t/2) k - z t k)) = z (t+w*(t/2-t)) := by
    funext k; unfold z; ring
  simp_rw [E] at D
  refine ⟨t/2,⟨by linarith [ht.1],by linarith [ht.1]⟩,_,?_,
    (((D c hc).sub (D b hb)).const_mul (b-a)).sub (((D b hb).sub (D a ha)).mul_const (c-b))⟩
  simp only [← mul_sub,← sum_sub_distrib,mul_sum,sum_mul]
  refine sum_nonpos fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have F : z (t/2) k - z t k ≤ 0 := by unfold z; nlinarith [ht.1,hxy k hk']
  have T := level_turn h (by simp [z,hz,hz']) hk' ha hc hab hbc
  linarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (dl_pos r).le F) T]

lemma field_limit (hx : x ∈ Mono1 r) (ha : a ∈ interior) {s : ℕ → ℝ}
    (hs : ∀ n, s n ∈ interior) (ht : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun n => fieldAt x r (s n)) atTop (𝓝 (fieldAt x r a)) := by
  have H := stp_QP (mono_grid hx)
  have he (u) (hu : u ∈ interior) : IsFstar Vpm mupm (law u) (stp r (grid r x)) (opt (law u) r x) :=
    dgnu_isFstar finSet_pm unitV_pm H (law_int hu)
  have hc : Continuous law := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [law] <;> fun_prop
  have hn := nrm_tendsto finSet_pm unitV_pm H (law_int ha)
    (fun n => (law_int (hs n)).1) (fun _ => H) (hc.continuousAt.tendsto.comp ht)
    (by simp [L1d,nF,frob])
    (Eventually.of_forall fun n => he _ (hs n)) (he _ ha)
  have hf := ((tendsto_pi_nhds.mp hn 1).sub (tendsto_pi_nhds.mp hn 0)).div_const 2
  simpa only [fieldAt,center,nrm,add_sub_add_right_eq_sub] using hf

lemma field_support (hx : x ∈ Mono1 r) (ha : a ∈ interior) (hb : b ∈ interior) :
    (b-a)*fieldAt x r a ≤ cost x r b - cost x r a := by
  have H := stp_QP (mono_grid hx)
  have h := le_gnu finSet_pm unitV_pm (law_int hb).1 H (opt (law a) r x)
  have e : cost x r a = valF Vpm mupm (law a) (stp r (grid r x)) (opt (law a) r x) :=
    gnu_eq_val finSet_pm unitV_pm H (law_int ha).1 (dgnu_isFstar finSet_pm unitV_pm H (law_int ha))
  rw [e]
  change _ ≤ cost x r b at h
  simp only [valF,Fin.sum_univ_two] at h ⊢
  unfold fieldAt center
  simp [law] at h ⊢
  linarith only [h]

attribute [local irreducible] fieldAt cost
set_option maxHeartbeats 800000 in
theorem field_spread (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) (hz : x 0 = 0) (hz' : y 0 = 0)
    (hxy : ∀ k ≤ r, x k ≤ y k)
    (ha : a ∈ interior) (hb : b ∈ interior) (hab : a < b) :
    fieldAt y r a-fieldAt x r a ≤ fieldAt y r b-fieldAt x r b := by
  let d := fun n : ℕ => (b-a) / ((n:ℝ)+1+1)
  have hd (n) : 0 < d n ∧ d n < b-a := by
    unfold d
    exact ⟨div_pos (sub_pos.mpr hab) (by positivity),
      div_lt_self (sub_pos.mpr hab) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)⟩
  have ht : Tendsto d atTop (𝓝 0) := by
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul (b-a)
    simpa [d,Function.comp_def,div_eq_mul_inv] using H
  have A (n) : a+d n ∈ interior := ⟨by linarith [ha.1,(hd n).1], by linarith [hb.2,(hd n).2]⟩
  have B (n) : b-d n ∈ interior := ⟨by linarith [ha.1,(hd n).2], by linarith [hb.2,(hd n).1]⟩
  have hA := field_limit hx ha A (by simpa using ht.const_add a)
  have hB := field_limit hx hb B (by simpa using ht.const_sub b)
  refine le_of_tendsto_of_tendsto (hA.const_sub _) (hB.const_sub _) (Eventually.of_forall fun n => ?_)
  dsimp only
  have F := gap_turn hx hy hz hz' hxy ha hb (show a < a+d n by linarith [(hd n).1]) (by linarith [(hd n).2])
  have G := gap_turn hx hy hz hz' hxy ha hb (show a < b-d n by linarith [(hd n).2]) (by linarith [(hd n).1])
  have U := field_support hx (A n) ha
  have V := field_support hx (B n) hb
  have W := field_support hy ha (A n)
  have X := field_support hy hb (B n)
  unfold gapCost at F G
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hab) (hd n).1)
  linarith only [F,G,mul_nonneg (sub_pos.mpr hab).le (sub_nonneg.mpr U),
    mul_nonneg (sub_pos.mpr hab).le (sub_nonneg.mpr V),mul_nonneg (sub_pos.mpr hab).le (sub_nonneg.mpr W),
    mul_nonneg (sub_pos.mpr hab).le (sub_nonneg.mpr X)]

end GaussianComparison.Cascade.Ising
