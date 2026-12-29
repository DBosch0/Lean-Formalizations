import GaussianComparison.Cascade.IsingLimit
import GaussianComparison.Cascade.IsingShift

/-! Recover the reverse order of the two indices by integrating around
a rectangle, using only first derivatives from within the cone. -/
open GaussianComparison.Static Filter Topology Finset
noncomputable section
namespace GaussianComparison.Cascade.Ising

def Earlier : Prop :=
  ∀ (ν : Field), IntType ν → ∀ (r : ℕ), 0 < r → ∀ (x y : ℕ → ℝ), x ∈ Mono1 r → y ∈ Mono1 r →
    ∀ j ≤ r, x j ≤ y j → (∀ k ≤ r, k ≠ j → x k = y k) →
      ∀ i < j, level ν r y i ≤ level ν r x i

variable {r i j : ℕ} {x y : ℕ → ℝ} {ν : Field}
def Controls (r i j : ℕ) : Prop :=
  ∀ (ν : Field), IntType ν → ∀ (x y : ℕ → ℝ), x ∈ Mono1 r → y ∈ Mono1 r →
    x j ≤ y j → (∀ k ≤ r, k ≠ j → x k = y k) → level ν r y i ≤ level ν r x i

private def bump (x : ℕ → ℝ) (i : ℕ) (u : ℝ) (k : ℕ) := x k + if k = i then u else 0

private lemma raised (hx : x ∈ Mono1 r) {u : ℝ} (hu : 0 ≤ u)
    (hb : i < r → x i + u ≤ x (i+1)) : bump x i u ∈ Mono1 r := by
  refine ⟨add_nonneg hx.1 (by split <;> simp [hu]),fun k hk => ?_⟩
  unfold bump
  split_ifs with h h'
  · omega
  · subst k; simpa using hb hk
  · linarith [hx.2 k hk]
  · simpa using hx.2 k hk

private lemma partialD (hν : IntType ν) (hi : i ≤ r) {u v : ℝ}
    (hu : bump x i u ∈ Mono1 r) (hv : bump x i v ∈ Mono1 r) :
    HasDerivWithinAt (fun t : ℝ => energy ν r (bump x i (u+t*(v-u))))
      (dl r * ((v-u)*level ν r (bump x i u) i)) (Set.Ici 0) 0 := by
  have H := derivative hu hv hν
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)) (fun k _ hk => by simp [bump,hk])] at H
  have e (t : ℝ) : (fun k => bump x i u k + t * (bump x i v k - bump x i u k)) =
      bump x i (u+t*(v-u)) := by funext k; unfold bump; split <;> ring
  simp_rw [e] at H
  simpa only [bump,ite_true,add_sub_add_left_eq_sub] using H

private lemma rect (H : Controls r j i) (hν : IntType ν) (hj : j < i) (hi : i ≤ r)
    {T u : ℝ} (ht : 0 < T) (hu : 0 ≤ u)
    (h : ∀ t ∈ Set.Icc 0 T, bump x j t ∈ Mono1 r)
    (h' : ∀ t ∈ Set.Icc 0 T, bump (bump x i u) j t ∈ Mono1 r) :
    energy ν r (bump (bump x j T) i u) - energy ν r (bump x j T) ≤
      energy ν r (bump x i u) - energy ν r x := by
  let z := bump x i u
  have comm : bump (bump x j T) i u = bump z j T := by
    funext k; unfold z bump; ring
  have E (w : ℕ → ℝ) : bump w j 0 = w := by funext k; simp [bump]
  have C (w : ℕ → ℝ) (hw : ∀ t ∈ Set.Icc 0 T, bump w j t ∈ Mono1 r) :=
    energy_cont hw (fun k => by unfold bump; split <;> fun_prop) hν
  suffices energy ν r (bump x j 0) - energy ν r (bump z j 0) ≤
      energy ν r (bump x j T) - energy ν r (bump z j T) by
    rw [E,E] at this
    rw [comm]; unfold z at *; linarith
  refine descent (fun t => energy ν r (bump x j t) - energy ν r (bump z j t)) ht
    ((C x h).sub (C z h')) ?_
  intro t ht'
  have a : t ∈ Set.Icc 0 T := ⟨ht'.1.le,ht'.2⟩
  have b : t/2 ∈ Set.Icc 0 T := ⟨by linarith [a.1],by linarith [a.1,a.2]⟩
  have L := H ν hν _ _ (h t a) (h' t a)
    (by simp [bump,hu]) (fun k _ hk => by simp [bump,hk])
  refine ⟨t/2,⟨by linarith [ht'.1],by linarith [ht'.1]⟩,_,?_,
    (partialD hν (hj.le.trans hi) (h t a) (h _ b)).sub
      (partialD hν (hj.le.trans hi) (h' t a) (h' _ b))⟩
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonpos_left L (by linarith [ht'.1])) (dl_pos r).le)

private lemma reverse (H : Controls r j i) (hν : IntType ν) (hj : j < i) (hi : i ≤ r)
    (hx : x ∈ Mono1 r) {T d : ℝ} (ht : 0 < T) (hd : 0 < d)
    (hu : i < r → x i + d ≤ x (i+1)) (hy : bump x j T ∈ Mono1 r) :
    level ν r (bump x j T) i ≤ level ν r x i := by
  have P (t : ℝ) (a : t ∈ Set.Icc 0 T) : bump x j t ∈ Mono1 r := by
    refine raised hx a.1 fun h => ?_
    have e := hy.2 j h
    simp [bump] at e
    linarith [a.2]
  have Q (t : ℝ) (a : t ∈ Set.Icc 0 T) (u : ℝ) (b : u ∈ Set.Icc 0 d) :
      bump (bump x j t) i u ∈ Mono1 r := by
    refine raised (P t a) b.1 fun h => ?_
    simp only [bump,ite_eq_right (show i ≠ j by omega),ite_eq_right (show i+1 ≠ j by omega),add_zero]
    linarith [hu h,b.2]
  have E (w : ℕ → ℝ) (l : ℕ) : bump w l 0 = w := by funext k; simp [bump]
  have D (w : ℕ → ℝ) (hw : w ∈ Mono1 r) (hw' : bump w i d ∈ Mono1 r) :
      Tendsto (slope (fun t => energy ν r (bump w i (t*d))) 0) (𝓝[>] 0)
        (𝓝 (dl r * (d*level ν r w i))) := by
    have h := partialD hν hi (show bump w i 0 ∈ Mono1 r by rwa [E]) hw'
    simp only [sub_zero,zero_add,E] at h
    rwa [← hasDerivWithinAt_Ioi_iff_Ici,hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi] at h
  have B : d ∈ Set.Icc 0 d := ⟨hd.le,le_rfl⟩
  have h1 := D _ hy (Q T ⟨ht.le,le_rfl⟩ d B)
  have h2 := D _ hx (raised hx hd.le hu)
  apply le_of_mul_le_mul_left _ hd
  apply le_of_mul_le_mul_left _ (dl_pos r)
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
  have b : s*d ∈ Set.Icc 0 d := ⟨mul_nonneg hs.1.le hd.le, mul_le_of_le_one_left hd.le hs.2⟩
  rw [slope_def_field,slope_def_field]
  simp only [zero_mul,E,sub_zero]
  refine div_le_div_of_nonneg_right (rect H hν hj hi ht b.1 P ?_) hs.1.le
  intro t a
  rw [show bump (bump x i (s*d)) j t = bump (bump x j t) i (s*d) by funext k; unfold bump; ring]
  exact Q t a _ b

theorem Controls.reverse (H : Controls r j i) (h : j < i) (hi : i ≤ r) : Controls r i j := by
  intro ν hν x y hx hy hle he
  have hn := h.ne'
  rcases hle.eq_or_lt with e|e
  · rw [level_eq (x := x) (y := y) (r := r) (fun k hk => by
      by_cases a : k = j
      · rwa [a]
      exact he k hk a)]
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  let z := fun (w : ℕ → ℝ) (n k : ℕ) => w k + k*d n
  have M (w : ℕ → ℝ) (hw : w ∈ Mono1 r) (n : ℕ) (k : ℕ) (hk : k < r) :
      z w n k + d n ≤ z w n (k+1) := by
    unfold z; push_cast; linarith [hw.2 k hk]
  have dp (n) : 0 < d n := by unfold d; positivity
  have Z (w : ℕ → ℝ) (hw : w ∈ Mono1 r) (n : ℕ) : z w n ∈ Mono1 r :=
    ⟨by simpa [z] using hw.1,fun k hk => (le_add_of_nonneg_right (dp n).le).trans (M w hw n k hk)⟩
  have L (w : ℕ → ℝ) (hw : w ∈ Mono1 r) := level_limit hν hw hi (Z _ hw) (by
    intro k
    simpa [z,d] using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (k:ℝ)).const_add (w k)))
  refine le_of_tendsto_of_tendsto (L y hy) (L x hx) (Eventually.of_forall fun n => ?_)
  have eq (k : ℕ) (hk : k ≤ r) : z y n k = bump (z x n) j (y j - x j) k := by
    unfold bump z
    split
    · subst k; ring
    · rename_i hne; rw [he k hk hne,add_zero]
  dsimp only
  rw [level_eq eq]
  exact Ising.reverse H hν h hi (Z _ hx n) (sub_pos.mpr e) (dp n) (M _ hx n i)
    ⟨by rw [← eq _ (Nat.zero_le r)]; exact (Z _ hy n).1,fun k hk => by
      rw [← eq k hk.le,← eq (k+1) hk]; exact (Z _ hy n).2 k hk⟩

theorem Earlier.offDiagonal (H : Earlier) : OffDiagonal := by
  intro ν hν r hr x y hx hy j hj hle he i hi hn
  rcases hn.lt_or_gt with h|h
  · exact H ν hν r hr x y hx hy j hj hle he i h
  exact Controls.reverse (r := r) (j := j) (i := i)
    (fun μ hμ u v hu hv hl he' => H μ hμ r hr u v hu hv i hi hl he' j h)
    h hi ν hν x y hx hy hle he

end GaussianComparison.Cascade.Ising

namespace GaussianComparison.Cascade

theorem bmConvFact_of_earlier (h : Ising.Earlier) : BMConvFact :=
  bmConvFact_of_offDiagonal h.offDiagonal

end GaussianComparison.Cascade
