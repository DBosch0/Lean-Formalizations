/- Deterministic covering of all scales, including the last interval down
to zero. Bounds are first proved in the eigenvalues of XᵀX. -/
import GaussianComparison.Limit.EdgeNeighbours
open MeasureTheory Real Filter Topology Set Matrix Finset ProbabilityTheory
open GaussianComparison.Gauss GaussianComparison.Static
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Limit.Edge
variable {n p : ℕ} [NeZero p]
local notation "MatX" => Matrix (Fin n) (Fin p) ℝ

variable {D k t : ℝ}

/-- The final available scale includes all smaller widths. -/
def cell (D : ℝ) (n p : ℕ) (k : ℕ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | 1 ≤ (k:ℝ) ∧ (k:ℝ)^48 ≤ p ∧ ∃ i, (∀ j, Ridge.eig X i ≤ Ridge.eig X j) ∧
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/(k:ℝ)^20 ∧ (1 ≤ t*(k+1:ℝ)^20 ∨ (p:ℝ) < (k+1:ℝ)^48) ∧
      D*p*t/(k:ℝ)^8 < (neighbours (Ridge.eig X) i t).card}

omit [NeZero p] in
theorem cardinal {d : Fin p → ℝ} (i : Fin p) (ht : 0 ≤ t) :
    (neighbours d i t).card + 1 = (univ.filter (fun j => d j-d i ≤ t)).card := by
  let S := univ.filter (fun j => d j-d i ≤ t)
  have he : neighbours d i t = S.erase i := by
    ext k; simp [S,neighbours]
  have hi : i ∈ S := by simp [S,ht]
  rw [he,card_erase_add_one hi]

theorem cell_prob {B : ℝ} {k : ℕ} (w : Window (aspect n p) B (p:ℝ)⁻¹ (1/(k:ℝ)^10))
    (hn : p ≤ n) (hk : 2 ≤ (k:ℝ)) (hb : 8*B ≤ k) (hD : 8*B ≤ D)
    (hp : (k:ℝ)^48 ≤ p) :
    (Xlaw n p).real (cell D n p k) ≤ loss B / (k:ℝ)^2 := by
  refine (measureReal_mono ?_).trans (alert_bound w hn (by linarith) hp)
  rintro X ⟨_,_,i,hi,t,ht,htd,_,hc⟩
  by_contra hx
  have he : Ridge.eig X i = Ridge.eig X (idx X) := le_antisymm (hi _) (low_le X i)
  have he' : (neighbours (Ridge.eig X) i t).card = count X t := by
    apply Nat.add_right_cancel (m:=1)
    rw [count,cardinal i ht,cardinal _ ht,he]
  rw [he'] at hc
  exact hc.not_ge ((local_count w hk hp hb hx ht htd).trans (by gcongr))

def big (D : ℝ) := D*(2^48*D)

private theorem convert_bound {N P : ℝ} (hd : 1 ≤ D) (hk : 1 ≤ k)
    (ht : 0 ≤ t) (hp : 0 < P) (hn : 1 ≤ N)
    (he : 1 ≤ t*(k+1)^20 ∨ P < (k+1)^48)
    (hc : N ≤ D*P*t/k^8) : N^5 ≤ (big D*P)^5*t^6 := by
  have hk0 : 0 < k := by linarith
  have hd0 : 0 < D := by linarith
  have hb : 1 ≤ (2^48:ℝ)*D := by linarith
  have hu : 1 ≤ (2^48*D)*t*k^40 := by
    have hg : k+1 ≤ 2*k := by linarith
    rcases he with he|he
    · have h1 := he.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hg 20) ht)
      rw [mul_pow] at h1
      have h2 : (2:ℝ)^20*k^20 ≤ (2^48*D)*k^40 := by
        exact mul_le_mul (by linarith) (pow_le_pow_right₀ hk (by decide)) (by positivity) (by positivity)
      linarith [mul_le_mul_of_nonneg_left h2 ht]
    · have h1 : P ≤ 2^48*k^48 := by
        rw [← mul_pow]; exact he.le.trans (pow_le_pow_left₀ (by positivity) hg _)
      have hh := (le_div_iff₀ (by positivity)).mp (hn.trans hc)
      apply le_of_mul_le_mul_right _ (show 0 < k^8 by positivity)
      linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ D*t by positivity)]
  have hu' := hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (2^48:ℝ)*D ≤ (2^48*D)^5 by
      simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 5)) ht) (by positivity))
  refine (pow_le_pow_left₀ (by linarith) hc 5).trans ?_
  rw [div_pow,← pow_mul,div_le_iff₀ (by positivity)]
  unfold big
  exact (le_mul_of_one_le_right (show 0 ≤ (D*P*t)^5 by positivity) hu').trans_eq (by ring)

omit [NeZero p] in
theorem cover {p : ℕ} (hp : 0 < p) (_ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ k ∈ Finset.range (p+1), 1 ≤ (k:ℝ) ∧ (k:ℝ)^48 ≤ p ∧ t ≤ 1/(k:ℝ)^20 ∧
      (1 ≤ t*(k+1:ℝ)^20 ∨ (p:ℝ) < (k+1:ℝ)^48) := by
  let S := (Finset.range (p+1)).filter fun k : ℕ => 1 ≤ (k:ℝ) ∧ (k:ℝ)^48 ≤ p ∧ t ≤ 1/(k:ℝ)^20
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hS : S.Nonempty := ⟨1,by simp [S,hp,hp1,ht1]⟩
  let k := S.max' hS
  obtain ⟨hk,hk1,hkp,hkt⟩ := mem_filter.mp (max'_mem S hS)
  refine ⟨k,hk,hk1,hkp,hkt,?_⟩
  by_contra! h
  have he : ((k+1:ℕ):ℝ)^48 ≤ p := by push_cast; exact h.2
  have hu : (k+1:ℕ) ≤ p := by
    have hl := pow_le_pow_right₀ (show (1:ℝ) ≤ (↑(k+1:ℕ):ℝ) by simp) (by decide : 1 ≤ 48)
    rw [pow_one] at hl
    exact_mod_cast hl.trans he
  have hm : k+1 ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by simp,he,?_⟩
    push_cast
    exact (le_div_iff₀ (by positivity)).mpr h.1.le
  exact Nat.not_succ_le_self k (le_max' S _ hm)

theorem sparse_grid (hD : 1 ≤ D) (X : MatX)
    (hx : X ∉ ⋃ k ∈ Finset.range (p+1), cell D n p k) (i : Fin p)
    (hi : ∀ j, Ridge.eig X i ≤ Ridge.eig X j) :
    SparseAt (big D) (Ridge.eig X) i := by
  have hd : 1 ≤ big D := one_le_mul_of_one_le_of_one_le hD (by linarith)
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  intro t ht
  let S := neighbours (Ridge.eig X) i t
  by_cases ht1 : t ≤ 1
  · obtain ⟨k,hk,hk1,hkp,hkt,hle⟩ := cover (NeZero.pos p) ht ht1
    have hh : (S.card:ℝ) ≤ D*p*t/(k:ℝ)^8 := by
      by_contra! hb
      exact hx (Set.mem_iUnion₂.mpr ⟨k,hk,hk1,hkp,i,hi,t,ht,hkt,hle,hb⟩)
    by_cases hn : S.card = 0
    · change (S.card:ℝ)^5 ≤ _
      rw [hn,Nat.cast_zero,zero_pow (by decide : 5 ≠ 0)]
      have : 0 < big D := by linarith
      positivity
    exact convert_bound hD hk1 ht hp (by exact_mod_cast Nat.pos_of_ne_zero hn) hle hh
  have hc : (S.card:ℝ) ≤ p := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
  exact (pow_le_pow_left₀ (by positivity) (hc.trans (le_mul_of_one_le_left hp.le hd)) 5).trans
    (le_mul_of_one_le_right (by exact pow_nonneg (mul_nonneg (by linarith) hp.le) _)
      (one_le_pow₀ (le_of_not_ge ht1)))
end GaussianComparison.Limit.Edge
