import GaussianComparison.Quant.HaarSpace
import GaussianComparison.Quant.SphereRegression

/-! Gram matrix of all shifts on the unrevealed coordinates. -/
namespace GaussianComparison.Quant.PathGram
open Variational Trajectory HaarPath HaarSpace FreshDirection MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n k : ℕ} (m : MetricData E) (rd : ℝ → ℝ)

def dd (f : ℝ → ℝ) (z t : ℝ) :=
  if z = t then derivWithin f (Set.Ici 0) z else (f z - f t)/(z-t)

theorem divided (p : ℝ) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    dd (energy m p) z t = ⟪Q m z,Q m t⟫/p := by
  unfold dd
  split
  · subst t
    rw [real_inner_self_eq_norm_sq]
    exact (energy_deriv m p hz).derivWithin (uniqueDiffOn_Ici 0 z hz)
  · rename_i hne
    rw [gram m p hz ht,div_right_comm,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

theorem perp {u : ℕ → E} (hq : m.q = 0)
    {y : E} (hy : y ∈ (constraints m rd u k).S) :
    ⟪(path m rd u k).fixed,y⟫ = 0 := by
  rw [sum_fixed,hq,zero_add,sum_inner]
  exact Finset.sum_eq_zero fun j hj => by
    rw [real_inner_smul_left,((active m rd u k y).mp hy).2 _ (Finset.mem_range.mp hj),mul_zero]

variable (e : OrthonormalBasis (Fin n) ℝ E) {O : Matrix (Fin n) (Fin n) ℝ}

theorem pullback (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hs : m.S = ⊤) (hq : m.q = 0) (hk : k ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    ∃ x : space e hk, iso e h ↑x = (path m rd (dirs e O) k).target z -
      (path m rd (dirs e O) k).fixed ∧
      ∀ u : space e hk, ⟪(path m rd (dirs e O) k).target z,act e O ↑u⟫ = ⟪x,u⟫ := by
  have hf := frame e m h hs hq hk
  have hc := current m rd _ hf
  have hy := feasible (constraints m rd (dirs e O) k) hz
  rw [remaining e hk h m rd hs,← (hc.2 z hz).1,← hc.1] at hy
  obtain ⟨x,hx,he⟩ := hy
  refine ⟨⟨x,hx⟩,he,fun u => ?_⟩
  have hu : iso e h ↑u ∈ (constraints m rd (dirs e O) k).S := by
    rw [remaining e hk h m rd hs]
    exact ⟨u,u.property,rfl⟩
  rw [← image e h,← sub_zero ⟪_,iso e h ↑u⟫,← perp m rd hq hu,← inner_sub_left]
  change iso e h x = _ at he
  rw [← he,(iso e h).inner_map_map]
  rfl

theorem reduced {u : ℕ → E} (hf : Frame m u k) (hq : m.q = 0)
    {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    let s := path m rd u k
    ⟪s.target z-s.fixed,s.target t-s.fixed⟫ =
      ⟪s.target z,s.target t⟫ - ‖s.fixed‖^2 := by
  have hc := current m rd _ hf
  have hp (a : ℝ) (ha : 0 ≤ a) :
      ⟪(path m rd u k).fixed,(path m rd u k).target a⟫ = ‖(path m rd u k).fixed‖^2 := by
    have he := feasible (constraints m rd u k) ha
    rw [← (hc.2 a ha).1,← hc.1] at he
    have hh := perp m rd hq he
    rw [inner_sub_right,real_inner_self_eq_norm_sq] at hh
    exact sub_eq_zero.mp hh
  dsimp only
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hp t ht,real_inner_self_eq_norm_sq,
    real_inner_comm (path m rd u k).fixed,hp z hz]
  ring

variable [MeasurableSpace E] [BorelSpace E]
theorem covariance (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hs : m.S = ⊤) (hq : m.q = 0) (hk : k < n) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    let s := path m rd (dirs e O) k
    let μ := (stdGaussian (space e hk.le)).map DirectionLaw.direction
    (∫ u : space e hk.le, ⟪s.target z,act e O ↑u⟫ * ⟪s.target t,act e O ↑u⟫ ∂μ) =
      (dd (energy (constraints m rd (dirs e O) k) n) z t - ‖s.fixed‖^2/n) /
        ((↑(n-k) : ℝ)/n) := by
  dsimp only
  obtain ⟨x,hx,ex⟩ := pullback m rd e h hs hq hk.le hz
  obtain ⟨y,hy,ey⟩ := pullback m rd e h hs hq hk.le ht
  have hf := frame e m h hs hq hk.le
  have hc := current m rd _ hf
  have hm := Nat.sub_pos_of_lt hk
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hk).ne'
  simp_rw [ex,ey]
  rw [SphereRegression.covariance (DirectionLaw.uniform (basis e hk.le) hm) (basis e hk.le) hm,
    divided _ _ hz ht,← (hc.2 z hz).1,← (hc.2 t ht).1,← sub_div,div_div_div_cancel_right₀ hn]
  change ⟪(x : E),(y : E)⟫ / _ = _
  rw [← (iso e h).inner_map_map,hx,hy,reduced m rd hf hq hz ht]

end
end GaussianComparison.Quant.PathGram
