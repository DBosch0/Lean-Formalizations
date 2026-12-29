import GaussianComparison.Attention.ShortcutMeshAxis
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
variable {m n : ℕ} {a b q l r : ℝ} {c : AxisBox}

def meshBasePolynomial (q : ℝ) :=
  ∑ j ∈ Finset.range 8, (-q/4096)^j / j.factorial

theorem base_checked (hp : 0 ≤ q) (hu : q ≤ 1) (hm : m ≤ gridScale)
    (h : |decodeGrid m - meshBasePolynomial q| ≤ gridUnit) : MeshBase m q := by
  have ht : |-q/4096| ≤ 1/4096 := by rw [abs_le]; constructor <;> linarith
  have he : |exp (-q/4096) - meshBasePolynomial q| ≤ gridUnit := by
    apply (exp_bound (ht.trans (by norm_num)) (n := 8) (by norm_num)).trans
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 8) (by positivity)).trans
    norm_num [Nat.factorial,gridUnit,gridScale]
  exact ⟨hp,hm,(abs_sub_le _ _ _).trans ((add_le_add h (by rwa [abs_sub_comm] : |meshBasePolynomial q-exp (-q/4096)| ≤ gridUnit)).trans (by linarith))⟩

theorem hull_cover (ha : (n:ℝ) ≤ a*gridScale) (hb : b*gridScale ≤ (m:ℝ))
    (q : ℝ) (hq : q ∈ Icc a b) : (MeshHull.units m n).Has q :=
  hull_units ((mul_le_mul_of_nonneg_right hq.2 grid_pos.le).trans hb)
    (ha.trans (mul_le_mul_of_nonneg_right hq.1 grid_pos.le))

structure AxisCell (L T : Fields → ℝ) (a b gl gu dl du : ℝ) : Prop where
  gain : ∀ q ∈ Icc a b, axialGain L T q ∈ Icc gl gu
  slope : ∀ q ∈ Icc a b, axialSlope L T q ∈ Icc dl du

def MeshHull.Covers (A : MeshHull) (s l r : ℝ) :=
  s*((A.up:ℝ)-meshBias) ≤ -16384*(l+5/10^8)*gridScale ∧
  s*((A.neg:ℝ)-meshBias) ≤ 16384*(r-5/10^8)*gridScale

attribute [local irreducible] meshMean

theorem AxisBatchCert.cell {A : MeshHull × MeshHull} {gl gu dl du : ℝ}
    (hh : AxisBatchCert c 0 641 A) (h : c.Valid a b) (ht : MeshInputs)
    (he : ∀ q ∈ Icc a b, AxisError c.L c.T q)
    (hg : A.1.Covers 4 gl gu) (hd : A.2.Covers 4 dl du) :
    AxisCell c.L c.T a b gl gu dl du := by
  constructor
  · intro q hq
    exact (hh a b q h ht hq).1.scaled (by norm_num : (0:ℝ) ≤ 4) (he q hq).1 hg.1 hg.2
  · intro q hq
    exact (hh a b q h ht hq).2.scaled (by norm_num : (0:ℝ) ≤ 4) (he q hq).2 hd.1 hd.2

theorem AxisBox.Valid.error (h : c.Valid a b)
    (hc : (c.sem = true → c.shift = 0) ∧ b ≤ if c.sem then (3/4:ℝ) else 1/4)
    (q : ℝ) (hq : q ∈ Icc a b) : AxisError c.L c.T q := by
  have hn := h.low.nonneg.trans hq.1
  have hb := hq.2.trans hc.2
  unfold AxisBox.L AxisBox.T
  cases hs : c.sem <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hb ⊢
  · have hshift : (c.shift:ℝ) ≤ 64 := by exact_mod_cast h.shift
    exact shifted_error (by rw [abs_of_nonneg (by positivity)]; linarith) (by rwa [abs_of_nonneg hn])
  · rw [hc.1 hs,Nat.cast_zero,zero_div,show shiftedAxis 0 = teacherLogit by funext z; simp [shiftedAxis]]
    exact semantic_error (by rwa [abs_of_nonneg hn])
end
end GaussianComparison.Attention.Shortcut
