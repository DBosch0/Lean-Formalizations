import GaussianComparison.Quant.HaarMenu

namespace GaussianComparison.Quant.PilotBins
open Filter Topology MeasureTheory Finset PooledRisk HaarMenu
noncomputable section
variable {a h v z : ℝ}

def key (D : Batch a h v) (z : ℝ) (d : ℕ) (i : Fin D.r) :=
  ⌊d * BlockData.L D.base.l (D.w i) z⌋₊

theorem close (D : Batch a h v) (hz : 0 ≤ z) {d : ℕ} (hd : 0 < d)
    (h : ∀ i j, key D z d i = key D z d j) : varL z D ≤ (1/(d:ℝ))^2 := by
  let L := fun i => BlockData.L D.base.l (D.w i) z
  have hp : 0 < (d:ℝ) := by positivity
  have hl (i) : 0 ≤ L i := (Profile.fit_bound (col D i) hz).1
  have hh (i j) : L i - L j ≤ 1/d := by
    have ht : (key D z d j:ℝ) ≤ d * L j := Nat.floor_le (mul_nonneg hp.le (hl j))
    have hs : d * L i < (key D z d i:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [h i j] at hs
    rw [le_div_iff₀ hp]
    linarith
  have hb (i) : |L i - ∑ j, D.t j*L j| ≤ 1/d := by
    rw [show L i - ∑ j, D.t j*L j = ∑ j, D.t j*(L i-L j) by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,D.hs,one_mul]]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g:=fun j => D.t j*(1/d)) fun j _ => ?_).trans_eq ?_)
    · rw [abs_mul,abs_of_nonneg (D.ht _)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hh j i],hh i j⟩) (D.ht j)
    rw [← sum_mul,D.hs,one_mul]
  exact (sum_le_sum (g:=fun i => D.t i*(1/(d:ℝ))^2) fun i _ =>
    mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 2)
      (D.ht i)).trans_eq (by rw [← sum_mul,D.hs,one_mul])

def count (h : ℝ) (d : ℕ) := (1+⌈h*d⌉₊)^d

theorem budget (h : ℝ) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧ ∀ᶠ n in atTop, count h (d n) ≤ k n := by
  let d := fun n => Nat.findGreatest (fun i => count h i ≤ k n) (k n)
  refine ⟨d,tendsto_atTop.mpr fun i => ?_,?_⟩
  · filter_upwards [hk.eventually (eventually_ge_atTop i),
      hk.eventually (eventually_ge_atTop (count h i))] with n hn he
    exact Nat.le_findGreatest hn he
  filter_upwards [hk.eventually (eventually_ge_atTop (count h 0))] with n hn
  exact Nat.findGreatest_spec (P:=fun i => count h i ≤ k n) (Nat.zero_le (k n)) hn

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ν : ∀ n, Measure (Ω n)}
    {s : ℕ → ℝ} {X : ∀ n, Ω n → ℝ}

def Binned (G : Groups ν s X) :=
  ∃ (q : ℕ → ℝ) (d : ℕ → ℕ), Tendsto d atTop atTop ∧
    (∀ z : ℚ, 0 < z → ∃ k, q k = z) ∧
    ∀ n k, k < d n → ∀ i j l,
      key ((G.B n).x i) (q k) (d n) j = key ((G.B n).x i) (q k) (d n) l

theorem tight (G : Groups ν s X) (h : Binned G) : Tight G := by
  obtain ⟨q,d,hd,hq,hb⟩ := h
  intro z hz
  obtain ⟨k,hk⟩ := hq z hz
  have ht := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hd).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards with n
    exact sum_nonneg fun i _ => mul_nonneg ((G.B n).pos i)
      (sum_nonneg fun j _ => mul_nonneg (((G.B n).x i).ht j) (sq_nonneg _))
  filter_upwards [hd.eventually (eventually_gt_atTop k)] with n hn
  have he := hb n k hn
  rw [hk] at he
  refine (sum_le_sum (g:=fun i => (G.B n).w i * (1/(d n:ℝ))^2) fun i _ =>
    mul_le_mul_of_nonneg_left (close _ (by exact_mod_cast hz.le : (0:ℝ) ≤ z)
      (Nat.zero_lt_of_lt hn) (he i)) ((G.B n).pos i)).trans_eq ?_
  rw [← sum_mul,(G.B n).mass,one_mul]
  rfl
theorem bins (D : Batch a h v) (d : ℕ) (q : Fin d → ℝ) (hq : ∀ i, 0 ≤ q i) :
    ∃ label : Fin D.r → Fin (count h d), ∀ i j, label i = label j →
      ∀ k, key D (q k) d i = key D (q k) d j := by
  let I := Fin (1+⌈h*d⌉₊)
  have hk (i : Fin D.r) (k : Fin d) : key D (q k) d i < 1+⌈h*d⌉₊ := by
    have he : BlockData.L D.base.l (D.w i) (q k) ≤ h :=
      (Profile.fit_bound (col D i) (hq k)).2
    have hu : key D (q k) d i ≤ ⌈h*d⌉₊ :=
      Nat.floor_le_ceil _ |>.trans (Nat.ceil_mono (by rw [mul_comm h]; gcongr))
    omega
  let f := fun i : Fin D.r => fun k : Fin d => (⟨_,hk i k⟩ : I)
  let e : (Fin d → I) ≃ Fin (count h d) := Fintype.equivFinOfCardEq
    (by simp [I,count])
  exact ⟨fun i => e (f i),fun _ _ he k => congrArg Fin.val (congrFun (e.injective he) k)⟩

end
end GaussianComparison.Quant.PilotBins
