import GaussianComparison.Cascade.IsingComparison

/-! Continuity of individual constrained level averages, including at ties. -/
open GaussianComparison.Static Filter Topology Finset MeasureTheory
noncomputable section
namespace GaussianComparison.Cascade.Ising
variable {r i : ℕ} {x : ℕ → ℝ} {ν : Field}

private def test (r i : ℕ) := stp r (grid r (fun k => k + if k = i then (1:ℝ) else 0)) -
  stp r (grid r (fun k => k))

private lemma test_ip (hx : x ∈ Mono1 r) (hi : i ≤ r) :
    ipP (test r i) (dgnu Vpm mupm ν (stp r (grid r x))) = dl r * level ν r x i := by
  let a := grid r x
  let f := Classical.epsilon (IsFstar Vpm mupm ν (stp r a))
  have ha := stp_QP (mono_grid hx)
  have h : (fun k : ℕ => (k:ℝ)) ∈ Mono1 r := ⟨by simp,fun k _ => by simp⟩
  have h' : (fun k => k + if k = i then (1:ℝ) else 0) ∈ Mono1 r := by
    refine ⟨by simp; split <;> norm_num,fun k _ => ?_⟩
    push_cast; split_ifs <;> linarith
  have hu {D} (hd : IsDPsi Vpm mupm f (stp r a) D) :=
    ip_tendsto (stp_QP (mono_grid h)) (stp_QP (mono_grid h')) hd.1.1
      (E := fun j => dpsiStep Vpm mupm f j (smp j (stp r a)))
      (fun j => (dpsiStep_mono finSet_pm unitV_pm f _).1)
      (fun j => (dpsiStep_mono finSet_pm unitV_pm f _).2) hd.2
  have he := tendsto_nhds_unique (hu (isDPsi_dpsiF finSet_pm unitV_pm f ha))
    (hu (isDPsi_stp finSet_pm unitV_pm f (mono_grid hx)))
  refine he.trans ?_
  refine (integral_floor (fun k => frob
    (grid r (fun l => l + if l = i then (1:ℝ) else 0) k - grid r (fun l => l) k)
    (dpsiStep Vpm mupm f r a k)) r).trans ?_
  congr 1
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp [frob,grid,min_eq_left hi,level,f,a]
  intro k hk hki
  simp [frob,grid,min_eq_left (Nat.le_of_lt_succ (mem_range.mp hk)),hki]

theorem level_limit (hν : IntType ν) (hx : x ∈ Mono1 r) (hi : i ≤ r)
    {z : ℕ → ℕ → ℝ} (hz : ∀ n, z n ∈ Mono1 r)
    (hc : ∀ k, Tendsto (fun n => z n k) atTop (𝓝 (x k))) :
    Tendsto (fun n => level ν r (z n) i) atTop (𝓝 (level ν r x i)) := by
  have hl : Tendsto (fun n => L1d (stp r (grid r (z n))) (stp r (grid r x))) atTop (𝓝 0) := by
    have H := (tendsto_finsetSum (range (r+1)) (fun k _ =>
      ((hc (min k r)).sub_const (x (min k r))).abs)).const_mul (dl r)
    simp only [sub_self,abs_zero,sum_const_zero,mul_zero] at H
    refine squeeze_zero (fun _ => L1d_nonneg _ _) (fun n => ?_) H
    simpa only [Nat.cast_one,one_pow,one_mul] using Cav.L1d_stp_le_sum r (grid r (z n)) (grid r x)
      (ε := dl r * ∑ k ∈ range (r+1), |z n (min k r) - x (min k r)|) (fun _ _ => le_rfl)
  have ht := ((lem_gtype_c finSet_pm unitV_pm hν (stp_QP (mono_grid hx))).2.2.2
    (fun _ => ν) _ (fun _ => hν.1) (fun n => stp_QP (mono_grid (hz n)))
    tendsto_const_nhds hl).2 (test r i)
  have hh := ht (by
    intro a b
    refine MemLp.of_bound ?_ 1 (Eventually.of_forall fun s => ?_)
    · exact ((measurable_of_countable (fun k => (grid r (fun l => l + if l = i then (1:ℝ) else 0) k -
        grid r (fun l => l) k) a b)).comp (show Measurable (fun s : ℝ => ⌊s * (r + 1)⌋₊) by fun_prop)).aestronglyMeasurable
    simp [test,stp,grid]; split <;> norm_num)
  rw [test_ip hx hi] at hh
  have E (n) := test_ip (ν := ν) (hz n) hi
  simp_rw [E] at hh
  simpa only [mul_div_cancel_left₀ _ (dl_pos r).ne'] using hh.div_const (dl r)

end GaussianComparison.Cascade.Ising
