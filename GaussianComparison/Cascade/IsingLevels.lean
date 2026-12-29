import GaussianComparison.Cascade.IsingVariation
import GaussianComparison.Cascade.CavG

/-! On a finite scalar grid the type-constrained derivative is exactly the
level average at a maximizing external field. -/
open GaussianComparison.Static Filter Topology Finset
noncomputable section
namespace GaussianComparison.Cascade.Ising
variable {r : ℕ} {x y : ℕ → ℝ} {ν : Field}

def grid (r : ℕ) (x : ℕ → ℝ) : Grid := fun i => Matrix.of fun _ _ => x (min i r)
def energy (ν : Field) (r : ℕ) (x : ℕ → ℝ) := val ν r (grid r x)

lemma mono_grid (h : x ∈ Mono1 r) : MonoT r (grid r x) := by
  have psd : ∀ M : KM 1, 0 ≤ M 0 0 → M.PosSemidef := by
    intro M h
    have e : M = Matrix.diagonal fun _ => M 0 0 := by
      ext i j; rw [Subsingleton.elim i 0,Subsingleton.elim j 0]; simp
    rw [e]; exact Matrix.PosSemidef.diagonal fun _ => h
  refine ⟨psd _ (by simpa [grid] using h.1), fun i hi => psd _ ?_⟩
  simpa [grid,min_eq_left hi.le,min_eq_left (show i+1 ≤ r from hi)] using sub_nonneg.mpr (h.2 i hi)

lemma energy_eq (ν : Field) {a : Grid} (ha : MonoT r a) :
    energy ν r (fun i => a i 0 0) = val ν r a := by
  have he : ∀ f, psiF Vpm mupm f (stp r (grid r (fun i => a i 0 0))) = psiF Vpm mupm f (stp r a) := by
    intro f
    have h : (fun i => a i 0 0) ∈ Mono1 r := by
      refine ⟨psd_diag_nonneg ha.1 _,fun i hi => sub_nonneg.mp (psd_diag_nonneg (ha.2 i hi) 0)⟩
    have H := (lem_functionals_a_psi finSet_pm unitV_pm f).2.2
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    refine le_antisymm ((H _ (stp_QP (mono_grid h)) _ (stp_QP ha)).trans ?_) (abs_nonneg _)
    have hz := Cav.L1d_stp_le_sum r (grid r fun i => a i 0 0) a (ε := 0) (by
      intro i j
      rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
      rw [sum_eq_zero (fun l hl => by simp [grid,min_eq_left (Nat.le_of_lt_succ (mem_range.mp hl))])]
      simp)
    simpa using hz
  unfold energy val gnu
  simp_rw [he]

lemma energy_cont {z : ℝ → ℕ → ℝ} {S : Set ℝ} (hz : ∀ t ∈ S, z t ∈ Mono1 r)
    (hc : ∀ i, Continuous fun t => z t i) (hν : IntType ν) :
    ContinuousOn (fun t => energy ν r (z t)) S := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hl : Continuous (fun s => dl r * ∑ i ∈ range (r+1), |z s (min i r) - z t (min i r)|) :=
    continuous_const.mul (continuous_finsetSum (range (r+1)) fun i _ => ((hc (min i r)).sub (continuous_const (y := z t (min i r)))).abs)
  have he := (hl.continuousWithinAt (x := t) (s := S)).tendsto
  simp only [sub_self,abs_zero,sum_const_zero,mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.norm_eq_abs]
  refine (gnu_lip finSet_pm unitV_pm hν.1 (stp_QP (mono_grid (hz s hs))) (stp_QP (mono_grid (hz t ht)))).trans ?_
  simpa only [Nat.cast_one,one_pow,one_mul] using Cav.L1d_stp_le_sum r (grid r (z s)) (grid r (z t))
    (ε := dl r * ∑ i ∈ range (r+1), |z s (min i r) - z t (min i r)|) (fun _ _ => le_rfl)

def level (ν : Field) (r : ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  dpsiStep Vpm mupm (Classical.epsilon (IsFstar Vpm mupm ν (stp r (grid r x)))) r (grid r x) i 0 0

lemma derivative (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r) (hν : IntType ν) :
    HasDerivWithinAt (fun t : ℝ => energy ν r (fun i => x i + t * (y i - x i)))
      (dl r * ∑ i ∈ range (r+1), (y i - x i) * level ν r x i) (Set.Ici 0) 0 := by
  let a := grid r x
  let b := grid r y
  let f := Classical.epsilon (IsFstar Vpm mupm ν (stp r a))
  have ha := stp_QP (mono_grid hx)
  have hb := stp_QP (mono_grid hy)
  have hu {D} (hd : IsDPsi Vpm mupm f (stp r a) D) :=
    ip_tendsto ha hb hd.1.1 (E := fun i => dpsiStep Vpm mupm f i (smp i (stp r a)))
      (fun i => (dpsiStep_mono finSet_pm unitV_pm f _).1)
      (fun i => (dpsiStep_mono finSet_pm unitV_pm f _).2) hd.2
  have he := tendsto_nhds_unique (hu (isDPsi_dpsiF finSet_pm unitV_pm f ha))
    (hu (isDPsi_stp finSet_pm unitV_pm f (mono_grid hx)))
  have hh := gnu_hasDeriv finSet_pm unitV_pm ha hb hν
  unfold dgnu at hh
  rw [he] at hh
  have e : ipP (stp r b - stp r a) (stp r (dpsiStep Vpm mupm f r a)) =
      dl r * ∑ i ∈ range (r+1), (y i - x i) * level ν r x i := by
    refine (integral_floor (fun i => frob (b i - a i) (dpsiStep Vpm mupm f r a i)) r).trans ?_
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp [frob,b,a,grid,min_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)),level,f]
  rw [← e]
  exact hh

end GaussianComparison.Cascade.Ising
