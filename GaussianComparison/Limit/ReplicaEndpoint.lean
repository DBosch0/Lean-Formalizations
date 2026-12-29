/- Original conditional mixed moment and the one-level interpolation remainder. -/
import GaussianComparison.Limit.ReplicaOriginal
import GaussianComparison.Limit.HierSign
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open HierCode

private def truncUnit (x : ℝ) := min 1 (max (-1) x)
private theorem trunc_bound (x) : |truncUnit x| ≤ 1 := by
  rw [abs_le,truncUnit]; exact ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩
private theorem trunc_lip (x y) : |truncUnit x-truncUnit y| ≤ |x-y| := by
  have h := le_abs_self (x-y)
  have h' := neg_le_abs (x-y)
  rw [abs_le]
  unfold truncUnit
  grind
private theorem trunc_eq {x} (h : |x| ≤ 1) : truncUnit x = x := by
  rw [truncUnit,max_eq_right (abs_le.mp h).1,min_eq_right (abs_le.mp h).2]

def mixed : Test where
  F x y := truncUnit x * truncUnit y
  unit x y := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (trunc_bound x)).trans (trunc_bound y)
  lip x y z w := by
    rw [show truncUnit x * truncUnit y - truncUnit z * truncUnit w =
      (truncUnit x-truncUnit z)*truncUnit y + truncUnit z*(truncUnit y-truncUnit w) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (trunc_bound y)).trans (trunc_lip x z))
      ((mul_le_of_le_one_left (abs_nonneg _) (trunc_bound z)).trans (trunc_lip y w))

theorem mixed_target {A B : ℝ} (ha : A ∈ Icc (0:ℝ) 1) (hb : B ∈ Icc (0:ℝ) 1) :
    target mixed.F A B = A*B := by
  have hA := (abs_of_nonneg ha.1).trans_le ha.2
  have hB := (abs_of_nonneg hb.1).trans_le hb.2
  simp only [target,mixed,trunc_eq hA,trunc_eq hB,trunc_eq (abs_neg A |>.trans_le hA),
    trunc_eq (abs_neg B |>.trans_le hB)]
  ring

theorem mixed_joint {p : ℕ} (hp : 0 < p) (γ β : ℝ) (n : ℕ) :
    joint mixed γ β n p = orig0 γ β n p
      (fun C X i j => if i = j then 0 else gL0 C X i j * gR0 C i j) := by
  let M := Mcode γ p
  have : IsProbabilityMeasure (shellUnif p) := isProbabilityMeasure_shellUnif p
  have hgL0_abs : ∀ (code : Fin M → Mat p 1) (X : Matrix (Fin n) (Fin p) ℝ) (i i' : Fin M), |gL0 code X i i'| ≤ 1 := fun code X i i' => by
    rw [gL0]
    by_cases h0 : √(sqn (X * code i)) * √(sqn (X * code i')) = 0
    · rw [h0, div_zero, abs_zero]; exact zero_le_one
    · rw [abs_div, abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)),
        div_le_one (lt_of_le_of_ne (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (Ne.symm h0))]
      have hcs : (frob (X * code i) (X * code i')) ^ 2 ≤ sqn (X * code i) * sqn (X * code i') := by
        simp only [sqn, frob, Fin.sum_univ_one]
        simp_rw [← pow_two]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => (X * code i) a 0) (fun a => (X * code i') a 0)
      have hsqn_nn : ∀ M' : Mat n 1, 0 ≤ sqn M' := fun M' => by
        simp only [sqn, frob]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hsq : |frob (X * code i) (X * code i')| ^ 2 ≤ (√(sqn (X * code i)) * √(sqn (X * code i'))) ^ 2 := by
        rw [sq_abs, mul_pow, sq_sqrt (hsqn_nn _), sq_sqrt (hsqn_nn _)]
        exact hcs
      nlinarith [abs_nonneg (frob (X * code i) (X * code i')), mul_nonneg (sqrt_nonneg (sqn (X * code i))) (sqrt_nonneg (sqn (X * code i')))]
  have hae_code : ∀ᵐ code ∂codeMeas p M, ∀ i : Fin M, sqn (code i) = p := by
    rw [ae_all_iff]
    intro i
    have hmp : MeasurePreserving (fun code : Fin M → Mat p 1 => code i) (codeMeas p M) (shellUnif p) :=
      measurePreserving_eval (fun _ : Fin M => shellUnif p) i
    exact hmp.quasiMeasurePreserving.ae (ae_sqn_shellUnif hp)
  have hgR0_abs_ae : ∀ (code : Fin M → Mat p 1), (∀ i, sqn (code i) = p) → ∀ (i i' : Fin M), |gR0 code i i'| ≤ 1 := fun code hc i i' => by
    rw [gR0, abs_div, abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p), div_le_one (Nat.cast_pos.2 hp)]
    have hcs : (frob (code i) (code i')) ^ 2 ≤ sqn (code i) * sqn (code i') := by
      simp only [sqn, frob, Fin.sum_univ_one]
      simp_rw [← pow_two]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => code i a 0) (fun a => code i' a 0)
    rw [hc i, hc i', ← pow_two] at hcs
    nlinarith [sq_abs (frob (code i) (code i')), abs_nonneg (frob (code i) (code i')), Nat.cast_nonneg (α := ℝ) p]
  unfold joint orig0
  apply integral_congr_ae
  filter_upwards [hae_code] with C hc
  apply integral_congr_ae
  filter_upwards with X
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [mixed,omitDiag,trunc_eq (hgL0_abs C X i j),trunc_eq (hgR0_abs_ae C hc i j)]

def remainder (γ k β A B τ2 : ℝ) (n p : ℕ) :=
  let ζ := zetaC 1 (two 0 k) β
  ∑ j ∈ Finset.range (1+1), (ζ (j+1)-ζ j) *
    orig0 γ β n p fun C X i l => (gL0 C X i l - two A (A+τ2) j)*(gR0 C i l - two B 1 j)

theorem remainder_eq {α γ k β A B τ2 : ℝ} {n p : ℕ} (hα : 1 < α) (hγ : 0 < γ)
    (hn : 0 < n) (hp : 0 < p) (ha : 0 ≤ A) (hb : B ∈ Icc (0:ℝ) 1)
    (ht : 0 < τ2) (hk : 0 < k) (hβ : k < β) :
    let pd := orig0 γ β n p fun _ _ i j => if i = j then 1 else 0
    remainder γ k β A B τ2 n p = endpoint A B (A+τ2) k β pd (joint mixed γ β n p / (1-pd)) := by
  intro pd
  have h := (cor_hierend hα hγ hn hp (casc_two ha ht hb hk) (lam := β)
    (by simpa [two] using hβ)).2.2.1
  rw [mixed_joint hp]
  unfold remainder
  dsimp only
  rw [h,Finset.sum_range_one]
  simp only [endpoint,pd,zetaC,two,zero_add,ite_true,one_ne_zero,ite_false,le_refl,sub_zero]

/-- Both iterated limits, with the finite Gibbs quantities inside the dimension limits. -/
theorem iterated_endpoint {α γ τ2 : ℝ} {n p : ℕ → ℕ}
    (hα : 1 < α) (hγ : 0 < γ) (ht : 0 < τ2)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hs : Sizes α n p)
    (hg : EdgeGap α n p) (hi : EdgeStieltjes α n p) :
    let A := A0star α γ
    let B := B0star α γ
    let k := kstar α γ
    ∃ P R : ℝ → ℝ,
      (∀ β > k, Tendsto (fun j => orig0 γ β (n j) (p j) fun _ _ i l =>
        if i = l then 1 else 0) atTop (𝓝 (P β)) ∧
        Tendsto (fun j => β * remainder γ k β A B τ2 (n j) (p j)) atTop (𝓝 (R β))) ∧
      Tendsto P (𝓝[>] k) (𝓝 0) ∧ Tendsto R (𝓝[>] k) (𝓝 (2*k*A*B)) := by
  intro A B k
  have hk : 0 < k := (hier_opt hα hγ).2.2.2.1
  have hB : B ∈ Icc (0:ℝ) 1 := ⟨(hier_opt hα hγ).1,(hier_opt hα hγ).2.1.le⟩
  have hA : A ∈ Icc (0:ℝ) 1 := by
    have hl := wm_pos hα
    have hlq := (sq_spec hα hγ).1.1
    have hq := hl.trans hlq
    unfold A
    rw [(optimal_original hα hγ hbelow).1]
    exact ⟨div_nonneg (mul_nonneg hl.le hB.1) hq.le,
      (div_le_one hq).mpr ((mul_le_of_le_one_right hl.le hB.2).trans hlq.le)⟩
  refine ⟨_,_,?_,collision_vanish hk,endpoint_limit A B (A+τ2) hk⟩
  intro β hb
  obtain ⟨hp,hc⟩ := original_pair mixed hα hγ hb hbelow hs hg hi
  rw [mixed_target hA hB] at hc
  refine ⟨hp,?_⟩
  have hcont : Continuous (fun z : ℝ × ℝ => β * endpoint A B (A+τ2) k β z.1 z.2) := by
    unfold endpoint; fun_prop
  have h := (hcont.tendsto _).comp (hp.prodMk_nhds hc)
  apply h.congr
  intro j
  rw [remainder_eq hα hγ (hs.pos j).1 (hs.pos j).2 hA.1 hB ht hk hb]
  rfl
end GaussianComparison.Limit.Replica
