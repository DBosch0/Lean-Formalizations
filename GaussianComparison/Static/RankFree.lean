import GaussianComparison.Static.ThinCrossing

/-! Removing jitter in the crossing and spacing formulas. -/
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nontrivial IR] {N : ℕ}
local notation "γ" => gaussPi (N + 1)
variable {A B C D : Matrix (IL × IR) (Fin (N+1)) ℝ}
variable {μ : Measure (IL × IR → ℝ)} [IsProbabilityMeasure μ]
variable (P : IL × IR → IL × IR → ℝ)

private lemma full_integral {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0:ℝ) 1)) :
    Tendsto (fun q : ℝ × ℝ => ∫ t in q.1..q.2, g t) (𝓝[>] 0 ×ˢ 𝓝[<] 1)
      (𝓝 (∫ t in Set.Ioo (0:ℝ) 1, g t)) := by
  let L := 𝓝[>] (0:ℝ) ×ˢ 𝓝[<] (1:ℝ)
  have he : ∀ᶠ q : ℝ × ℝ in L, (∫ t in Set.Ioo (0:ℝ) 1, (Set.Ioc q.1 q.2).indicator g t) =
      ∫ t in q.1..q.2, g t := by
    have hev : ∀ᶠ q : ℝ × ℝ in L, q.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ q.2 ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
      Filter.prod_mem_prod (Ioo_mem_nhdsGT (by norm_num)) (Ioo_mem_nhdsLT (by norm_num))
    filter_upwards [hev] with q h
    have hs : Set.Ioc q.1 q.2 ⊆ Set.Ioo (0:ℝ) 1 :=
      fun _ ht => ⟨h.1.1.trans ht.1,ht.2.trans_lt h.2.2⟩
    rw [intervalIntegral.integral_of_le (h.1.2.trans h.2.1).le,
      MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hs]
  refine Tendsto.congr' he (tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖)
    (Eventually.of_forall fun q => hg.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun q => ae_of_all _ fun t => by simp only [Set.indicator]; split <;> simp) hg.norm ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine tendsto_const_nhds.congr' ?_
  have h : ∀ᶠ q : ℝ × ℝ in L, q.1 < t ∧ t < q.2 :=
    Filter.prod_mem_prod (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.1))
      (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.2))
  filter_upwards [h] with q hq
  exact (Set.indicator_of_mem (show t ∈ Set.Ioc q.1 q.2 from ⟨hq.1,hq.2.le⟩) g).symm

variable (hAB : A * Bᵀ = 0)
variable (hin : ∀ t ∈ Set.Ioo (0:ℝ) 1, Function.Injective (√t • A + √(1-t) • B))
variable (hn : ∀ t ∈ Set.Ioo (0:ℝ) 1, let M := √t • A + √(1-t) • B
          ∀ a b, M a ⬝ᵥ M a = M b ⬝ᵥ M b)
private lemma diff_pos {M : Matrix (IL × IR) (Fin (N+1)) ℝ} (hi : Function.Injective M)
    {x y : IL × IR} (h : x ≠ y) : 0 < (M*Mᵀ) x x + (M*Mᵀ) y y - 2*(M*Mᵀ) x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hi.ne h)
  have he : (M*Mᵀ) x x + (M*Mᵀ) y y - 2*(M*Mᵀ) x y = ∑ j, (M x j - M y j)^2 := by
    simp only [Matrix.mul_apply, transpose_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [he]
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

include hAB hin in
private lemma thin_int :
    IntegrableOn (spacingBound A B) (Set.Ioo (0:ℝ) 1) := by
  unfold spacingBound
  refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y hy => ?_
  let v := fun M : Matrix (IL × IR) (Fin (N+1)) ℝ =>
    (M*Mᵀ) x x + (M*Mᵀ) y y - 2*(M*Mᵀ) x y
  have hv (M : Matrix (IL × IR) (Fin (N+1)) ℝ) : 0 ≤ v M := by
    have he : v M = ∑ j, (M x j - M y j)^2 := by
      simp only [v, Matrix.mul_apply, transpose_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [he]; positivity
  have e (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      v (√t • A + √(1-t) • B) = t*v A + (1-t)*v B := by
    have hBA : B * Aᵀ = 0 := by simpa using congrArg Matrix.transpose hAB
    simp only [v, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, hAB, hBA, smul_zero, zero_add, add_zero, smul_smul, Real.mul_self_sqrt ht.1.le,
      Real.mul_self_sqrt (sub_nonneg.mpr ht.2.le), Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hp : 0 < v A + v B := by
    let t : ℝ := 1/2
    have ht : t ∈ Set.Ioo (0:ℝ) 1 := by unfold t; constructor <;> norm_num
    have hxx := (mem_erase.mp hy).1.symm
    have hq : 0 < v (√t • A + √(1-t) • B) := diff_pos (hin t ht) hxx
    rw [e t ht] at hq
    unfold t at hq; linarith
  refine (invRootMix (hv A) (hv B) hp).congr_fun ?_ measurableSet_Ioo
  intro t ht
  dsimp only; rw [← e t ht]

variable (hC : C*Cᵀ = 1) (hD : D*Dᵀ = 1) (hCD : C*Dᵀ = 0)
    (hAC : A*Cᵀ = 0) (hBC : B*Cᵀ = 0) (hAD : A*Dᵀ = 0) (hBD : B*Dᵀ = 0)
include hC hD hCD hAC hBC hAD hBD
private lemma cov_jit (η t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    let M := √t • A + √(1-t) • B
    let J := √t • (A+η • C) + √(1-t) • (B+η • D)
    J*Jᵀ = M*Mᵀ + (η^2) • 1 := by
  dsimp only

  have tr : ∀ X Y : Matrix (IL × IR) (Fin (N+1)) ℝ, X*Yᵀ = 0 → Y*Xᵀ = 0 := by
    intro X Y e
    simpa using congrArg Matrix.transpose e
  have cov : ∀ X Y : Matrix (IL × IR) (Fin (N+1)) ℝ, X*Yᵀ = 0 → Y*Yᵀ = 1 →
      (X+η • Y)*(X+η • Y)ᵀ = X*Xᵀ + (η^2) • 1 := by
    intro X Y e h
    simp [Matrix.add_mul,Matrix.mul_add,e,tr _ _ e,h,smul_smul,sq]
  let X := √t • A + √(1-t) • B
  let Y := √t • C + √(1-t) • D
  have e : X*Yᵀ = 0 := by simp [X,Y,Matrix.add_mul,Matrix.mul_add,hAC,hBC,hAD,hBD]
  have h : Y*Yᵀ = 1 := by
    simp only [Y,transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      hC,hD,hCD,tr _ _ hCD,smul_zero,add_zero,zero_add,smul_smul,mul_self_sqrt ht.1.le,
      mul_self_sqrt (sub_nonneg.mpr ht.2.le), ← add_smul,add_sub_cancel,one_smul]
  have eq : √t • (A+η • C) + √(1-t) • (B+η • D) = X+η • Y := by
    simp only [X,Y,smul_add,smul_comm η,add_add_add_comm]
  rw [eq,cov X Y e h]

private lemma nd_jit {η : ℝ} (hη : 0 < η) : NonDegen (A+η • C) (B+η • D) := by
  intro t ht
  rw [cov_jit hC hD hCD hAC hBC hAD hBD η t ht]
  let X := √t • A + √(1-t) • B
  have hp : (X*Xᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose X
  have hd := (PosDef.one (n := IL × IR) (R := ℝ)).smul (sq_pos_of_pos hη)
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hp.isHermitian.add hd.isHermitian, fun w hw => ?_⟩
  rw [add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hp.dotProduct_mulVec_nonneg w) ((posDef_iff_dotProduct_mulVec.1 hd).2 hw)

include hin
private lemma smaller_jit (η t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Function.Injective (√t • (A+η • C) + √(1-t) • (B+η • D)) ∧
    spacingBound (A+η • C) (B+η • D) t ≤ spacingBound A B t := by
  let M := √t • A + √(1-t) • B
  let J := √t • (A+η • C) + √(1-t) • (B+η • D)
  have he : J*Jᵀ = M*Mᵀ + (η^2) • 1 := cov_jit hC hD hCD hAC hBC hAD hBD η t ht
  have hv (x y : IL × IR) (hne : x ≠ y) :
      (M*Mᵀ) x x + (M*Mᵀ) y y - 2*(M*Mᵀ) x y ≤
      (J*Jᵀ) x x + (J*Jᵀ) y y - 2*(J*Jᵀ) x y := by
    rw [he]; simp [hne]; nlinarith
  constructor
  · intro x y heq
    by_contra hne
    have hh := (diff_pos (hin t ht) hne).trans_le (hv x y hne)
    change J x = J y at heq
    simp only [Matrix.mul_apply,transpose_apply,heq] at hh
    linarith
  · refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
    have hne := (mem_erase.mp hy).1.symm
    have hp := diff_pos (hin t ht) hne
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (mul_pos (by positivity) hp))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hv x y hne) (by positivity)))

include hAB hn
private lemma int_jit :
    Tendsto (fun η : ℝ => ∫ t in Set.Ioo (0:ℝ) 1, ∫ f, crossingJ P (A+η • C) (B+η • D) f t ∂μ)
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioo (0:ℝ) 1, thinDensity μ P A B t)) := by
  have hs := smaller_jit hin hC hD hCD hAC hBC hAD hBD
  have hd := fun η (hη : 0 < η) => nd_jit hC hD hCD hAC hBC hAD hBD hη
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => (∑ x, ∑ y, |P x y|) * spacingBound A B t)
    (Eventually.of_forall fun η => (crossing_sm P).integral_prod_left.aestronglyMeasurable) ?_
    ((thin_int hAB hin).const_mul _) ?_
  · filter_upwards [eventually_mem_nhdsWithin] with η hη
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine (norm_integral_le_of_norm_le_const (ae_of_all μ (j_bound P (hd η hη) ht))).trans ?_
    simp only [probReal_univ,mul_one]
    exact mul_le_mul_of_nonneg_left (hs η t ht).2 (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact iterated_tie_limit (joint_tie_limit μ P A B C D t (fun η => (hs η t ht).1) (hn t ht))
      (fun η hη => random_tie_limit P (hd η hη) ht)


/-- Level crossing with injective, equal-length coefficient rows. C and D are independent
standard coordinate blocks for the proof, with zero coefficients in the original fields. -/
theorem rank_free_crossing (hf : Integrable id μ) (n c : ℝ)
    (hΔ : ∀ x y, (A*Aᵀ - B*Bᵀ) x y = n * P x y - c)
    (hP : ∀ x y, x.2 = y.2 → P x y = 0) :
    (∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ) - (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ) =
      n/2 * ∫ t in Set.Ioo (0:ℝ) 1, thinDensity μ P A B t := by
  have hj := int_jit (μ := μ) P hAB hin hn hC hD hCD hAC hBC hAD hBD
  have hv := (jitter_shift (A := A) hf hC).sub (jitter_shift (A := B) hf hD)
  refine tendsto_nhds_unique hv ((hj.const_mul (n/2)).congr' ?_)
  filter_upwards [eventually_mem_nhdsWithin] with η hη
  have hd := nd_jit hC hD hCD hAC hBC hAD hBD (show 0 < η from hη)
  have he : (A+η • C)*(B+η • D)ᵀ = 0 := by
    have e : C*Bᵀ = 0 := by simpa using congrArg Matrix.transpose hBC
    simp [Matrix.add_mul,Matrix.mul_add,hAB,hAD,e,hCD]
  have hΔ' : ∀ x y, ((A+η • C)*(A+η • C)ᵀ - (B+η • D)*(B+η • D)ᵀ) x y = n * P x y - c := by
    have cov : ∀ X Y : Matrix (IL × IR) (Fin (N+1)) ℝ, X*Yᵀ = 0 → Y*Yᵀ = 1 →
        (X+η • Y)*(X+η • Y)ᵀ = X*Xᵀ + (η^2) • 1 := by
      intro X Y e h
      have e' : Y*Xᵀ = 0 := by simpa using congrArg Matrix.transpose e
      simp [Matrix.add_mul,Matrix.mul_add,e,e',h,smul_smul,sq]
    rw [cov A C hAC hC,cov B D hBD hD,add_sub_add_right_eq_sub]
    exact hΔ
  have hi : IntegrableOn (fun t => ∫ f, crossingJ P (A+η • C) (B+η • D) f t ∂μ) (Set.Ioo (0:ℝ) 1) := by
    refine Integrable.mono' ((thin_int he (fun t ht =>
      (smaller_jit hin hC hD hCD hAC hBC hAD hBD η t ht).1)).const_mul (∑ x, ∑ y, |P x y|))
      (crossing_sm P).integral_prod_left.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (norm_integral_le_of_norm_le_const (ae_of_all μ (j_bound P hd ht))).trans (by simp)
  exact tendsto_nhds_unique ((full_integral hi).const_mul (n/2)) (random_crossing P hd hf he n c hΔ' hP)

theorem rank_free_spacing (hf : Integrable id μ) {n : ℝ} (hn0 : 0 < n) (c : ℝ)
    (hΔ : ∀ x y, (A*Aᵀ - B*Bᵀ) x y = n * P x y - c)
    (hP : ∀ x y, x.2 = y.2 → P x y = 0) {S : ℝ} (hb : ∀ x y, |P x y| ≤ S) :
    |(∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ)/n - (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ)/n| ≤
      S/2 * ∫ t in Set.Ioo (0:ℝ) 1, thinDensity μ (fun _ _ => 1) A B t := by
  have hj := int_jit (μ := μ) (fun _ _ => 1) hAB hin hn hC hD hCD hAC hBC hAD hBD
  have hv := ((jitter_shift (A := A) hf hC).div_const n).sub ((jitter_shift (A := B) hf hD).div_const n)
  refine le_of_tendsto_of_tendsto hv.abs (hj.const_mul (S/2)) ?_

  filter_upwards [eventually_mem_nhdsWithin] with η hη
  have hd := nd_jit hC hD hCD hAC hBC hAD hBD (show 0 < η from hη)
  have he : (A+η • C)*(B+η • D)ᵀ = 0 := by
    have e : C*Bᵀ = 0 := by simpa using congrArg Matrix.transpose hBC
    simp [Matrix.add_mul,Matrix.mul_add,hAB,hAD,e,hCD]
  have hΔ' : ∀ x y, ((A+η • C)*(A+η • C)ᵀ - (B+η • D)*(B+η • D)ᵀ) x y = n * P x y - c := by
    have cov : ∀ X Y : Matrix (IL × IR) (Fin (N+1)) ℝ, X*Yᵀ = 0 → Y*Yᵀ = 1 →
        (X+η • Y)*(X+η • Y)ᵀ = X*Xᵀ + (η^2) • 1 := by
      intro X Y e h
      have e' : Y*Xᵀ = 0 := by simpa using congrArg Matrix.transpose e
      simp [Matrix.add_mul,Matrix.mul_add,e,e',h,smul_smul,sq]
    rw [cov A C hAC hC,cov B D hBD hD,add_sub_add_right_eq_sub]
    exact hΔ
  exact random_spacing P hd hf he n c hΔ' hP hn0 hb
end GaussianComparison.Static
