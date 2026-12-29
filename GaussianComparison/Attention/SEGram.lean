/-
Paper IV, `app:ampub`, `app:ubk`: state evolution as a Gram–Schmidt recursion.

**Status: proved.** Let `f_1, …, f_J` be adapted: `f_j(z, P)` depends on the columns `P_i`, `i < j`. There are an orthonormal
(or zero) adapted family `V_j(z, g)` and a coefficient matrix `C` such that, with `P_i = Σ_j C_{ij} g_j`,
`f_i(z, P) = Σ_j C_{ij} V_j/√α` almost surely and `C C^⊤ = α E⟨f_i, f_{i'}⟩` (`se_gram`).
-/
import GaussianComparison.Attention.AchGen

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit

noncomputable section

namespace GaussianComparison.Attention

namespace Explore

variable {𝒵 : Type} [MeasurableSpace 𝒵] {L J : ℕ}

/-- The Gaussian fields `P_i = Σ_j C_{ij} g_j`. -/
def Pf {I : Type} (C : I → Fin J → ℝ) (ω : 𝒵 × (Fin J → Fin L → ℝ)) : Fin L → I → ℝ := fun l i => ∑ j, C i j * ω.2 j l

lemma measurable_Pf {I : Type} (C : I → Fin J → ℝ) : Measurable (Pf (𝒵 := 𝒵) (L := L) C) := by unfold Pf; fun_prop

/-- `E⟨A, B⟩`. -/
def ip (ζ : Measure 𝒵) (A B : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) : ℝ := ∫ ω, ∑ l, A ω l * B ω l ∂sampLaw ζ L J

/-- Square integrable. -/
def L2f (ζ : Measure 𝒵) (A : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) : Prop := ∀ l, MemLp (fun ω => A ω l) 2 (sampLaw ζ L J)

variable {ζ : Measure 𝒵}

lemma ip_int {A B : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ} (hA : L2f ζ A) (hB : L2f ζ B) :
    Integrable (fun ω => ∑ l, A ω l * B ω l) (sampLaw ζ L J) := integrable_finsetSum _ fun l _ => (hA l).integrable_mul (hB l)

lemma ip_comm (A B : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) : ip ζ A B = ip ζ B A := by
  unfold ip; congr 1; funext ω; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma ip_sub {A B D : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ} (hA : L2f ζ A) (hB : L2f ζ B) (hD : L2f ζ D) :
    ip ζ (fun ω l => A ω l - B ω l) D = ip ζ A D - ip ζ B D := by
  unfold ip
  rw [← integral_sub (ip_int hA hD) (ip_int hB hD)]
  congr 1; funext ω; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma ip_smul (c : ℝ) (A D : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) : ip ζ (fun ω l => c * A ω l) D = c * ip ζ A D := by
  unfold ip
  rw [← integral_const_mul]
  congr 1; funext ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma ip_sum {I : Type} (s : Finset I) (c : I → ℝ) (A : I → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) (D : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ)
    (hA : ∀ i ∈ s, L2f ζ (A i)) (hD : L2f ζ D) : ip ζ (fun ω l => ∑ i ∈ s, c i * A i ω l) D = ∑ i ∈ s, c i * ip ζ (A i) D := by
  unfold ip
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i hi => (ip_int (hA i hi) hD).const_mul _]
  congr 1; funext ω
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma ip_congr {A A' B B' : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ} (h : ∀ᵐ ω ∂sampLaw ζ L J, A ω = A' ω)
    (h' : ∀ᵐ ω ∂sampLaw ζ L J, B ω = B' ω) : ip ζ A B = ip ζ A' B' :=
  integral_congr_ae (by filter_upwards [h, h'] with ω h1 h2; rw [h1, h2])

lemma ip_self_zero {A : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ} (hA : L2f ζ A) (h : ip ζ A A = 0) : ∀ᵐ ω ∂sampLaw ζ L J, A ω = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg (fun ω => Finset.sum_nonneg fun l _ => mul_self_nonneg (A ω l)) (ip_int hA hA)).1 h
  filter_upwards [h1] with ω hω
  exact dot_self_zero hω

/-- The adapted functions. -/
structure AdFam (ζ : Measure 𝒵) (f : Fin J → 𝒵 → (Fin L → Fin J → ℝ) → Fin L → ℝ) : Prop where
  meas : ∀ j, Measurable fun q : 𝒵 × (Fin L → Fin J → ℝ) => f j q.1 q.2
  l2 : ∀ j (C : Fin J → Fin J → ℝ), L2f ζ (J := J) (fun ω => f j ω.1 (Pf C ω))
  ad : ∀ j z P P', (∀ l, ∀ i < j, P l i = P' l i) → f j z P = f j z P'

theorem se_gram [IsProbabilityMeasure ζ] {f : Fin J → 𝒵 → (Fin L → Fin J → ℝ) → Fin L → ℝ} (hf : AdFam ζ f) {α : ℝ} (hα : 0 < α) :
    ∃ (V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) (e : Fin J → ℝ) (C : Fin J → Fin J → ℝ), OrthoFam ζ V e ∧
      (∀ i, ∀ᵐ ω ∂sampLaw ζ L J, f i ω.1 (Pf C ω) = fun l => ∑ j, C i j * ((√α)⁻¹ * V j ω l)) ∧
      ∀ i i', ∑ j, C i j * C i' j = α * ip ζ (fun ω => f i ω.1 (Pf C ω)) (fun ω => f i' ω.1 (Pf C ω)) := by
  have hsα : 0 < √α := Real.sqrt_pos.2 hα
  -- induction over the number of completed steps
  have key : ∀ m ≤ J, ∃ (V : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ) (e : Fin J → ℝ) (C : Fin J → Fin J → ℝ), OrthoFam ζ V e ∧
      (∀ j : Fin J, m ≤ j.val → V j = fun _ => 0) ∧ (∀ i j : Fin J, i < j → C i j = 0) ∧ (∀ i j, e j = 0 → C i j = 0) ∧
      ∀ i : Fin J, i.val < m → ∀ᵐ ω ∂sampLaw ζ L J, f i ω.1 (Pf C ω) = fun l => ∑ j, C i j * ((√α)⁻¹ * V j ω l) := by
    intro m
    induction m with
    | zero =>
      refine fun _ => ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0, ⟨fun _ => measurable_const, fun _ _ => MemLp.zero', fun _ => Or.inl rfl,
        fun _ _ _ => rfl, fun i j => by simp, fun _ _ _ _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨V, e, C, hV, hV0, hC0, hCe, hrel⟩ := ih (Nat.le_of_succ_le hm)
      set M : Fin J := ⟨m, hm⟩ with hM
      -- the new function and its residual
      set F : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ := fun ω => f M ω.1 (Pf C ω) with hF
      have hFm : Measurable F := (hf.meas M).comp (measurable_fst.prodMk (measurable_Pf C))
      have hF2 : L2f ζ F := hf.l2 M C
      set c : Fin J → ℝ := fun j => ip ζ F (V j) with hc
      set S : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ := fun ω l => ∑ j, c j * V j ω l with hS
      set r : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ := fun ω l => F ω l - S ω l with hr
      have hS2 : L2f ζ S := fun l => memLp_finsetSum _ fun j _ => (hV.l2 j l).const_mul _
      have hSm : Measurable S := measurable_pi_iff.2 fun l => Finset.measurable_sum _ fun j _ => ((measurable_pi_apply l).comp (hV.meas j)).const_mul _
      have hr2 : L2f ζ r := fun l => (hF2 l).sub (hS2 l)
      have hrm : Measurable r := measurable_pi_iff.2 fun l => ((measurable_pi_apply l).comp hFm).sub ((measurable_pi_apply l).comp hSm)
      have hgram : ∀ i j, ip ζ (V i) (V j) = if i = j then e i else 0 := hV.gram
      have hrV : ∀ j, ip ζ r (V j) = 0 := fun j => by
        rw [hr, ip_sub hF2 hS2 (hV.l2 j), hS, ip_sum _ _ _ _ (fun i _ => hV.l2 i) (hV.l2 j)]
        simp only [hgram, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rcases hV.he j with h | h
        · have : c j = 0 := by
            simp only [hc, ip, hV.hz j h, Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero]
          rw [this, zero_mul, sub_zero]; exact this
        · rw [h, mul_one, sub_self]
      have had : ∀ z g g', (∀ i < M, g i = g' i) → F (z, g) = F (z, g') := fun z g g' hg => by
        refine hf.ad M z _ _ fun l i hi => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · rw [hC0 i j hij, zero_mul, zero_mul]
        · change C i j * g j l = C i j * g' j l
          rw [hg j (lt_of_le_of_lt (not_lt.1 hij) hi)]
      have hadS : ∀ z g g', (∀ i < M, g i = g' i) → S (z, g) = S (z, g') := fun z g g' hg => by
        funext l
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : m ≤ j.val
        · rw [hV0 j hj]
        · rw [hV.adapted j z g g' fun i hi => hg i (hi.trans (Fin.lt_def.2 (not_le.1 hj)))]
      set ρ : ℝ := ip ζ r r with hρ
      have hρ0 : 0 ≤ ρ := integral_nonneg fun ω => Finset.sum_nonneg fun l _ => mul_self_nonneg _
      set v : 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ := fun ω l => (√ρ)⁻¹ * r ω l with hv
      have hv2 : L2f ζ v := fun l => (hr2 l).const_mul _
      have hvm : Measurable v := measurable_pi_iff.2 fun l => ((measurable_pi_apply l).comp hrm).const_mul _
      set eM : ℝ := if ρ = 0 then 0 else 1 with heM
      have hvv : ip ζ v v = eM := by
        rw [hv, ip_smul, ip_comm, ip_smul, ← hρ, heM]
        split_ifs with h
        · rw [h]; simp
        · have h1 := Real.mul_self_sqrt hρ0
          have h2 : √ρ ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne hρ0 (Ne.symm h))).ne'
          field_simp; rw [pow_two]; exact h1.symm
      have hvV : ∀ j, ip ζ v (V j) = 0 := fun j => by rw [hv, ip_smul, hrV, mul_zero]
      set V' : Fin J → 𝒵 × (Fin J → Fin L → ℝ) → Fin L → ℝ := fun j => if j = M then v else V j with hV'
      set e' : Fin J → ℝ := fun j => if j = M then eM else e j with he'
      set C' : Fin J → Fin J → ℝ := fun i j => if i = M then (if j = M then √α * √ρ else √α * c j) else C i j with hC'
      have hVM : V M = fun _ => 0 := hV0 M le_rfl
      have hcM : c M = 0 := by simp only [hc, ip, hVM, Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero]
      have hcgt : ∀ j, M < j → c j = 0 := fun j hj => by
        simp only [hc, ip, hV0 j (le_of_lt (Fin.lt_def.1 hj)), Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero]
      -- the fields with index `< M` are unchanged
      have hP : ∀ i ≤ M, ∀ ω : 𝒵 × (Fin J → Fin L → ℝ), f i ω.1 (Pf C' ω) = f i ω.1 (Pf C ω) := fun i hi ω => by
        refine hf.ad i _ _ _ fun l i' hi' => ?_
        have : i' ≠ M := (hi'.trans_le hi).ne
        simp only [Pf, hC', this, if_false]
      refine ⟨V', e', C', ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun j => ?_⟩, fun j hj => ?_, fun i j hij => ?_, fun i j hj => ?_, fun i hi => ?_⟩
      · by_cases h : j = M
        · simp only [hV', h, if_true]; exact hvm
        · simp only [hV', h, if_false]; exact hV.meas j
      · by_cases h : j = M
        · simp only [hV', h, if_true]; exact hv2
        · simp only [hV', h, if_false]; exact hV.l2 j
      · by_cases h : j = M
        · simp only [he', h, if_true, heM]; split_ifs <;> simp
        · simp only [he', h, if_false]; exact hV.he j
      · by_cases h : j = M
        · simp only [he', hV', h, if_true, heM]
          intro h0 ω
          have hρz : ρ = 0 := by by_contra hne; rw [if_neg hne] at h0; exact one_ne_zero h0
          funext l; simp [hv, hρz]
        · simp only [he', hV', h, if_false]; exact hV.hz j
      · change ip ζ (V' i) (V' j) = _
        by_cases hi : i = M
        · by_cases hj : j = M
          · simp only [hV', he', hi, hj, if_true]; exact hvv
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            rw [if_neg hij]; simp only [hV', hi, hj, if_true, if_false]; exact hvV j
        · by_cases hj : j = M
          · have hij : i ≠ j := fun h => hi (h.trans hj)
            rw [if_neg hij]; simp only [hV', hi, hj, if_true, if_false]; rw [ip_comm]; exact hvV i
          · simp only [hV', he', hi, hj, if_false]; exact hgram i j
      · intro z g g' hg
        by_cases h : j = M
        · simp only [hV', h, if_true]
          rw [h] at hg
          funext l; simp only [hv, hr]; rw [had z g g' hg, hadS z g g' hg]
        · simp only [hV', h, if_false]; exact hV.adapted j z g g' hg
      · have h : j ≠ M := fun h => by rw [h] at hj; exact absurd hj (by simp [hM])
        simp only [hV', h, if_false]; exact hV0 j (Nat.le_of_succ_le hj)
      · by_cases h : i = M
        · have hj : j ≠ M := fun h' => (hij.ne (h.trans h'.symm))
          simp only [hC', h, hj, if_true, if_false]; rw [hcgt j (h ▸ hij), mul_zero]
        · simp only [hC', h, if_false]; exact hC0 i j hij
      · by_cases hi : i = M
        · by_cases h : j = M
          · simp only [he', h, if_true, heM] at hj
            have hρz : ρ = 0 := by by_contra hne; rw [if_neg hne] at hj; exact one_ne_zero hj
            simp only [hC', hi, h, if_true, hρz, Real.sqrt_zero, mul_zero]
          · simp only [he', h, if_false] at hj
            have : c j = 0 := by simp only [hc, ip, hV.hz j hj, Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero]
            simp only [hC', hi, h, if_true, if_false, this, mul_zero]
        · by_cases h : j = M
          · simp only [hC', hi, if_false]; rw [h]
            rcases lt_or_gt_of_ne hi with h1 | h1
            · exact hC0 i M h1
            · exact hCe i M (by
                rcases hV.he M with h2 | h2
                · exact h2
                · have := hgram M M
                  rw [if_pos rfl, h2] at this
                  simp [ip, hVM] at this)
          · simp only [he', h, if_false] at hj
            simp only [hC', hi, if_false]; exact hCe i j hj
      · by_cases h : i = M
        · -- the new relation
          have hae : ∀ᵐ ω ∂sampLaw ζ L J, ∀ l, r ω l = √ρ * v ω l := by
            by_cases hρz : ρ = 0
            · filter_upwards [ip_self_zero hr2 hρz] with ω hω l
              rw [hω, hρz]; simp
            · refine ae_of_all _ fun ω l => ?_
              have h2 : √ρ ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne hρ0 (Ne.symm hρz))).ne'
              simp only [hv]; rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
          filter_upwards [hae] with ω hω
          rw [hP i (le_of_eq h) ω, h]
          funext l
          have h1 : F ω l = S ω l + √ρ * v ω l := by rw [← hω l]; simp only [hr]; ring
          change F ω l = _
          rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ M)]
          have h2 : S ω l = ∑ j ∈ Finset.univ.erase M, c j * V j ω l := by
            simp only [hS]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M), hcM, zero_mul, zero_add]
          rw [h2, add_comm]
          congr 1
          · simp only [hC', hV', if_true]; field_simp
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j ≠ M := (Finset.mem_erase.1 hj).1
            simp only [hC', hV', hj', if_true, if_false]; field_simp
        · have hiM : i < M := lt_of_le_of_ne (Fin.le_def.2 (Nat.le_of_lt_succ hi)) h
          filter_upwards [hrel i (Fin.lt_def.1 hiM)] with ω hω
          rw [hP i hiM.le ω, hω]
          funext l
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hC', hV', h, if_false]
          by_cases hj : j = M
          · rw [hj, hC0 i M hiM, zero_mul, zero_mul]
          · simp only [hj, if_false]
  obtain ⟨V, e, C, hV, -, -, hCe, hrel⟩ := key J le_rfl
  refine ⟨V, e, C, hV, fun i => hrel i i.2, fun i i' => ?_⟩
  rw [ip_congr (hrel i i.2) (hrel i' i'.2)]
  have h1 : ∀ i, (fun (ω : 𝒵 × (Fin J → Fin L → ℝ)) l => ∑ j, C i j * ((√α)⁻¹ * V j ω l)) = fun ω l => ∑ j, (C i j * (√α)⁻¹) * V j ω l := fun i => by
    funext ω l; exact Finset.sum_congr rfl fun _ _ => by ring
  have hS2 : ∀ i, L2f ζ (fun (ω : 𝒵 × (Fin J → Fin L → ℝ)) l => ∑ j, (C i j * (√α)⁻¹) * V j ω l) := fun i l => memLp_finsetSum _ fun j _ => (hV.l2 j l).const_mul _
  have hgram : ∀ i j, ip ζ (V i) (V j) = if i = j then e i else 0 := hV.gram
  rw [h1, h1, ip_sum _ _ _ _ (fun j _ => hV.l2 j) (hS2 i'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ip_comm, ip_sum _ _ _ _ (fun j _ => hV.l2 j) (hV.l2 j)]
  simp only [hgram, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : (√α)⁻¹ * (√α)⁻¹ = α⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hα.le]
  rcases hV.he j with h | h
  · rw [hCe i j h]; ring
  · rw [h, mul_one]
    calc C i j * C i' j = α * α⁻¹ * (C i j * C i' j) := by rw [mul_inv_cancel₀ hα.ne', one_mul]
      _ = _ := by rw [← h2]; ring

end Explore

end GaussianComparison.Attention
