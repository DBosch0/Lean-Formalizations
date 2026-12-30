import GaussianComparison.Quant.ChiMean
import GaussianComparison.Quant.OrderMean
import GaussianComparison.Gaussian.Conc

/-! The augmented Gordon comparison retains the scalar Gaussian for expectation bounds.
The covariance calculation follows Gaussian.GordonCGMT.gordon_cgmt. -/
namespace GaussianComparison.Quant.Augmented
open MeasureTheory ProbabilityTheory Real Finset Matrix GaussianComparison.Gauss
noncomputable section
variable {n p K L : ℕ} [NeZero K] [NeZero L]

abbrev Space (n p : ℕ) := Fin (n*p+p+n+1) → ℝ

theorem lower (u : Fin L → Fin n → ℝ) (v : Fin K → Fin p → ℝ)
    (hu : ∀ l, enrm (u l) = 1) (hv : ∀ k, enrm (v k) = 1) (c : ℝ) :
    (gaussPi (n*p+p+n+1)).real {x | c < mm2 (fun k l =>
      (gB n x ⬝ᵥ v k) + (hB p x ⬝ᵥ u l))} ≤
    (gaussPi (n*p+p+n+1)).real {x | c < mm2 (fun k l =>
      bil x (u l) (v k) + x (Fin.last _))} := by
  let A : Matrix (Fin (K * L)) (Fin (n * p + p + n + 1)) ℝ := fun a =>
    rowVec (fun i j => u ((finProdFinEquiv (m := K) (n := L)).symm a).2 i * v ((finProdFinEquiv (m := K) (n := L)).symm a).1 j) 0 0 (enrm (u ((finProdFinEquiv (m := K) (n := L)).symm a).2) * enrm (v ((finProdFinEquiv (m := K) (n := L)).symm a).1))
  let B : Matrix (Fin (K * L)) (Fin (n * p + p + n + 1)) ℝ := fun a =>
    rowVec 0 (fun j => enrm (u ((finProdFinEquiv (m := K) (n := L)).symm a).2) * v ((finProdFinEquiv (m := K) (n := L)).symm a).1 j) (fun i => enrm (v ((finProdFinEquiv (m := K) (n := L)).symm a).1) * u ((finProdFinEquiv (m := K) (n := L)).symm a).2 i) 0
  -- covariances
  have cAA : ∀ a b, ∑ i, A a i * A b i =
      (∑ i, u ((finProdFinEquiv (m := K) (n := L)).symm a).2 i * u ((finProdFinEquiv (m := K) (n := L)).symm b).2 i) * (∑ j, v ((finProdFinEquiv (m := K) (n := L)).symm a).1 j * v ((finProdFinEquiv (m := K) (n := L)).symm b).1 j) +
        enrm (u ((finProdFinEquiv (m := K) (n := L)).symm a).2) * enrm (v ((finProdFinEquiv (m := K) (n := L)).symm a).1) * (enrm (u ((finProdFinEquiv (m := K) (n := L)).symm b).2) * enrm (v ((finProdFinEquiv (m := K) (n := L)).symm b).1)) := by
    intro a b
    rw [sum_rowVec]
    simp only [A, rowVec_iG, rowVec_ig, rowVec_ih, rowVec_last, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    rw [Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have cBB : ∀ a b, ∑ i, B a i * B b i =
      enrm (u ((finProdFinEquiv (m := K) (n := L)).symm a).2) * enrm (u ((finProdFinEquiv (m := K) (n := L)).symm b).2) * (∑ j, v ((finProdFinEquiv (m := K) (n := L)).symm a).1 j * v ((finProdFinEquiv (m := K) (n := L)).symm b).1 j) +
        enrm (v ((finProdFinEquiv (m := K) (n := L)).symm a).1) * enrm (v ((finProdFinEquiv (m := K) (n := L)).symm b).1) * (∑ i, u ((finProdFinEquiv (m := K) (n := L)).symm a).2 i * u ((finProdFinEquiv (m := K) (n := L)).symm b).2 i) := by
    intro a b
    rw [sum_rowVec]
    simp only [B, rowVec_iG, rowVec_ig, rowVec_ih, rowVec_last, Pi.zero_apply, sum_const_zero,
      zero_add, mul_zero, add_zero, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  have hdiag : ∀ a, ∑ i, B a i * B a i = ∑ i, A a i * A a i := fun a => by
    rw [cAA, cBB, ← enrm_mul_self, ← enrm_mul_self]; ring
  have hsame : ∀ a b, a ≠ b → rowK a = rowK b → ∑ i, A a i * A b i ≤ ∑ i, B a i * B b i := by
    intro a b _ hk
    simp only [rowK] at hk
    rw [cAA, cBB, ← hk, ← enrm_mul_self]; exact le_of_eq (by ring)
  have hdiff : ∀ a b, rowK a ≠ rowK b → ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i := by
    intro a b _
    rw [cAA, cBB]
    have h1 := inner_le_enrm (u ((finProdFinEquiv (m := K) (n := L)).symm a).2) (u ((finProdFinEquiv (m := K) (n := L)).symm b).2)
    have h2 := inner_le_enrm (v ((finProdFinEquiv (m := K) (n := L)).symm a).1) (v ((finProdFinEquiv (m := K) (n := L)).symm b).1)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have G := gordon_prob_mm rowK rowK_surj c B A hdiag hsame hdiff
  have eA (x : Space n p) : mmF rowK_surj (A *ᵥ x) =
      mm2 (fun k l => bil x (u l) (v k) + x (Fin.last _)) := by
    rw [mmF_eq_mm2]
    congr 1; funext k l
    simp only [mulVec,dotProduct]
    rw [sum_rowVec]
    simp only [Equiv.symm_apply_apply,Pi.zero_apply,zero_mul,sum_const_zero,
      add_zero,hu,hv,one_mul,bil]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have eB (x : Space n p) : mmF rowK_surj (B *ᵥ x) =
      mm2 (fun k l => (gB n x ⬝ᵥ v k) + (hB p x ⬝ᵥ u l)) := by
    rw [mmF_eq_mm2]
    congr 1; funext k l
    simp only [mulVec,dotProduct]
    rw [sum_rowVec]
    simp only [ Equiv.symm_apply_apply,Pi.zero_apply,zero_mul,sum_const_zero,
      zero_add,add_zero,hu,hv,mul_one,mul_zero,gB,hB,mul_comm]
  simp_rw [eA,eB] at G
  exact G

theorem witness (hn : 0 < n) (g : Fin n → ℝ) :
    ∃ u ∈ Sph n, u ⬝ᵥ g = enrm g := by
  by_cases h : enrm g = 0
  · obtain ⟨u,hu⟩ := sph_nonempty hn
    exact ⟨u,hu,by rw [h,eq_zero_of_enrm h,dotProduct_zero]⟩
  have hp := (enrm_nonneg g).lt_of_ne (Ne.symm h)
  refine ⟨(enrm g)⁻¹ • g,?_,?_⟩
  · change enrm _ = 1
    rw [enrm_smul,abs_of_pos (by positivity),inv_mul_cancel₀ h]
  · rw [smul_dotProduct,smul_eq_mul,dotProduct,← enrm_mul_self,inv_mul_cancel_left₀ h]

theorem bil_eq (x : Space n p) (u : Fin n → ℝ) (v : Fin p → ℝ) :
    bil x u v = u ⬝ᵥ Gv x v := by
  simp [bil,Gv,dotProduct,Finset.mul_sum,mul_assoc]

private theorem increment {u : Fin n → ℝ} {v : Fin p → ℝ}
    (hu : enrm u = 1) (hv : enrm v = 1) (x y : Space n p) :
    bil x u v - bil y u v ≤ enrm (x-y) := by
  let a := rowVec (fun i j => u i * v j) 0 0 0
  have ha : enrm a = 1 := by
    have h := enrm_mul_self a
    rw [show a = rowVec (fun i j => u i * v j) 0 0 0 from rfl,sum_rowVec] at h
    simp only [rowVec_iG,Pi.zero_apply,zero_mul,sum_const_zero,add_zero] at h
    have e : ∑ i, ∑ j, u i*v j*(u i*v j) = 1 := by
      have h' : (∑ i, u i*u i)*(∑ j, v j*v j) = 1 := by
        rw [← enrm_mul_self,← enrm_mul_self,hu,hv,one_mul,one_mul]
      rw [← h',sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e] at h
    change enrm a * enrm a = 1 at h
    nlinarith [enrm_nonneg a]
  have h := inner_le_enrm a (x-y)
  rw [ha,one_mul] at h
  unfold a at h
  rw [sum_rowVec] at h
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero,Pi.sub_apply] at h
  refine le_trans (le_of_eq ?_) h
  simp only [bil,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def high (u : Fin K → Fin n → ℝ) (v : Fin K → Fin p → ℝ) (x : Space n p) :=
  univ.sup' univ_nonempty fun i => bil x (u i) (v i)

def low (n : ℕ) (v : Fin K → Fin p → ℝ) (x : Space n p) :=
  univ.inf' univ_nonempty fun i => enrm (Gv (n:=n) x (v i))

private theorem lip (F : Space n p → ℝ) (h : ∀ x y, F x - F y ≤ enrm (x-y)) (x y) :
    |F x - F y| ≤ 1 * √(∑ i, (x i - y i)^2) := by
  have e : enrm (y-x) = enrm (x-y) := by simp [enrm,sub_sq_comm (y _) (x _)]
  rw [one_mul,abs_sub_le_iff]
  exact ⟨h x y,(h y x).trans_eq e⟩

theorem high_lip {u : Fin K → Fin n → ℝ} {v : Fin K → Fin p → ℝ}
    (hu : ∀ i, enrm (u i) = 1) (hv : ∀ i, enrm (v i) = 1) (x y) :
    |high u v x - high u v y| ≤ 1 * √(∑ i, (x i - y i)^2) := by
  refine lip _ ?_ x y
  intro x y
  rw [sub_le_iff_le_add]
  refine sup'_le _ _ fun i hi => ?_
  exact (sub_le_iff_le_add.mp (increment (hu i) (hv i) x y)).trans
    (add_le_add le_rfl (le_sup' (fun j => bil y (u j) (v j)) hi))

theorem low_lip (hn : 0 < n) {v : Fin K → Fin p → ℝ}
    (hv : ∀ i, enrm (v i) = 1) (x y) :
    |low n v x - low n v y| ≤ 1 * √(∑ i, (x i - y i)^2) := by
  refine lip _ ?_ x y
  intro x y
  rw [sub_le_comm]
  refine le_inf' _ _ fun i hi => ?_
  obtain ⟨u,hu,he⟩ := witness hn (Gv (n:=n) x (v i))
  have h := increment hu (hv i) x y
  rw [bil_eq,he,bil_eq] at h
  have he' := inner_le_enrm u (Gv (n:=n) y (v i))
  rw [show enrm u = 1 from hu,one_mul] at he'
  rw [sub_le_comm]
  exact (sub_le_sub (inf'_le (fun j => enrm (Gv (n:=n) x (v j))) hi) he').trans h

end
end GaussianComparison.Quant.Augmented
