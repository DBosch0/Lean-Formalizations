import GaussianComparison.Gaussian.GordonCGMT

/-! A one-sided comparison over arbitrary paired vectors.
The covariance calculation specializes Gaussian/GordonCGMT to singleton rows. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory Real Finset Matrix GaussianComparison.Gauss
noncomputable section

variable {n p K : ℕ}
abbrev GordonNoise (n p : ℕ) := Fin (n*p+p+n+1) → ℝ

def bilinearNoise (x : GordonNoise n p) (u : Fin n → ℝ) (v : Fin p → ℝ) :=
  ∑ i, ∑ j, u i * x (iG i j) * v j

def splitNoise (x : GordonNoise n p) (u : Fin n → ℝ) (v : Fin p → ℝ) :=
  enrm u * ∑ j, x (ig n j) * v j + enrm v * ∑ i, x (ih p i) * u i

theorem finite_slepian [NeZero K] (u : Fin K → Fin n → ℝ) (v : Fin K → Fin p → ℝ)
    (ψ : Fin K → ℝ) (c : ℝ) :
    (gaussPi (n*p+p+n+1)).real {x | ∃ i, bilinearNoise x (u i) (v i) + ψ i ≤ c} ≤
      2 * (gaussPi (n*p+p+n+1)).real {x | ∃ i, splitNoise x (u i) (v i) + ψ i ≤ c} := by
  let A : Matrix (Fin K) (Fin (n * p + p + n + 1)) ℝ := fun a =>
    rowVec (fun i j => u a i * v a j) 0 0 (enrm (u a) * enrm (v a))
  let B : Matrix (Fin K) (Fin (n * p + p + n + 1)) ℝ := fun a =>
    rowVec 0 (fun j => enrm (u a) * v a j) (fun i => enrm (v a) * u a i) 0
  have cAA : ∀ a b, ∑ i, A a i * A b i =
      (∑ i, u a i * u b i) * (∑ j, v a j * v b j) +
        enrm (u a) * enrm (v a) * (enrm (u b) * enrm (v b)) := by
    intro a b
    rw [sum_rowVec]
    simp only [A, rowVec_iG, rowVec_ig, rowVec_ih, rowVec_last, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    rw [Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have cBB : ∀ a b, ∑ i, B a i * B b i =
      enrm (u a) * enrm (u b) * (∑ j, v a j * v b j) +
        enrm (v a) * enrm (v b) * (∑ i, u a i * u b i) := by
    intro a b
    rw [sum_rowVec]
    simp only [B, rowVec_iG, rowVec_ig, rowVec_ih, rowVec_last, Pi.zero_apply, sum_const_zero,
      zero_add, mul_zero, add_zero, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  have hw : ∀ a, 0 ≤ A a (Fin.last _) := fun a => by
    simp only [A, rowVec_last]; exact mul_nonneg (enrm_nonneg _) (enrm_nonneg _)
  have hdiag : ∀ a, ∑ i, B a i * B a i = ∑ i, A a i * A a i := fun a => by
    rw [cAA, cBB, ← enrm_mul_self, ← enrm_mul_self]; ring
  have hdiff : ∀ a b, id a ≠ id b → ∑ i, B a i * B b i ≤ ∑ i, A a i * A b i := by
    intro a b _
    rw [cAA, cBB]
    have h1 := inner_le_enrm (u a) (u b)
    have h2 := inner_le_enrm (v a) (v b)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have G := gordon_po_ao id Function.surjective_id ψ c A B hw hdiag
    (fun _ _ h e => (h e).elim) hdiff

  have em (y : Fin K → ℝ) : mmF Function.surjective_id (y+ψ) ≤ c ↔ ∃ i, y i + ψ i ≤ c := by
    rw [← not_lt,lt_mmF_iff]
    simp [sub_lt_iff_lt_add]
  have eA (x : GordonNoise n p) (a : Fin K) :
      (dropLast A *ᵥ x) a = bilinearNoise x (u a) (v a) := by
    rw [show (dropLast A *ᵥ x) a = (A *ᵥ x) a - A a (Fin.last _) * x (Fin.last _) by
      linarith [mulVec_eq_dropLast A x a]]
    simp only [mulVec, dotProduct]
    rw [sum_rowVec]
    simp only [A, rowVec_last, Pi.zero_apply, zero_mul, sum_const_zero, add_zero,
      add_sub_cancel_right,bilinearNoise]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have eB (x : GordonNoise n p) (a : Fin K) :
      (B *ᵥ x) a = splitNoise x (u a) (v a) := by
    simp only [mulVec, dotProduct]
    rw [sum_rowVec]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add, add_zero,
      splitNoise,Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  simpa only [em,eA,eB] using G


theorem paired_slepian {ι : Type*} (u : ι → Fin n → ℝ) (v : ι → Fin p → ℝ)
    (ψ : ι → ℝ) (c : ℝ) (S : Set (GordonNoise n p))
    (hs : ∀ x i, splitNoise x (u i) (v i) + ψ i ≤ c → x ∈ S) :
    (gaussPi (n*p+p+n+1)).real {x | ∃ i, bilinearNoise x (u i) (v i) + ψ i < c} ≤
      2 * (gaussPi (n*p+p+n+1)).real S := by
  classical
  let μ := gaussPi (n*p+p+n+1)
  let U (i : ι) := {x | bilinearNoise x (u i) (v i) + ψ i < c}
  have ho (i : ι) : IsOpen (U i) := by
    apply isOpen_lt _ continuous_const
    unfold bilinearNoise
    fun_prop
  have hn : 0 ≤ 2 * μ.real S := by positivity
  change μ.real {x | ∃ i, x ∈ U i} ≤ 2 * μ.real S
  rw [show {x | ∃ i, x ∈ U i} = ⋃ i, U i by ext; simp,Measure.real,← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hn,
    (isOpen_iUnion ho).measure_eq_iSup_isCompact]
  refine iSup_le fun T => iSup_le fun ht => iSup_le fun hT => ?_
  obtain ⟨s,h⟩ := hT.elim_finite_subcover U ho ht
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hn]
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he] at h
    simp [h]
  have : Nonempty ↥s := he.to_subtype
  let e := (Fintype.equivFin ↥s).symm
  let f := fun k => (e k).val
  refine le_trans ?_ ((finite_slepian (u ∘ f) (v ∘ f) (ψ ∘ f) c).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num)))
  · refine measureReal_mono ?_
    intro x hx
    obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp (h hx)
    obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
    exact ⟨k,by simpa only [Function.comp_apply,f,hk] using
      (show bilinearNoise x (u i) (v i) + ψ i < c from hx').le⟩
  · rintro x ⟨k,hk⟩
    exact hs x (f k) hk

end
end GaussianComparison.Attention.Shortcut
