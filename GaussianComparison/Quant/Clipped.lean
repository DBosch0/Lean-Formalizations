import GaussianComparison.Quant.Bartlett

/-! Full suffix feedback in triangular coordinates. -/
namespace GaussianComparison.Quant.Clipped
open MeasureTheory Matrix GaussianComparison.Gauss GaussianComparison.Cascade
open Bartlett
noncomputable section
variable {p : ℕ} {A R M : KM p}

private theorem upper {B : KM p} (h : triangular B) : B.IsUpperTriangular :=
  fun _ _ h' => h.2 _ _ h'

private theorem diagonal_mul {A B : KM p} (ha : A.IsUpperTriangular)
    (hb : B.IsUpperTriangular) (i : Fin p) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [ha h,zero_mul]
    · rw [hb h,mul_zero]
  · simp

theorem product (ha : triangular A) (hr : triangular R) : triangular (A * R) :=
  ⟨fun i => by rw [diagonal_mul (upper ha) (upper hr)]; exact mul_pos (ha.1 i) (hr.1 i),
    fun _ _ h => (upper ha).mul (upper hr) h⟩

/-- The upper triangularity of H M is the complete set of suffix normal equations. -/
theorem diagonal_step {B : KM p} (hb : triangular B)
    (hm : M.IsLowerTriangular) (hd : ∀ i, M i i = 1)
    (fit : (B * Bᵀ * M).IsUpperTriangular) :
    Bᵀ * M = diagonal (fun i => B i i) := by
  have hu : IsUnit B.det := by
    rw [det_of_isUpperTriangular (upper hb)]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hb.1 i).ne')
  let _ := ((Matrix.isUnit_iff_isUnit_det B).mpr hu).invertible
  have hl : (Bᵀ * M).IsLowerTriangular :=
    (show Bᵀ.IsLowerTriangular from fun _ _ h => hb.2 _ _ h).mul hm
  have hh : (Bᵀ * M).IsUpperTriangular := by
    have e := (show B⁻¹.IsUpperTriangular from
      blockTriangular_inv_of_blockTriangular (upper hb)).mul fit
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul] at e
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · rw [hl h,diagonal_apply_ne _ h.ne]
  · subst j
    have ht : Mᵀ.IsUpperTriangular := fun _ _ h => hm h
    have e := diagonal_mul ht (upper hb) i
    rw [← transpose_transpose (Bᵀ * M),transpose_mul,transpose_transpose,transpose_apply,e,
      transpose_apply,hd,one_mul,diagonal_apply_eq]
  · rw [hh h,diagonal_apply_ne _ h.ne']

def past (A : KM p) (e : Fin p → ℝ) (i : Fin p) :=
  ∑ j ∈ Finset.Iio i, A j i * e j

theorem component (ha : triangular A) (e : Fin p → ℝ) (i : Fin p) :
    (Aᵀ *ᵥ e) i = past A e i + A i i * e i := by
  change (∑ j, A j i * e j) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  symm
  refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr
    ⟨(Finset.mem_Iio.mp hj).ne,Finset.mem_univ _⟩) ?_
  intro j h h'
  rw [ha.2 _ _ (lt_of_le_of_ne (le_of_not_gt (fun e => h' (Finset.mem_Iio.mpr e)))
    (Finset.mem_erase.mp h).1.symm),zero_mul]

theorem transition (ha : triangular A) (hr : triangular R)
    (hm : M.IsLowerTriangular) (hd : ∀ i, M i i = 1)
    (fit : ((A * R) * (A * R)ᵀ * M).IsUpperTriangular)
    (e f : Fin p → ℝ) (he : e = M *ᵥ (e - f)) :
    (∀ i, f i = -(past A e i + past R (Aᵀ *ᵥ e) i / R i i) / A i i) ∧
    Chi.stat ((A * R)ᵀ *ᵥ e) =
      ∑ i, A i i ^ 2 * (R i i)^2 * (e i - f i)^2 := by
  have h (i : Fin p) : ((A * R)ᵀ *ᵥ e) i = A i i * R i i * (e i - f i) := by
    conv_lhs => rw [he,mulVec_mulVec,diagonal_step (product ha hr) hm hd fit,
      mulVec_diagonal, diagonal_mul (upper ha) (upper hr)]
    rfl
  constructor
  · intro i
    have eq := h i
    rw [transpose_mul,← mulVec_mulVec,component hr,component ha] at eq
    have ai := ha.1 i
    have ri := hr.1 i
    field_simp
    linarith
  · unfold Chi.stat
    exact Finset.sum_congr rfl fun i _ => by rw [h]; ring

abbrev Out (p : ℕ) := (Fin p → ℝ) × ℝ × ℝ
abbrev Round := ℝ → ℝ

def lead (A : KM (p+1)) := A.submatrix Fin.castSucc Fin.castSucc
def last (A : KM (p+1)) := fun i : Fin p => A i.castSucc (Fin.last p)
def diagEnd (A : KM (p+1)) := A (Fin.last p) (Fin.last p)

def push (rd : Round) (A : KM (p+1)) (w : Fin (p+1) → ℝ)
    (o : Out p) (a t : ℝ) : Out (p+1) :=
  let b := last A ⬝ᵥ o.1
  let f := -(b + t) / diagEnd A
  let e := rd (w (Fin.last p) + f) - w (Fin.last p)
  (Fin.lastCases e o.1, o.2.1 + (b + diagEnd A * e)^2,
    o.2.2 + diagEnd A ^ 2 * a * (e - f)^2)

def run (rd : Round) : {p : ℕ} → KM p → (Fin p → ℝ) → KM p → Out p
  | 0, _, _, _ => (0,0,0)
  | _p+1, A, w, R =>
    let o := run rd (lead A) (w ∘ Fin.castSucc) (lead R)
    push rd A w o (diagEnd R ^ 2) ((last R ⬝ᵥ ((lead A)ᵀ *ᵥ o.1)) / diagEnd R)

theorem lead_tri {A : KM (p+1)} (ha : triangular A) : triangular (lead A) :=
  ⟨fun _ => ha.1 _, fun _ _ h => ha.2 _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)⟩

theorem leading {A : KM (p+1)} (ha : triangular A) (e : Fin (p+1) → ℝ) :
    (Aᵀ *ᵥ e) ∘ Fin.castSucc = (lead A)ᵀ *ᵥ (e ∘ Fin.castSucc) := by
  funext i
  change ∑ j, A j i.castSucc * e j = _
  rw [Fin.sum_univ_castSucc,ha.2 _ _ (Fin.castSucc_lt_last i),zero_mul,add_zero]
  rfl

theorem past_prefix (A : KM (p+1)) (e : Fin (p+1) → ℝ) (i : Fin p) :
    past A e i.castSucc = past (lead A) (e ∘ Fin.castSucc) i := by
  have h (j : Fin (p+1)) : j < i.castSucc → ∃ l : Fin p, l.castSucc = j := by
    intro hj
    exact ⟨⟨j.val,by omega⟩,by ext; rfl⟩
  symm
  apply Finset.sum_bij (fun j _ => j.castSucc)
  · simp
  · exact fun _ _ _ _ e => Fin.castSucc_injective _ e
  · intro j hj
    obtain ⟨l,rfl⟩ := h j (Finset.mem_Iio.mp hj)
    exact ⟨l,by simpa using hj,rfl⟩
  · intros; rfl

theorem past_last (A : KM (p+1)) (e : Fin (p+1) → ℝ) :
    past A e (Fin.last p) = last A ⬝ᵥ (e ∘ Fin.castSucc) := by
  have eq : Finset.Iio (Fin.last p) = Finset.univ.erase (Fin.last p) := by
    ext i
    simp only [Finset.mem_Iio,Finset.mem_erase,Finset.mem_univ,and_true]; exact (Fin.le_last i).lt_iff_ne
  unfold past
  rw [eq]
  have h := Fin.sum_univ_castSucc (fun j => A j (Fin.last p) * e j)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last p))] at h
  exact add_right_cancel h

def cost (A R : KM p) (e f : Fin p → ℝ) :=
  ∑ i, A i i ^ 2 * (R i i)^2 * (e i - f i)^2

theorem evaluate (rd : Round) (ha : triangular A)
    (w e f : Fin p → ℝ) (he : ∀ i, e i = rd (w i + f i) - w i)
    (hf : ∀ i, f i = -(past A e i + past R (Aᵀ *ᵥ e) i / R i i) / A i i) :
    run rd A w R = (e,Chi.stat (Aᵀ *ᵥ e),cost A R e f) := by
  induction p with
  | zero =>
    have h : e = 0 := Subsingleton.elim _ _
    simp [run,h,Chi.stat,cost]
  | succ p ih =>
    have ht (i : Fin p) :
        (f ∘ Fin.castSucc) i = -(past (lead A) (e ∘ Fin.castSucc) i +
          past (lead R) ((lead A)ᵀ *ᵥ (e ∘ Fin.castSucc)) i / lead R i i) / lead A i i := by
      have h := hf i.castSucc
      rw [past_prefix,past_prefix,leading ha] at h
      exact h
    rw [run,ih (lead_tri ha) (w ∘ Fin.castSucc) (e ∘ Fin.castSucc) (f ∘ Fin.castSucc)
      (fun i => he i.castSucc) ht]
    have hl := hf (Fin.last p)
    rw [past_last,past_last,leading ha] at hl
    have hy : Chi.stat (Aᵀ *ᵥ e) = Chi.stat ((lead A)ᵀ *ᵥ (e ∘ Fin.castSucc)) +
        (last A ⬝ᵥ (e ∘ Fin.castSucc) + diagEnd A * e (Fin.last p))^2 := by
      rw [← leading ha]
      unfold Chi.stat
      rw [Fin.sum_univ_castSucc,component ha e (Fin.last p),past_last]
      rfl
    have hw : (Fin.lastCases (motive:=fun _ => ℝ) (e (Fin.last p))
        (e ∘ Fin.castSucc) : Fin (p+1) → ℝ) = e := by
      funext i; cases i using Fin.lastCases <;> simp
    simp only [push,diagEnd,← hl,← he,hw,hy]
    congr 2
    unfold cost
    rw [Fin.sum_univ_castSucc (fun i : Fin (p+1) => A i i ^ 2 * R i i ^ 2 * (e i - f i)^2)]
    rfl

theorem energy (rd : Round) (ha : triangular A) (w : Fin p → ℝ) (R : KM p) :
    (run rd A w R).2.1 = Chi.stat (Aᵀ *ᵥ (run rd A w R).1) := by
  induction p with
  | zero => simp [run,Chi.stat]
  | succ p ih =>
    let o := run rd (lead A) (w ∘ Fin.castSucc) (lead R)
    let e := (run rd A w R).1
    have h : e ∘ Fin.castSucc = o.1 := by
      funext i
      simp [e,o,run,push]
    have he : (run rd A w R).2.1 = o.2.1 +
        (last A ⬝ᵥ o.1 + diagEnd A * e (Fin.last p))^2 := by
      simp [e,o,run,push]
    have hp : o.2.1 = Chi.stat ((lead A)ᵀ *ᵥ o.1) := ih (lead_tri ha) _ _
    have hl : (Aᵀ *ᵥ e) ∘ Fin.castSucc = (lead A)ᵀ *ᵥ o.1 := by rw [leading ha,h]
    change _ = Chi.stat (Aᵀ *ᵥ e)
    rw [he,hp,← hl]
    unfold Chi.stat
    rw [Fin.sum_univ_castSucc (fun i : Fin (p+1) => (Aᵀ *ᵥ e) i ^ 2),
      component ha e (Fin.last p),past_last,h]
    rfl

theorem actual (rd : Round) (ha : triangular A) (hr : triangular R)
    (hm : M.IsLowerTriangular) (hd : ∀ i, M i i = 1)
    (fit : ((A * R) * (A * R)ᵀ * M).IsUpperTriangular)
    (w e f : Fin p → ℝ) (he : e = M *ᵥ (e - f)) (hq : ∀ i, e i = rd (w i + f i) - w i) :
    run rd A w R = (e,Chi.stat (Aᵀ *ᵥ e),Chi.stat ((A * R)ᵀ *ᵥ e)) := by
  obtain ⟨ht,hc⟩ := transition ha hr hm hd fit e f he
  rw [hc]
  exact evaluate rd ha w e f hq ht

end
end GaussianComparison.Quant.Clipped
