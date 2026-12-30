import GaussianComparison.Quant.Refit

/-! Covariance intervals, including singular differences of the endpoints. -/
namespace GaussianComparison.Quant.Interval
open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℝ

omit [DecidableEq I] in
private theorem congruent {S : M} (h : 0 ≤ S) (A : M) : 0 ≤ Aᵀ*S*A :=
  Matrix.nonneg_iff_posSemidef.mpr (h.posSemidef.conjTranspose_mul_mul_same A)

omit [Fintype I] [DecidableEq I] in
private theorem symmetric {A : M} (h : 0 ≤ A) : Aᵀ = A := by
  simpa using h.posSemidef.isHermitian.eq

theorem inverse_on_range {R : M} (hr : Rᵀ = R) :
    ∃ P : M, Pᵀ = P ∧ R*P = P*R ∧ R*P*R = R := by
  have hh : R.IsHermitian := by simpa [IsHermitian] using hr
  let U : M := hh.eigenvectorUnitary
  let a := hh.eigenvalues
  have hu : Uᵀ * U = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using hh.eigenvectorUnitary.property.1
  have he : R = U*diagonal a*Uᵀ := by
    simpa [U,a,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def]
      using hh.spectral_theorem
  let D := fun b : I → ℝ => U * diagonal b * Uᵀ
  have e (b c : I → ℝ) : D b * D c = D (fun i => b i * c i) := by
    unfold D
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U,hu,Matrix.one_mul,← Matrix.mul_assoc (diagonal b),
      diagonal_mul_diagonal]
  change R = D a at he
  rw [he]
  refine ⟨D (fun i => (a i)⁻¹),?_,?_,?_⟩
  · simp [D,transpose_mul,Matrix.mul_assoc]
  · rw [e,e]; simp [mul_comm]
  · rw [e,e]; simp

private theorem vanish {S D : M} (hs : 0 ≤ S) (hz : Dᵀ * S * D = 0) : S * D = 0 := by
  let B := CFC.sqrt S
  have hb : Bᵀ = B := symmetric (CFC.sqrt_nonneg S)
  have e : B*B = S := CFC.sqrt_mul_sqrt_self _ hs
  have h : (B*D)ᴴ * (B*D) = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial,transpose_mul,hb,← Matrix.mul_assoc,
      Matrix.mul_assoc Dᵀ,e,hz]
  have he : B * D = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [h,trace_zero])
  rw [← e,Matrix.mul_assoc,he,Matrix.mul_zero]

theorem factor {S R : M} (hs : 0 ≤ S) (hr : Rᵀ = R) (hk : S ≤ R*R) :
    ∃ F : M, 0 ≤ F ∧ F ≤ 1 ∧ S = R * F * R := by
  obtain ⟨P,hp,hc,he⟩ := inverse_on_range hr
  let D := 1-R*P
  have hd : Dᵀ = D := by simp [D,transpose_mul,hr,hp,hc]
  have hz : R*D = 0 := by
    unfold D
    rw [Matrix.mul_sub,Matrix.mul_one,hc,← Matrix.mul_assoc,he,sub_self]
  have hl := congruent (sub_nonneg.mpr hk) D
  rw [Matrix.mul_sub Dᵀ (R*R) S,Matrix.sub_mul,Matrix.mul_assoc Dᵀ (R*R),Matrix.mul_assoc R R,
    hz,Matrix.mul_zero,Matrix.mul_zero,zero_sub,neg_nonneg] at hl
  have h := vanish hs (le_antisymm hl (congruent hs D))
  have h1 : S * (R*P) = S := by
    symm; simpa [D,Matrix.mul_sub,sub_eq_zero] using h
  have h2 := congrArg Matrix.transpose h1
  simp only [transpose_mul,hp,hr,symmetric hs] at h2
  have hi := congruent (sub_nonneg.mpr hk) P
  have h3 : Pᵀ * (R*R) * P = R*P := by
    rw [hp,← Matrix.mul_assoc,← hc,he]
  rw [Matrix.mul_sub,Matrix.sub_mul,h3] at hi
  have h4 : R*P ≤ 1 := by
    have h5 := congruent (show (0:M) ≤ 1 by exact zero_le_one) D
    rw [hd,Matrix.mul_one,show D*D = D by
      unfold D
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,
        ← Matrix.mul_assoc,he,sub_self,sub_zero]] at h5
    exact sub_nonneg.mp h5
  refine ⟨Pᵀ*S*P,congruent hs _,(sub_nonneg.mp hi).trans h4,?_⟩
  rw [hp,← Matrix.mul_assoc,← Matrix.mul_assoc,hc,h2,Matrix.mul_assoc,← hc,h1]

def cap (L U G : M) := (L*G).trace + (CFC.sqrt (U-L) * G * CFC.sqrt (U-L))⁺.trace

theorem interval {S L U G : M} (hl : L ≤ S) (hu : S ≤ U) (hg : IsSelfAdjoint G) :
    (S*G).trace ≤ cap L U G := by
  let R := CFC.sqrt (U-L)
  have hr : Rᵀ = R := symmetric (CFC.sqrt_nonneg _)
  have he : R * R = U-L := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr (hl.trans hu))
  obtain ⟨F,hf,h1,h2⟩ := factor (sub_nonneg.mpr hl) hr
    (by rw [he]; gcongr)
  have hh : IsSelfAdjoint (R*G*R) := by
    change (R*G*R)ᴴ = _
    have h : Gᵀ = G := by simpa [IsSelfAdjoint,Matrix.star_eq_conjTranspose] using hg
    simp [transpose_mul,h,hr,Matrix.mul_assoc]
  have h := Refit.support hf (show F ≤ (1:ℝ) • (1:M) by simpa using h1) hh
  rw [one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ R,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← h2,Matrix.sub_mul,trace_sub] at h
  exact (sub_le_iff_le_add'.mp h)

theorem both {S L U G : M} {s : ℝ} (hl : L ≤ S) (hu : S ≤ U)
    (hs : 0 ≤ S) (hb : S ≤ s • (1:M)) (hg : IsSelfAdjoint G) (v : ℝ) :
    (S*G).trace + v ≤ min (s * G⁺.trace) (cap L U G) + v :=
  add_le_add_left (le_min (Refit.support hs hb hg) (interval hl hu hg)) _

/-- The comparison may choose its contrast and allowance on the interval sample. -/
theorem simultaneous {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : M} {s δ α : ℝ} (hs : 0 ≤ S) (hb : S ≤ s • (1:M))
    (L U : Ω → M) (G : Ω → J → M) (loss v : Ω → J → ℝ)
    (hg : ∀ w j, IsSelfAdjoint (G w j))
    (hi : μ.real {w | ¬(L w ≤ S ∧ S ≤ U w)} ≤ α)
    (ha : μ.real {w | ∃ j, (S * G w j).trace + v w j < loss w j} ≤ δ-α) :
    μ.real {w | ∃ j, min (s * (G w j)⁺.trace) (cap (L w) (U w) (G w j))
      + v w j < loss w j} ≤ δ := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hi ha).trans_eq (by ring)))
  rintro w ⟨j,h⟩
  by_cases he : L w ≤ S ∧ S ≤ U w
  · exact Or.inr ⟨j,(both he.1 he.2 hs hb (hg w j) _).trans_lt h⟩
  · exact Or.inl he

end
end GaussianComparison.Quant.Interval
