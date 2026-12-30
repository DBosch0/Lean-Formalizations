import GaussianComparison.Quant.Interval
import GaussianComparison.Quant.Whiten

/-! Effective sample size in the covariance interval for correlated Gaussian rows. -/
namespace GaussianComparison.Quant.RowInterval
open Matrix MeasureTheory GaussianComparison.Cascade GaussianComparison.Static
open Projection
open scoped MatrixOrder
noncomputable section
variable {p m n : ℕ}

private theorem rank_sandwich (A B : KM m) : (A * B * A).rank ≤ B.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem projector {W P : KM m} (hw : Wᵀ = W) (hp : Pᵀ = P)
    (he : W*W*P*(W*W) = W*W) (he' : P*(W*W)*P = P) :
    (W*P*W)ᵀ = W*P*W ∧ W*P*W*(W*P*W) = W*P*W ∧
    (W*P*W).rank = (W*W).rank := by
  let B := W*P*W
  have hb : Bᵀ = B := by simp [B,transpose_mul,hw,hp,Matrix.mul_assoc]
  have h1 : W*B*W = W*W := by simpa only [B,Matrix.mul_assoc] using he
  have hr : (W*W).rank = W.rank := by simpa [hw] using rank_conjTranspose_mul_self W
  refine ⟨hb,?_,le_antisymm ?_ (by rw [← h1]; exact rank_sandwich W B)⟩
  · have hh := congrArg (fun Q => W*Q*W) he'
    simpa only [Matrix.mul_assoc] using hh
  · rw [hr]
    exact rank_mul_le_right _ _

private theorem indicators (a : Fin m → ℝ) (h : ∀ i, a i * a i = a i)
    (hn : (diagonal a).rank = n) :
    ∃ V : Mat m n, Vᵀ * V = 1 ∧ V * Vᵀ = diagonal a := by
  classical
  rw [rank_diagonal] at hn
  let e := (Fintype.equivFinOfCardEq hn).symm
  let f := fun i => (e i).val
  have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  let V : Mat m n := Matrix.of fun i j => if f j = i then 1 else 0
  refine ⟨V,?_,?_⟩
  · ext i j
    simp [V,Function.swap,Matrix.mul_apply,Matrix.one_apply,hf.eq_iff,eq_comm]
  · ext i j
    by_cases hi : a i = 0
    · have he (k : Fin n) : f k ≠ i := fun h' => (e k).property (by change a (f k) = 0; rwa [h'])
      simp [Matrix.mul_apply,V,he,diagonal_apply,hi]
    · obtain ⟨l,hl⟩ := e.surjective ⟨i,hi⟩
      have he : f l = i := congrArg Subtype.val hl
      have ha := mul_left_cancel₀ hi ((h i).trans (mul_one (a i)).symm)
      rw [Matrix.mul_apply, Finset.sum_eq_single l]
      · simp [V,he,diagonal_apply,ha]
      · intro k _ hk
        have hne : f k ≠ i := fun h' => hk (hf (h'.trans he.symm))
        simp [V,hne]
      · simp

theorem basis {B : KM m} (hb : Bᵀ = B) (he : B*B = B) (hn : B.rank = n) :
    ∃ U : Mat m n, Uᵀ * U = 1 ∧ U * Uᵀ = B := by
  have hh : B.IsHermitian := by simpa [IsHermitian] using hb
  let O : KM m := hh.eigenvectorUnitary
  let a := hh.eigenvalues
  have hl : Oᵀ * O = 1 := by
    simpa only [O,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using hh.eigenvectorUnitary.property.1
  have hr : O * Oᵀ = 1 := by
    simpa only [O,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using hh.eigenvectorUnitary.property.2
  have hs : B = O*diagonal a*Oᵀ := by
    simpa [O,a,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def]
      using hh.spectral_theorem
  have h1 : Oᵀ * B * O = diagonal a := by
    rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.one_mul,
      Matrix.mul_assoc,hl,Matrix.mul_one]
  have h2 : diagonal a * diagonal a = diagonal a := by
    rw [← h1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc O Oᵀ,hr,Matrix.one_mul,← Matrix.mul_assoc B B,he]
  have h3 (i : Fin m) : a i * a i = a i := by
    simpa [diagonal_mul_diagonal] using congrFun (congrFun h2 i) i
  have h4 : (diagonal a).rank = n := by
    apply le_antisymm
    · rw [← hn,← h1]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · rw [← hn,hs]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  obtain ⟨V,hv,hv'⟩ := indicators a h3 h4
  refine ⟨O*V,?_,?_⟩
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Oᵀ,hl,Matrix.mul_one,hv]
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc O V,hv',← hs]

def cov (n : ℕ) (P : KM m) (Y : Mat m p) := (n:ℝ)⁻¹ • (Yᵀ * P * Y)

def sample (z : Design p n) := (n:ℝ)⁻¹ • (Xof z * (Xof z)ᵀ)

/-- P satisfies the symmetric Moore--Penrose identities for the row covariance W². -/
theorem reduction {W P : KM m} (hw : Wᵀ = W) (hp : Pᵀ = P)
    (he : W*W*P*(W*W) = W*W) (he' : P*(W*W)*P = P)
    (hn : (W*W).rank = n) (R : KM p) :
    ∃ f : Design p m → Design p n, MeasurePreserving f (design p m) (design p n) ∧
      ∀ x, cov n P (W * (Xof x)ᵀ * R) = Rᵀ * sample (f x) * R := by
  obtain ⟨hb,hh,hr⟩ := projector hw hp he he'
  obtain ⟨U,hu,hv⟩ := basis hb hh (hr.trans hn)
  refine ⟨Whiten.rows U,Whiten.standard U hu,?_⟩
  intro x
  have e : Xof (Whiten.rows U x) = Xof x * U := rfl
  simp only [cov,sample,e,transpose_mul,transpose_transpose,hw,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᵀ,hv]
  simp only [Matrix.mul_assoc]

def lower (T : KM p) (b : ℝ) := ((1+b)^2)⁻¹ • T
def upper (T : KM p) (b : ℝ) := ((1-b)^2)⁻¹ • T

theorem endpoints {Z : KM p} {b : ℝ} (hb : 0 ≤ b)
    (hi : Z ≤ (1+b)^2 • (1 : KM p))
    (lo : b < 1 → (1-b)^2 • (1 : KM p) ≤ Z) (R : KM p) :
    lower (Rᵀ * Z * R) b ≤ Rᵀ * R ∧
    (b < 1 → Rᵀ * R ≤ upper (Rᵀ * Z * R) b) := by
  constructor
  · have h := ((sub_nonneg.mpr hi).posSemidef.conjTranspose_mul_mul_same R).nonneg
    rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul] at h
    unfold lower
    have e := smul_le_smul_of_nonneg_left (sub_nonneg.mp h) (by positivity : 0 ≤ ((1+b)^2)⁻¹)
    rwa [inv_smul_smul₀ (by positivity : (1+b)^2 ≠ 0)] at e
  · intro h'
    have h := ((sub_nonneg.mpr (lo h')).posSemidef.conjTranspose_mul_mul_same R).nonneg
    rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul] at h
    unfold upper
    have h1 := pow_pos (sub_pos.mpr h') 2
    have e := smul_le_smul_of_nonneg_left (sub_nonneg.mp h) (inv_nonneg.mpr h1.le)
    rwa [inv_smul_smul₀ h1.ne'] at e

/-- Both endpoints use one event, with no second charge for the lower singular value. -/
theorem coverage {W P : KM m} (hw : Wᵀ = W) (hp : Pᵀ = P)
    (he : W*W*P*(W*W) = W*W) (he' : P*(W*W)*P = P)
    (hn : (W*W).rank = n) (R : KM p) {b α : ℝ} (hb : 0 ≤ b)
    (E : Set (Design p n)) (hm : MeasurableSet E) (hprob : (design p n).real E ≤ α)
    (hi : ∀ z ∉ E, sample z ≤ (1+b)^2 • (1 : KM p))
    (lo : ∀ z ∉ E, b < 1 → (1-b)^2 • (1 : KM p) ≤ sample z) :
    (design p m).real {x | let T := cov n P (W * (Xof x)ᵀ * R)
      ¬(lower T b ≤ Rᵀ * R ∧ (b < 1 → Rᵀ * R ≤ upper T b))} ≤ α := by
  obtain ⟨f,mp,hf⟩ := reduction hw hp he he' hn R
  have h : (design p m).real (f ⁻¹' E) = (design p n).real E :=
    congrArg ENNReal.toReal (mp.measure_preimage hm.nullMeasurableSet)
  refine (measureReal_mono ?_).trans (h.trans_le hprob)
  intro x hx
  by_contra he
  apply hx
  rw [hf]
  exact endpoints hb (hi _ he) (lo _ he) R

end
end GaussianComparison.Quant.RowInterval
