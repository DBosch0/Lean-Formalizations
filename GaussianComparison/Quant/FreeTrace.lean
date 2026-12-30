import GaussianComparison.Quant.QuadraticMean

/-! Spherical averages for the embedded free space. -/
namespace GaussianComparison.Quant.FreeTrace
open Variational QuadraticMean LinearMap MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (U : G →ₗᵢ[ℝ] E) (A : E →ₗ[ℝ] E)

def pull := (adjoint U.toLinearMap).comp (A.comp U.toLinearMap)

theorem form (x : G) : ⟪x,pull U A x⟫ = ⟪U x,A (U x)⟫ :=
  LinearMap.adjoint_inner_right U.toLinearMap x (A (U x))

theorem project {x : E} (hx : x ∈ range U.toLinearMap) :
    U ((adjoint U.toLinearMap) x) = x := by
  obtain ⟨y,rfl⟩ := hx
  change U _ = U y
  congr 1
  apply ext_inner_left ℝ
  intro z
  rw [adjoint_inner_right]
  exact U.inner_map_map _ _

theorem lift_trace (ha : ∀ x, A x ∈ range U.toLinearMap) :
    trace ℝ G (pull U A) = trace ℝ E A := by
  have he : U.toLinearMap.comp ((adjoint U.toLinearMap).comp A) = A := by
    ext x
    exact project U (ha x)
  rw [pull,← comp_assoc,trace_comp_comm',he]

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ] {d : ℕ}

theorem estimate (h : Spherical.Uniform μ) (hd : Module.finrank ℝ G = d)
    (hp : 0 < d) (ha : ∀ x, A x ∈ range U.toLinearMap)
    {B : ℝ} (hb : ∀ x : G, ‖x‖ = 1 → |⟪U x,A (U x)⟫| ≤ B) :
    (∫ x, ⟪U x,A (U x)⟫ ∂μ) = trace ℝ E A/d ∧
    (∫ x, (⟪U x,A (U x)⟫ - trace ℝ E A/d)^2 ∂μ) ≤ 2*B^2/(d+2) := by
  have hh := moments (pull U A) h hd hp (B:=B) (fun x hx => by rw [form]; exact hb x hx)
  simp only [form,lift_trace U A ha] at hh
  exact hh

variable (m : MetricData E)

theorem pivot (h : Spherical.Uniform μ) (hd : Module.finrank ℝ G = d)
    (hp : 0 < d) (hu : range U.toLinearMap = m.S) {z : ℝ} (hz : 0 ≤ z) :
    (∫ x, ⟪U x,M m z (U x)⟫ ∂μ) = trace ℝ E (M m z)/d ∧
    (∫ x, (⟪U x,M m z (U x)⟫ - trace ℝ E (M m z)/d)^2 ∂μ) ≤
      2*(1/m.a)^2/(d+2) := by
  refine estimate U _ h hd hp (fun x => hu.symm ▸ (spec m hz (innerₗ E x)).1) ?_
  intro x hx
  have hn : ‖U x‖ = 1 := by rw [U.norm_map,hx]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hn,one_mul,← hn]
  exact norm_bound m hz _

theorem tested (h : Spherical.Uniform μ) (hd : Module.finrank ℝ G = d)
    (hp : 0 < d) (hu : range U.toLinearMap = m.S) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t)
    (T : E →ₗ[ℝ] E) {H : ℝ} (hb : ∀ x, ‖T x‖ ≤ H*‖x‖) (hh : 0 ≤ H) :
    let q := fun x => ⟪M m z (U x),T (M m t (U x))⟫
    let c := -PathGram.dd (TraceStep.total m T) t z / d
    (∫ x, q x ∂μ) = c ∧ (∫ x, (q x - c)^2 ∂μ) ≤ 2*(H/m.a^2)^2/(d+2) := by
  intro q c
  let L := (M m z).comp (T.comp (M m t))
  have he (x : G) : ⟪U x,L (U x)⟫ = q x := TraceStep.adjoint m hz _ _
  have hc : trace ℝ E L/d = c := by
    unfold c L
    rw [TraceStep.quotient m T ht hz,neg_neg,trace_comp_comm',comp_assoc]
  have hr (x : E) : L x ∈ range U.toLinearMap := by
    rw [hu]
    exact (spec m hz _).1
  have hn (x : G) (hx : ‖x‖ = 1) : |⟪U x,L (U x)⟫| ≤ H/m.a^2 := by
    rw [he]
    unfold q
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := norm_bound m hz (U x)
    have h2 := norm_bound m ht (U x)
    rw [U.norm_map,hx] at h1 h2
    refine (mul_le_mul h1 ((hb _).trans (mul_le_mul_of_nonneg_left h2 hh))
      (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq ?_
    ring
  have H1 := estimate U L h hd hp hr hn
  simp only [he,hc] at H1
  exact H1

open HaarSpace HaarPath Trajectory
variable {n k : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (hk : k ≤ n)
    {O : Matrix (Fin n) (Fin n) ℝ}

def embed (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) :=
  (iso e h).toLinearIsometry.comp (space e hk).subtypeₗᵢ

theorem embed_apply (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : space e hk) :
    embed e hk h x = FreshDirection.act e O ↑x := image e h x

theorem embed_range (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (rd : ℝ → ℝ) (hs : m.S = ⊤) (hkn : k ≤ n) :
    range (embed e hkn h).toLinearMap = (constraints m rd (dirs e O) k).S := by
  rw [remaining e hkn h m rd hs]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨↑y,y.property,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨⟨y,hy⟩,rfl⟩

end
end GaussianComparison.Quant.FreeTrace
