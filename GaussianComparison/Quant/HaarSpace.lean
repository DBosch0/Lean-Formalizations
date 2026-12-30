import GaussianComparison.Quant.HaarPath

namespace GaussianComparison.Quant.HaarSpace
open Variational Trajectory FreshDirection HaarPath Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n k : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)
    {O : Matrix (Fin n) (Fin n) ℝ} (hk : k ≤ n)

def space := (Submodule.span ℝ (Set.range fun i : Fin k => e (i.castLE hk)))ᗮ

theorem mem (x : E) : x ∈ space e hk ↔ ∀ i : Fin k, ⟪e (i.castLE hk),x⟫ = 0 := by
  constructor
  · intro hx i
    exact hx _ (Submodule.subset_span (Set.mem_range_self i))
  intro hx
  rw [space,Submodule.mem_orthogonal']
  change Submodule.span ℝ _ ≤ LinearMap.ker (innerₗ E x)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change ⟪x,e (i.castLE hk)⟫ = 0
  rw [real_inner_comm,hx]

variable [FiniteDimensional ℝ E]
theorem dim : finrank ℝ (space e hk) = n-k := by
  let v := fun i : Fin k => e (i.castLE hk)
  have hi : LinearIndependent ℝ v :=
    e.orthonormal.linearIndependent.comp _ (Fin.castLE_injective hk)
  have hd := (Submodule.span ℝ (Set.range v)).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card hi,finrank_eq_card_basis e.toBasis,Fintype.card_fin,
    Fintype.card_fin] at hd
  change finrank ℝ (Submodule.span ℝ (Set.range v))ᗮ = _
  omega

def iso (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) : E ≃ₗᵢ[ℝ] E :=
  e.equiv (OrthonormalBasis.mk (columns e h)
    ((columns e h).linearIndependent.span_eq_top_of_card_eq_finrank'
      (finrank_eq_card_basis e.toBasis).symm).ge) (Equiv.refl _)

theorem image (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : E) :
    iso e h x = act e O x := by
  let A := (LinearMap.toMatrix e.toBasis e.toBasis).symm O
  have he : (iso e h).toLinearEquiv.toLinearMap = A := by
    apply e.toBasis.ext
    intro i
    simp [iso,OrthonormalBasis.equiv_apply_basis,A,act]
  exact DFunLike.congr_fun he x

theorem remaining (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (m : MetricData E) (rd : ℝ → ℝ) (hs : m.S = ⊤) :
    (constraints m rd (dirs e O) k).S =
      (space e hk).map (iso e h).toLinearEquiv.toLinearMap := by
  ext x
  obtain ⟨x,rfl⟩ := (iso e h).surjective x
  simp only [active,hs,Submodule.mem_top,true_and]
  have he (i : Fin k) : dirs e O i.val = iso e h (e (i.castLE hk)) := by
    rw [image,dirs,dite_eq_left (i.isLt.trans_le hk)]
    rfl
  constructor
  · intro hx
    refine ⟨x,(mem e hk x).mpr fun i => ?_,rfl⟩
    have hh := hx i.val i.isLt
    rw [he,(iso e h).inner_map_map] at hh
    exact hh
  rintro ⟨y,hy,heq⟩ j hj
  obtain rfl := (iso e h).injective (show iso e h y = iso e h x from heq)
  rw [show dirs e O j = _ from he ⟨j,hj⟩,(iso e h).inner_map_map]
  exact (mem e hk y).mp hy ⟨j,hj⟩

def basis : OrthonormalBasis (Fin (n-k)) ℝ (space e hk) :=
  (stdOrthonormalBasis ℝ _).reindex (finCongr (dim e hk))

theorem dimension (h : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (m : MetricData E) (rd : ℝ → ℝ) (hs : m.S = ⊤) (hkn : k ≤ n) :
    finrank ℝ (constraints m rd (dirs e O) k).S = n-k := by
  rw [remaining e hkn h m rd hs,← dim e hkn]
  exact (LinearIsometryEquiv.submoduleMap (space e hkn) (iso e h)).toLinearEquiv.finrank_eq.symm

open MeasureTheory ProbabilityTheory
variable [MeasurableSpace E] [BorelSpace E]

theorem step (m : MetricData E) (rd : ℝ → ℝ)
    {η : Measure (Matrix (Fin n) (Fin n) ℝ)} (h : Limit.IsHaarO n η)
    (hlt : k < n) {Z : Type*} [MeasurableSpace Z] (F : State E → E → Z)
    (hf : Measurable (fun p : (Fin k → E) × E => F (path m rd (pastVec p.1) k) p.2)) :
    IdentDistrib (fun O => F (path m rd (dirs e O) k) (dirs e O k))
      (fun t : Matrix (Fin n) (Fin n) ℝ × space e hlt.le =>
        F (path m rd (dirs e t.1) k) (act e t.1 ↑(DirectionLaw.direction t.2)))
      η (η.prod (stdGaussian (space e hlt.le))) :=
  resample e m rd h hlt _ (fun x => (mem e hlt.le x).mp) (basis e hlt.le) F hf

end
end GaussianComparison.Quant.HaarSpace
