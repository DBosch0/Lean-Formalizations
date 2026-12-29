import GaussianComparison.Attention.LimitThm

open Real MeasureTheory Filter Topology
noncomputable section
namespace GaussianComparison.Attention
open Explore GaussianComparison.Limit

/-- All absolute overlap pairs of global minimizers. -/
def projections (P : Params) (α : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ a b q : ℝ, 0 ≤ q ∧ ePot P α a b q = eStar P α ∧ z = (|a|,|b|)}

theorem projections_compact (P : Params) {α : ℝ} (hα : 0 < α) :
    (projections P α).Nonempty ∧ IsCompact (projections P α) := by
  obtain ⟨a,b,q,_,hq,he⟩ := eC_attained P hα isClosed_univ Set.univ_nonempty
  refine ⟨⟨_,a,b,q,hq,he,rfl⟩,?_⟩
  let S := {p : ℝ × ℝ × ℝ | rid P α p ≤ eStar P α} ∩ {p | 0 ≤ p.2.2}
  have hs : IsCompact S := (rid_compact P hα _).inter_right (isClosed_le continuous_const (by fun_prop))
  let T := S ∩ eP P α ⁻¹' Set.Iic (eStar P α)
  have ht : IsCompact T :=
    (eP_lsc P hα (S := S) (fun _ hp => hp.2)).isCompact_inter_preimage_Iic hs _
  let f := fun p : ℝ × ℝ × ℝ => (|p.1|,|p.2.1|)
  have eq : projections P α = f '' T := by
    ext z
    constructor
    · rintro ⟨x,y,r,hr,hv,rfl⟩
      have hh : eP P α (x,y,√r) = eStar P α := by simpa [eP,sq_sqrt hr] using hv
      refine ⟨(x,y,√r),⟨⟨?_,sqrt_nonneg _⟩,hh.le⟩,rfl⟩
      exact (rid_le_ePot P hα (p := (x,y,√r)) (sqrt_nonneg _)).trans hh.le
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,_,p.2.2 ^ 2,sq_nonneg _,le_antisymm (show eP P α p ≤ _ from hp.2)
        (eC_le P hα (C := Set.univ) p (Set.mem_univ _) hp.1.2),rfl⟩
  rw [eq]
  exact ht.image (by unfold f; fun_prop)

/-- Any open neighbourhood of the projected set catches all sufficiently
low-risk configurations with high probability. No branch assumption is used. -/
theorem localise_set (P : Params) {α : ℝ} {n d : ℕ → ℕ} {u Qs : ∀ j, Fin (d j) → ℝ}
    (hS : AttnSeq α n d u Qs) {U : Set (ℝ × ℝ)} (hu : IsOpen U) (hp : projections P α ⊆ U) :
    ∃ η > 0, ProbTo1 (fun j => dataLaw P.σ (n j) (d j)) fun j => {x | ∀ Q,
      risk P (u j) (Qs j) x Q ≤ eStar P α + η → (|thOv (Qs j) Q|, |mOv (u j) Q|) ∈ U} := by
  let C := (fun z : ℝ × ℝ => (|z.1|,|z.2|)) ⁻¹' Uᶜ
  by_cases hn : C.Nonempty
  · have hc : IsClosed C := hu.isClosed_compl.preimage (by fun_prop)
    obtain ⟨η,hη,h⟩ := exclude_closed P hS hc hn
      (fun a b q hq he h => h (hp ⟨a,b,q,hq,he,rfl⟩))
    refine ⟨η,hη,probTo1_mono' (fun j x hx Q hQ => ?_) h⟩
    by_contra he
    exact (hx Q he).not_ge hQ
  · have hall : ∀ a b : ℝ, (|a|,|b|) ∈ U := by
      intro a b
      by_contra he
      exact hn ⟨(a,b),he⟩
    exact ⟨1,one_pos,by simp [ProbTo1,hall]⟩

end GaussianComparison.Attention
