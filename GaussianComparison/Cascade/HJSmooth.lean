import GaussianComparison.Cascade.HJSliceAMain
import GaussianComparison.Cascade.CavGrad

open Real MeasureTheory Matrix Filter Topology Finset
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Bridge
open scoped MatrixOrder Matrix.Norms.Elementwise NNReal
noncomputable section
namespace GaussianComparison.Cascade
open Cav TinExt
variable {k m : ℕ} {u : (Fin k → ℝ) → ℝ} {Q : KM k} {c : ℝ≥0} {δ K : ℝ}

private lemma moll_semiconvex (hu : LipschitzWith c u) (hd : 0 < δ)
    (A B : ℝ) (hh : ConvexOn ℝ Set.univ (fun y => A * (y ⬝ᵥ y) + B * u y)) :
    ConvexOn ℝ Set.univ (fun y => A * (y ⬝ᵥ y) + B * uS (liftU u) δ y) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  let D := fun v : Fin k → ℝ => A * (v ⬝ᵥ v)
  let F := fun v (t : EuclideanSpace ℝ (Fin k)) => rhoD δ t * (D v + B * u (v - WithLp.ofLp t))
  have fact (v : Fin k → ℝ) : Integrable (F v) ∧ (∫ t, F v t) = D v + B * uS (liftU u) δ v := by
    have hi := molF_int hd c.2 (liftU_lip hu) (eL k v)
    have he : F v = fun t => rhoD δ t * D v + B * (rhoD δ t * liftU u (eL k v - t)) := by
      funext t
      change _ * (_ + _ * u (v - WithLp.ofLp t)) = _ + B * (_ * u (v - WithLp.ofLp t))
      ring
    rw [he,uS,molF_eq,integral_add ((rhoD_int hd).mul_const _) (hi.const_mul _),
      integral_mul_const, integral_rhoD hd,one_mul,integral_const_mul]
    exact ⟨((rhoD_int hd).mul_const _).add (hi.const_mul _),rfl⟩
  change D z + B * uS (liftU u) δ z ≤ a * (D x + B * uS (liftU u) δ x) + b * (D y + B * uS (liftU u) δ y)
  rw [← (fact z).2,← (fact x).2,← (fact y).2,← integral_const_mul,← integral_const_mul,
    ← integral_add ((fact x).1.const_mul _) ((fact y).1.const_mul _)]
  refine integral_mono (fact z).1 (((fact x).1.const_mul _).add ((fact y).1.const_mul _)) ?_
  intro t
  let v := WithLp.ofLp t
  have ht := hh.2 (Set.mem_univ (x-v)) (Set.mem_univ (y-v)) ha hb hab
  rw [show a • (x-v) + b • (y-v) = z-v by
    unfold z; rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]] at ht
  have hu' : D z + B * u (z-v) ≤ a * (D x + B * u (x-v)) + b * (D y + B * u (y-v)) := by
    simp only [smul_eq_mul,sub_dotProduct,dotProduct_sub] at ht
    have he : z ⬝ᵥ v = a * (x ⬝ᵥ v) + b * (y ⬝ᵥ v) := by simp [z,add_dotProduct,smul_dotProduct]
    have he' : v ⬝ᵥ z = a * (v ⬝ᵥ x) + b * (v ⬝ᵥ y) := by simp [z,dotProduct_add,dotProduct_smul]
    rw [he,he'] at ht
    unfold D
    linarith only [ht, congrArg (fun r => A*r*(v ⬝ᵥ v)) hab]
  have h := mul_le_mul_of_nonneg_left hu' (rhoD_nonneg hd t)
  simp only [F]
  unfold v at h
  linarith only [h]

set_option maxHeartbeats 800000 in

/-- Convex Lipschitz losses with K|y|²/2-u convex and the a.e. gradient constraint. -/
theorem hj_slice_semiconcave {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hK : 0 ≤ K) (hok : (Loss.lip u Q).OK)
    (hc : ConvexOn ℝ Set.univ u)
    (hh : ConvexOn ℝ Set.univ (fun y => K / 2 * (y ⬝ᵥ y) - u y))
    (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) :
    ∃ φ : (Fin m → ℝ) → ℝ, ContinuousOn φ (stdSimplex ℝ (Fin m)) ∧ TypeLim α lam V μ u φ ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p →
        Tendsto (fun j => Fmu (n j) (p j) lam V μ u) atTop (𝓝 (sInf (φ '' stdSimplex ℝ (Fin m)))) := by
  refine type_limit_of_joint hV hα hlam hok.1 ?_
  intro ε hε
  obtain ⟨c,hu⟩ := hok.1
  let δ := ε / (3*(c+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : c * δ ≤ ε/3 := by
    unfold δ
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let v := uS (liftU u) δ
  have hv : HJLoss Q K v := by
    refine ⟨hK,?_,?_,?_,?_⟩
    · simpa [v] using moll_semiconvex hu hd 0 1 (by simpa using hc)
    · exact (contDiff_molF (n := 2) hd c.2 (liftU_lip hu)).comp (eL k).contDiff
    · intro y; unfold v; rw [moll_grad_eq hu hd]; exact moll_constraint hu hd hok y
    · simpa [v,sub_eq_add_neg] using moll_semiconvex hu hd (K/2) (-1) (by simpa [sub_eq_add_neg] using hh)
  obtain ⟨d,hv'⟩ := hv.lipU
  have hu' : ∀ y, |v y - u y| ≤ c * δ := uS_close hd c.2 (liftU_lip hu)
  obtain ⟨Cc,hCc,hconc⟩ := thm_conc_k k
  obtain ⟨η,hη,h⟩ := fnu_joint hCc.le (fun hG hr hε hc hK hH hpsd hsym s hs =>
    (hconc hG hr hε hc hK hH hpsd hsym s hs).1.trans (hconc hG hr hε hc hK hH hpsd hsym s hs).2)
    hV hα hlam hv.psd hv hT (ε/3) (by positivity)
  refine ⟨η,hη,fun {n p n' p'} hs hs' => ?_⟩
  obtain ⟨N,hN⟩ := h hs hs'
  refine ⟨N,fun j hj i hi ν ν' hν hν' hdist => ?_⟩
  have hh' := abs_le.mp (hN j hj i hi ν ν' hν hν' hdist)
  have he' : ∀ y, |u y - v y| ≤ c * δ := fun y => by rw [abs_sub_comm]; exact hu' y
  have h1 := Fnu_close hV (hs.pos j).1 (hs.pos j).2 hν hlam hu hv' he'
  have h2 := Fnu_close hV (hs.pos j).1 (hs.pos j).2 hν hlam hv' hu hu'
  have h3 := Fnu_close hV (hs'.pos i).1 (hs'.pos i).2 hν' hlam hu hv' he'
  have h4 := Fnu_close hV (hs'.pos i).1 (hs'.pos i).2 hν' hlam hv' hu hu'
  rw [abs_le]
  constructor <;> linarith only [he,hh'.1,hh'.2,h1,h2,h3,h4]

end GaussianComparison.Cascade
