import GaussianComparison.Cascade.CavLip
import GaussianComparison.Cascade.CavTrunc
import GaussianComparison.Cascade.HighTB

open Real MeasureTheory Matrix Filter Topology Finset
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise NNReal
noncomputable section
namespace GaussianComparison.Cascade
variable {k : ℕ} {α : ℝ}

namespace Cav

/-- A common spectral cap for the stationary paths at all temperatures and aspect ratios. -/
def quadCap (H : KM k) := truncM H * (1/2 * (∑ a, ∑ b, |H a b|) + 1)

lemma truncM_pos (H : KM k) : 0 < truncM H := by unfold truncM; positivity

lemma quadCap_pos (H : KM k) : 0 < quadCap H := by
  unfold quadCap; have := truncM_pos H; positivity

private lemma cap_Sb {m : ℕ} (P : CavB k m) [hp : Fact P.OK] {H : KM k} (hH : H.PosSemidef)
    (h0 : ∀ y, 0 ≤ P.u y) (hg : ∀ y, P.G y ⬝ᵥ P.G y ≤ truncM H * P.u y)
    (hu : ∀ y, P.u y ≤ quadU H y + 1)
    {r : ℕ} (hr : 1 ≤ r) {ρ : ℕ → KM k} {v : Fin m → ℝ} (hρ : MonoT r ρ)
    (hv : v ∈ stdSimplex ℝ (Fin m)) (hq : (Qty P.V v - ρ r).PosSemidef) :
    (quadCap H • (1 : KM k) - SbB P r ρ (Qty P.V v)).PosSemidef := by
  have ht := SbB_tr_le (B := P) hr hρ hq hH (truncM_pos H) zero_le_one h0 hg hu
  have hf : frob H (Qty P.V v) ≤ ∑ a, ∑ b, |H a b| := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Qty_simplex_abs (B := P) hv a b)
  have hc : trace (SbB P r ρ (Qty P.V v)) ≤ quadCap H :=
    ht.trans (mul_le_mul_of_nonneg_left (by linarith) (truncM_pos H).le)
  have h := rowLim_B (B := P) (ρ := ρ) (Qd := Qty P.V v) hr
  have hS : (SbB P r ρ (Qty P.V v)).PosSemidef := by simpa using h.psd.add (h.mono.psd r le_rfl)
  have h1 := (Matrix.PosSemidef.one (n := Fin k) (R := ℝ)).smul (sub_nonneg.mpr hc)
  rw [sub_smul] at h1
  simpa using h1.add (psd_le_trace hS)

set_option maxHeartbeats 800000 in
theorem typeAllB_quad (hα : 0 < α) {H : KM k} (hH : H.PosDef) :
    TypeAllB α (.quad H) (quadCap H) := by
  intro m V μ hV hU lam hl n p hz ν hν νp hp ht
  obtain ⟨hlip,e,he,hgap⟩ := lem_huber hH hl
  let T (j : ℕ) := (j : ℝ) + 1
  have hT : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have he' : Tendsto (fun j => e (T j) + 2 * (T j)⁻¹) atTop (𝓝 0) := by
    simpa using (he.comp hT).add ((tendsto_inv_atTop_zero.comp hT).const_mul 2)
  have hQ : (quadCap H • (1 : KM k)).PosSemidef := Matrix.PosSemidef.one.smul (quadCap_pos H).le
  refine upper_approx_loss hV hU hν hα hl (ℓ := .quad H) hH hQ rfl he' fun j => ?_
  have hTj : 1 ≤ T j := by simp [T]
  have htj : 0 < T j := zero_lt_one.trans_le hTj
  obtain ⟨u,G,A,D,hd,hcl,h0,hg⟩ := trunc_smooth hH.posSemidef htj.le (inv_pos.mpr htj)
  have hu (y) : u y ≤ quadU H y + 1 := by
    linarith [(abs_le.mp (hcl y)).2,(hlip _ hTj).2 y,inv_le_one_of_one_le₀ hTj]
  obtain ⟨a,b,hs,hb⟩ := smooth_upper hV hU hν hα hl hd (lip_OK hd.lipschitzWith) hQ (by
    intro P hP heq hG r hr ρ v hρ hv hq
    apply cap_Sb P hH.posSemidef _ _ _ hr hρ hv hq
    · rw [heq]; exact h0
    · rw [heq,hG]; exact hg
    · rw [heq]; exact hu) hz hp ht
  refine ⟨a,b,⟨hs.hA,hs.hB,hs.stat⟩,fun ε hε => ?_⟩
  obtain ⟨hf,hi⟩ := hgap _ hTj hV hU
  obtain ⟨c,hc⟩ := (hlip _ hTj).1
  have hi' := (abs_le.mp (TinQ_close (Qty_psd hν.1.1) hs.hB hl hd.lipschitzWith hc hcl)).2
  have hi'' := (hi ν hν.1 b hs.hB).1
  filter_upwards [hb ε hε] with i h
  have hf' := Fnu_close hV (hz.pos i).1 (hz.pos i).2 (hp i) hl hc hd.lipschitzWith
    (fun y => by rw [abs_sub_comm]; exact hcl y)
  have hf'' := (hf _ _ (hz.pos i).1 (hz.pos i).2 _ (hp i)).2
  simp only [Loss.u, Pnu] at h ⊢
  linarith only [hf',hf'',hi',hi'',h]

end Cav

/-- **`thm:matrix_typeall` (b)** (upper bound at a stationary pair). For `ν` in the relative
interior and types `ν_p → ν` there is a pair `(A_*,B_*)` satisfying `eq:stationary` with
`limsup F_{n,ν_p}(λ) ≤ 𝒫^ν(A_*,B_*)`; `A_* ⪯ Q_L` for Lipschitz `u`, `A_* ⪯ C_{α,H} I` for quadratic `u`. -/
theorem thm_matrix_typeall_b (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    ∃ C : ℝ, ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → UnitV V → ∀ {lam : ℝ}, 0 < lam →
      ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ {ν : Fin m → ℝ}, IntType ν → ∀ {νp : ℕ → Fin m → ℝ},
      (∀ j, IsType (p j) (νp j)) → Tendsto νp atTop (𝓝 ν) →
      ∃ A B : ℝ → KM k, StatPair α lam V μ ℓ ν C A B ∧
        LimsupLe (fun j => Fnu (n j) (p j) lam V μ ℓ.u (νp j)) (Pnu α lam V μ ℓ ν A B) := by
  cases ℓ with
  | lip u Q => exact ⟨0, fun {m V μ} => Cav.typeAllB_lip hα hℓ⟩
  | quad H => exact ⟨Cav.quadCap H, fun {m V μ} => Cav.typeAllB_quad hα hℓ⟩

end GaussianComparison.Cascade
