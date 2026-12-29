import GaussianComparison.Cascade.FixedLaw

/-! Fixed-type convexity for a singleton. This also handles the empty ambient
coordinate space, since the alphabet map is injective. -/
open Finset Real Filter Topology Matrix
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw
variable {k : ℕ} {V : Fin 1 → Fin k → ℝ} {μ ν : Fin 1 → ℝ}

private lemma single_step (hV : FinSet V μ) (f : Fin 1 → ℝ) {r : ℕ} {a : Grid k}
    (ha : MonoT r a) : psiStep V μ f r a = Rs r a (V 0) (V 0) - f 0 := by
  let W : Fin 2 → Fin k → ℝ := fun _ => V 0
  have hc : cc W = V 0 := by funext i; simp [cc, W]; ring
  have hμ : μ 0 = 1 := by simpa using hV.sum
  let c := f 0 - V 0 ⬝ᵥ (a r *ᵥ V 0)
  have he : lfE (muM μ) (Hq (r := r) V f a) =
      fun ω => c + linB (bq W r a) ω := by
    funext ω
    rw [lfE, integral_muM (fun i => (hV.pos i).le), linB_bq, hc]
    simp [Hq, hμ, c]
    ring
  have hl : LipB (r := r) (M := Fin k → ℝ) 0 (fun _ => c) := fun _ _ => by simp
  have hs : ∑ l : Fin (r + 1), zt r l * (bq W r a l ⬝ᵥ bq W r a l) / 2 =
      V 0 ⬝ᵥ (a r *ᵥ V 0) - Rs r a (V 0) (V 0) := by
    rw [← sum_zt_incr]
    exact sum_congr rfl fun l _ => by rw [bq_dot W ha,hc]; ring
  rw [psiStep, he, casc_lin le_rfl hl, hs, casc_const (expMom_gauss (E := Fin k))]
  unfold c
  ring

theorem single_value (hV : FinSet V μ) (hU : UnitV V) (hν : IntType ν)
    {q : ℝ → KM k} (hq : q ∈ QP k) : gnu V μ ν q = Ib q (V 0) (V 0) := by
  obtain ⟨_,hw⟩ := QP.wpath hq
  obtain ⟨f,hf⟩ := exists_Fstar hV hU hq hν
  have h1 : ν 0 = 1 := by simpa using hν.1.2
  have h2 := (hw.psi_tendsto hV hU f).1
  simp_rw [fun r => single_step hV f (hw.monoT r)] at h2
  have h3 : psiF V μ f q = Ib q (V 0) (V 0) - f 0 :=
    tendsto_nhds_unique h2 ((hw.riemann_tendsto (V 0) (V 0)).sub_const _)
  rw [gnu_eq_val hV hU hq hν.1 hf, valF, h3]
  simp [h1]

theorem small_alphabet {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}
    (hV : FinSet V μ) (hU : UnitV V) (hm : m ≤ 2) : HypCtype V μ := by
  have := hV.ne
  interval_cases m
  · intro ν hν
    refine ⟨convex_QP, fun q hq q' hq' a b ha hb hab => ?_⟩
    obtain ⟨_,h⟩ := QP.wpath hq
    obtain ⟨_,h'⟩ := QP.wpath hq'
    rw [single_value hV hU hν (convex_QP hq hq' ha hb hab), single_value hV hU hν hq,
      single_value hV hU hν hq', Ib_comb h h']
    exact le_rfl
  · exact lem_twopoint_k_cvx hV hU

end GaussianComparison.Cascade.FixedLaw
