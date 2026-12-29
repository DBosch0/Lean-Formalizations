import GaussianComparison.Cascade.CavUpper
open Real MeasureTheory Matrix Filter Topology Finset
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise NNReal
noncomputable section
namespace GaussianComparison.Cascade.Cav
variable {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ ν : Fin m → ℝ}
  {α lam : ℝ} {u v : (Fin k → ℝ) → ℝ} {c d : ℝ≥0} {η : ℝ}

/-- Uniform perturbations of the row loss move the type free energy by at most the same amount. -/
theorem Fnu_close (hV : FinSet V μ) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hν : IsType p ν)
    (hl : 0 < lam) (hu : LipschitzWith c u) (hv : LipschitzWith d v) (he : ∀ y, |u y - v y| ≤ η) :
    Fnu n p lam V μ u ν ≤ Fnu n p lam V μ v ν + η := by
  obtain ⟨_,_,ha,hb,hc,hab⟩ := loss_bound (u := u) (.inl ⟨_,hu⟩)
  obtain ⟨_,_,ha',hb',hc',hab'⟩ := loss_bound (u := v) (.inl ⟨_,hv⟩)
  have hi := logZ_integrable hn hp hc ha hb (hab n) hl V hV.pos hν
  have hj := logZ_integrable hn hp hc' ha' hb' (hab' n) hl V hV.pos hν
  have hμ x := (hV.pos x).le
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∫ ω, log (Zty μ (Eng n lam v V ω) ν) ∂gam n p k ≤
      ∫ ω, (log (Zty μ (Eng n lam u V ω) ν) + lam * n * η) ∂gam n p k := by
    refine integral_mono hj (hi.add (integrable_const _)) fun ω => ?_
    rw [← log_exp (lam * n * η), ← log_mul (Zty_pos hV.pos _ hν).ne' (exp_pos _).ne']
    refine log_le_log (Zty_pos hV.pos _ hν) ?_
    unfold Zty; rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (prod_nonneg fun _ _ => hμ _)
    have hsum : sepPhi n u (Xc ω * rowsV V x) - sepPhi n v (Xc ω * rowsV V x) ≤ n * η := by
      unfold sepPhi; rw [← sum_sub_distrib]
      simpa using sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
        (abs_le.mp (he ((Xc ω * rowsV V x) i))).2)
    unfold Eng; linarith only [mul_le_mul_of_nonneg_left hsum hl.le]
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul] at h
  rw [Fnu_eq hμ, Fnu_eq hμ]
  field_simp
  linarith

theorem TinQ_close {Q : KM k} (hQ : Q.PosSemidef) {B : ℝ → KM k} (hb : B ∈ QLe Q)
    (hl : 0 < lam) (hu : LipschitzWith c u) (hv : LipschitzWith d v) (he : ∀ y, |u y - v y| ≤ η) :
    |TinQ lam u Q B - TinQ lam v Q B| ≤ η := by
  have h1 := ((TinExt.lem_functionals_a_in_lip hl hu).1 Q hQ).2.1 B hb
  have h2 := ((TinExt.lem_functionals_a_in_lip hl hv).1 Q hQ).2.1 B hb
  exact le_of_tendsto' (h1.sub h2).abs fun _ => TinExt.tin_close hu hv hl Q _ he

/-- Transfer a sequence of stationary bounds with vanishing errors to the limiting loss. -/
theorem upper_approx_loss (hV : FinSet V μ) (hU : UnitV V) (hν : IntType ν)
    (hα : 0 < α) (hl : 0 < lam) {ℓ : Loss k} (hok : ℓ.OK)
    {Q : KM k} (hQ : Q.PosSemidef) {C : ℝ} (hbd : ℓ.bd C = QLe Q)
    {x : ℕ → ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ j, ∃ a b, StatPair α lam V μ ℓ ν C a b ∧ LimsupLe x (Pnu α lam V μ ℓ ν a b + e j)) :
    ∃ a b, StatPair α lam V μ ℓ ν C a b ∧ LimsupLe x (Pnu α lam V μ ℓ ν a b) := by
  choose A B hs hx using h
  let S := {y : ℝ | LimsupLe x y}
  by_cases hb : BddBelow S
  · have hn : S.Nonempty := ⟨_, hx 0⟩
    have hc : 0 ≤ lam ^ 2 * α / 2 := by positivity
    have hd : Tendsto (fun j => L1d ((lam ^ 2 * α / 2) • A j) ((lam ^ 2 * α / 2) • A j)) atTop (𝓝 0) := by
      simp [L1d, nF, frob]
    obtain ⟨a,b,hp,hval⟩ := stationary_limit hV hU hν hα hl (Loss.lipOrQuad hok) hQ hbd
      (fun _ => hν) tendsto_const_nhds (A := A) (B := B) (fun j => hbd ▸ (hs j).hA) (fun j => (hs j).hB)
      (fun j => QP_smul_nonneg hc (show A j ∈ QLe Q from hbd ▸ (hs j).hA).1)
      hd (fun j => (hs j).stat) he (L := sInf S) (fun j => csInf_le hb (hx j))
    refine ⟨a,b,hp,fun ε hε => ?_⟩
    obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt hn (show sInf S < Pnu α lam V μ ℓ ν a b + ε by linarith)
    exact (hy _ (sub_pos.mpr hy')).mono fun i hi => by linarith
  · refine ⟨_,_,hs 0,fun ε hε => ?_⟩
    obtain ⟨y,hy,hy'⟩ := not_bddBelow_iff.mp hb (Pnu α lam V μ ℓ ν (A 0) (B 0))
    exact (hy ε hε).mono fun i hi => by linarith
end GaussianComparison.Cascade.Cav
