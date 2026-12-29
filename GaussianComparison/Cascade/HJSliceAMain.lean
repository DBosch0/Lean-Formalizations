/-
Paper V, `thm:matrix_hj_slice` (a), from the bound of `thm:conc_k`: assembly.

`fnu_unif`: along two sequences of sizes, the free energies of close types are close, uniformly in the types. The proof
rounds each size down to a multiple of `D` (`round_at`), moves to a type of the finite net of types at size `D`
(`lem:typemod`), and compares the two sizes at that type (`fnu_close`). The limit `φ` is then defined along
`p = (j+1)!`, and `F^μ_n` is the minimum over types up to Gaussian concentration (`eq:mintypes`).
-/
import GaussianComparison.Cascade.ConcMain
import GaussianComparison.Cascade.HJRound

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

section Unif

variable {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {QL : KM k} {K lam α : ℝ}

/-- `lem:typemod` with an entrywise distance. -/
lemma tm_bound {G : ℝ → ℝ} (hG0 : ∀ x, 0 ≤ x → 0 ≤ G x) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hG : ∀ ν ν' : Fin m → ℝ, IsType p ν → IsType p ν' → ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
      |Fnu n p lam V μ u ν - Fnu n p lam V μ u ν'| ≤ G ((p : ℝ) / n) * (√θ + θ * log (exp 1 / θ)))
    {ν ν' : Fin m → ℝ} (hν : IsType p ν) (hν' : IsType p ν') {δ : ℝ} (hδ : ∀ x, |ν x - ν' x| ≤ δ) :
    |Fnu n p lam V μ u ν - Fnu n p lam V μ u ν'| ≤ 4 * G ((p : ℝ) / n) * √(m * δ / 2) := by
  set θ := 1 / 2 * ∑ x, |ν x - ν' x|
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := theta_le_one hν hν' hp
  have hθδ : θ ≤ m * δ / 2 := by
    have : ∑ x, |ν x - ν' x| ≤ ∑ _x : Fin m, δ := Finset.sum_le_sum fun x _ => hδ x
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [θ]; linarith
  have hGp : 0 ≤ G ((p : ℝ) / n) := hG0 _ (by positivity)
  refine (hG ν ν' hν hν' θ rfl).trans ?_
  have := mul_le_mul_of_nonneg_left ((mod_le hθ0 hθ1).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hθδ) (by norm_num : (0 : ℝ) ≤ 4))) hGp
  linarith

/-- **Uniform comparison of two sequences of sizes.** -/
theorem fnu_unif {Cc : ℝ} (hCc : 0 ≤ Cc) (hconc : ConcBound k Cc) (hV : FinSet V μ) (hα : 0 < α) (hlam : 0 < lam)
    (hQL : QL.PosSemidef) (hu : HJLoss QL K u) (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) :
    ∀ ε > 0, ∃ η > 0, ∀ {n p n' p' : ℕ → ℕ}, Sizes α n p → Sizes α n' p' → ∀ᶠ j in atTop, ∀ ν ν' : Fin m → ℝ, IsType (p j) ν → IsType (p' j) ν' →
      (∀ x, |ν x - ν' x| ≤ η) → |Fnu (n j) (p j) lam V μ u ν - Fnu (n' j) (p' j) lam V μ u ν'| ≤ ε := by
  intro ε hε
  obtain ⟨cu, hcu⟩ := hu.lipU
  obtain ⟨G, hGc, hG0, hG⟩ := lem_typemod_fixed hV hlam (u := u) (Or.inl ⟨cu, hcu⟩)
  have hm : (0 : ℝ) < m := by exact_mod_cast hV.ne
  set Gb := |G α⁻¹| + 1
  have hGb : 0 < Gb := by positivity
  set τ := (ε / (20 * Gb)) ^ 2 / 3
  have hτ : 0 < τ := by positivity
  -- the denominator
  obtain ⟨D, h1, hD⟩ : ∃ D : ℕ, (m : ℝ) ^ 2 / τ ≤ D ∧ 0 < D :=
    ⟨⌈(m : ℝ) ^ 2 / τ⌉₊ + 1, by push_cast; linarith [Nat.le_ceil ((m : ℝ) ^ 2 / τ)], Nat.succ_pos _⟩
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hmD : (m : ℝ) * ((m : ℝ) / D) / 2 ≤ τ / 2 := by
    rw [div_le_iff₀ hτ] at h1
    have : (m : ℝ) * ((m : ℝ) / D) ≤ τ := by
      rw [← mul_div_assoc, div_le_iff₀ hDr]; nlinarith
    linarith
  set η := τ / (m + 1)
  have hη : 0 < η := by positivity
  have hmη : (m : ℝ) * η ≤ τ := by
    simp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨η, hη, fun {n p n' p'} hs hs' => ?_⟩
  -- the rounded sizes
  set P₀ : ℕ → ℕ := fun j => max 1 (p j / D) * D
  set P₀' : ℕ → ℕ := fun j => max 1 (p' j / D) * D
  have hS₀ := sizes_round hα hs hD
  have hS₀' := sizes_round hα hs' hD
  have hdP : ∀ j, D ∣ P₀ j := fun j => dvd_mul_left _ _
  have hdP' : ∀ j, D ∣ P₀' j := fun j => dvd_mul_left _ _
  -- (E1) large sizes
  have E1 := hs.tend.eventually_ge_atTop D
  have E1' := hs'.tend.eventually_ge_atTop D
  -- (E2) rounding errors
  have E2 := (errRd_tendsto (c := cu) (V := V) (μ := μ) hα hs (D := D) hGc hlam (p₀ := fun j => p j / D * D)
    (e := fun j => p j % D) (fun j => (Nat.div_add_mod' _ _).symm) (fun j => (Nat.mod_lt _ hD).le)).eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 5))
  have E2' := (errRd_tendsto (c := cu) (V := V) (μ := μ) hα hs' (D := D) hGc hlam (p₀ := fun j => p' j / D * D)
    (e := fun j => p' j % D) (fun j => (Nat.div_add_mod' _ _).symm) (fun j => (Nat.mod_lt _ hD).le)).eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 5))
  -- (E3) the modulus
  have hGl : ∀ {n q : ℕ → ℕ}, Sizes α n q → ∀ᶠ j in atTop, G ((q j : ℝ) / n j) ≤ Gb := fun {n q} h => by
    have := ((hGc.tendsto _).comp (tendsto_p_div_n hα h)).eventually (gt_mem_nhds (by
      show G α⁻¹ < Gb; simp only [Gb]; linarith [le_abs_self (G α⁻¹)]))
    exact this.mono fun j hj => hj.le
  have E3 := hGl hS₀
  have E3' := hGl hS₀'
  -- (E4) `D/P₀` small
  have hDP : ∀ {n q : ℕ → ℕ}, Sizes α n q → ∀ᶠ j in atTop, (D : ℝ) / q j ≤ η := fun {n q} h =>
    ((tendsto_const_nhds (x := (D : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp h.tend)).eventually
      (ge_mem_nhds hη)
  have E4 := hDP hS₀
  have E4' := hDP hS₀'
  -- (E5) the net
  have E5 : ∀ᶠ j in atTop, ∀ νh ∈ TySet D m,
      |Fnu (n j) (P₀ j) lam V μ u νh - Fnu (n' j) (P₀' j) lam V μ u νh| ≤ ε / 5 := by
    rw [Filter.eventually_all_finset]
    intro νh hνh
    have h := fnu_close hCc hconc hV hα hlam hQL hu hT hD (mem_TySet.1 hνh) hS₀ hS₀' hdP hdP'
    have := h.eventually (Metric.closedBall_mem_nhds 0 (by positivity : (0 : ℝ) < ε / 5))
    exact this.mono fun j hj => by simpa [Real.dist_eq] using hj
  filter_upwards [E1, E1', E2, E2', E3, E3', E4, E4', E5] with j h1 h1' h2 h2' h3 h3' h4 h4' h5
  intro ν ν' hν hν' hνν'
  have hn := (hs.pos j).1
  have hn' := (hs'.pos j).1
  have hq : 0 < p j / D := (Nat.one_le_div_iff hD).2 h1
  have hq' : 0 < p' j / D := (Nat.one_le_div_iff hD).2 h1'
  have hP : P₀ j = p j / D * D := by simp only [P₀]; rw [max_eq_right hq]
  have hP' : P₀' j = p' j / D * D := by simp only [P₀']; rw [max_eq_right hq']
  have hp₀ : 0 < p j / D * D := Nat.mul_pos hq hD
  have hp₀' : 0 < p' j / D * D := Nat.mul_pos hq' hD
  -- rounding
  obtain ⟨ν₁, hν₁, hνν₁, hr⟩ := round_at (c := cu) hn hp₀ (Nat.div_add_mod' (p j) D).symm hV hcu hlam hG0
    (hG _ _ hn hp₀) hν (s := 1 / √(n j : ℝ)) (by have : (0 : ℝ) < n j := (by exact_mod_cast hn); positivity)
  obtain ⟨ν₁', hν₁', hνν₁', hr'⟩ := round_at (c := cu) hn' hp₀' (Nat.div_add_mod' (p' j) D).symm hV hcu hlam hG0
    (hG _ _ hn' hp₀') hν' (s := 1 / √(n' j : ℝ)) (by have : (0 : ℝ) < n' j := (by exact_mod_cast hn'); positivity)
  -- the net point
  obtain ⟨νh, hνh, hνhν⟩ := exists_type_near hV.ne hD (hν.mem (hs.pos j).2)
  have hνhP : IsType (p j / D * D) νh := IsType.mul hD hνh _ hq
  have hνhP' : IsType (p' j / D * D) νh := IsType.mul hD hνh _ hq'
  -- the distances
  have hep : ((p j % D : ℕ) : ℝ) / ((p j / D * D : ℕ) : ℝ) ≤ η := by
    refine le_trans (div_le_div_of_nonneg_right (show ((p j % D : ℕ) : ℝ) ≤ D by
      exact_mod_cast (Nat.mod_lt _ hD).le) (Nat.cast_nonneg _)) ?_
    rw [← hP]; exact h4
  have hep' : ((p' j % D : ℕ) : ℝ) / ((p' j / D * D : ℕ) : ℝ) ≤ η := by
    refine le_trans (div_le_div_of_nonneg_right (show ((p' j % D : ℕ) : ℝ) ≤ D by
      exact_mod_cast (Nat.mod_lt _ hD).le) (Nat.cast_nonneg _)) ?_
    rw [← hP']; exact h4'
  have hd1 : ∀ x, |ν₁ x - νh x| ≤ η + m / D := fun x => by
    have a := hνν₁ x; have b := hνhν x
    calc |ν₁ x - νh x| ≤ |ν x - ν₁ x| + |νh x - ν x| := by
          rw [show ν₁ x - νh x = -(ν x - ν₁ x) - (νh x - ν x) by ring]
          exact (abs_sub _ _).trans (by rw [abs_neg])
      _ ≤ η + m / D := add_le_add (a.trans hep) b
  have hd2 : ∀ x, |ν₁' x - νh x| ≤ 2 * η + m / D := fun x => by
    have a := hνν₁' x; have b := hνhν x; have c' := hνν' x
    calc |ν₁' x - νh x| ≤ |ν' x - ν₁' x| + |ν x - ν' x| + |νh x - ν x| := by
          rw [show ν₁' x - νh x = -(ν' x - ν₁' x) - (ν x - ν' x) - (νh x - ν x) by ring]
          refine (abs_sub _ _).trans ?_
          rw [show |-(ν' x - ν₁' x) - (ν x - ν' x)| + |νh x - ν x| =
            |-(ν' x - ν₁' x) - (ν x - ν' x)| + |νh x - ν x| from rfl]
          have := abs_sub (-(ν' x - ν₁' x)) (ν x - ν' x)
          rw [abs_neg] at this
          linarith
      _ ≤ 2 * η + m / D := by linarith [a.trans hep', b]
  -- the two `typemod` steps
  have ht1 := tm_bound hG0 hn hp₀ (hG _ _ hn hp₀) hν₁ hνhP hd1
  have ht2 := tm_bound hG0 hn' hp₀' (hG _ _ hn' hp₀') hν₁' hνhP' hd2
  have hsq : ∀ {q : ℕ}, (q : ℝ) = (p j / D * D : ℕ) ∨ (q : ℝ) = (p' j / D * D : ℕ) → True := fun _ => trivial
  have hθ1 : 4 * G (((p j / D * D : ℕ) : ℝ) / n j) * √(m * (η + m / D) / 2) ≤ ε / 5 := by
    have hG' : G (((p j / D * D : ℕ) : ℝ) / n j) ≤ Gb := by rw [← hP]; exact h3
    have hG0' : 0 ≤ G (((p j / D * D : ℕ) : ℝ) / n j) := hG0 _ (by positivity)
    have hs3 : √(m * (η + m / D) / 2) ≤ √(3 * τ) := Real.sqrt_le_sqrt (by nlinarith)
    have he : 4 * Gb * √(3 * τ) = ε / 5 := by
      simp only [τ]
      rw [show 3 * ((ε / (20 * Gb)) ^ 2 / 3) = (ε / (20 * Gb)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      field_simp; ring
    calc _ ≤ 4 * Gb * √(3 * τ) := by
          have := Real.sqrt_nonneg (m * (η + m / D) / 2)
          nlinarith
      _ = ε / 5 := he
  have hθ2 : 4 * G (((p' j / D * D : ℕ) : ℝ) / n' j) * √(m * (2 * η + m / D) / 2) ≤ ε / 5 := by
    have hG' : G (((p' j / D * D : ℕ) : ℝ) / n' j) ≤ Gb := by rw [← hP']; exact h3'
    have hG0' : 0 ≤ G (((p' j / D * D : ℕ) : ℝ) / n' j) := hG0 _ (by positivity)
    have hs3 : √(m * (2 * η + m / D) / 2) ≤ √(3 * τ) := Real.sqrt_le_sqrt (by nlinarith)
    have he : 4 * Gb * √(3 * τ) = ε / 5 := by
      simp only [τ]
      rw [show 3 * ((ε / (20 * Gb)) ^ 2 / 3) = (ε / (20 * Gb)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      field_simp; ring
    calc _ ≤ 4 * Gb * √(3 * τ) := by
          have := Real.sqrt_nonneg (m * (2 * η + m / D) / 2)
          nlinarith
      _ = ε / 5 := he
  have h5' := h5 νh (mem_TySet.2 hνh)
  rw [hP, hP'] at h5'
  have hr2 : errRd G lam cu V μ (n j) (p j / D * D) (p j % D) (1 / √(n j : ℝ)) ≤ ε / 5 := h2
  have hr2' : errRd G lam cu V μ (n' j) (p' j / D * D) (p' j % D) (1 / √(n' j : ℝ)) ≤ ε / 5 := h2'
  rw [abs_le] at hr hr' ht1 ht2 h5' ⊢
  constructor <;> linarith

lemma sizes_comp {n p : ℕ → ℕ} (hs : Sizes α n p) {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Sizes α (n ∘ a) (p ∘ a) :=
  ⟨fun j => hs.pos (a j), hs.tend.comp ha, hs.ratio.comp ha⟩

/-- **The joint form**: the indices of the two sequences need not be equal. -/
theorem fnu_joint {Cc : ℝ} (hCc : 0 ≤ Cc) (hconc : ConcBound k Cc) (hV : FinSet V μ) (hα : 0 < α) (hlam : 0 < lam)
    (hQL : QL.PosSemidef) (hu : HJLoss QL K u) (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) :
    ∀ ε > 0, ∃ η > 0, ∀ {n p n' p' : ℕ → ℕ}, Sizes α n p → Sizes α n' p' → ∃ N, ∀ j ≥ N, ∀ i ≥ N,
      ∀ ν ν' : Fin m → ℝ, IsType (p j) ν → IsType (p' i) ν' →
      (∀ x, |ν x - ν' x| ≤ η) → |Fnu (n j) (p j) lam V μ u ν - Fnu (n' i) (p' i) lam V μ u ν'| ≤ ε := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := fnu_unif hCc hconc hV hα hlam hQL hu hT ε hε
  refine ⟨η, hη, fun {n p n' p'} hs hs' => ?_⟩
  by_contra hne
  push Not at hne
  choose j hj i hi ν ν' hν hν' hcl hbad using hne
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hit : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h (sizes_comp hs hjt) (sizes_comp hs' hit))
  have := hN N le_rfl (ν N) (ν' N) (hν N) (hν' N) (hcl N)
  exact absurd (hbad N) (not_lt.2 this)

end Unif

section Phi

variable {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {QL : KM k} {K lam α : ℝ}

/-- Entrywise closeness of the rounded types. -/
lemma near_types (hm : 0 < m) {pc : ℕ → ℕ} (hpc : ∀ i, 0 < pc i) (hpt : Tendsto pc atTop atTop) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ i in atTop, (m : ℝ) / pc i ≤ η :=
  ((tendsto_const_nhds (x := (m : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hpt)).eventually
    (ge_mem_nhds hη)

/-- The limit construction needs only a Lipschitz loss and a joint Cauchy estimate. -/
theorem type_limit_of_joint (hV : FinSet V μ) (hα : 0 < α) (hlam : 0 < lam)
    (hu : ∃ c : NNReal, LipschitzWith c u) (hJ :
    ∀ ε > 0, ∃ η > 0, ∀ {n p n' p' : ℕ → ℕ}, Sizes α n p → Sizes α n' p' → ∃ N, ∀ j ≥ N, ∀ i ≥ N,
      ∀ ν ν' : Fin m → ℝ, IsType (p j) ν → IsType (p' i) ν' →
      (∀ x, |ν x - ν' x| ≤ η) → |Fnu (n j) (p j) lam V μ u ν - Fnu (n' i) (p' i) lam V μ u ν'| ≤ ε) :
    ∃ φ : (Fin m → ℝ) → ℝ, ContinuousOn φ (stdSimplex ℝ (Fin m)) ∧ TypeLim α lam V μ u φ ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p →
        Tendsto (fun j => Fmu (n j) (p j) lam V μ u) atTop (𝓝 (sInf (φ '' stdSimplex ℝ (Fin m)))) := by
  have hm := hV.ne
  obtain ⟨nc, pc, hsc⟩ := exists_sizes hα
  set S := stdSimplex ℝ (Fin m)
  choose ρ hρT hρd using fun (i : ℕ) (x : S) => exists_type_near hm (hsc.pos i).2 x.2
  set a : S → ℕ → ℝ := fun x i => Fnu (nc i) (pc i) lam V μ u (ρ i x)
  -- the sequences are Cauchy
  have hcau : ∀ x : S, CauchySeq (a x) := fun x => by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨η, hη, hJη⟩ := hJ (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := hJη hsc hsc
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (near_types hm (fun i => (hsc.pos i).2) hsc.tend
      (by positivity : (0 : ℝ) < η / 2))
    refine ⟨max N N₁, fun i hi => ?_⟩
    rw [Real.dist_eq]
    have h := hN i (le_of_max_le_left hi) (max N N₁) (le_max_left _ _) (ρ i x) (ρ (max N N₁) x) (hρT i x)
      (hρT _ x) (fun y => by
        have h1 := hρd i x y; have h2 := hρd (max N N₁) x y
        have h3 := hN₁ i (le_of_max_le_right hi); have h4 := hN₁ (max N N₁) (le_max_right _ _)
        calc |ρ i x y - ρ (max N N₁) x y| ≤ |ρ i x y - x.1 y| + |ρ (max N N₁) x y - x.1 y| := by
              rw [show ρ i x y - ρ (max N N₁) x y = (ρ i x y - x.1 y) - (ρ (max N N₁) x y - x.1 y) by ring]
              exact abs_sub _ _
          _ ≤ η := by linarith)
    exact lt_of_le_of_lt h (by linarith)
  choose L hL using fun x : S => cauchySeq_tendsto_of_complete (hcau x)
  classical
  set φ : (Fin m → ℝ) → ℝ := fun x => if hx : x ∈ S then L ⟨x, hx⟩ else 0
  have hφL : ∀ x : S, φ x.1 = L x := fun x => by simp [φ, x.2]
  -- the key estimate: types along any sizes against the canonical sequence
  have key : ∀ ε > 0, ∃ η > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p → ∃ N, ∀ j ≥ N, ∀ ν, IsType (p j) ν →
      ∀ x : S, (∀ y, |ν y - x.1 y| ≤ η) → |Fnu (n j) (p j) lam V μ u ν - φ x.1| ≤ ε := by
    intro ε hε
    obtain ⟨η, hη, hJη⟩ := hJ ε hε
    refine ⟨η / 2, by positivity, fun {n p} hs => ?_⟩
    obtain ⟨N, hN⟩ := hJη hs hsc
    refine ⟨N, fun j hj ν hν x hx => ?_⟩
    rw [hφL x]
    have hev : ∀ᶠ i in atTop, |Fnu (n j) (p j) lam V μ u ν - a x i| ≤ ε := by
      filter_upwards [Filter.eventually_ge_atTop N, near_types hm (fun i => (hsc.pos i).2) hsc.tend
        (by positivity : (0 : ℝ) < η / 2)] with i hi hi'
      refine hN j hj i hi ν (ρ i x) hν (hρT i x) fun y => ?_
      have h1 := hρd i x y; have h2 := hx y
      calc |ν y - ρ i x y| ≤ |ν y - x.1 y| + |ρ i x y - x.1 y| := by
            rw [show ν y - ρ i x y = (ν y - x.1 y) - (ρ i x y - x.1 y) by ring]; exact abs_sub _ _
        _ ≤ η := by linarith
    have hlim := ((continuous_abs.tendsto _).comp ((hL x).const_sub (Fnu (n j) (p j) lam V μ u ν)))
    exact le_of_tendsto hlim (hev.mono fun i hi => hi)
  -- continuity
  have hcont : ContinuousOn φ S := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨η, hη, hk⟩ := key (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := hk hsc
    refine ⟨η / 2, by positivity, fun y hy hxy => ?_⟩
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (near_types hm (fun i => (hsc.pos i).2) hsc.tend
      (by positivity : (0 : ℝ) < η / 2))
    set i := max N N₁
    have hρ := hρd i ⟨x, hx⟩
    have h1 := hN i (le_max_left _ _) (ρ i ⟨x, hx⟩) (hρT i _) ⟨x, hx⟩ fun z =>
      (hρ z).trans ((hN₁ i (le_max_right _ _)).trans (by linarith))
    have h2 := hN i (le_max_left _ _) (ρ i ⟨x, hx⟩) (hρT i _) ⟨y, hy⟩ fun z => by
      have h3 := hρ z; have h4 := hN₁ i (le_max_right _ _)
      have h5 : |x z - y z| ≤ η / 2 := by
        have := (dist_le_pi_dist x y z); rw [Real.dist_eq] at this; rw [dist_comm] at hxy; linarith
      calc |ρ i ⟨x, hx⟩ z - y z| ≤ |ρ i ⟨x, hx⟩ z - x z| + |x z - y z| := by
            rw [show ρ i ⟨x, hx⟩ z - y z = (ρ i ⟨x, hx⟩ z - x z) + (x z - y z) by ring]; exact abs_add_le _ _
        _ ≤ η := by linarith
    rw [Real.dist_eq]
    simp only at h1 h2
    calc |φ y - φ x| ≤ |Fnu (nc i) (pc i) lam V μ u (ρ i ⟨x, hx⟩) - φ y| +
          |Fnu (nc i) (pc i) lam V μ u (ρ i ⟨x, hx⟩) - φ x| := by
          rw [show φ y - φ x = (Fnu (nc i) (pc i) lam V μ u (ρ i ⟨x, hx⟩) - φ x) -
            (Fnu (nc i) (pc i) lam V μ u (ρ i ⟨x, hx⟩) - φ y) by ring]
          rw [add_comm]; exact abs_sub _ _
      _ < ε := by linarith
  -- `TypeLim`
  have hTL : TypeLim α lam V μ u φ := by
    intro n p hs ε hε
    obtain ⟨η, hη, hk⟩ := key ε hε
    obtain ⟨N, hN⟩ := hk hs
    filter_upwards [Filter.eventually_ge_atTop N] with j hj ν hν
    exact hN j hj ν hν ⟨ν, hν.mem (hs.pos j).2⟩ fun y => by simp only [sub_self, abs_zero]; positivity
  refine ⟨φ, hcont, hTL, fun {n p} hs => ?_⟩
  obtain ⟨cu, hcu⟩ := hu
  have hSc : IsCompact S := isCompact_stdSimplex _ _
  have hSne : S.Nonempty := ⟨_, uniform_simplex hm⟩
  obtain ⟨xs, hxs, hmin⟩ := hSc.exists_isMinOn hSne hcont
  have hinf : sInf (φ '' S) = φ xs :=
    (IsLeast.csInf_eq ⟨⟨xs, hxs, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩)
  rw [hinf, Metric.tendsto_atTop]
  intro ε hε
  -- continuity at the minimiser
  obtain ⟨δ, hδ, hδφ⟩ := (Metric.continuousOn_iff.1 hcont) xs hxs (ε / 3) (by positivity)
  choose νp hνp hνd using fun j => exists_type_near hm (hs.pos j).2 hxs
  have E1 := near_types hm (fun j => (hs.pos j).2) hs.tend (by positivity : (0 : ℝ) < δ / 2)
  have E2 := hTL hs (ε / 3) (by positivity)
  have E3 := (tendsto_errL hα hs m hlam cu (s2V_nonneg V)).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (E1.and (E2.and E3))
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN j hj
  have hn := (hs.pos j).1
  have hp := (hs.pos j).2
  -- upper bound
  obtain ⟨a, b, hSB⟩ := SB_of_lip hcu hn hp hV
  have hup := hSB.Fmu_le_Fnu hlam (hνp j)
  have hφν : |φ (νp j) - φ xs| < ε / 3 := by
    have := hδφ (νp j) ((hνp j).mem hp) (by
      rw [dist_pi_lt_iff hδ]
      intro y; rw [Real.dist_eq]; linarith [hνd j y])
    rwa [Real.dist_eq] at this
  have hT1 := h2 (νp j) (hνp j)
  -- lower bound
  obtain ⟨ν, hν, hle⟩ := FFG_ge_lip hn hp hcu hlam hV 0 (s := 1 / √(n j : ℝ))
    (by have h0 : (0 : ℝ) < n j := (by exact_mod_cast hn); positivity)
  have e0 : prodMG (p j) lam V μ 0 = prodM (p j) V μ := by simp [prodMG, prodM]
  rw [e0] at hle
  have hF : (Sys.mk lam (prodM (p j) V μ) fun _ => sepPhi (n j) u).FF = Fmu (n j) (p j) lam V μ u := rfl
  rw [hF] at hle
  have herr : errL m lam cu (s2V V) (n j) (p j) < ε / 3 := h3
  unfold errL at herr
  simp only [Pi.zero_apply, mul_zero, add_zero] at hle
  have hT2 := h2 ν hν
  have hmn : φ xs ≤ φ ν := hmin (hν.mem hp)
  rw [Real.dist_eq, abs_lt]
  rw [abs_le] at hT1 hT2
  rw [abs_lt] at hφν
  constructor <;> linarith

/-- **`thm:matrix_hj_slice` (a), from the bound of `thm:conc_k`.** -/
theorem thm_matrix_hj_slice_a_of {Cc : ℝ} (hCc : 0 ≤ Cc) (hconc : ConcBound k Cc) (hV : FinSet V μ) (hα : 0 < α)
    (hlam : 0 < lam) (hQL : QL.PosSemidef) (hu : HJLoss QL K u) (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) :
    ∃ φ : (Fin m → ℝ) → ℝ, ContinuousOn φ (stdSimplex ℝ (Fin m)) ∧ TypeLim α lam V μ u φ ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p →
        Tendsto (fun j => Fmu (n j) (p j) lam V μ u) atTop (𝓝 (sInf (φ '' stdSimplex ℝ (Fin m)))) := by
  exact type_limit_of_joint hV hα hlam hu.lipU (fnu_joint hCc hconc hV hα hlam hQL hu hT)

end Phi

end GaussianComparison.Cascade

namespace GaussianComparison.Cascade

lemma HJLoss.psd {k : ℕ} {QL : KM k} {K : ℝ} {u : (Fin k → ℝ) → ℝ} (hu : HJLoss QL K u) : QL.PosSemidef := by
  have h1 := hu.grad 0
  have h2 : (vecMulVec (gradU u 0) (gradU u 0)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (gradU u 0)
  simpa using h1.add h2

/-- **`thm:matrix_hj_slice` (a)** (limits on product sets at high temperature): for `λK r_Λ² ≤ 1` there is a continuous
`φ_λ` on `𝒫(Λ)` with `max_ν |F_{n,ν}(λ) − φ_λ(ν)| → 0`, and `lim F_n^μ(λ) = min_ν φ_λ(ν)`. No convexity in the path.
Proved from `thm_conc_k`. -/
theorem thm_matrix_hj_slice_a {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) {α lam K : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {QL : KM k} {u : (Fin k → ℝ) → ℝ} (hu : HJLoss QL K u)
    (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) :
    ∃ φ : (Fin m → ℝ) → ℝ, ContinuousOn φ (stdSimplex ℝ (Fin m)) ∧ TypeLim α lam V μ u φ ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p →
        Tendsto (fun j => Fmu (n j) (p j) lam V μ u) atTop (𝓝 (sInf (φ '' stdSimplex ℝ (Fin m)))) := by
  obtain ⟨Cc, hCc, hconc⟩ := thm_conc_k k
  exact thm_matrix_hj_slice_a_of hCc.le (fun hG hr hε hc hK hH hpsd hsym s hs =>
    (hconc hG hr hε hc hK hH hpsd hsym s hs).1.trans (hconc hG hr hε hc hK hH hpsd hsym s hs).2) hV hα hlam hu.psd hu
    hT

end GaussianComparison.Cascade
