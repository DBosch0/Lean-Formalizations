/-
# Paper V: the Gram-shell problem on product sets (`cor:matrix_gramshell`)

`cor_matrix_gramshell_ub` is proved from `lem:nuc_red` (b) (the bound `EVsh ≤ nucVal` at every size, `nuc_upper`) and
`cor:statbound` for the quadratic losses `u_M(y) = ½yᵀH_My`; the sorry-free form is `cor_matrix_gramshell_ub_of`.
`cor_matrix_gramshell_lim` is proved from `cor:matrix_compact` (a) and the finite net `nuc_net` of `lem:nuc_red` (b)
(fixed finite set of `M`, independent of `n`); the sorry-free form is `cor_matrix_gramshell_lim_of`.
-/
import GaussianComparison.Cascade.CompactAB
import GaussianComparison.Cascade.NucRed

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m : ℕ}

/-- `H_M = Q^{1/2}MQ^{1/2} ≻ 0`. -/
lemma HM_posDef {QL M : KM k} (hQL : QL.PosDef) (hM : M.PosDef) : (HM QL M).PosDef := by
  have hT : (msq QL)ᴴ = msq QL := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact msq_symm QL
  have hinj : Function.Injective (msq QL).mulVec := by
    have hu := msq_isUnit hQL
    intro x y hxy
    have := congrArg ((msq QL)⁻¹).mulVec hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using this
  have := Matrix.PosDef.conjTranspose_mul_mul_same hM hinj
  rw [hT] at this
  exact this

lemma _root_.GaussianComparison.Limit.Sizes.n_eventually {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) (N : ℕ) :
    ∀ᶠ j in atTop, N ≤ n j := by
  have h1 := hs.ratio.eventually (lt_mem_nhds (by linarith : α / 2 < α))
  have h2 := (tendsto_natCast_atTop_atTop.comp hs.tend).eventually_ge_atTop (2 * N / α)
  filter_upwards [h1, h2] with j hj1 hj2
  have hp : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
  rw [lt_div_iff₀ hp] at hj1
  have : (N : ℝ) ≤ n j := by
    have := (div_le_iff₀ hα).1 (by simpa using hj2)
    nlinarith
  exact_mod_cast this

lemma groundV_range_eq (n p : ℕ) (V : Fin m → Fin k → ℝ) (u : (Fin k → ℝ) → ℝ) (ω : Noise n p k → ℝ) :
    groundV (Set.range (rowsV (p := p) V)) (fun _ => sepPhi n u) ω = gsV n p V u 0 ω := by
  unfold groundV gsV
  rw [← Set.range_comp]
  congr 1
  ext x; simp

lemma nucVal_eq (n p : ℕ) (QL M : KM k) (V : Fin m → Fin k → ℝ) :
    nucVal n p QL (Set.range (rowsV (p := p) V)) M = 1 / 2 * trace M⁻¹ + EgsV n p V (quadU (HM QL M)) 0 := by
  unfold nucVal EgsV
  simp only [groundV_range_eq]

lemma frob_rowsV {V : Fin m → Fin k → ℝ} (hU : UnitV V) (c : Fin p → Fin m) :
    frob (rowsV V c) (rowsV V c) ≤ p * 1 := by
  calc frob (rowsV V c) (rowsV V c) = ∑ i, V (c i) ⬝ᵥ V (c i) := by simp [frob, dotProduct, rowsV]
    _ ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ => hU _
    _ = p * 1 := by simp

/-- **`cor:matrix_gramshell`**, upper bound, from `cor:statbound` for the losses `u_M` (as a hypothesis). -/
theorem cor_matrix_gramshell_ub_of {α : ℝ} (hα : 0 < α) {QL : KM k} (hQL : QL.PosDef) {C : KM k → ℝ}
    (hb : ∀ M : KM k, M.PosDef → TypeAllB α (.quad (HM QL M)) (C M)) {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}
    (hV : FinSet V μ) (hU : UnitV V) {n p : ℕ → ℕ} (hs : Sizes α n p) (M : KM k) (hM : M.PosDef) {lam : ℝ}
    (hlam : 0 < lam) {ν : Fin m → ℝ} (hν : IntType ν) :
    limsup (fun j => ((EVsh (n j) (p j) QL (Set.range (rowsV V)) : ℝ) : EReal)) atTop ≤
      ((1 / 2 * trace M⁻¹ : ℝ) : EReal) + SstatNu α lam V μ (.quad (HM QL M)) ν (C M) := by
  have hℓ : (Loss.quad (HM QL M)).OK := HM_posDef hQL hM
  obtain ⟨h1, h2⟩ := cor_statbound_of hℓ (hb M hM) hV hU hlam hs hν
  have hev : ∀ᶠ j in atTop, ((EVsh (n j) (p j) QL (Set.range (rowsV V)) : ℝ) : EReal) ≤
      (fun _ => ((1 / 2 * trace M⁻¹ : ℝ) : EReal)) j + ((EgsV (n j) (p j) V (Loss.quad (HM QL M)).u 0 : ℝ) : EReal) := by
    filter_upwards [hs.n_eventually hα k] with j hj
    have : Nonempty (Fin (p j) → Fin m) := ⟨fun _ => ⟨0, hV.ne⟩⟩
    have h := nuc_upper (hs.pos j).2 (hs.pos j).1 hj hQL (Set.finite_range _).isCompact (Set.range_nonempty _)
      (CR := 1) (by rintro _ ⟨c, rfl⟩; exact frob_rowsV hU c) hM
    rw [nucVal_eq] at h
    rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 h
  have hc : limsup (fun _ : ℕ => ((1 / 2 * trace M⁻¹ : ℝ) : EReal)) atTop = ((1 / 2 * trace M⁻¹ : ℝ) : EReal) :=
    limsup_const _
  refine (Filter.limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)).trans ?_
  refine (EReal.limsup_add_le (by rw [hc]; exact Or.inl (EReal.coe_ne_bot _))
    (by rw [hc]; exact Or.inl (EReal.coe_ne_top _))).trans ?_
  rw [hc]
  exact add_le_add le_rfl (h1.trans h2)

-- `cor_matrix_gramshell_ub` is proved in `ProductCor.lean`.

/-! ### The limit -/

lemma EgsV_quad_nonneg (n p : ℕ) (QL : KM k) {M : KM k} (hM : M.PosDef) (V : Fin m → Fin k → ℝ) (hm : 0 < m) :
    0 ≤ EgsV n p V (quadU (HM QL M)) 0 := by
  unfold EgsV
  refine div_nonneg (integral_nonneg fun ω => ?_) (Nat.cast_nonneg _)
  have : Nonempty (Fin p → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨c, rfl⟩
  have := sepPhi_nonneg QL hM.posSemidef (Xc ω * rowsV V c)
  simpa using this

/-- Replacing `n` by `max n k` does not change a sequence of sizes in the limit. -/
lemma sizes_max {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) (N : ℕ) :
    Sizes α (fun j => max (n j) N) p ∧ ∀ᶠ j in atTop, max (n j) N = n j := by
  have hev : ∀ᶠ j in atTop, max (n j) N = n j := by
    filter_upwards [hs.n_eventually hα N] with j hj using max_eq_left hj
  refine ⟨⟨fun j => ⟨lt_of_lt_of_le (hs.pos j).1 (le_max_left _ _), (hs.pos j).2⟩, hs.tend, ?_⟩, hev⟩
  refine hs.ratio.congr' ?_
  filter_upwards [hev] with j hj using by rw [hj]

/-- **`cor:matrix_gramshell`**, the limit, from the limits for each `M` (`cor:matrix_compact` (a), as a hypothesis). -/
theorem cor_matrix_gramshell_lim_of {α : ℝ} (hα : 0 < α) {QL : KM k} (hQL : QL.PosDef)
    {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V)
    (ha : ∀ M : KM k, M.PosDef → ∃ L : ℝ,
      Tendsto (fun lam => infS α lam V μ (.quad (HM QL M)) 0) atTop (𝓝 (L : EReal)) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) V (quadU (HM QL M)) 0) atTop (𝓝 L)) :
    ∃ L : KM k → ℝ,
      (∀ M : KM k, M.PosDef →
        Tendsto (fun lam => infS α lam V μ (.quad (HM QL M)) 0) atTop (𝓝 ((L M : ℝ) : EReal))) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p →
        Tendsto (fun j => EVsh (n j) (p j) QL (Set.range (rowsV V))) atTop
          (𝓝 (sInf ((fun M : KM k => 1 / 2 * trace M⁻¹ + L M) '' {M | M.PosDef}))) := by
  have hex : ∀ M : KM k, ∃ L : ℝ, M.PosDef → (Tendsto (fun lam => infS α lam V μ (.quad (HM QL M)) 0) atTop
      (𝓝 (L : EReal)) ∧ ∀ {n p : ℕ → ℕ}, Sizes α n p →
        Tendsto (fun j => EgsV (n j) (p j) V (quadU (HM QL M)) 0) atTop (𝓝 L)) := fun M => by
    by_cases hM : M.PosDef
    · obtain ⟨L, h⟩ := ha M hM; exact ⟨L, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hM⟩
  choose L hL using hex
  refine ⟨L, fun M hM => (hL M hM).1, ?_⟩
  -- it suffices to treat sizes with `k ≤ n`
  suffices main : ∀ {n p : ℕ → ℕ}, Sizes α n p → (∀ j, k ≤ n j) →
      Tendsto (fun j => EVsh (n j) (p j) QL (Set.range (rowsV V))) atTop
        (𝓝 (sInf ((fun M : KM k => 1 / 2 * trace M⁻¹ + L M) '' {M | M.PosDef}))) by
    intro n p hs
    obtain ⟨hs', hev⟩ := sizes_max hα hs k
    refine (main hs' fun j => le_max_right _ _).congr' ?_
    filter_upwards [hev] with j hj using by simp only [hj]
  intro n p hs hnk
  set h : KM k → ℝ := fun M => 1 / 2 * trace M⁻¹ + L M with hhdef
  have hLnn : ∀ M : KM k, M.PosDef → 0 ≤ L M := fun M hM =>
    ge_of_tendsto ((hL M hM).2 hs) (Eventually.of_forall fun j => EgsV_quad_nonneg _ _ QL hM V hV.ne)
  have hbdd : BddBelow (h '' {M | M.PosDef}) := ⟨0, by
    rintro _ ⟨M, hM, rfl⟩
    have := hM.inv.posSemidef.trace_nonneg
    have := hLnn M hM
    simp only [hhdef]; positivity⟩
  have hne : (h '' {M | M.PosDef}).Nonempty := ⟨_, 1, PosDef.one, rfl⟩
  set I := sInf (h '' {M | M.PosDef})
  have hrow : ∀ j, IsCompact (Set.range (rowsV (p := p j) V)) := fun j => (Set.finite_range _).isCompact
  have hrne : ∀ j, (Set.range (rowsV (p := p j) V)).Nonempty := fun j => by
    have : Nonempty (Fin (p j) → Fin m) := ⟨fun _ => ⟨0, hV.ne⟩⟩
    exact Set.range_nonempty _
  have hrbd : ∀ j, ∀ R ∈ Set.range (rowsV (p := p j) V), frob R R ≤ p j * 1 := fun j => by
    rintro _ ⟨c, rfl⟩; exact frob_rowsV hU c
  -- nucVal converges for each `M`
  have hconv : ∀ M : KM k, M.PosDef →
      Tendsto (fun j => nucVal (n j) (p j) QL (Set.range (rowsV V)) M) atTop (𝓝 (h M)) := fun M hM => by
    simp only [nucVal_eq]
    exact tendsto_const_nhds.add ((hL M hM).2 hs)
  refine tendsto_order.2 ⟨fun a haI => ?_, fun a haI => ?_⟩
  · -- lower bound, by the net
    set ε := (I - a) / 3
    have hε : 0 < ε := by simp only [ε]; linarith
    obtain ⟨N, hNpd, hev⟩ := nuc_net hα hs hnk hQL hrow hrne hrbd hε
    have hevN : ∀ᶠ j in atTop, ∀ M ∈ N, h M - ε < nucVal (n j) (p j) QL (Set.range (rowsV V)) M :=
      (Filter.eventually_all_finset N).2 fun M hMN =>
        (hconv M (hNpd M hMN)).eventually (lt_mem_nhds (by linarith))
    filter_upwards [hev, hevN] with j ⟨M, hMN, hM⟩ hj
    have hI : I ≤ h M := csInf_le hbdd ⟨M, hNpd M hMN, rfl⟩
    have := hj M hMN
    simp only [ε] at *
    linarith
  · -- upper bound, at one `M`
    obtain ⟨_, ⟨M, hM, rfl⟩, hMa⟩ := exists_lt_of_csInf_lt hne haI
    filter_upwards [(hconv M hM).eventually (gt_mem_nhds hMa)] with j hj
    exact lt_of_le_of_lt (nuc_upper (hs.pos j).2 (hs.pos j).1 (hnk j) hQL (hrow j) (hrne j) (hrbd j) hM) hj

-- `cor_matrix_gramshell_lim` is proved in `ProductCor.lean`.

end GaussianComparison.Cascade
