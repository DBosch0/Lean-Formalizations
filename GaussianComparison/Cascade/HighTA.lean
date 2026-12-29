/-
Paper V, `thm:highT`: the assembly. `thm:upper_brouwer` (a), (c) with the bound of `thm:conc_k` and `ε = p^{−1/2}`
give the limsup bound. The hypercube conclusion is in `HighTCube`.
-/
import GaussianComparison.Cascade.ConcMain
import GaussianComparison.Cascade.HighTPrep
import GaussianComparison.Cascade.SymPathNS

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k : ℕ}

/-- The limit of `err` in `thm:highT`: with `δ = (r+1)^{−1}`,
`(λ/2) tr Q_L (√(C (tr Q_R)² δ^{1/3} + 5√k (tr Q_R)² (2δ)^{1/3}) + δ tr Q_R) ≤ C' λ tr Q_L tr Q_R (r+1)^{−1/6}`. -/
lemma errLim_le {Cc lam a b : ℝ} (hCc : 0 ≤ Cc) (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℕ) :
    lam / 2 * a * (√(Cc * b ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * b ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ)) + dl r * b) ≤
      (√(Cc + 10 * √k) + 1) / 2 * lam * a * b * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) := by
  set d := dl r with hd
  have hd0 : 0 < d := by rw [hd, dl]; positivity
  have hd1 : d ≤ 1 := by rw [hd, dl]; exact inv_le_one_of_one_le₀ (by have := r.cast_nonneg (α := ℝ); linarith)
  have hk : 0 ≤ √(k : ℝ) := Real.sqrt_nonneg _
  have e6 : ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) = d ^ (1 / 6 : ℝ) := by
    rw [hd, dl, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have e3 : d ^ (1 / 3 : ℝ) = (d ^ (1 / 6 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
  have h2 : (2 * d) ^ (1 / 3 : ℝ) ≤ 2 * d ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hd0.le]
    have : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hd6 : d ≤ d ^ (1 / 6 : ℝ) := by
    calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ ≤ d ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by norm_num)
  set s := d ^ (1 / 6 : ℝ)
  have hs : 0 ≤ s := by positivity
  have hin : Cc * b ^ 2 * d ^ (1 / 3 : ℝ) + 5 * √k * b ^ 2 * (2 * d) ^ (1 / 3 : ℝ) ≤
      (Cc + 10 * √k) * (b * s) ^ 2 := by
    rw [mul_pow, ← e3]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5 * √(k : ℝ) * b ^ 2)
    nlinarith [this]
  have hsq : √(Cc * b ^ 2 * d ^ (1 / 3 : ℝ) + 5 * √k * b ^ 2 * (2 * d) ^ (1 / 3 : ℝ)) ≤
      √(Cc + 10 * √k) * (b * s) := by
    calc _ ≤ √((Cc + 10 * √k) * (b * s) ^ 2) := Real.sqrt_le_sqrt hin
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e6]
  have hdb : d * b ≤ s * b := mul_le_mul_of_nonneg_right hd6 hb
  have hc : 0 ≤ lam / 2 * a := by positivity
  calc lam / 2 * a * (√(Cc * b ^ 2 * d ^ (1 / 3 : ℝ) + 5 * √k * b ^ 2 * (2 * d) ^ (1 / 3 : ℝ)) + d * b)
      ≤ lam / 2 * a * (√(Cc + 10 * √k) * (b * s) + s * b) :=
        mul_le_mul_of_nonneg_left (add_le_add hsq hdb) hc
    _ = _ := by ring

section Assembly

variable {α lam : ℝ} {QL QR : KM k} {n p : ℕ → ℕ} {μ : ∀ j, Measure (Mat (p j) k)}
  {SR : ∀ j, Set (Mat (p j) k)} {Φ : ∀ j, Mat (n j) k → ℝ}

/-- `(λ²(n/p) p^{−1/2} p tr Q_R)^{−1/3} (tr Q_R)² → 0`. -/
lemma tendsto_Tterm (hα : 0 < α) (hs : Sizes α n p) (hlam : 0 < lam) (hQR : QR.PosSemidef) :
    Tendsto (fun j => trace QR ^ 2 *
      (lam ^ 2 * ((n j : ℝ) / p j) * (√(p j : ℝ))⁻¹ * p j * trace QR) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
  rcases hQR.trace_nonneg.lt_or_eq with ht | ht
  · have hT : Tendsto (fun j => lam ^ 2 * trace QR * (((n j : ℝ) / p j) * √(p j : ℝ))) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) (hs.ratio.pos_mul_atTop hα ?_)
      exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hs.tend)
    have e : ∀ j, lam ^ 2 * ((n j : ℝ) / p j) * (√(p j : ℝ))⁻¹ * p j * trace QR =
        lam ^ 2 * trace QR * (((n j : ℝ) / p j) * √(p j : ℝ)) := fun j => by
      have hp : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
      have hsp : √(p j : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
      have : (√(p j : ℝ))⁻¹ * p j = √(p j : ℝ) := by
        field_simp; rw [Real.sq_sqrt hp.le]
      calc lam ^ 2 * ((n j : ℝ) / p j) * (√(p j : ℝ))⁻¹ * p j * trace QR
          = lam ^ 2 * ((n j : ℝ) / p j) * ((√(p j : ℝ))⁻¹ * p j) * trace QR := by ring
        _ = _ := by rw [this]; ring
    simp_rw [e]
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hT).const_mul (trace QR ^ 2)
  · simp [← ht]

/-- **The assembly of `thm:highT`**: if `W_br` obeys the bound of `thm:conc_k` and `hyp:Cjoint` holds, then
`limsup |𝔽_n(λ) − 𝒮_{n,r}(λ)| ≤ C' λ tr Q_L tr Q_R (r+1)^{−1/6}`, `C' = (√(C + 10√k) + 1)/2`. -/
theorem highT_assembly {Cc : ℝ} (hCc : 0 ≤ Cc) (hα : 0 < α) (hs : Sizes α n p) {r : ℕ} (hr : 1 ≤ r)
    (hG : ∀ j, (Sys.mk lam (μ j) fun _ => Φ j).Good QL QR (SR j))
    (hW : ∀ j, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ s : State k, SEps r QL QR ε s →
      (Sys.mk lam (μ j) fun _ => Φ j).Wbr r s ≤ Cc * trace QR ^ 2 *
        ((lam ^ 2 * ((n j : ℝ) / p j) * ε * p j * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)))
    (hCj : ∀ j, HypCjoint (Sys.mk lam (μ j) fun _ => Φ j) r QL QR) :
    HighTConcl ((√(Cc + 10 * √k) + 1) / 2) r QL QR lam μ Φ := by
  have hlam : 0 < lam := (hG 0).hlam
  have hQL := (hG 0).hQL
  have hQR := (hG 0).hQR
  set ε : ℕ → ℝ := fun j => (√(p j : ℝ))⁻¹ with hε
  have hεI : ∀ j, ε j ∈ Set.Ioc (0 : ℝ) 1 := fun j => by
    have hp : (1 : ℝ) ≤ p j := by exact_mod_cast (hs.pos j).2
    refine ⟨inv_pos.2 (Real.sqrt_pos.2 (by linarith)), inv_le_one_of_one_le₀ ?_⟩
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hp
  set u : ℕ → ℝ := fun j => trace QR ^ 2 *
    (lam ^ 2 * ((n j : ℝ) / p j) * ε j * p j * trace QR) ^ (-(1 / 3) : ℝ) with hu
  set om : ℕ → ℝ := fun j => Cc * u j + Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) with hom
  -- the two-sided bound
  have hbd : ∀ j, |(Sys.mk lam (μ j) fun _ => Φ j).FF - (Sys.mk lam (μ j) fun _ => Φ j).Snr r QL QR| ≤
      errB (n j) (p j) r QL QR lam (ε j) (om j) := fun j => by
    have hWj : ∀ s : State k, SEps r QL QR (ε j) s → (Sys.mk lam (μ j) fun _ => Φ j).Wbr r s ≤ om j :=
      fun s hs' => (hW j (ε j) (hεI j) s hs').trans (le_of_eq (by simp only [hom, hu]; ring))
    have h1 := thm_upper_brouwer_a (hG j) hr (hεI j) hWj
    have h2 := thm_upper_brouwer_c (hG j) hr (hεI j) hWj (hCj j)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  -- the limit of `err`
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_Tterm hα hs hlam hQR
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hs.tend))
  set L := lam / 2 * trace QL * (√(Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) +
    5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ)) + dl r * trace QR) with hL
  have herr : ∀ j, errB (n j) (p j) r QL QR lam (ε j) (om j) = lam * ε j * trace QR + lam / 2 * trace QL *
      (√((Cc + 5 * √k) * u j + (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) +
        5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ))) + dl r * trace QR) := fun j => by
    simp only [errB, thetaP, hom, hu]; congr 3; ring
  have hlim : Tendsto (fun j => errB (n j) (p j) r QL QR lam (ε j) (om j)) atTop (𝓝 L) := by
    simp_rw [herr]
    have h1 : Tendsto (fun j => lam * ε j * trace QR) atTop (𝓝 0) := by
      simpa using (hε0.const_mul lam).mul_const (trace QR)
    have h2 : Tendsto (fun j => (Cc + 5 * √k) * u j + (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) +
        5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ))) atTop
        (𝓝 (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ))) := by
      simpa using (hu0.const_mul (Cc + 5 * √k)).add_const _
    have h3 := ((Real.continuous_sqrt.tendsto _).comp h2).add_const (dl r * trace QR)
    simpa [hL] using h1.add (h3.const_mul (lam / 2 * trace QL))
  have hLle := errLim_le (k := k) hCc hlam.le hQL.trace_nonneg hQR.trace_nonneg r (Cc := Cc)
  intro η hη
  filter_upwards [(hlim.eventually (gt_mem_nhds (lt_add_of_pos_right L hη)))] with j hj
  refine (hbd j).trans (hj.le.trans ?_)
  have : L ≤ (√(Cc + 10 * √k) + 1) / 2 * lam * trace QL * trace QR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) := hLle
  linarith

end Assembly

section Cube

variable {p k : ℕ}

lemma measurable_lmul (O : Matrix (Fin p) (Fin p) ℝ) : Measurable fun R : Mat p k => O * R :=
  (continuous_const.matrix_mul continuous_id).measurable

lemma orth_inv_mul (O : Matrix.orthogonalGroup (Fin p) ℝ) :
    ((O⁻¹ : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * O = 1 := by
  rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]

/-- The orthogonal matrices that preserve the outer set and its measure. -/
def symGrp (SR : Set (Mat p k)) (π₀ : Measure (Mat p k)) : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ) where
  carrier := {O | (fun R => (O : Matrix (Fin p) (Fin p) ℝ) * R) '' SR = SR ∧
    π₀.map (fun R => (O : Matrix (Fin p) (Fin p) ℝ) * R) = π₀}
  one_mem' := by simp [Submonoid.coe_one, Matrix.one_mul, Measure.map_id']
  mul_mem' := by
    rintro O O' ⟨h1, h2⟩ ⟨h1', h2'⟩
    have e : (fun R : Mat p k => ((O * O' : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * R) =
        (fun R => (O : Matrix (Fin p) (Fin p) ℝ) * R) ∘ fun R => (O' : Matrix (Fin p) (Fin p) ℝ) * R := by
      funext R; simp [Submonoid.coe_mul, Matrix.mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [e, Set.image_comp, h1', h1]
    · rw [e, ← Measure.map_map (measurable_lmul _) (measurable_lmul _), h2', h2]
  inv_mem' := by
    rintro O ⟨h1, h2⟩
    have hc : (fun R : Mat p k => ((O⁻¹ : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ) * R) ∘
        (fun R => (O : Matrix (Fin p) (Fin p) ℝ) * R) = id := by
      funext R; simp only [Function.comp_apply, ← Matrix.mul_assoc, orth_inv_mul, Matrix.one_mul, id]
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← h1]
      rw [← Set.image_comp, hc, Set.image_id]
    · conv_lhs => rw [← h2]
      rw [Measure.map_map (measurable_lmul _) (measurable_lmul _), hc, Measure.map_id]

/-- `SymSet` for `symGrp` reduces to transitivity by measure-preserving orthogonal maps. -/
lemma symSet_symGrp {SR : Set (Mat p k)} {π₀ : Measure (Mat p k)}
    (htr : ∀ R ∈ SR, ∀ R' ∈ SR, ∃ O : Matrix.orthogonalGroup (Fin p) ℝ, O ∈ symGrp SR π₀ ∧
      (O : Matrix (Fin p) (Fin p) ℝ) * R = R') : SymSet SR π₀ (symGrp SR π₀) :=
  ⟨fun O hO R hR => hO.1 ▸ ⟨R, hR, rfl⟩, fun O hO => hO.2, htr⟩

/-- A uniform measure on a net is invariant under a measurable map that permutes the (distinct) points. -/
lemma unifNet_map_perm {b : ℕ} {NR : Fin b → Mat p k} (hinj : Function.Injective NR) {g : Mat p k → Mat p k}
    (hg : Measurable g) (hginj : Function.Injective g) (hmap : ∀ i, ∃ j, g (NR i) = NR j) :
    (unifNet NR).map g = unifNet NR := by
  choose σ hσ using hmap
  have hσi : Function.Injective σ := fun i i' h => hinj (hginj (by rw [hσ, hσ, h]))
  set e := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
  ext s hs
  rw [Measure.map_apply hg hs, unifNet_apply, unifNet_apply]
  congr 1
  rw [← e.sum_comp (fun i => Measure.dirac (NR i) s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' _ (hg hs), Measure.dirac_apply' _ hs]
  have : (NR i ∈ g ⁻¹' s) ↔ NR (σ i) ∈ s := by rw [Set.mem_preimage, hσ]
  simp only [Set.indicator, Pi.one_apply, e, Equiv.ofBijective_apply]
  by_cases h : NR (σ i) ∈ s
  · rw [if_pos (this.2 h), if_pos h]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

/-! ### The hypercube -/

lemma cubeCode_entry (i : Fin (Fintype.card (Fin p → Bool))) (r : Fin p) (a : Fin 1) :
    cubeCode p i r a = 1 ∨ cubeCode p i r a = -1 := by
  simp only [cubeCode, Matrix.of_apply]; split_ifs <;> simp

lemma cubeCode_inj : Function.Injective (cubeCode p) := fun i j h => by
  apply (Fintype.equivFin (Fin p → Bool)).symm.injective
  funext r
  have := congrFun (congrFun h r) 0
  simp only [cubeCode, Matrix.of_apply] at this
  by_cases hi : (Fintype.equivFin (Fin p → Bool)).symm i r <;>
    by_cases hj : (Fintype.equivFin (Fin p → Bool)).symm j r <;> simp_all <;> norm_num at this

lemma cubeCode_surj {M : Mat p 1} (hM : ∀ r, M r 0 = 1 ∨ M r 0 = -1) : ∃ i, cubeCode p i = M := by
  refine ⟨Fintype.equivFin (Fin p → Bool) fun r => decide (M r 0 = 1), ?_⟩
  ext r a
  have ha : a = 0 := Subsingleton.elim _ _
  subst ha
  simp only [cubeCode, Matrix.of_apply, Equiv.symm_apply_apply]
  rcases hM r with h | h <;> simp [h]; norm_num

lemma cubeCode_onShell (i : Fin (Fintype.card (Fin p → Bool))) : OnShell (p : ℝ) (1 : KM 1) (cubeCode p i) := by
  ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha hb
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, ite_true,
    smul_eq_mul, mul_one]
  have h1 : ∀ r : Fin p, cubeCode p i r 0 * cubeCode p i r 0 = 1 := fun r => by
    rcases cubeCode_entry i r 0 with h | h <;> rw [h] <;> norm_num
  simp_rw [h1]
  simp

/-- The sign matrix `diag(R_r R'_r)`. -/
def signM (R R' : Mat p 1) : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun r => R r 0 * R' r 0

lemma signM_sq {R R' : Mat p 1} (hR : ∀ r, R r 0 = 1 ∨ R r 0 = -1) (hR' : ∀ r, R' r 0 = 1 ∨ R' r 0 = -1) :
    signM R R' * signM R R' = 1 := by
  rw [signM, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext r
  rcases hR r with h | h <;> rcases hR' r with h' | h' <;> simp [h, h']

lemma signM_orth {R R' : Mat p 1} (hR : ∀ r, R r 0 = 1 ∨ R r 0 = -1) (hR' : ∀ r, R' r 0 = 1 ∨ R' r 0 = -1) :
    signM R R' ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have : (signM R R')ᵀ = signM R R' := by rw [signM, Matrix.diagonal_transpose]
  rw [this]; exact signM_sq hR hR'

lemma signM_mul {R R' M : Mat p 1} : signM R R' * M = Matrix.of fun r a => R r 0 * R' r 0 * M r a := by
  ext r a; simp [signM, Matrix.diagonal_mul]

lemma cube_symSet : SymSet (Set.range (cubeCode p)) (cubeM p) (symGrp (Set.range (cubeCode p)) (cubeM p)) := by
  refine symSet_symGrp ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have hR := fun r => cubeCode_entry i r 0
  have hR' := fun r => cubeCode_entry j r 0
  set O : Matrix.orthogonalGroup (Fin p) ℝ := ⟨signM (cubeCode p i) (cubeCode p j), signM_orth hR hR'⟩
  have hO : (O : Matrix (Fin p) (Fin p) ℝ) = signM (cubeCode p i) (cubeCode p j) := rfl
  have hent : ∀ M : Mat p 1, (∀ r, M r 0 = 1 ∨ M r 0 = -1) → ∀ r, (signM (cubeCode p i) (cubeCode p j) * M) r 0 = 1 ∨
      (signM (cubeCode p i) (cubeCode p j) * M) r 0 = -1 := fun M hM r => by
    rw [signM_mul, Matrix.of_apply]
    rcases hR r with h | h <;> rcases hR' r with h' | h' <;> rcases hM r with h'' | h'' <;> simp [h, h', h'']
  have hmap : ∀ m, ∃ m', (O : Matrix (Fin p) (Fin p) ℝ) * cubeCode p m = cubeCode p m' := fun m => by
    obtain ⟨m', hm'⟩ := cubeCode_surj (hent _ fun r => cubeCode_entry m r 0)
    exact ⟨m', by rw [hO, hm']⟩
  have hinvol : ∀ M : Mat p 1, (O : Matrix (Fin p) (Fin p) ℝ) * ((O : Matrix (Fin p) (Fin p) ℝ) * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hO, signM_sq hR hR', Matrix.one_mul]
  refine ⟨O, ⟨?_, ?_⟩, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      obtain ⟨m', hm'⟩ := hmap m; exact ⟨m', hm'.symm⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨m', hm'⟩ := hmap m
      exact ⟨cubeCode p m', ⟨m', rfl⟩, by rw [← hm']; exact hinvol _⟩
  · exact unifNet_map_perm cubeCode_inj (measurable_lmul _)
      (fun M M' h => by rw [← hinvol M, h, hinvol]) hmap
  · rw [hO]; ext r a
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    rw [signM_mul, Matrix.of_apply]
    rcases hR r with h | h <;> rcases hR' r with h' | h' <;> simp [h, h']

variable {n : ℕ}

/-- A `HighPhi` landscape, independent of `R`, satisfies the standing assumptions. -/
lemma HighPhi.landscape {QL : KM k} {K : ℝ} {Φ : Mat n k → ℝ} (hΦ : HighPhi QL K Φ) (SR : Set (Mat p k)) :
    Landscape QL SR fun _ => Φ := by
  refine ⟨hΦ.smooth.continuous.measurable.comp measurable_snd, fun _ _ => hΦ.smooth,
    ⟨max (n * k * √(n * trace QL)) (K * (n * k)), fun _ _ Y =>
      ⟨(hΦ.grad_bdd Y).trans (le_max_left _ _), (hΦ.hess_bdd Y).trans (le_max_right _ _)⟩⟩,
    ⟨|Φ 0|, fun _ _ => le_rfl⟩, fun _ _ Y => hΦ.grad Y⟩

lemma cube_good (hn : 0 < n) (hp : 0 < p) {lam K : ℝ} (hlam : 0 < lam) {QL : KM 1} (hQL : QL.PosSemidef)
    {Φ : Mat n 1 → ℝ} (hΦ : HighPhi QL K Φ) :
    (Sys.mk lam (cubeM p) fun _ => Φ).Good QL 1 (Set.range (cubeCode p)) := by
  have hb : 0 < Fintype.card (Fin p → Bool) := Fintype.card_pos
  have hP : IsProbabilityMeasure (cubeM p) := unifNet_prob hb _
  exact ⟨hn, hp, hlam, hQL, Matrix.PosSemidef.one, ⟨(Set.finite_range _).isCompact, ⟨_, ⟨0, hb⟩, rfl⟩,
    by rintro _ ⟨i, rfl⟩; exact cubeCode_onShell i, (inferInstance : IsFiniteMeasure (cubeM p)),
    IsProbabilityMeasure.ne_zero (cubeM p), unifNet_compl _⟩, hP, hΦ.landscape _⟩

/-- The scalar parameters `q_l = c A_l`, linear in `A`. -/
def qLin (c : ℝ) : (ℕ → KM 1) →ₗ[ℝ] (ℕ → ℝ) where
  toFun A l := c * A l 0 0
  map_add' A B := by funext l; simp; ring
  map_smul' t A := by funext l; simp; ring

end Cube
end GaussianComparison.Cascade
