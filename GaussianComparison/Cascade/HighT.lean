/-
Paper V, `sec:highT` and `app:conc`: high temperature (`hyp:Cjoint`, `thm:upper_brouwer`, `thm:conc_k`, `lem:logconc`,
`eq:cubeTout`, `prop:stiefel_cvx`, `thm:highT`, `lem:typemod`, `thm:matrix_hj_slice`).

**Status: in progress.** `eq_cubeTout`, `prop_stiefel_cvx_b` and `thm_upper_brouwer_a`, `_b` (via `Euler.lean`) and `_c` (via `BrouwerC.lean`, Brouwer's theorem for compact convex sets) are proved, and `lem:typemod` is proved in
`TypeMod.lean`; every other theorem in this file is a stub (`sorry`). See `docs/paper5.md`.

Formulation.
* `λK‖Q_R‖_op ≤ 1` is written `I − λK Q_R ⪰ 0` (with `K ≥ 0` and `Q_R ⪰ 0` this is the same). `D²Φ ⪯ K I` is `HessLe`.
* *Convexity.* The convexity of the one-body functional `ψ` of the hypercube (Chen–Issa–Mourrat, Props. 2.2 and 2.4;
  Ho, Thm 1.8) is the definition `CubeConvFact`. It is proved as `cubeConvFact` and used in `thm_highT_a`.
* *The uniform measure on a Stiefel manifold* `{RᵀR = pQ}` is built as the law of `√p G(GᵀG)^{−1/2} Q^{1/2}`, `G` standard
  Gaussian (`stiefM`). For `p < k` it is a junk value; the statements that use it are asymptotic in `p`.
* `lem:logconc`: `∇²U_τ ⪰ δ Σ_l ∇²F̂_l` is stated as convexity of `U_τ − δ Σ_l F̂_l`, without second derivatives.
* *Finite outer sets.* `Λ = {V x : x ∈ Fin m}` for an injective `V : Fin m → ℝ^k`, and a point of `Λ^p` is an assignment
  `c : Fin p → Fin m`. `typ c` is its type, `typeM` and `prodM` are the measures `μ^{⊗p}` on a type class and on `Λ^p`.
  The simplex `𝒫(Λ)` is Mathlib's `stdSimplex`.
* The limit function `φ_λ` in `thm:matrix_hj_slice` is the same for all sequences `n/p → α` (`TypeLim`).
-/
import GaussianComparison.Cascade.NoSync
import GaussianComparison.Cascade.Euler
import GaussianComparison.Cascade.BrouwerC
import GaussianComparison.Limit.Spectral

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### Bounds from concentration -/

/-- **`hyp:Cjoint`** (outer convexity): for every `B ∈ 𝒦_B`, `A ↦ 𝖳[A,B]` is convex on `𝒦_A`. A hypothesis of the
paper, not a claim. -/
def HypCjoint (S : Sys n p k) (r : ℕ) (QL QR : KM k) : Prop :=
  ∀ B ∈ KB r QR, ConvexOn ℝ (KA r QL) fun A => S.T r A B

-- `errB` (`err` of `thm:upper_brouwer`) is defined in `Euler.lean`.

lemma KA_nonempty {QL : KM k} (hQL : QL.PosSemidef) : (0 : ℕ → KM k) ∈ KA r QL :=
  ⟨monoT_zero, by simpa using hQL⟩

lemma KB_nonempty {QR : KM k} (hQR : QR.PosSemidef) : (fun _ => QR : ℕ → KM k) ∈ KB r QR :=
  ⟨⟨hQR, fun l _ => by simpa using Matrix.PosSemidef.zero⟩, rfl⟩

section Brouwer

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} {ε om : ℝ}

/-- **`thm:upper_brouwer` (a)**: if `W_br ≤ ω` on `𝔖_ε`, then `𝔽_n(λ) ≥ 𝒮_{n,r}(λ) − err`. -/
theorem thm_upper_brouwer_a (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om) :
    S.Snr r QL QR - errB n p r QL QR S.lam ε om ≤ S.FF := by
  obtain ⟨C, hC⟩ := h.P_bdd (r := r)
  rw [sub_le_iff_le_add]
  refine csSup_le (Set.Nonempty.image _ (⟨_, KB_nonempty h.hQR⟩ : (KB r QR).Nonempty)) ?_
  rintro _ ⟨B, hB, rfl⟩
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  obtain ⟨A, hA, hAP⟩ := approx_follow_L h hr hε hW hB hκ
  have hbdd : BddBelow ((fun A => S.P r QR A B) '' KA r QL) :=
    ⟨-C, by rintro _ ⟨A', hA', rfl⟩; exact neg_le_of_abs_le (hC A' hA' B hB)⟩
  refine (csInf_le hbdd ⟨A, hA, rfl⟩).trans ?_
  have := (abs_le.1 hAP).1
  linarith

/-- **`thm:upper_brouwer` (b)**: `𝔽_n(λ) ≤ min{inf_A sup_B 𝒫, inf_B sup_A 𝒫} + err`. -/
theorem thm_upper_brouwer_b (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om) :
    S.FF ≤ min (sInf ((fun A => sSup ((fun B => S.P r QR A B) '' KB r QR)) '' KA r QL))
        (sInf ((fun B => sSup ((fun A => S.P r QR A B) '' KA r QL)) '' KB r QR)) +
      errB n p r QL QR S.lam ε om := by
  obtain ⟨C, hC⟩ := h.P_bdd (r := r)
  rw [← sub_le_iff_le_add]
  refine le_min (le_csInf (Set.Nonempty.image _ (⟨_, KA_nonempty h.hQL⟩ : (KA r QL).Nonempty)) ?_)
    (le_csInf (Set.Nonempty.image _ (⟨_, KB_nonempty h.hQR⟩ : (KB r QR).Nonempty)) ?_)
  · rintro _ ⟨A, hA, rfl⟩
    refine le_of_forall_pos_le_add fun κ hκ => ?_
    obtain ⟨B, hB, hBP⟩ := approx_follow_R h hr hε hW hA hκ
    have hbdd : BddAbove ((fun B => S.P r QR A B) '' KB r QR) :=
      ⟨C, by rintro _ ⟨B', hB', rfl⟩; exact le_of_abs_le (hC A hA B' hB')⟩
    have := le_csSup hbdd ⟨B, hB, rfl⟩
    have := (abs_le.1 hBP).2
    linarith
  · rintro _ ⟨B, hB, rfl⟩
    refine le_of_forall_pos_le_add fun κ hκ => ?_
    obtain ⟨A, hA, hAP⟩ := approx_follow_L h hr hε hW hB hκ
    have hbdd : BddAbove ((fun A => S.P r QR A B) '' KA r QL) :=
      ⟨C, by rintro _ ⟨A', hA', rfl⟩; exact le_of_abs_le (hC A' hA' B hB)⟩
    have := le_csSup hbdd ⟨A, hA, rfl⟩
    have := (abs_le.1 hAP).2
    linarith

/-- **`thm:upper_brouwer` (c)**: under `hyp:Cjoint`, `𝔽_n(λ) ≤ 𝒮_{n,r}(λ) + err`. -/
theorem thm_upper_brouwer_c (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om) (hC : HypCjoint S r QL QR) :
    S.FF ≤ S.Snr r QL QR + errB n p r QL QR S.lam ε om :=
  upper_brouwer_c h hr hε hW hC

end Brouwer

/-! ### Concentration of the branch overlaps -/

/-- A group of orthogonal matrices acting on the outer set, preserving `π`, and transitive. -/
structure SymSet (SR : Set (Mat p k)) (π₀ : Measure (Mat p k)) (𝒪 : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ)) :
    Prop where
  acts : ∀ O ∈ 𝒪, ∀ R ∈ SR, (O : Matrix (Fin p) (Fin p) ℝ) * R ∈ SR
  inv : ∀ O ∈ 𝒪, π₀.map (fun R => (O : Matrix (Fin p) (Fin p) ℝ) * R) = π₀
  trans : ∀ R ∈ SR, ∀ R' ∈ SR, ∃ O ∈ 𝒪, (O : Matrix (Fin p) (Fin p) ℝ) * R = R'

-- `thm_conc_k` (**`thm:conc_k`**) is proved in `ConcMain.lean`.

section LogConc

/-- `𝖫_R(G,η) = √((1−t)/p) GR + Σ_l η_l (b_l − b_{l−1})^{1/2}`. -/
def LL (t : ℝ) (b : ℕ → KM k) (R : Mat p k) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) : Mat n k :=
  √((1 - t) / p) • (G * R) + ∑ l : Fin (r + 1), η l * msq (b l - prevM b l)

/-- `D_l = λ²α(a_l − a_{l−1})`, the row covariance of the increment of `−λ√α g` at level `l`. -/
def Dinc (n p : ℕ) (lam : ℝ) (a : ℕ → KM k) (l : ℕ) : KM k := (lam ^ 2 * ((n : ℝ) / p)) • (a l - prevM a l)

/-- The free energies `F_l(y;G,η)` of `app:conc`: `Frec m` is `F_{r−m}`, defined downwards from the leaf value
`F_r = log E_R exp{−λΦ(𝖫_R(G,η)) + tr(yᵀR)}` by `eq:ruelle`, integrating over `η_l` and the increment of `y`. -/
def Frec (lam : ℝ) (π₀ : Measure (Mat p k)) (Φ : Mat n k → ℝ) (s : State k) :
    ℕ → Mat p k → Matrix (Fin n) (Fin p) ℝ → (Fin (r + 1) → Mat n k) → ℝ
  | 0 => fun y G η => log (∫ R, exp (-lam * Φ (LL s.1 s.2.2 R G η) + trace (yᵀ * R)) ∂π₀)
  | m + 1 => fun y G η => (zt r (r - m))⁻¹ * log (∫ e : (Fin n × Fin k → ℝ) × (Fin p × Fin k → ℝ),
      exp (zt r (r - m) * Frec lam π₀ Φ s m (y + Xof e.2 * msq (Dinc n p lam s.2.1 (r - m))) G
        (Function.update η ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ (Xof e.1)))
      ∂(gaussV (E := Fin n × Fin k) 1).prod (gaussV (E := Fin p × Fin k) 1))

/-- `χ_l = (c/2)(‖G‖² + Σ_{m≤l} ‖η_m‖²)`. -/
def chiL (c : ℝ) (l : ℕ) (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) : ℝ :=
  c / 2 * (frob G G + ∑ m : Fin (r + 1), if (m : ℕ) ≤ l then frob (η m) (η m) else 0)

/-- `F̂_l = F_l + χ_l`. -/
def Fhat (lam : ℝ) (π₀ : Measure (Mat p k)) (Φ : Mat n k → ℝ) (s : State k) (c : ℝ) (l : ℕ) (y : Mat p k)
    (G : Matrix (Fin n) (Fin p) ℝ) (η : Fin (r + 1) → Mat n k) : ℝ :=
  Frec lam π₀ Φ s (r - l) y G η + chiL c l G η

/-- The disorder `Γ = (G, η_0, …, η_r, y_0, …, y_r)` along a branch. -/
abbrev Dis (n p k r : ℕ) := Matrix (Fin n) (Fin p) ℝ × (Fin (r + 1) → Mat n k) × (Fin (r + 1) → Mat p k)

/-- `V_ref = ½‖G‖² + ½Σ_l‖η_l‖² + V_f(y)`, with `V_f(y) = ½ Σ_l tr[(y_l − y_{l−1}) D_l⁻¹ (y_l − y_{l−1})ᵀ]`. -/
def Vref (lam : ℝ) (s : State k) (x : Dis n p k r) : ℝ :=
  1 / 2 * frob x.1 x.1 + 1 / 2 * ∑ l, frob (x.2.1 l) (x.2.1 l) +
    1 / 2 * ∑ l : Fin (r + 1), let d := x.2.2 l - if h : (l : ℕ) = 0 then 0 else x.2.2 ⟨l - 1, by omega⟩
      trace (d * (Dinc n p lam s.2.1 l)⁻¹ * dᵀ)

/-- The potential `U_τ` (`eq:pot`): the law of the disorder given `R = τ` has density `∝ e^{−U_τ}`. -/
def Upot (lam : ℝ) (π₀ : Measure (Mat p k)) (Φ : Mat n k → ℝ) (s : State k) (τ : Mat p k) (x : Dis n p k r) : ℝ :=
  Vref lam s x + lam * Φ (LL s.1 s.2.2 τ x.1 x.2.1) - trace ((x.2.2 (Fin.last r))ᵀ * τ) +
    dl r * ∑ l : Fin (r + 1), Frec lam π₀ Φ s (r - l) (x.2.2 l) x.1 x.2.1

-- `lem_logconc` (`lem:logconc`) is proved in `LogConc.lean`.

end LogConc

/-! ### The hypercube and Stiefel manifolds -/

/-- The scalar cascade field with covariance `q_{γ∧γ'}`. -/
def zF (q : ℕ → ℝ) (ω : Branch ℝ r) : ℝ := ∑ l : Fin (r + 1), √(q l - if (l : ℕ) = 0 then 0 else q (l - 1)) * ω l

/-- Standard Gaussian marks in `ℝ`. -/
abbrev g1 : ℕ → Measure ℝ := fun _ => ProbabilityTheory.gaussianReal 0 1

/-- `ψ(q) = q_r − E log Σ_γ v_γ cosh(z_γ)`, `z` a scalar cascade field with covariance `2q_{γ∧γ'}` (`eq:cubeTout`). -/
def psiCube (r : ℕ) (q : ℕ → ℝ) : ℝ := q r - casc (r := r) g1 fun ω => log (cosh (zF (fun l => 2 * q l) ω))

/-- Non-decreasing non-negative scalar tuples. -/
def Mono1 (r : ℕ) : Set (ℕ → ℝ) := {q | 0 ≤ q 0 ∧ ∀ l < r, q l ≤ q (l + 1)}

/-- Convexity of `ψ` on non-decreasing `q` (Chen–Issa–Mourrat, Props. 2.2 and 2.4; Ho, Thm 1.8). Proved as `cubeConvFact`. -/
def CubeConvFact : Prop := ∀ r ≥ 1, ConvexOn ℝ (Mono1 r) (psiCube r)

/-- The uniform probability on the hypercube. -/
def cubeM (p : ℕ) : Measure (Mat p 1) := unifNet (cubeCode p)

/-! #### Tools for `eq:cubeTout` -/

section MapMarks

variable {M M' : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [NormedAddCommGroup M'] [MeasurableSpace M'] [BorelSpace M'] [SecondCountableTopology M']

lemma comp_update' (φ : M → M') (ω : Branch M r) (i : Fin (r + 1)) (z : M) :
    (fun j => φ (Function.update ω i z j)) = Function.update (fun j => φ (ω j)) i (φ z) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Change of variables in the marks: if the leaf sees the marks through `φ`, the recursion is that of the image laws. -/
lemma xrec_map {P : ℕ → Measure M} {P' : ℕ → Measure M'} (hP' : ExpMom P') {φ : M → M'} (hφ : Measurable φ)
    (hmap : ∀ l, (P l).map φ = P' l) {K : ℝ} (hK : 0 ≤ K) {L : Branch M' r → ℝ} (hL : LipB K L) :
    ∀ m ≤ r, ∀ ω : Branch M r, Xrec P (fun ω => L (fun i => φ (ω i))) m ω = Xrec P' L m (fun i => φ (ω i))
  | 0, _, ω => rfl
  | m + 1, hm, ω => by
      have ih := xrec_map hP' hφ hmap hK hL m (by omega)
      simp only [Xrec]
      congr 2
      set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      have hc : Continuous fun z' => exp (gridZ r (r - m) * Xrec P' L m (Function.update (fun j => φ (ω j)) i z')) :=
        Real.continuous_exp.comp (continuous_const.mul
          ((hL.xrec hK hP' m (by omega)).continuous.comp (continuous_const.update i continuous_id)))
      rw [← hmap (r - m), integral_map hφ.aemeasurable hc.aestronglyMeasurable]
      congr 1; funext z
      rw [ih, comp_update' φ ω i z]

lemma casc_map {P : ℕ → Measure M} {P' : ℕ → Measure M'} (hP' : ExpMom P') {φ : M → M'} (hφ : Measurable φ)
    (hmap : ∀ l, (P l).map φ = P' l) {K : ℝ} (hK : 0 ≤ K) {L : Branch M' r → ℝ} (hL : LipB K L) :
    casc P (fun ω => L (fun i => φ (ω i))) = casc P' L := by
  unfold casc
  simp_rw [xrec_map hP' hφ hmap hK hL r le_rfl]
  have : ∀ i : Fin (r + 1), SigmaFinite ((P i).map φ) := fun i => by
    rw [hmap]; have := hP'.prob i; infer_instance
  have hΦ : Measurable fun (ω : Branch M r) (i : Fin (r + 1)) => φ (ω i) :=
    measurable_pi_iff.2 fun i => hφ.comp (measurable_pi_apply i)
  rw [← integral_map hΦ.aemeasurable (hL.xrec hK hP' r le_rfl).continuous.aestronglyMeasurable, brLaw, brLaw,
    Measure.pi_map_pi (fun i => hφ.aemeasurable)]
  simp only [hmap]

end MapMarks

/-! ### The hypercube average -/

lemma integral_finset_sum_dirac {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] (s : Finset ι)
    (x : ι → X) (f : X → ℝ) : ∫ y, f y ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hint : ∀ t : Finset ι, Integrable f (∑ i ∈ t, Measure.dirac (x i)) := fun t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha iht =>
        rw [sum_insert ha]
        exact (integrable_dirac eNorm_lt_top).add_measure iht
    rw [sum_insert hj, integral_add_measure (integrable_dirac eNorm_lt_top) (hint s), integral_dirac, ih,
      sum_insert hj]

lemma cube_avg (p : ℕ) (g : Mat p 1) (c : ℝ) :
    ∫ R, exp (c * trace (gᵀ * R)) ∂cubeM p = ∏ i, cosh (c * g i 0) := by
  classical
  simp only [cubeM, unifNet]
  rw [integral_smul_measure, integral_finset_sum_dirac]
  simp only [cubeCode]
  rw [Equiv.sum_comp (Fintype.equivFin (Fin p → Bool)).symm
    (fun s => exp (c * trace (gᵀ * Matrix.of fun r (_ : Fin 1) => if s r then (1 : ℝ) else -1)))]
  have htr : ∀ s : Fin p → Bool, exp (c * trace (gᵀ * Matrix.of fun r (_ : Fin 1) => if s r then (1 : ℝ) else -1)) =
      ∏ i, exp (c * (g i 0 * if s i then 1 else -1)) := fun s => by
    rw [← exp_sum, ← mul_sum]
    simp [Matrix.trace, Matrix.mul_apply]
  simp only [htr]
  rw [← Fintype.prod_sum (fun i (b : Bool) => exp (c * (g i 0 * if b then 1 else -1)))]
  have h2 : ∀ i, ∑ b : Bool, exp (c * (g i 0 * if b then 1 else -1)) = 2 * cosh (c * g i 0) := fun i => by
    rw [Fintype.sum_bool, Real.cosh_eq]; simp; ring
  simp only [h2, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  rw [ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc]
  simp

/-! ### Independent coordinates of the Gaussian marks -/

section Restr

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The restriction of `z` to the coordinates in `A` (zero elsewhere). -/
def restr (A : Finset E) (z : E → ℝ) : E → ℝ := fun e => if e ∈ A then z e else 0

lemma restr_idem (A : Finset E) (z : E → ℝ) : restr A (restr A z) = restr A z := by
  funext e; by_cases he : e ∈ A <;> simp [restr, he]

lemma restr_apply_mem {A : Finset E} {e : E} (he : e ∈ A) (z : E → ℝ) : restr A z e = z e := by simp [restr, he]

lemma indep_restr {A B : Finset E} (hAB : Disjoint A B) :
    ProbabilityTheory.IndepFun (restr A) (restr B) (gaussV (E := E) 1) := by
  have hi : ProbabilityTheory.iIndepFun (fun (e : E) (z : E → ℝ) => z e) (gaussV (E := E) 1) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ (x : ℝ) => x) fun _ => aemeasurable_id
  have h := hi.indepFun_finset A B hAB fun e => measurable_pi_apply e
  have ext_meas : ∀ T : Finset E, Measurable fun (y : T → ℝ) (e : E) => if h : e ∈ T then y ⟨e, h⟩ else 0 :=
    fun T => measurable_pi_iff.2 fun e => by
      by_cases he : e ∈ T
      · simpa [he] using measurable_pi_apply (⟨e, he⟩ : T)
      · simp [he]
  have h2 := h.comp (ext_meas A) (ext_meas B)
  convert h2 using 1
  · funext z e; by_cases he : e ∈ A <;> simp [restr, he]
  · funext z e; by_cases he : e ∈ B <;> simp [restr, he]

end Restr

section Coord

variable {M : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

lemma LipB.sum {ι : Type*} (s : Finset ι) {K : ℝ} {X : ι → Branch M r → ℝ} (hX : ∀ i ∈ s, LipB K (X i)) :
    LipB (s.card * K) fun ω => ∑ i ∈ s, X i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => intro ω ω'; simp
  | insert j s hj ih =>
    intro ω ω'
    have h1 := hX j (mem_insert_self j s) ω ω'
    have h2 := ih (fun i hi => hX i (mem_insert_of_mem hi)) ω ω'
    simp only [sum_insert hj, card_insert_of_notMem hj]
    push_cast; nlinarith

end Coord

/-! ### `eq:cubeTout` -/

lemma msq_one {D : KM 1} (hD : 0 ≤ D 0 0) : msq D = √(D 0 0) • (1 : KM 1) := by
  refine CFC.sqrt_unique ?_ ?_
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, Real.mul_self_sqrt hD]
  · rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)

lemma ExpMom.g1 : ExpMom (M := ℝ) g1 where
  prob _ := inferInstance
  exp _ c := by simpa [Real.norm_eq_abs] using integrable_exp_abs_N01 c

lemma lipB_zF (q : ℕ → ℝ) :
    LipB (∑ l : Fin (r + 1), |√(q l - if (l : ℕ) = 0 then 0 else q (l - 1))|)
      fun ω : Branch ℝ r => log (cosh (zF q ω)) := by
  intro ω ω'
  have hlc : ∀ x y : ℝ, log (cosh x) ≤ log (cosh y) + |x - y| := fun x y => by
    have hc : cosh x ≤ cosh y * exp (|x - y|) := by
      have e : x = y + (x - y) := by ring
      rw [e, Real.cosh_add, add_sub_cancel_left]
      have h1 : sinh y * sinh (x - y) ≤ cosh y * |sinh (x - y)| :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          have h3 : |sinh y| ≤ cosh y := abs_le.2 ⟨by nlinarith [Real.cosh_add_sinh y, Real.exp_pos y],
            by nlinarith [Real.cosh_sub_sinh y, Real.exp_pos (-y)]⟩
          exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
      have h2 : cosh (x - y) + |sinh (x - y)| = exp (|x - y|) := by
        rcases le_or_gt 0 (x - y) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.2 h), Real.cosh_add_sinh]
        · rw [abs_of_neg h, abs_of_neg (Real.sinh_neg_iff.2 h), ← Real.cosh_neg, ← Real.sinh_neg,
            Real.cosh_add_sinh, neg_sub]
      nlinarith [Real.cosh_pos y]
    calc log (cosh x) ≤ log (cosh y * exp (|x - y|)) := log_le_log (Real.cosh_pos _) hc
      _ = _ := by rw [log_mul (Real.cosh_pos _).ne' (exp_ne_zero _), log_exp]
  refine (hlc _ (zF q ω')).trans (add_le_add le_rfl ?_)
  simp only [zF, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, Real.norm_eq_abs]
  calc ∑ l : Fin (r + 1), |√(q l - if (l : ℕ) = 0 then 0 else q (l - 1))| * |ω l - ω' l| ≤
        ∑ l : Fin (r + 1), (∑ l : Fin (r + 1), |√(q l - if (l : ℕ) = 0 then 0 else q (l - 1))|) * |ω l - ω' l| :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
          (single_le_sum (f := fun l : Fin (r + 1) => |√(q l - if (l : ℕ) = 0 then 0 else q (l - 1))|)
            (fun _ _ => abs_nonneg _) (mem_univ l)) (abs_nonneg _)
    _ = _ := by rw [← mul_sum]


lemma xrec_zero {M : Type*} [MeasurableSpace M] {P : ℕ → Measure M} (hP : ∀ l, IsProbabilityMeasure (P l)) :
    ∀ m, Xrec P (fun _ : Branch M r => (0 : ℝ)) m = fun _ => 0
  | 0 => rfl
  | m + 1 => by
      funext ω
      simp only [Xrec, xrec_zero hP m, mul_zero, exp_zero, integral_const, smul_eq_mul, mul_one]
      have := hP (r - m)
      simp

/-! #### `eq:cubeTout` -/

set_option maxHeartbeats 1000000 in
/-- **`eq:cubeTout`**: on the hypercube `𝖳_out[A] + (λ/2)A_r = ψ(q)/(αλ)`, `q = λ²αA/2`, `α = n/p`. -/
theorem eq_cubeTout (hn : 0 < n) (hp : 0 < p) (hr : 1 ≤ r) {lam : ℝ} (hlam : 0 < lam) {A : ℕ → KM 1}
    (hA : MonoT r A) :
    Tout n lam (cubeM p) r A + lam / 2 * A r 0 0 =
      ((n : ℝ) / p * lam)⁻¹ * psiCube r fun l => lam ^ 2 * ((n : ℝ) / p) / 2 * A l 0 0 := by
  classical
  set c := lam * √((n : ℝ) / p) with hc
  set q : ℕ → ℝ := fun l => lam ^ 2 * ((n : ℝ) / p) / 2 * A l 0 0 with hq
  set Lc : Branch ℝ r → ℝ := fun ω => log (cosh (zF (fun l => 2 * q l) ω)) with hLcdef
  set e : Fin p → Noise n p 1 := fun i => Sum.inr (Sum.inl (i, 0)) with he
  have he_inj : Function.Injective e := fun i j h => by simpa [he] using h
  set φ : Fin p → (Noise n p 1 → ℝ) → ℝ := fun i z => z (e i) with hφ
  have hD : ∀ l : Fin (r + 1), 0 ≤ (A l - prevM A l) 0 0 := fun l => by
    rcases Nat.eq_zero_or_pos (l : ℕ) with h0 | h0
    · simpa [prevM, h0] using hA.zero.diag_nonneg (i := 0)
    · have := hA.step ((l : ℕ) - 1) (by omega)
      have e1 : (l : ℕ) - 1 + 1 = l := by omega
      rw [e1] at this
      simpa [prevM, h0.ne'] using this.diag_nonneg (i := 0)
  have hgF : ∀ (ω : Branch (Noise n p 1 → ℝ) r) (i : Fin p),
      c * gF A ω i 0 = zF (fun l => 2 * q l) (fun l => φ i (ω l)) := by
    intro ω i
    simp only [gF, zF, Matrix.sum_apply, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have hd : (2 * q l - if (l : ℕ) = 0 then 0 else 2 * q (l - 1)) =
        lam ^ 2 * ((n : ℝ) / p) * (A l - prevM A l) 0 0 := by
      by_cases h0 : (l : ℕ) = 0 <;> simp [hq, prevM, h0] <;> ring
    rw [hd, msq_one (hD l), Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
    simp [Matrix.mul_apply, gc, Xof, hφ, he, hc]
    ring
  -- the leaf is a sum over the coordinates
  have hleaf : lfE (cubeM p) (fun ω R => -lam * (√((n : ℝ) / p) * trace ((gF A ω)ᵀ * R))) =
      fun ω => ∑ i, Lc (fun l => φ i (ω l)) := by
    funext ω
    have h1 : ∀ R : Mat p 1, -lam * (√((n : ℝ) / p) * trace ((gF A ω)ᵀ * R)) = (-c) * trace ((gF A ω)ᵀ * R) :=
      fun R => by rw [hc]; ring
    simp only [lfE, h1]
    rw [cube_avg]
    simp only [neg_mul, Real.cosh_neg]
    rw [Real.log_prod (fun i _ => (Real.cosh_pos _).ne')]
    simp only [hgF, hLcdef]
  have hP := expMom_mkL n p 1
  set K := ∑ l : Fin (r + 1), |√((2 * q l) - if (l : ℕ) = 0 then 0 else 2 * q (l - 1))| with hKdef
  have hK : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
  have hLc : LipB K Lc := lipB_zF _
  have hφL : ∀ i, LipB K fun ω : Branch (Noise n p 1 → ℝ) r => Lc (fun l => φ i (ω l)) := fun i ω ω' =>
    (hLc (fun l => φ i (ω l)) (fun l => φ i (ω' l))).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => by
        simpa [hφ] using norm_le_pi_norm (ω l - ω' l) (e i)) hK))
  have hKp : K ≤ p * K := le_mul_of_one_le_left hK (by exact_mod_cast hp)
  have hsum : ∀ s : Finset (Fin p), Xrec (mkL n p 1) (fun ω => ∑ i ∈ s, Lc (fun l => φ i (ω l))) r =
      fun ω => ∑ i ∈ s, Xrec (mkL n p 1) (fun ω => Lc (fun l => φ i (ω l))) r ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using xrec_zero (r := r) hP.prob r
    | insert j s hj ih =>
      have hY := LipB.mono (show (s.card : ℝ) * K ≤ p * K from
        mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ s).trans (by simp)) hK) (LipB.sum s fun i _ => hφL i)
      have hadd := xrec_add (mul_nonneg (Nat.cast_nonneg _) hK) hP (LipB.mono hKp (hφL j)) hY
        (u := restr {e j}) (v := restr (s.image e)) (restr_idem _) (restr_idem _)
        (fun _ => indep_restr (by
          rw [Finset.disjoint_singleton_left, Finset.mem_image]
          rintro ⟨i, hi, hij⟩; exact hj (he_inj hij ▸ hi)))
        (fun ω => by simp only [hφ, restr_apply_mem (mem_singleton_self (e j))])
        (fun ω => sum_congr rfl fun i hi => by
          simp only [hφ, restr_apply_mem (mem_image_of_mem e hi)]) r le_rfl
      simp only [sum_insert hj]
      rw [hadd, ih]
  have hmap : ∀ i, ∀ l, (mkL n p 1 l).map (φ i) = g1 l := fun i l =>
    (measurePreserving_eval (fun _ : Noise n p 1 => ProbabilityTheory.gaussianReal 0 1) (e i)).map_eq
  have hcasc : casc (mkL n p 1) (fun ω => ∑ i, Lc (fun l => φ i (ω l))) = p * casc g1 Lc := by
    have h1 : ∀ i, casc (mkL n p 1) (fun ω => Lc (fun l => φ i (ω l))) = casc g1 Lc := fun i =>
      casc_map ExpMom.g1 (measurable_pi_apply _) (hmap i) hK hLc
    unfold casc at h1 ⊢
    rw [hsum univ, integral_finsetSum _ (fun i _ => ((hφL i).xrec hK hP r le_rfl).integrable hP)]
    simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Tout, psiCube, hleaf, hcasc]
  rw [← hLcdef]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  simp only [hq]
  field_simp
  ring


/-- The uniform probability on the Stiefel manifold `{R ∈ ℝ^{p×k} : RᵀR = pQ}`: the law of `√p G(GᵀG)^{−1/2} Q^{1/2}`. -/
def stiefM (p : ℕ) (Q : KM k) : Measure (Mat p k) :=
  (gaussV (E := Fin p × Fin k) 1).map fun x => √(p : ℝ) • (Xof x * msq ((Xof x)ᵀ * Xof x)⁻¹ * msq Q)

/-- The cascade field `w_γ ∈ ℝ^{p×k}` with i.i.d. rows of covariance `q_{γ∧γ'}`. -/
def wF (q : ℕ → KM k) (ω : Branch (Fin p × Fin k → ℝ) r) : Mat p k :=
  ∑ l : Fin (r + 1), Xof (ω l) * msq (q l - prevM q l)

/-- Standard Gaussian marks in `ℝ^{p×k}`. -/
abbrev gPK (p k : ℕ) : ℕ → Measure (Fin p × Fin k → ℝ) := fun _ => gaussV (E := Fin p × Fin k) 1

/-- `G_p(q) = p⁻¹ E log Σ_γ v_γ ∫ e^{tr(w_γᵀR)} σ_p(dR)`, `w` with row covariance `2q_{γ∧γ'}`. -/
def GpSt (p r : ℕ) (q : ℕ → KM k) : ℝ :=
  (p : ℝ)⁻¹ * casc (r := r) (gPK p k)
    (lfE (stiefM p (1 : KM k)) fun ω R => trace ((wF (fun l => (2 : ℝ) • q l) ω)ᵀ * R))

/-- `C_l`: `C_1 = L`, `C_{l+1} = C_l + ζ_l D_l`, `D_l = 2(q_l − q_{l−1})`. -/
def Cst (r : ℕ) (q : ℕ → KM k) (L : KM k) (l : ℕ) : KM k :=
  L + ∑ i ∈ Ico 1 l, (2 * zt r i) • (q i - q (i - 1))

/-- `I(q,L)` (`eq:stiefelI`). -/
def Ist (r : ℕ) (q : ℕ → KM k) (L : KM k) : ℝ :=
  1 / 2 * (trace L + (∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • (q l - q (l - 1)))) - k + 2 * trace (L⁻¹ * q 0) -
    1 / zt r 1 * log (Cst r q L 1).det +
    (∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r q L l).det) +
    (1 / zt r r - 1) * log (Cst r q L (r + 1)).det)

/-- `G(q) = min_{L ≻ 0} I(q,L)`. -/
def Gst (r : ℕ) (q : ℕ → KM k) : ℝ := sInf (Ist r q '' {L | L.PosDef})

/-- `ψ^St(q) = tr q_r − G(q)`. -/
def psiSt (r : ℕ) (q : ℕ → KM k) : ℝ := trace (q r) - Gst r q

/-! ### Spectral linear algebra (used for `prop:stiefel_cvx` (b) and `lem:nuc_red`) -/

/-- Spectral decomposition of a real positive semi-definite matrix. -/
lemma spec_psd {Z : KM k} (hZ : Z.PosSemidef) :
    ∃ (U : KM k) (d : Fin k → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, 0 ≤ d i) ∧ Z = U * diagonal d * Uᵀ := by
  refine ⟨(hZ.1.eigenvectorUnitary : KM k), hZ.1.eigenvalues, ?_, ?_, hZ.eigenvalues_nonneg, ?_⟩
  · have := Unitary.coe_star_mul_self hZ.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := Unitary.coe_mul_star_self hZ.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := hZ.1.spectral_theorem
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this

lemma trace_tmul_self_nonneg {a b : ℕ} (D : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ trace (Dᵀ * D) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, transpose_apply]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

/-- `2 tr(AᵀB) ≤ tr(AᵀA) + tr(BᵀB)`. -/
lemma two_trace_le {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℝ) :
    2 * trace (Aᵀ * B) ≤ trace (Aᵀ * A) + trace (Bᵀ * B) := by
  have h := trace_tmul_self_nonneg (A - B)
  have e : trace ((A - B)ᵀ * (A - B)) = trace (Aᵀ * A) + trace (Bᵀ * B) - 2 * trace (Aᵀ * B) := by
    have : trace (Bᵀ * A) = trace (Aᵀ * B) := by
      rw [← trace_transpose (Aᵀ * B), transpose_mul, transpose_transpose]
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, this]; ring
  linarith

lemma msq_symm (A : KM k) : (msq A)ᵀ = msq A := msq_transpose A

lemma msq_isUnit {M : KM k} (hM : M.PosDef) : IsUnit (msq M).det := by
  have h := congrArg det (msq_mul_self hM.posSemidef)
  rw [det_mul] at h
  have : M.det ≠ 0 := hM.det_pos.ne'
  rw [isUnit_iff_ne_zero]
  intro h0; rw [h0, zero_mul] at h; exact this h.symm

/-- **Matrix AM–GM**: for `M ≻ 0` and `Z ⪰ 0`, `tr √Z ≤ ½ tr M⁻¹ + ½ tr(MZ)`. -/
lemma trace_msq_le {M Z : KM k} (hM : M.PosDef) (hZ : Z.PosSemidef) :
    trace (msq Z) ≤ 1 / 2 * trace M⁻¹ + 1 / 2 * trace (M * Z) := by
  set A := msq M
  set S := msq Z
  have hA : A * A = M := msq_mul_self hM.posSemidef
  have hS : S * S = Z := msq_mul_self hZ
  have hAu := msq_isUnit hM
  have hAi : A⁻¹ * A = 1 := nonsing_inv_mul A hAu
  have hAi' : A * A⁻¹ = 1 := mul_nonsing_inv A hAu
  have hMi : M⁻¹ = A⁻¹ * A⁻¹ := by rw [← hA, Matrix.mul_inv_rev]
  have hAT : Aᵀ = A := msq_symm M
  have hST : Sᵀ = S := msq_symm Z
  have hAiT : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAT]
  have h := two_trace_le (A⁻¹) (A * S)
  have e1 : trace ((A⁻¹)ᵀ * (A * S)) = trace S := by
    rw [hAiT, ← Matrix.mul_assoc, hAi, Matrix.one_mul]
  have e2 : trace ((A⁻¹)ᵀ * A⁻¹) = trace M⁻¹ := by rw [hAiT, hMi]
  have e3 : trace ((A * S)ᵀ * (A * S)) = trace (M * Z) := by
    rw [transpose_mul, hAT, hST, Matrix.mul_assoc, ← Matrix.mul_assoc A A S, hA, trace_mul_comm,
      Matrix.mul_assoc, hS]
  rw [e1, e2, e3] at h
  linarith

section Spec

variable {U : KM k} (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
include hU hU'

lemma conj_diag_mul (d e : Fin k → ℝ) :
    (U * diagonal d * Uᵀ) * (U * diagonal e * Uᵀ) = U * diagonal (d * e) * Uᵀ := by
  rw [show U * diagonal d * Uᵀ * (U * diagonal e * Uᵀ) = U * diagonal d * (Uᵀ * U) * diagonal e * Uᵀ by
    simp only [Matrix.mul_assoc], hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  rfl

lemma trace_conj_diag (d : Fin k → ℝ) : trace (U * diagonal d * Uᵀ) = ∑ i, d i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]

lemma conj_diag_psd {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i) : (U * diagonal d * Uᵀ).PosSemidef := by
  have := (PosSemidef.diagonal (show 0 ≤ d from hd)).mul_mul_conjTranspose_same U
  simpa [conjTranspose_eq_transpose_of_trivial] using this

lemma conj_diag_pd {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) : (U * diagonal d * Uᵀ).PosDef := by
  have hinj : Function.Injective U.vecMul := fun x y h => by
    have := congrArg (fun z => z ᵥ* Uᵀ) h
    simpa [vecMul_vecMul, hU'] using this
  have := (PosDef.diagonal hd).mul_mul_conjTranspose_same hinj
  simpa [conjTranspose_eq_transpose_of_trivial] using this

lemma msq_conj_diag {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i) :
    msq (U * diagonal d * Uᵀ) = U * diagonal (fun i => √(d i)) * Uᵀ := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [conj_diag_mul hU hU']
    have : ((fun i => √(d i)) * fun i => √(d i)) = d := funext fun i => Real.mul_self_sqrt (hd i)
    rw [this]
  · rw [Matrix.nonneg_iff_posSemidef]; exact conj_diag_psd hU hU' fun i => Real.sqrt_nonneg _

lemma inv_conj_diag {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) :
    (U * diagonal d * Uᵀ)⁻¹ = U * diagonal (fun i => (d i)⁻¹) * Uᵀ := by
  refine inv_eq_right_inv ?_
  rw [conj_diag_mul hU hU']
  have : d * (fun i => (d i)⁻¹) = fun _ => 1 := by funext i; simp [hd i]
  rw [this]
  show U * diagonal (fun _ => (1 : ℝ)) * Uᵀ = 1
  rw [diagonal_one, Matrix.mul_one, hU']

end Spec

/-! ### Tools for `prop:stiefel_cvx` (b): `log det` and the functional `I(q,L)` -/

lemma det_conj_diag {U : KM k} (hU : Uᵀ * U = 1) (d : Fin k → ℝ) :
    (U * diagonal d * Uᵀ).det = ∏ i, d i := by
  have h1 : U.det * U.det = 1 := by
    have := congrArg det hU
    rwa [det_mul, det_transpose, det_one] at this
  rw [det_mul, det_mul, det_transpose, det_diagonal]
  calc U.det * (∏ i, d i) * U.det = (U.det * U.det) * ∏ i, d i := by ring
    _ = _ := by rw [h1, one_mul]

/-- Simultaneous diagonalisation: for `A ≻ 0`, `B ⪰ 0` there are `d ≥ 0` with
`det(sA + tB) = det A · ∏(s + t dᵢ)` for all `s, t`, and `d > 0` if `B ≻ 0`. -/
lemma det_pencil {A B : KM k} (hA : A.PosDef) (hB : B.PosSemidef) :
    ∃ d : Fin k → ℝ, (∀ i, 0 ≤ d i) ∧ (B.PosDef → ∀ i, 0 < d i) ∧
      ∀ s t : ℝ, (s • A + t • B).det = A.det * ∏ i, (s + t * d i) := by
  set S := msq A
  have hS : S * S = A := msq_mul_self hA.posSemidef
  have hSu := msq_isUnit hA
  have hST : Sᵀ = S := msq_symm A
  have hSi : S⁻¹ * S = 1 := nonsing_inv_mul S hSu
  have hSi' : S * S⁻¹ = 1 := mul_nonsing_inv S hSu
  have hSiT : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hST]
  set M := S⁻¹ * B * S⁻¹
  have hMpsd : M.PosSemidef := by
    have := hB.conjTranspose_mul_mul_same (S⁻¹)
    simpa [conjTranspose_eq_transpose_of_trivial, hSiT] using this
  obtain ⟨U, d, hU, hU', hd, hMd⟩ := spec_psd hMpsd
  have hB' : B = S * M * S := by
    simp only [M]
    rw [show S * (S⁻¹ * B * S⁻¹) * S = (S * S⁻¹) * B * (S⁻¹ * S) by simp only [Matrix.mul_assoc], hSi', hSi,
      Matrix.one_mul, Matrix.mul_one]
  refine ⟨d, hd, fun hBpd i => ?_, fun s t => ?_⟩
  · have hMpd : M.PosDef := by
      have hinj : Function.Injective (S⁻¹).mulVec := fun x y h => by
        have := congrArg (fun z => S *ᵥ z) h
        simpa [mulVec_mulVec, hSi'] using this
      have := hBpd.conjTranspose_mul_mul_same hinj
      simpa [conjTranspose_eq_transpose_of_trivial, hSiT] using this
    have hD : diagonal d = Uᵀ * M * U := by
      rw [hMd, show Uᵀ * (U * diagonal d * Uᵀ) * U = (Uᵀ * U) * diagonal d * (Uᵀ * U) by
        simp only [Matrix.mul_assoc], hU, Matrix.one_mul, Matrix.mul_one]
    have hinjU : Function.Injective U.mulVec := fun x y h => by
      have := congrArg (fun z => Uᵀ *ᵥ z) h
      simpa [mulVec_mulVec, hU] using this
    have hc := hMpd.conjTranspose_mul_mul_same hinjU
    rw [conjTranspose_eq_transpose_of_trivial, ← hD] at hc
    have := hc.diag_pos (i := i)
    simpa using this
  · have e : s • A + t • B = S * (U * diagonal (fun i => s + t * d i) * Uᵀ) * S := by
      have h1 : U * diagonal (fun i => s + t * d i) * Uᵀ = s • (1 : KM k) + t • M := by
        have hdg : diagonal (fun i => s + t * d i) = s • (1 : KM k) + t • diagonal d := by
          ext i j
          by_cases h : i = j
          · subst h; simp
          · simp [diagonal, Matrix.one_apply, h]
        rw [hMd, hdg, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']
      rw [h1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS,
        Matrix.mul_smul, Matrix.smul_mul, hB', Matrix.mul_assoc S M S]
    rw [e, det_mul, det_mul, det_conj_diag hU]
    have : S.det * S.det = A.det := by rw [← det_mul, hS]
    calc S.det * (∏ i, (s + t * d i)) * S.det = (S.det * S.det) * ∏ i, (s + t * d i) := by ring
      _ = _ := by rw [this]

/-- `det` is monotone: `det L ≤ det(L + P)` for `L ≻ 0`, `P ⪰ 0`. -/
lemma det_le_det_add {L P : KM k} (hL : L.PosDef) (hP : P.PosSemidef) : L.det ≤ (L + P).det := by
  obtain ⟨d, hd, -, hdet⟩ := det_pencil hL hP
  have := hdet 1 1
  simp only [one_smul, one_mul] at this
  rw [this]
  have h1 : (1 : ℝ) ≤ ∏ i, (1 + d i) := by
    exact Finset.one_le_prod₀ fun i _ => by linarith [hd i]
  nlinarith [hL.det_pos]

/-- **Concavity of `log det`** on positive definite matrices. -/
lemma logdet_concave {A B : KM k} (hA : A.PosDef) (hB : B.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * log A.det + b * log B.det ≤ log (a • A + b • B).det := by
  obtain ⟨d, -, hdpos, hdet⟩ := det_pencil hA hB.posSemidef
  have hd := hdpos hB
  have hAd := hA.det_pos
  have hBdet : B.det = A.det * ∏ i, d i := by
    have := hdet 0 1; simpa using this
  have hprod : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hd i
  have hpos : ∀ i, 0 < a + b * d i := fun i => by
    rcases eq_or_lt_of_le hb with h | h
    · subst h; linarith
    · have := mul_pos h (hd i); linarith
  rw [hdet a b, hBdet, Real.log_mul hAd.ne' hprod.ne', Real.log_mul hAd.ne'
    (Finset.prod_pos fun i _ => hpos i).ne', Real.log_prod (fun i _ => (hd i).ne'),
    Real.log_prod (fun i _ => (hpos i).ne')]
  have key : ∀ i, b * log (d i) ≤ log (a + b * d i) := fun i => by
    have := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 one_pos)
      (show d i ∈ Set.Ioi 0 from hd i) ha hb hab
    simpa [smul_eq_mul, Real.log_one] using this
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [← Finset.mul_sum] at this
  have e : a * log A.det + b * log A.det = log A.det := by rw [← add_mul, hab, one_mul]
  nlinarith

section Stiefel

lemma ztp (l : ℕ) (hl : 1 ≤ l) : 0 < zt r l := by
  unfold zt dl; have : (1 : ℝ) ≤ l := by exact_mod_cast hl
  positivity

lemma ztm {l l' : ℕ} (h : l ≤ l') : zt r l ≤ zt r l' := by
  unfold zt dl; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma ztl {l : ℕ} (hl : l ≤ r) : zt r l ≤ 1 := by
  unfold zt dl
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  have : (l : ℝ) ≤ r := by exact_mod_cast hl
  linarith

lemma Cst_sub_psd {q : ℕ → KM k} (hq : MonoT r q) (L : KM k) {l : ℕ} (hl : l ≤ r + 1) :
    (Cst r q L l - L).PosSemidef := by
  unfold Cst
  rw [add_sub_cancel_left]
  refine posSemidef_sum _ fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
  have hz : 0 ≤ 2 * zt r i := by have := ztp (r := r) i h1; positivity
  have : (q i - q (i - 1)).PosSemidef := by
    have := hq.step (i - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  exact this.smul hz

lemma Cst_pd {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) {l : ℕ} (hl : l ≤ r + 1) :
    (Cst r q L l).PosDef := by
  have := hL.add_posSemidef (Cst_sub_psd hq L hl)
  rwa [add_sub_cancel] at this

lemma Cst_mix (q q' : ℕ → KM k) (L : KM k) (l : ℕ) {a b : ℝ} (hab : a + b = 1) :
    Cst r (a • q + b • q') L l = a • Cst r q L l + b • Cst r q' L l := by
  unfold Cst
  have hL : L = a • L + b • L := by rw [← add_smul, hab, one_smul]
  conv_lhs => rw [hL]
  simp only [smul_add, Finset.smul_sum, Pi.add_apply, Pi.smul_apply, smul_sub, smul_smul]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm a, mul_comm b]
  abel

lemma tele_sum (f : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) : ∑ l ∈ Icc 2 N, (f (l - 1) - f l) = f 1 - f N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · rw [show Icc 2 (N + 1) = insert (N + 1) (Icc 2 N) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), ih h]
      simp

lemma trace_mul_psd_nonneg {A B : KM k} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ trace (A * B) := by
  set S := msq B
  have hS : S * S = B := msq_mul_self hB
  have hST : Sᵀ = S := msq_symm B
  rw [← hS, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have := hA.conjTranspose_mul_mul_same S
  rw [conjTranspose_eq_transpose_of_trivial, hST] at this
  exact this.trace_nonneg

lemma trace_sub_logdet {L : KM k} (hL : L.PosDef) : (k : ℝ) ≤ trace L - log L.det := by
  obtain ⟨U, d, hU, hU', hd, hLd⟩ := spec_psd hL.posSemidef
  have hdet : L.det = ∏ i, d i := by rw [hLd, det_conj_diag hU]
  have hdpos : ∀ i, 0 < d i := fun i => by
    rcases (hd i).lt_or_eq with h | h
    · exact h
    · have : L.det = 0 := by rw [hdet]; exact Finset.prod_eq_zero (Finset.mem_univ i) h.symm
      exact absurd this hL.det_pos.ne'
  rw [hdet, Real.log_prod (fun i _ => (hdpos i).ne'), hLd, trace_conj_diag hU hU', ← Finset.sum_sub_distrib]
  calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith [Real.log_le_sub_one_of_pos (hdpos i)]

/-- `I(q, ·)` is bounded below on `𝕊_k^{++}`. -/
lemma Ist_ge (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) :
    1 / 2 * (∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • (q l - q (l - 1)))) ≤ Ist r q L := by
  have hC1 : Cst r q L 1 = L := by simp [Cst]
  have hlog : ∀ l, l ≤ r + 1 → log L.det ≤ log (Cst r q L l).det := fun l hl => by
    have := det_le_det_add hL (Cst_sub_psd hq L hl)
    rw [add_sub_cancel] at this
    exact Real.log_le_log hL.det_pos this
  have hc : ∀ l ∈ Icc 2 r, 0 ≤ 1 / zt r (l - 1) - 1 / zt r l := fun l hl => by
    obtain ⟨h1, -⟩ := Finset.mem_Icc.1 hl
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (ztp (l - 1) (by omega)) (ztm (by omega))
  have hcr : 0 ≤ 1 / zt r r - 1 := by
    rw [sub_nonneg, le_div_iff₀ (ztp r hr), one_mul]; exact ztl le_rfl
  have hT1 : (∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l)) * log L.det ≤
      ∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r q L l).det := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l hl =>
      mul_le_mul_of_nonneg_left (hlog l (by have := (Finset.mem_Icc.1 hl).2; omega)) (hc l hl)
  have hT2 := mul_le_mul_of_nonneg_left (hlog (r + 1) le_rfl) hcr
  have htel := tele_sum (fun l => 1 / zt r l) hr
  have htr := trace_sub_logdet hL
  have hq0 : 0 ≤ trace (L⁻¹ * q 0) := trace_mul_psd_nonneg hL.inv.posSemidef hq.zero
  unfold Ist
  rw [hC1]
  rw [htel] at hT1
  nlinarith

/-- `I(·, L)` is concave on monotone tuples. -/
lemma Ist_concave (hr : 1 ≤ r) {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {L : KM k} (hL : L.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Ist r q L + b * Ist r q' L ≤ Ist r (a • q + b • q') L := by
  have hlog : ∀ l, l ≤ r + 1 → a * log (Cst r q L l).det + b * log (Cst r q' L l).det ≤
      log (Cst r (a • q + b • q') L l).det := fun l hl => by
    rw [Cst_mix q q' L l hab]
    exact logdet_concave (Cst_pd hq hL hl) (Cst_pd hq' hL hl) ha hb hab
  have hc : ∀ l ∈ Icc 2 r, 0 ≤ 1 / zt r (l - 1) - 1 / zt r l := fun l hl => by
    obtain ⟨h1, -⟩ := Finset.mem_Icc.1 hl
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (ztp (l - 1) (by omega)) (ztm (by omega))
  have hcr : 0 ≤ 1 / zt r r - 1 := by
    rw [sub_nonneg, le_div_iff₀ (ztp r hr), one_mul]; exact ztl le_rfl
  have hT1 : a * (∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r q L l).det) +
      b * (∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r q' L l).det) ≤
      ∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r (a • q + b • q') L l).det := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    have := mul_le_mul_of_nonneg_left (hlog l (by have := (Finset.mem_Icc.1 hl).2; omega)) (hc l hl)
    nlinarith
  have hT2 := mul_le_mul_of_nonneg_left (hlog (r + 1) le_rfl) hcr
  have hC1 : ∀ q : ℕ → KM k, Cst r q L 1 = L := fun q => by simp [Cst]
  have hlin1 : ∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • ((a • q + b • q') l - (a • q + b • q') (l - 1))) =
      a * ∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • (q l - q (l - 1))) +
        b * ∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • (q' l - q' (l - 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, trace_smul, trace_sub, trace_add, smul_eq_mul]
    ring
  have hlin2 : trace (L⁻¹ * (a • q + b • q') 0) = a * trace (L⁻¹ * q 0) + b * trace (L⁻¹ * q' 0) := by
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
  unfold Ist
  rw [hC1, hC1, hC1, hlin1, hlin2]
  have e : ∀ x : ℝ, x = a * x + b * x := fun x => by rw [← add_mul, hab, one_mul]
  nlinarith [e (trace L), e (k : ℝ), e (1 / zt r 1 * log L.det)]

lemma Ist_ge2 (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) :
    1 / 2 * (trace L - log L.det - k) + 1 / 2 * (∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • (q l - q (l - 1)))) ≤
      Ist r q L := by
  have hC1 : Cst r q L 1 = L := by simp [Cst]
  have hlog : ∀ l, l ≤ r + 1 → log L.det ≤ log (Cst r q L l).det := fun l hl => by
    have := det_le_det_add hL (Cst_sub_psd hq L hl)
    rw [add_sub_cancel] at this
    exact Real.log_le_log hL.det_pos this
  have hc : ∀ l ∈ Icc 2 r, 0 ≤ 1 / zt r (l - 1) - 1 / zt r l := fun l hl => by
    obtain ⟨h1, -⟩ := Finset.mem_Icc.1 hl
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (ztp (l - 1) (by omega)) (ztm (by omega))
  have hcr : 0 ≤ 1 / zt r r - 1 := by
    rw [sub_nonneg, le_div_iff₀ (ztp r hr), one_mul]; exact ztl le_rfl
  have hT1 : (∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l)) * log L.det ≤
      ∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r q L l).det := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l hl =>
      mul_le_mul_of_nonneg_left (hlog l (by have := (Finset.mem_Icc.1 hl).2; omega)) (hc l hl)
  have hT2 := mul_le_mul_of_nonneg_left (hlog (r + 1) le_rfl) hcr
  have htel := tele_sum (fun l => 1 / zt r l) hr
  have hq0 : 0 ≤ trace (L⁻¹ * q 0) := trace_mul_psd_nonneg hL.inv.posSemidef hq.zero
  unfold Ist
  rw [hC1]
  rw [htel] at hT1
  nlinarith

lemma log_le_half {x : ℝ} (hx : 0 < x) : log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' two_ne_zero] at h1
  have := Real.log_two_lt_d9
  linarith

lemma trace_le_of_logdet {L : KM k} (hL : L.PosDef) : trace L ≤ 2 * (trace L - log L.det) := by
  obtain ⟨U, d, hU, hU', hd, hLd⟩ := spec_psd hL.posSemidef
  have hdet : L.det = ∏ i, d i := by rw [hLd, det_conj_diag hU]
  have hdpos : ∀ i, 0 < d i := fun i => by
    rcases (hd i).lt_or_eq with h | h
    · exact h
    · have : L.det = 0 := by rw [hdet]; exact Finset.prod_eq_zero (Finset.mem_univ i) h.symm
      exact absurd this hL.det_pos.ne'
  rw [hdet, Real.log_prod (fun i _ => (hdpos i).ne'), hLd, trace_conj_diag hU hU', ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by linarith [log_le_half (hdpos i)]

lemma psd_entry_le {L : KM k} (hL : L.PosSemidef) (i j : Fin k) : |L i j| ≤ 2 * trace L := by
  have hdi : ∀ i, L i i ≤ trace L := fun i => by
    unfold trace
    exact Finset.single_le_sum (f := fun i => L i i) (fun j _ => hL.diag_nonneg) (mem_univ i)
  have htr := hL.trace_nonneg
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg hL.diag_nonneg]; linarith [hdi i]
  have hs : L j i = L i j := by simpa using hL.1.apply i j
  have key : ∀ c : ℝ, 0 ≤ L i i + L j j + 2 * c * L i j - (1 - c ^ 2) * L j j := fun c => by
    have := hL.dotProduct_mulVec_nonneg (Pi.single i 1 + c • Pi.single j 1)
    simp only [star_trivial] at this
    simp [dotProduct, mulVec, Pi.single_apply, Finset.sum_add_distrib, mul_add, add_mul, Finset.mul_sum,
      hij, Ne.symm hij, hs] at this
    nlinarith [this]
  have k1 := key 1
  have k2 := key (-1)
  rw [abs_le]; constructor <;> nlinarith [hdi i, hdi j]


lemma Ist_continuousAt {q : ℕ → KM k} (hq : MonoT r q) {L : KM k} (hL : L.PosDef) :
    ContinuousAt (Ist r q) L := by
  have hC : ∀ l, Continuous fun M : KM k => Cst r q M l := fun l => by unfold Cst; fun_prop
  have hlog : ∀ l, l ≤ r + 1 → ContinuousAt (fun M : KM k => log (Cst r q M l).det) L := fun l hl =>
    ((hC l).matrix_det.continuousAt).log (Cst_pd hq hL hl).det_pos.ne'
  have hinv : ContinuousAt (fun M : KM k => M⁻¹) L := by
    refine continuousAt_matrix_inv L ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hL.det_pos.ne'
  have htr0 : ContinuousAt (fun M : KM k => trace (M⁻¹ * q 0)) L :=
    (continuous_id.matrix_trace).continuousAt.comp (hinv.mul continuousAt_const)
  have hsum : ContinuousAt (fun M : KM k =>
      ∑ l ∈ Icc 2 r, (1 / zt r (l - 1) - 1 / zt r l) * log (Cst r q M l).det) L := by
    exact tendsto_finsetSum _ fun l hl => (hlog l (by have := (Finset.mem_Icc.1 hl).2; omega)).const_mul _
  unfold Ist
  refine ContinuousAt.mul continuousAt_const ?_
  refine ((((((continuous_id.matrix_trace.continuousAt.add continuousAt_const).sub continuousAt_const).add
    (htr0.const_mul _)).sub ((hlog 1 (by omega)).const_mul _)).add hsum).add
    ((hlog (r + 1) le_rfl).const_mul _))

set_option maxHeartbeats 1000000 in
/-- The minimum in `G(q) = inf_{L ≻ 0} I(q,L)` is attained (`prop:stiefel_cvx` (a), first part). -/
lemma stiefel_attain (hr : 1 ≤ r) {q : ℕ → KM k} (hq : MonoT r q) :
    ∃ L : KM k, L.PosDef ∧ Ist r q L = Gst r q := by
  classical
  set S := Ist r q '' {L : KM k | L.PosDef}
  have hne : S.Nonempty := ⟨_, 1, PosDef.one, rfl⟩
  have hbdd : BddBelow S := ⟨_, by rintro _ ⟨L, hL, rfl⟩; exact Ist_ge hr hq hL⟩
  set G := Gst r q
  set c0 := 1 / 2 * (∑ l ∈ Icc 1 r, zt r l * trace ((2 : ℝ) • (q l - q (l - 1))))
  have hseq : ∀ j : ℕ, ∃ L : KM k, L.PosDef ∧ Ist r q L < G + 1 / (j + 1) := fun j => by
    have hlt : sInf S < G + 1 / (j + 1) := by
      show G < G + 1 / (j + 1); have : (0 : ℝ) < 1 / (j + 1) := by positivity
      linarith
    obtain ⟨_, ⟨L, hL, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨L, hL, h⟩
  choose Ls hLs hLv using hseq
  have hGle : ∀ L : KM k, L.PosDef → G ≤ Ist r q L := fun L hL => csInf_le hbdd ⟨L, hL, rfl⟩
  set c := 2 * (G + 1 - c0) + k
  have htl : ∀ j, trace (Ls j) - log (Ls j).det ≤ c := fun j => by
    have h1 := Ist_ge2 hr hq (hLs j)
    have h2 := hLv j
    have h3 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
    simp only [c, c0] at h1 ⊢
    linarith
  have htr : ∀ j, trace (Ls j) ≤ 2 * c := fun j => (trace_le_of_logdet (hLs j)).trans (by linarith [htl j])
  have hdet : ∀ j, exp (-c) ≤ (Ls j).det := fun j => by
    have h0 := (hLs j).posSemidef.trace_nonneg
    rw [← Real.exp_log (hLs j).det_pos]
    exact Real.exp_le_exp.2 (by linarith [htl j])
  set B := 4 * c
  have hbox : ∀ j, Ls j ∈ (Set.univ.pi fun _ : Fin k => Set.univ.pi fun _ : Fin k => Set.Icc (-B) B :
      Set (Fin k → Fin k → ℝ)) := fun j => by
    intro a _ b _
    have := psd_entry_le (hLs j).posSemidef a b
    have := htr j
    exact abs_le.1 (by simp only [B]; linarith)
  obtain ⟨L₀, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hbox
  set M₀ : KM k := Matrix.of L₀
  have hlim' : Tendsto (fun j => Ls (φ j)) atTop (𝓝 M₀) := hlim
  have hpsd : M₀.PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hlim' (Eventually.of_forall fun j => (hLs (φ j)).posSemidef)
  have hdet0 : exp (-c) ≤ M₀.det :=
    ge_of_tendsto ((continuous_id.matrix_det.tendsto M₀).comp hlim')
      (Eventually.of_forall fun j => hdet (φ j))
  have hpd : M₀.PosDef := hpsd.posDef_iff_det_ne_zero.2 ((exp_pos _).trans_le hdet0).ne'
  have h1 : Tendsto (fun j => Ist r q (Ls (φ j))) atTop (𝓝 (Ist r q M₀)) :=
    (Ist_continuousAt hq hpd).tendsto.comp hlim'
  have h2 : Tendsto (fun j => Ist r q (Ls (φ j))) atTop (𝓝 G) := by
    have hu : Tendsto (fun j : ℕ => G + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 G) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add G
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun j => hGle _ (hLs (φ j))) (fun j => (hLv (φ j)).le)
  exact ⟨M₀, hpd, tendsto_nhds_unique h1 h2⟩


end Stiefel

-- `prop_stiefel_cvx_a` (`prop:stiefel_cvx` (a)) is proved in `StiefelConv.lean`; the attainment is `stiefel_attain`.

/-- **`prop:stiefel_cvx` (b)**: `ψ^St(q) = tr q_r − G(q)` is convex on monotone tuples. -/
theorem prop_stiefel_cvx_b (hr : 1 ≤ r) : ConvexOn ℝ {q : ℕ → KM k | MonoT r q} (psiSt r) := by
  have hbdd : ∀ q : ℕ → KM k, MonoT r q → BddBelow (Ist r q '' {L | L.PosDef}) := fun q hq =>
    ⟨_, by rintro _ ⟨L, hL, rfl⟩; exact Ist_ge hr hq hL⟩
  refine ⟨fun q hq q' hq' a b ha hb hab => ?_, fun q hq q' hq' a b ha hb hab => ?_⟩
  · replace hq : MonoT r q := hq
    replace hq' : MonoT r q' := hq'
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply]
      exact (hq.zero.smul ha).add (hq'.zero.smul hb)
    · have e : (a • q + b • q') (l + 1) - (a • q + b • q') l =
          a • (q (l + 1) - q l) + b • (q' (l + 1) - q' l) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel
      rw [e]
      exact ((hq.step l hl).smul ha).add ((hq'.step l hl).smul hb)
  · replace hq : MonoT r q := hq
    replace hq' : MonoT r q' := hq'
    have hG : a * Gst r q + b * Gst r q' ≤ Gst r (a • q + b • q') := by
      refine le_csInf ⟨_, 1, PosDef.one, rfl⟩ ?_
      rintro _ ⟨L, hL, rfl⟩
      have h1 : Gst r q ≤ Ist r q L := csInf_le (hbdd q hq) ⟨L, hL, rfl⟩
      have h2 : Gst r q' ≤ Ist r q' L := csInf_le (hbdd q' hq') ⟨L, hL, rfl⟩
      have := Ist_concave hr hq hq' hL ha hb hab
      nlinarith
    simp only [psiSt, Pi.add_apply, Pi.smul_apply, trace_add, trace_smul, smul_eq_mul]
    nlinarith


/-- The landscapes of `thm:highT`: `Φ` convex and `C²`, with `eq:H1_k`, `D²Φ ⪯ K`, `K ≥ 0`. -/
structure HighPhi (QL : KM k) (K : ℝ) (Φ : Mat n k → ℝ) : Prop where
  hK : 0 ≤ K
  conv : ConvexOn ℝ Set.univ Φ
  smooth : ContDiff ℝ 2 Φ
  hess : HessLe K Φ
  grad : ∀ Y, ((n : ℝ) • QL - (gradM Φ Y)ᵀ * gradM Φ Y).PosSemidef

/-- `limsup |𝔽_n(λ) − 𝒮_{n,r}(λ)| ≤ C λ tr Q_L tr Q_R (r+1)^{−1/6}`, the conclusion of `thm:highT`. -/
def HighTConcl (C : ℝ) (r : ℕ) (QL QR : KM k) (lam : ℝ) {n p : ℕ → ℕ} (π₀ : ∀ j, Measure (Mat (p j) k))
    (Φ : ∀ j, Mat (n j) k → ℝ) : Prop :=
  LimsupLe (fun j => |(Sys.mk lam (π₀ j) fun _ => Φ j).FF - (Sys.mk lam (π₀ j) fun _ => Φ j).Snr r QL QR|)
    (C * lam * trace QL * trace QR * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ))

-- `thm_highT_a` (`thm:highT` (a)) is proved in `HighTA.lean`, from `thm_conc_k`.

-- `thm_highT_b` (`thm:highT` (b)) is proved in `StiefelConv.lean`, from `thm_conc_k` and `prop_stiefel_cvx_a`, via `HighTB.lean`.

/-! ### Product sets: types -/

section Types

variable {m : ℕ}

/-- The point of `Λ^p` with rows `V (c i)`. -/
def rowsV (V : Fin m → Fin k → ℝ) (c : Fin p → Fin m) : Mat p k := Matrix.of fun i => V (c i)

/-- The type (empirical distribution of the rows) of an assignment. -/
def typ (c : Fin p → Fin m) (x : Fin m) : ℝ := ((univ.filter fun i => c i = x).card : ℝ) / p

/-- `ν ∈ 𝒫_p(Λ)`: `ν` is the type of some point of `Λ^p`. -/
def IsType (p : ℕ) (ν : Fin m → ℝ) : Prop := ∃ c : Fin p → Fin m, typ c = ν

/-- `Q_ν = Σ_x ν_x x xᵀ`. -/
def Qty (V : Fin m → Fin k → ℝ) (ν : Fin m → ℝ) : KM k := ∑ x, ν x • vecMulVec (V x) (V x)

open Classical in
/-- The measure `μ^{⊗p}` restricted to the type class `T_{p,ν}`. -/
def typeM (p : ℕ) (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) : Measure (Mat p k) :=
  ∑ c : Fin p → Fin m, if typ c = ν then ENNReal.ofReal (∏ i, μ (c i)) • Measure.dirac (rowsV V c) else 0

/-- The measure `μ^{⊗p}` on `Λ^p`. -/
def prodM (p : ℕ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) : Measure (Mat p k) :=
  ∑ c : Fin p → Fin m, ENNReal.ofReal (∏ i, μ (c i)) • Measure.dirac (rowsV V c)

/-- The separable landscape `Φ(Y) = Σ_i u(Y_i)`. -/
def sepPhi (n : ℕ) (u : (Fin k → ℝ) → ℝ) (Y : Mat n k) : ℝ := ∑ i, u (Y i)

/-- `F_{n,ν}(λ)` (`eq:Fnu`). -/
def Fnu (n p : ℕ) (lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (u : (Fin k → ℝ) → ℝ) (ν : Fin m → ℝ) : ℝ :=
  (Sys.mk lam (typeM p V μ ν) fun _ => sepPhi n u).FF

/-- `F_n^μ(λ)` (`eq:Fnu`). -/
def Fmu (n p : ℕ) (lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (u : (Fin k → ℝ) → ℝ) : ℝ :=
  (Sys.mk lam (prodM p V μ) fun _ => sepPhi n u).FF

/-- `Λ = {V x}` finite and non-empty, `μ` a probability on it with full support. -/
structure FinSet (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) : Prop where
  ne : 0 < m
  inj : Function.Injective V
  pos : ∀ x, 0 < μ x
  sum : ∑ x, μ x = 1

/-- `u(y) = ½ yᵀHy`. -/
def quadU (H : KM k) (y : Fin k → ℝ) : ℝ := 1 / 2 * (y ⬝ᵥ (H *ᵥ y))

/-- The gradient of a row loss, as a vector. -/
def gradU (u : (Fin k → ℝ) → ℝ) (y : Fin k → ℝ) : Fin k → ℝ := fun a => fderiv ℝ u y (Pi.single a 1)

/-! `lem:typemod` is `lem_typemod` in `GaussianComparison/Cascade/TypeMod.lean`. -/

/-- `φ` is the limit of `F_{n,ν}(λ)`, uniformly over types, along every sequence with `n/p → α`. -/
def TypeLim (α lam : ℝ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (u : (Fin k → ℝ) → ℝ) (φ : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ ε > 0, ∀ᶠ j in atTop, ∀ ν, IsType (p j) ν →
    |Fnu (n j) (p j) lam V μ u ν - φ ν| ≤ ε

/-- The losses of `thm:matrix_hj_slice`: `u` convex and `C²`, `∇u∇uᵀ ⪯ Q_L`, `D²u ⪯ K I`. -/
structure HJLoss (QL : KM k) (K : ℝ) (u : (Fin k → ℝ) → ℝ) : Prop where
  hK : 0 ≤ K
  conv : ConvexOn ℝ Set.univ u
  smooth : ContDiff ℝ 2 u
  grad : ∀ y, (QL - vecMulVec (gradU u y) (gradU u y)).PosSemidef
  hess : ConvexOn ℝ Set.univ fun y => K / 2 * (y ⬝ᵥ y) - u y

-- `thm_matrix_hj_slice_a` (`thm:matrix_hj_slice` (a)) is proved in `HJSliceAMain.lean`, from `thm_conc_k`
-- (with `HJSliceA.lean`, `HJRound.lean`).

-- `thm_matrix_hj_slice_b` (`thm:matrix_hj_slice` (b)) is proved in `HJSliceB.lean`, from `thm_conc_k`.

end Types

end GaussianComparison.Cascade
