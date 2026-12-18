/-
Paper III, `sec:hier`: a hierarchical identity with `X` shared (`thm:hierid`, `cor:hierub`, `lem:hiercode`,
`thm:hiersupinf`, `prop:hiercoupled`, `cor:hiersign`, `prop:hierend`, `cor:hierend`, `prop:hierad`, `cor:hierad`,
`prop:rootcond`).

**Status: partial.** Proved: `prop_hierend`, `cor_hierend`; `thm_hierid` and `cor_hierub` are stated and proved in
`HierId.lean` (machinery in `HierRec.lean`, `HierAlg.lean`). Remaining stubs:
`lem_hiercode`, `thm_hiersupinf`, `prop_hiercoupled`, `cor_hiersign`, `prop_hierad`, `cor_hierad`, `prop_rootcond`.

Formulation.
* `k = 1`, `Q_R = 1`. The tree `ℕ^r` enters through one *path* of independent Gaussian variables per depth
  `l = 0, …, r` (`HPath`): at depth `l`, `g⁽ˡ⁾ ∈ ℝ^p`, `h⁽ˡ⁾ ∈ ℝ^n` and a scalar `ξ⁽ˡ⁾` for `z_α`. A leaf field is
  built from *variance profiles* `a, b, c : ℕ → ℝ` (non-decreasing in the depth): `g_α = Σ_l √(a_l − a_{l−1}) g⁽ˡ⁾`,
  and likewise `h_α` with `b`, `z_α` with `n c` (`a_{−1} = 0`). `thm:hierid` uses `a = (1−t)A`, `b = (1−t)B`,
  `c = tAB`; `prop:hierad` uses the adaptive profiles.
* *Ruelle cascades.* The Ruelle-cascade averages are written through their recursive representation
  (Bolthausen–Sznitman; Panchenko's book, Thm 2.9): the free energy is the recursion
  `Y_r = leaf`, `Y_{l−1} = −κ_l⁻¹ log E_l e^{−κ_lY_l}` (`Trec`), and the two-replica average of a function of the
  depth `j = α¹ ∧ α²` of the last common ancestor and of two configurations is
  `Σ_j (ζ_{j+1} − ζ_j) E[W_1⋯W_r · W'_{j+1}⋯W'_r · ⟨F_j⟩]`, with `W_l = e^{−κ_lY_l}/e^{−κ_lY_{l−1}}`, `ζ_l = κ_l/λ`
  (`ζ₀ = 0`, `ζ_{r+1} = 1`), and the second replica's path equal to the first up to depth `j` and independent after
  (`cascPair`). The identification of these expressions with Ruelle cascades is classical and is not formalised.
* The leaf measure is the nested measure with inner temperature `β` and outer weights `Z_R^{−λ/β}`, that is
  Paper II's `wt β (λ/β)`, and the leaf free energy is `Fnest β (λ/β)`.
* *Index sets.* `𝒫^sh_r` is defined for a set `S_L` (possibly infinite, e.g. the sphere) and a finite outer index
  `Fin M` with codewords `Rf` and a landscape `f(L, i)` that may depend on the codeword's index (this covers the coupled
  code). Random codes are integrated over.
* *Parameters.* `τ² > 0` in the infima over `(A₀, τ²)` (the paper takes `τ² ≥ 0`; at `τ² = 0` the formula of
  `lem:hiercode` is a limit).
-/
import FrozenCGMT.Limit.Transport

open Finset Real MeasureTheory Matrix Filter Topology
open FrozenCGMT.Static

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace FrozenCGMT.Limit

/-! ### Paths in the tree -/

/-- The Gaussian variables attached to one vertex: `g ∈ ℝ^p`, `h ∈ ℝ^n`, `ξ ∈ ℝ`. -/
abbrev DNoise (n p : ℕ) := (Fin p × Fin 1) ⊕ ((Fin n × Fin 1) ⊕ Unit)

/-- A root-to-leaf path: the variables at depths `0, …, r`. -/
abbrev HPath (n p r : ℕ) := Fin (r + 1) → (DNoise n p → ℝ)

/-- The law of one vertex's variables. -/
abbrev dGauss (n p : ℕ) : Measure (DNoise n p → ℝ) := gaussV (E := DNoise n p) 1

/-- The law of a path. -/
def pathGauss (n p r : ℕ) : Measure (HPath n p r) := Measure.pi fun _ => dGauss n p

/-- `a_{l−1}` with `a_{−1} = 0`. -/
def prevV (a : ℕ → ℝ) (l : ℕ) : ℝ := if l = 0 then 0 else a (l - 1)

variable {n p r : ℕ}

/-- `g_α = Σ_l √(a_l − a_{l−1}) g⁽ˡ⁾`. -/
def gPath (a : ℕ → ℝ) (ξ : HPath n p r) : Mat p 1 :=
  ∑ l : Fin (r + 1), √(a l - prevV a l) • Xof fun e => ξ l (Sum.inl e)

/-- `h_α = Σ_l √(b_l − b_{l−1}) h⁽ˡ⁾`. -/
def hPath (b : ℕ → ℝ) (ξ : HPath n p r) : Mat n 1 :=
  ∑ l : Fin (r + 1), √(b l - prevV b l) • Xof fun e => ξ l (Sum.inr (Sum.inl e))

/-- `z_α = Σ_l √(n(c_l − c_{l−1})) ξ⁽ˡ⁾`, so that `E z_α z_{α'} = n c(α ∧ α')`. -/
def zPath (c : ℕ → ℝ) (ξ : HPath n p r) : ℝ :=
  ∑ l : Fin (r + 1), √((n : ℝ) * (c l - prevV c l)) * ξ l (Sum.inr (Sum.inr ()))

/-- The recursion `T_r = leaf`, `T_{l−1} = −κ_l⁻¹ log E_l e^{−κ_lT_l}`: `Trec κ leaf m` is `T_{r−m}` (`m ≤ r`). -/
def Trec (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) : ℕ → HPath n p r → ℝ
  | 0 => leaf
  | m + 1 => fun ξ =>
    -(κ (r - m))⁻¹ * log (∫ ζ, exp (-κ (r - m) * Trec κ leaf m
      (Function.update ξ ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ ζ)) ∂dGauss n p)

/-- The leaf auxiliary value `V₀(α) = min_i max_{L ∈ S_L} [√α g_α·R_i + h_α·L + f(L,i)]`. -/
def leafV0 {M : ℕ} (SL : Set (Mat n 1)) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ) (A B : ℕ → ℝ)
    (ξ : HPath n p r) : ℝ :=
  mmSet SL Set.univ fun L i => √((n : ℝ) / p) * frob (gPath A ξ) (Rf i) + frob (hPath B ξ) L + f L i

/-- `E T₀` for the paths `A`, `B` (the first term of `𝒫^sh_r`). -/
def PshT0 {M : ℕ} (r : ℕ) (SL : Set (Mat n 1)) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ)
    (A B κ : ℕ → ℝ) : ℝ :=
  ∫ ξ, Trec κ (leafV0 SL Rf f A B) r ξ ∂pathGauss n p r

/-- **The shared-`X` functional** `𝒫^sh_r(A,B,κ) = E T₀ + (n/2) Σ_{l=1}^r κ_l(A_lB_l − A_{l−1}B_{l−1})`. -/
def Psh {M : ℕ} (r : ℕ) (SL : Set (Mat n 1)) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ)
    (A B κ : ℕ → ℝ) : ℝ :=
  PshT0 r SL Rf f A B κ + (n : ℝ) / 2 * ∑ l ∈ Icc 1 r, κ l * (A l * B l - A (l - 1) * B (l - 1))

/-- The admissible cascade parameters: `0 ≤ A₀ ≤ ⋯ ≤ A_r`, `0 ≤ B₀ ≤ ⋯ ≤ B_r = 1`, `0 < κ₁ < ⋯ < κ_r`, `r ≥ 1`. -/
structure CascParams (r : ℕ) (A B κ : ℕ → ℝ) : Prop where
  hr : 1 ≤ r
  A0 : 0 ≤ A 0
  Amono : ∀ l < r, A l ≤ A (l + 1)
  B0 : 0 ≤ B 0
  Bmono : ∀ l < r, B l ≤ B (l + 1)
  Br : B r = 1
  κ1 : 0 < κ 1
  κmono : ∀ l, 1 ≤ l → l < r → κ l < κ (l + 1)

/-! ### Cascade averages -/

/-- `ζ_l = κ_l/λ` for `1 ≤ l ≤ r`, `ζ₀ = 0`, `ζ_{r+1} = 1`. -/
def zetaC (r : ℕ) (κ : ℕ → ℝ) (lam : ℝ) (l : ℕ) : ℝ := if l = 0 then 0 else if l ≤ r then κ l / lam else 1

/-- `W_l = e^{−κ_lY_l}/e^{−κ_lY_{l−1}}`, with `Y_l = Trec (r − l)`. -/
def Wl (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ) (l : ℕ) (ξ : HPath n p r) : ℝ :=
  exp (-κ l * Trec κ leaf (r - l) ξ) / exp (-κ l * Trec κ leaf (r - l + 1) ξ)

/-- The path of the second replica: equal to `ξ` up to depth `j`, then `ξ'`. -/
def splice (ξ ξ' : HPath n p r) (j : ℕ) : HPath n p r := fun l => if (l : ℕ) ≤ j then ξ l else ξ' l

/-- The `j`-th term of a two-replica cascade average: replicas whose blocks split at depth `j`
(`j = r`: the same leaf), without the weight `ζ_{j+1} − ζ_j`. `μ ξ` is the leaf measure on `I_L × I_R`. -/
def cascTerm {IL IR : Type*} [Fintype IL] [Fintype IR] (κ : ℕ → ℝ) (leaf : HPath n p r → ℝ)
    (μ : HPath n p r → IL × IR → ℝ) (j : ℕ) (F : IL × IR → IL × IR → ℝ) : ℝ :=
  ∫ ξ, ∫ ξ', (∏ l ∈ Icc 1 r, Wl κ leaf l ξ) * (∏ l ∈ Ioc j r, Wl κ leaf l (splice ξ ξ' j)) *
    ∑ x, ∑ y, μ ξ x * μ (splice ξ ξ' j) y * F x y ∂pathGauss n p r ∂pathGauss n p r

/-- The two-replica cascade average `E⟨F(α¹ ∧ α², x¹, x²)⟩ = Σ_j (ζ_{j+1} − ζ_j) cascTerm_j`. -/
def cascPair {IL IR : Type*} [Fintype IL] [Fintype IR] (κ : ℕ → ℝ) (lam : ℝ) (leaf : HPath n p r → ℝ)
    (μ : HPath n p r → IL × IR → ℝ) (F : ℕ → IL × IR → IL × IR → ℝ) : ℝ :=
  ∑ j ∈ range (r + 1), (zetaC r κ lam (j + 1) - zetaC r κ lam j) * cascTerm κ leaf μ j (F j)

section Interp

variable {IL : Type*} [Fintype IL] [DecidableEq IL] [Nonempty IL] {M : ℕ} [NeZero M]

/-- The interpolating field at a leaf, for profiles `(a,b,c)` and `X`-weight `√t`:
`U(L,R) = √t(L·XR) + z_α + √α g_α·R + h_α·L + f(L,R)` (`z_α`, `g_α`, `h_α` with variances `nc`, `a`, `b`). -/
def Ufield (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ) (t : ℝ) (a b c : ℕ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (ξ : HPath n p r) : IL × Fin M → ℝ := fun x =>
  √t * frob (Lf x.1) (X * Rf x.2) + zPath c ξ + √((n : ℝ) / p) * frob (gPath a ξ) (Rf x.2) +
    frob (hPath b ξ) (Lf x.1) + f (Lf x.1) x.2

/-- The bracket `(Γ_L − A_j)(Γ_R − B_j)` of `thm:hierid`. -/
def hierBracket (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (A B : ℕ → ℝ) (j : ℕ) (x y : IL × Fin M) : ℝ :=
  (frob (Lf x.1) (Lf y.1) / n - A j) * (frob (Rf x.2) (Rf y.2) / p - B j)

/-- `E_X E⟨F⟩_t` for the cascade at time `t` with profiles `prof t = (a, b, c)`. -/
def hierPair (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ) (κ : ℕ → ℝ) (β lam : ℝ)
    (prof : ℝ → (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) (t : ℝ) (F : ℕ → IL × Fin M → IL × Fin M → ℝ) : ℝ :=
  ∫ X, cascPair (r := r) κ lam
    (fun ξ => Fnest β (lam / β) (Ufield Lf Rf f t (prof t).1 (prof t).2.1 (prof t).2.2 X ξ))
    (fun ξ => wt β (lam / β) (Ufield Lf Rf f t (prof t).1 (prof t).2.1 (prof t).2.2 X ξ)) F ∂Xlaw n p

/-- The profiles of `thm:hierid`: `a = (1−t)A`, `b = (1−t)B`, `c = tAB`. -/
def linProf (A B : ℕ → ℝ) (t : ℝ) : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun l => (1 - t) * A l, fun l => (1 - t) * B l, fun l => t * A l * B l)

/-- `E V₁` for finite `I_L` (`Lf`) and the code `Rf`. -/
def EV1h (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (f : Mat n 1 → Fin M → ℝ) : ℝ :=
  ∫ X, Vmm (fun x : IL × Fin M => frob (Lf x.1) (X * Rf x.2) + f (Lf x.1) x.2) ∂Xlaw n p

/-- The finite setting of `thm:hierid`: `k = 1`, `Q_R = 1`, `Q_L > 0`, finite index sets on the shells. -/
structure HierSetting (Lf : IL → Mat n 1) (Rf : Fin M → Mat p 1) (qL : ℝ) : Prop where
  hn : 0 < n
  hp : 0 < p
  hqL : 0 < qL
  hL : ∀ L, OnShell (n : ℝ) (sc qL) (Lf L)
  hR : ∀ i, OnShell (p : ℝ) (sc 1) (Rf i)

private lemma lz_add_const {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
    [Nonempty IL] [Nonempty IR] (β : ℝ) (H : IL × IR → ℝ) (c : ℝ) (R : IR) :
    lz β (fun x => H x + c) R = lz β H R + β * c := by
  simp only [lz]
  have hsum : ∑ L : IL, exp (β * (H (L, R) + c)) = exp (β * c) * ∑ L : IL, exp (β * H (L, R)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [mul_add, exp_add, mul_comm]
  rw [hsum, log_mul (exp_pos _).ne' (zsum_pos β H R).ne', log_exp, add_comm]

private lemma om_add_const {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
    [Nonempty IL] [Nonempty IR] (β : ℝ) (H : IL × IR → ℝ) (c : ℝ) (R : IR) (L : IL) :
    om β (fun x => H x + c) R L = om β H R L := by
  simp only [om, lz_add_const]; ring_nf

private lemma lo_add_const {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
    [Nonempty IL] [Nonempty IR] (β m : ℝ) (H : IL × IR → ℝ) (c : ℝ) :
    lo β m (fun x => H x + c) = lo β m H - m * β * c := by
  simp only [lo, lz_add_const]
  have hsum : ∑ R : IR, exp (-m * (lz β H R + β * c)) =
      exp (-(m * β * c)) * ∑ R : IR, exp (-m * lz β H R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [show -m * (lz β H R + β * c) = -(m * β * c) + -m * lz β H R by ring, exp_add]
  rw [hsum, log_mul (exp_pos _).ne' (osum_pos β m H).ne', log_exp]; ring

private lemma pw_add_const {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
    [Nonempty IL] [Nonempty IR] (β m : ℝ) (H : IL × IR → ℝ) (c : ℝ) (R : IR) :
    pw β m (fun x => H x + c) R = pw β m H R := by
  simp only [pw, lz_add_const, lo_add_const]; ring_nf

private lemma wt_add_const {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
    [Nonempty IL] [Nonempty IR] (β m : ℝ) (H : IL × IR → ℝ) (c : ℝ) :
    wt β m (fun x => H x + c) = wt β m H := by
  funext x; simp only [wt, pw_add_const, om_add_const]

lemma Fnest_add_const {IL IR : Type*} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
    [Nonempty IL] [Nonempty IR] {β m : ℝ} (hβ : β ≠ 0) (hm : m ≠ 0) (H : IL × IR → ℝ) (c : ℝ) :
    Fnest β m (fun x => H x + c) = Fnest β m H + c := by
  simp only [Fnest, lo_add_const]
  have hbm : β * m ≠ 0 := mul_ne_zero hβ hm
  field_simp [hbm]; ring

private lemma integral_exp_dGauss_unit (t : ℝ) :
    ∫ ζ : DNoise n p → ℝ, exp (t * ζ (Sum.inr (Sum.inr ()))) ∂dGauss n p = exp (t ^ 2 / 2) := by
  let s : DNoise n p := Sum.inr (Sum.inr ())
  have hprod : ∀ ζ : DNoise n p → ℝ,
      exp (t * ζ s) = ∏ e : DNoise n p, if e = s then exp (t * ζ e) else 1 := fun ζ => by
    rw [Finset.prod_ite_eq' Finset.univ s (fun e => exp (t * ζ e))]
    simp
  simp_rw [hprod]
  rw [dGauss, gaussV, integral_fintype_prod_eq_prod
    (f := fun (e : DNoise n p) (x : ℝ) => if e = s then exp (t * x) else 1)]
  have hite : ∀ i : DNoise n p,
      (∫ x : ℝ, (if i = s then exp (t * x) else 1) ∂ProbabilityTheory.gaussianReal 0 1) =
        if i = s then ∫ x : ℝ, exp (t * x) ∂ProbabilityTheory.gaussianReal 0 1 else 1 := fun i => by
    split_ifs <;> simp
  simp_rw [hite]
  rw [Finset.prod_ite_eq' Finset.univ s (fun _ => ∫ x : ℝ, exp (t * x) ∂ProbabilityTheory.gaussianReal 0 1)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hmgf := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [ProbabilityTheory.mgf, id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf
  exact hmgf

lemma Trec_const_add_zPath {κ c : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (F0 : ℝ) :
    ∀ m ≤ r, ∀ ξ : HPath n p r,
      Trec κ (fun ξ' => F0 + zPath c ξ') m ξ =
        F0 - (1 / 2) * ∑ j ∈ Ioc (r - m) r, κ j * (√((n : ℝ) * (c j - prevV c j))) ^ 2 +
          ∑ l : Fin (r + 1), if (l : ℕ) ≤ r - m then
            √((n : ℝ) * (c l - prevV c l)) * ξ l (Sum.inr (Sum.inr ())) else 0 := by
  intro m hm
  induction m with
  | zero =>
    intro ξ
    simp only [Trec, Nat.sub_zero, Ioc_self, sum_empty, mul_zero, sub_zero, zPath]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Nat.le_of_lt_succ l.2]
  | succ m ih =>
    intro ξ
    set d : ℕ := r - m
    have hd1 : 1 ≤ d := by omega
    have hdr : d ≤ r := Nat.sub_le r m
    have hd_lt : d < r + 1 := Nat.lt_succ_of_le hdr
    have hκd : 0 < κ d := hκ d hd1 hdr
    have hrm1 : r - (m + 1) = d - 1 := by omega
    let a : ℕ → ℝ := fun l => √((n : ℝ) * (c l - prevV c l))
    let s : DNoise n p := Sum.inr (Sum.inr ())
    let Cm : ℝ := F0 - (1 / 2) * ∑ j ∈ Ioc d r, κ j * (a j) ^ 2
    let Sm1 : ℝ := ∑ l : Fin (r + 1), if (l : ℕ) ≤ d - 1 then a l * ξ l s else 0
    have hupd : ∀ ζ : DNoise n p → ℝ,
        Trec κ (fun ξ' => F0 + zPath c ξ') m (Function.update ξ ⟨d, hd_lt⟩ ζ) =
          Cm + Sm1 + a d * ζ s := fun ζ => by
      rw [ih (Nat.le_of_succ_le hm) (Function.update ξ ⟨d, hd_lt⟩ ζ)]
      have hsplit : (∑ l : Fin (r + 1), if (l : ℕ) ≤ d then
            a l * Function.update ξ ⟨d, hd_lt⟩ ζ l s else 0) =
          Sm1 + a d * ζ s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d, hd_lt⟩ : Fin (r + 1)))]
        rw [add_comm]
        have hself : (if ((⟨d, hd_lt⟩ : Fin (r + 1)) : ℕ) ≤ d then
            a d * Function.update ξ ⟨d, hd_lt⟩ ζ ⟨d, hd_lt⟩ s else 0) = a d * ζ s := by
          simp
        rw [hself]
        congr 1
        rw [show Sm1 = ∑ l ∈ Finset.univ.erase (⟨d, hd_lt⟩ : Fin (r + 1)),
            if (l : ℕ) ≤ d - 1 then a l * ξ l s else 0 by
          dsimp only [Sm1]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d, hd_lt⟩ : Fin (r + 1)))]
          have hnot : ¬ (d ≤ d - 1) := by omega
          simp [hnot]]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hne : l ≠ ⟨d, hd_lt⟩ := Finset.ne_of_mem_erase hl
        have hne_val : (l : ℕ) ≠ d := fun h => hne (Fin.ext h)
        have hiff : (l : ℕ) ≤ d ↔ (l : ℕ) ≤ d - 1 := by omega
        simp [hne, hiff]
      rw [hsplit]; ring
    rw [Trec]
    have hupd' : ∀ ζ : DNoise n p → ℝ,
        Trec κ (fun ξ' => F0 + zPath c ξ') m
          (Function.update ξ ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ ζ) =
          Cm + Sm1 + a d * ζ s := hupd
    simp_rw [hupd']
    have hexp : ∀ ζ : DNoise n p → ℝ,
        exp (-κ d * (Cm + Sm1 + a d * ζ s)) =
          exp (-κ d * (Cm + Sm1)) * exp ((-κ d * a d) * ζ s) := fun ζ => by
      rw [← exp_add]; congr 1; ring
    rw [integral_congr_ae (Eventually.of_forall hexp)]
    rw [MeasureTheory.integral_const_mul, integral_exp_dGauss_unit (-κ d * a d),
      ← exp_add, log_exp]
    have hIoc : Ioc (d - 1) r = insert d (Ioc d r) := by
      ext j; simp only [mem_Ioc, mem_insert]; omega
    have hd_not : d ∉ Ioc d r := by simp
    rw [hrm1, hIoc, Finset.sum_insert hd_not]
    have hκd_ne : κ d ≠ 0 := hκd.ne'
    change -(κ d)⁻¹ * (-κ d * (Cm + Sm1) + (-κ d * a d) ^ 2 / 2) = _
    dsimp only [Cm, Sm1, a, s]
    field_simp [hκd_ne]
    ring

private lemma Wl_const_add_zPath {κ c : ℕ → ℝ} (hκ : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l) (F0 : ℝ)
    {l : ℕ} (hl1 : 1 ≤ l) (hlr : l ≤ r) (ξ : HPath n p r) :
    Wl κ (fun ξ' => F0 + zPath c ξ') l ξ =
      exp (-κ l * √((n : ℝ) * (c l - prevV c l)) * ξ ⟨l, Nat.lt_succ_of_le hlr⟩ (Sum.inr (Sum.inr ())) -
        (-κ l * √((n : ℝ) * (c l - prevV c l))) ^ 2 / 2) := by
  rw [Wl, ← exp_sub]
  congr 1
  have h1 := Trec_const_add_zPath (n := n) (p := p) (r := r) (c := c) hκ F0 (r - l) (Nat.sub_le r l) ξ
  have h2 := Trec_const_add_zPath (n := n) (p := p) (r := r) (c := c) hκ F0 (r - l + 1) (by omega) ξ
  rw [h1, h2]
  have hrl1 : r - (r - l) = l := by omega
  have hrl2 : r - (r - l + 1) = l - 1 := by omega
  rw [hrl1, hrl2]
  let a : ℕ → ℝ := fun j => √((n : ℝ) * (c j - prevV c j))
  let s : DNoise n p := Sum.inr (Sum.inr ())
  have hIoc : Ioc (l - 1) r = insert l (Ioc l r) := by
    ext j; simp only [mem_Ioc, mem_insert]; omega
  have hl_not : l ∉ Ioc l r := by simp
  have hsum_diff : (∑ j : Fin (r + 1), if (j : ℕ) ≤ l then a j * ξ j s else 0) -
      (∑ j : Fin (r + 1), if (j : ℕ) ≤ l - 1 then a j * ξ j s else 0) =
      a l * ξ ⟨l, Nat.lt_succ_of_le hlr⟩ s := by
    rw [← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨l, Nat.lt_succ_of_le hlr⟩ : Fin (r + 1)))]
    have hzero : ∑ j ∈ Finset.univ.erase (⟨l, Nat.lt_succ_of_le hlr⟩ : Fin (r + 1)),
        ((if (j : ℕ) ≤ l then a j * ξ j s else 0) - (if (j : ℕ) ≤ l - 1 then a j * ξ j s else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : (j : ℕ) ≠ l := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
      have hiff : (j : ℕ) ≤ l ↔ (j : ℕ) ≤ l - 1 := by omega
      simp [hiff]
    rw [hzero, add_zero]
    have hnot : ¬ (l ≤ l - 1) := by omega
    simp [hnot]
  rw [hIoc, Finset.sum_insert hl_not]
  dsimp only [a, s] at hsum_diff ⊢
  set S1 := ∑ l_1 : Fin (r + 1), if (l_1 : ℕ) ≤ l then √((n : ℝ) * (c ↑l_1 - prevV c ↑l_1)) * ξ l_1 (Sum.inr (Sum.inr ())) else 0
  set S2 := ∑ l_1 : Fin (r + 1), if (l_1 : ℕ) ≤ l - 1 then √((n : ℝ) * (c ↑l_1 - prevV c ↑l_1)) * ξ l_1 (Sum.inr (Sum.inr ())) else 0
  set R := ∑ j ∈ Ioc l r, κ j * √((n : ℝ) * (c j - prevV c j)) ^ 2
  have hring : -κ l * (F0 - 1 / 2 * R + S1) - -κ l * (F0 - 1 / 2 * (κ l * √((n : ℝ) * (c l - prevV c l)) ^ 2 + R) + S2) =
      -κ l * (S1 - S2) - (-κ l * √((n : ℝ) * (c l - prevV c l))) ^ 2 / 2 := by ring
  rw [hring, hsum_diff]
  ring

private lemma integral_prod_exp_pathGauss (S : Finset (Fin (r + 1))) (u : Fin (r + 1) → ℝ) :
    ∫ ξ : HPath n p r,
      (∏ l ∈ S, exp (u l * ξ l (Sum.inr (Sum.inr ())) - u l ^ 2 / 2)) ∂pathGauss n p r = 1 := by
  let s : DNoise n p := Sum.inr (Sum.inr ())
  have hprod : ∀ ξ : HPath n p r,
      (∏ l ∈ S, exp (u l * ξ l s - u l ^ 2 / 2)) =
        ∏ l : Fin (r + 1), if l ∈ S then exp (u l * ξ l s - u l ^ 2 / 2) else 1 := fun ξ => by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext l; simp
  simp_rw [hprod]
  rw [pathGauss, integral_fintype_prod_eq_prod
    (f := fun (l : Fin (r + 1)) (ζ : DNoise n p → ℝ) =>
      if l ∈ S then exp (u l * ζ s - u l ^ 2 / 2) else 1)]
  refine Finset.prod_eq_one fun l _ => ?_
  split_ifs with hl
  · have hsub : ∀ ζ : DNoise n p → ℝ,
        exp (u l * ζ (Sum.inr (Sum.inr ())) - u l ^ 2 / 2) =
          exp (-(u l ^ 2 / 2)) * exp (u l * ζ (Sum.inr (Sum.inr ()))) := fun ζ => by
      rw [← exp_add]; congr 1; ring
    rw [integral_congr_ae (Eventually.of_forall hsub)]
    rw [MeasureTheory.integral_const_mul, integral_exp_dGauss_unit (u l), ← exp_add, neg_add_cancel, exp_zero]
  · rw [integral_const, smul_eq_mul, mul_one]
    simp [Measure.real]

/-- **`prop:hierend`** (the integrand at `t = 1`). With `ζ_l = κ_l/λ`, `ζ₀ = 0`, `ζ_{r+1} = 1`:
`E⟨(Γ_L − A(α¹∧α²))(Γ_R − B(α¹∧α²))⟩₁ = Σ_{j=0}^r (ζ_{j+1} − ζ_j) E⟨(Γ_L¹² − A_j)(Γ_R¹² − B_j)⟩^orig`, where
`⟨·⟩^orig` is the two-replica average of the original nested measure with outer weights `Z_R^{−λ/β}`. -/
theorem prop_hierend {Lf : IL → Mat n 1} {Rf : Fin M → Mat p 1} {qL : ℝ} (hS : HierSetting Lf Rf qL)
    (f : Mat n 1 → Fin M → ℝ) {A B κ : ℕ → ℝ} (hP : CascParams r A B κ) {β lam : ℝ} (hβ : 0 < β)
    (hlam : κ r < lam) :
    hierPair (r := r) Lf Rf f κ β lam (linProf A B) 1 (hierBracket Lf Rf A B) =
      ∑ j ∈ range (r + 1), (zetaC r κ lam (j + 1) - zetaC r κ lam j) *
        ∫ X, avgPair β (lam / β) (fun x : IL × Fin M => frob (Lf x.1) (X * Rf x.2) + f (Lf x.1) x.2)
          (hierBracket Lf Rf A B j) ∂Xlaw n p := by
  have hκ_pos : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l := by
    intro l hl1 hlr
    induction l with
    | zero => omega
    | succ l ih =>
      rcases eq_or_lt_of_le hl1 with hl0 | hlt
      · rw [← hl0]; exact hP.κ1
      · exact lt_trans (ih (by omega) (by omega)) (hP.κmono l (by omega) (by omega))
  have hlam_pos : 0 < lam := lt_trans (hκ_pos r hP.hr le_rfl) hlam
  have hm_ne : lam / β ≠ 0 := (div_pos hlam_pos hβ).ne'
  let H0 : Matrix (Fin n) (Fin p) ℝ → IL × Fin M → ℝ := fun X x =>
    frob (Lf x.1) (X * Rf x.2) + f (Lf x.1) x.2
  let cAB : ℕ → ℝ := fun l => A l * B l
  have hU1 : ∀ X ξ,
      Ufield (r := r) Lf Rf f 1 (linProf A B 1).1 (linProf A B 1).2.1 (linProf A B 1).2.2 X ξ =
        fun x => H0 X x + zPath cAB ξ := fun X ξ => by
    funext x
    have hg0 : gPath (r := r) (fun l => (1 - (1 : ℝ)) * A l) ξ = 0 := by
      simp [gPath, prevV]
    have hh0 : hPath (r := r) (fun l => (1 - (1 : ℝ)) * B l) ξ = 0 := by
      simp [hPath, prevV]
    simp only [Ufield, linProf, sqrt_one, one_mul, H0]
    rw [hg0, hh0]
    simp only [frob, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, cAB]
    ring
  have hF1 : ∀ X ξ,
      Fnest β (lam / β) (Ufield (r := r) Lf Rf f 1 (linProf A B 1).1 (linProf A B 1).2.1 (linProf A B 1).2.2 X ξ) =
        Fnest β (lam / β) (H0 X) + zPath cAB ξ := fun X ξ => by
    rw [hU1 X ξ, Fnest_add_const hβ.ne' hm_ne]
  have hwt1 : ∀ X ξ,
      wt β (lam / β) (Ufield (r := r) Lf Rf f 1 (linProf A B 1).1 (linProf A B 1).2.1 (linProf A B 1).2.2 X ξ) =
        wt β (lam / β) (H0 X) := fun X ξ => by
    rw [hU1 X ξ, wt_add_const]
  have hcasc : ∀ X,
      cascPair (r := r) κ lam
        (fun ξ => Fnest β (lam / β) (Ufield Lf Rf f 1 (linProf A B 1).1 (linProf A B 1).2.1 (linProf A B 1).2.2 X ξ))
        (fun ξ => wt β (lam / β) (Ufield Lf Rf f 1 (linProf A B 1).1 (linProf A B 1).2.1 (linProf A B 1).2.2 X ξ))
        (hierBracket Lf Rf A B) =
      ∑ j ∈ range (r + 1), (zetaC r κ lam (j + 1) - zetaC r κ lam j) *
        avgPair β (lam / β) (H0 X) (hierBracket Lf Rf A B j) := fun X => by
    simp only [cascPair]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    simp only [cascTerm]
    have hF_eq : (fun ξ => Fnest β (lam / β)
        (Ufield (r := r) Lf Rf f 1 (linProf A B 1).1 (linProf A B 1).2.1 (linProf A B 1).2.2 X ξ)) =
        fun ξ => Fnest β (lam / β) (H0 X) + zPath cAB ξ := funext (hF1 X)
    simp_rw [hF_eq, hwt1 X]
    let u : Fin (r + 1) → ℝ := fun l => -κ l * √((n : ℝ) * (cAB l - prevV cAB l))
    let S1 : Finset (Fin (r + 1)) := Finset.univ.filter fun l => 1 ≤ (l : ℕ) ∧ (l : ℕ) ≤ r
    let S2 : Finset (Fin (r + 1)) := Finset.univ.filter fun l => j < (l : ℕ) ∧ (l : ℕ) ≤ r
    have hprod1 : ∀ ξ : HPath n p r,
        (∏ l ∈ Icc 1 r, Wl κ (fun ξ' => Fnest β (lam / β) (H0 X) + zPath cAB ξ') l ξ) =
          ∏ l ∈ S1, exp (u l * ξ l (Sum.inr (Sum.inr ())) - u l ^ 2 / 2) := fun ξ => by
      refine Finset.prod_bij (fun l hl => ⟨l, Nat.lt_succ_of_le (Finset.mem_Icc.1 hl).2⟩) ?_ ?_ ?_ ?_
      · intro l hl; simp [S1, Finset.mem_Icc.1 hl]
      · intro l₁ _ l₂ _ h; exact congrArg Fin.val h
      · intro b hb; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨b.1, Finset.mem_Icc.2 hb, Fin.ext rfl⟩
      · intro l hl
        have ⟨hl1, hlr⟩ := Finset.mem_Icc.1 hl
        rw [Wl_const_add_zPath hκ_pos (Fnest β (lam / β) (H0 X)) hl1 hlr ξ]
    have hprod2 : ∀ ξ ξ' : HPath n p r,
        (∏ l ∈ Ioc j r, Wl κ (fun ξ'' => Fnest β (lam / β) (H0 X) + zPath cAB ξ'') l (splice ξ ξ' j)) =
          ∏ l ∈ S2, exp (u l * ξ' l (Sum.inr (Sum.inr ())) - u l ^ 2 / 2) := fun ξ ξ' => by
      refine Finset.prod_bij (fun l hl => ⟨l, Nat.lt_succ_of_le (Finset.mem_Ioc.1 hl).2⟩) ?_ ?_ ?_ ?_
      · intro l hl; simp [S2, Finset.mem_Ioc.1 hl]
      · intro l₁ _ l₂ _ h; exact congrArg Fin.val h
      · intro b hb; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨b.1, Finset.mem_Ioc.2 hb, Fin.ext rfl⟩
      · intro l hl
        have ⟨hlj, hlr⟩ := Finset.mem_Ioc.1 hl
        have hl1 : 1 ≤ l := by omega
        rw [Wl_const_add_zPath hκ_pos (Fnest β (lam / β) (H0 X)) hl1 hlr (splice ξ ξ' j)]
        have hnot : ¬ (l ≤ j) := not_le.2 hlj
        simp [splice, hnot, u]
    simp_rw [hprod1, hprod2]
    have hpull : ∀ ξ : HPath n p r,
        (∫ ξ', (∏ l ∈ S1, exp (u l * ξ l (Sum.inr (Sum.inr ())) - u l ^ 2 / 2)) *
            (∏ l ∈ S2, exp (u l * ξ' l (Sum.inr (Sum.inr ())) - u l ^ 2 / 2)) *
            ∑ x, ∑ y, wt β (lam / β) (H0 X) x * wt β (lam / β) (H0 X) y * hierBracket Lf Rf A B j x y
            ∂pathGauss n p r) =
          (∏ l ∈ S1, exp (u l * ξ l (Sum.inr (Sum.inr ())) - u l ^ 2 / 2)) *
            avgPair β (lam / β) (H0 X) (hierBracket Lf Rf A B j) := fun ξ => by
      have hrearr : ∀ ξ' : HPath n p r,
          (∏ l ∈ S1, exp (u l * ξ l (Sum.inr (Sum.inr ())) - u l ^ 2 / 2)) *
            (∏ l ∈ S2, exp (u l * ξ' l (Sum.inr (Sum.inr ())) - u l ^ 2 / 2)) *
            ∑ x, ∑ y, wt β (lam / β) (H0 X) x * wt β (lam / β) (H0 X) y * hierBracket Lf Rf A B j x y =
          ((∏ l ∈ S1, exp (u l * ξ l (Sum.inr (Sum.inr ())) - u l ^ 2 / 2)) *
            avgPair β (lam / β) (H0 X) (hierBracket Lf Rf A B j)) *
            (∏ l ∈ S2, exp (u l * ξ' l (Sum.inr (Sum.inr ())) - u l ^ 2 / 2)) := fun ξ' => by
        rw [avgPair]; ring
      simp_rw [hrearr]
      rw [MeasureTheory.integral_const_mul, integral_prod_exp_pathGauss S2 u, mul_one]
    simp_rw [hpull]
    rw [integral_mul_const, integral_prod_exp_pathGauss S1 u, one_mul]
  rw [hierPair]
  simp_rw [hcasc]
  have hint : ∀ j ∈ range (r + 1),
      Integrable (fun X => (zetaC r κ lam (j + 1) - zetaC r κ lam j) *
        avgPair β (lam / β) (H0 X) (hierBracket Lf Rf A B j)) (Xlaw n p) := fun j _ => by
    refine Integrable.const_mul ?_ _
    have hprob : IsProbabilityMeasure (Xlaw n p) := by
      rw [Xlaw]
      have hcont : Continuous (fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x) := by
        change Continuous (fun x : Fin n × Fin p → ℝ => fun i j' => (√(p : ℝ))⁻¹ * x (i, j'))
        exact continuous_pi fun i => continuous_pi fun j' => continuous_const.mul (continuous_apply (i, j'))
      exact (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 inferInstance
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ =>
        avgPair β (lam / β) (H0 X) (hierBracket Lf Rf A B j)) := by
      have hH0_cont : Continuous H0 := by
        refine continuous_pi fun x => ?_
        have hlin : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => frob (Lf x.1) (X * Rf x.2)) := by
          have heq : (fun X : Matrix (Fin n) (Fin p) ℝ => frob (Lf x.1) (X * Rf x.2)) =
              fun X => ∑ b : Fin n, ∑ a : Fin 1, Lf x.1 b a * ∑ c : Fin p, X b c * Rf x.2 c a :=
            funext fun X => by simp [frob, Matrix.mul_apply]
          rw [heq]
          change Continuous (fun X : Fin n → Fin p → ℝ =>
            ∑ b : Fin n, ∑ a : Fin 1, Lf x.1 b a * ∑ c : Fin p, X b c * Rf x.2 c a)
          refine continuous_finsetSum Finset.univ fun b _ =>
            continuous_finsetSum Finset.univ fun a _ => ?_
          have hinner : Continuous (fun X : Fin n → Fin p → ℝ => ∑ c : Fin p, X b c * Rf x.2 c a) :=
            continuous_finsetSum Finset.univ fun c _ =>
              Continuous.mul ((continuous_apply c).comp (continuous_apply b)) continuous_const
          exact continuous_const.mul hinner
        exact hlin.add continuous_const
      have hwt_cont : ∀ x : IL × Fin M, Continuous (fun X => wt β (lam / β) (H0 X) x) := fun x =>
        (continuous_iff_continuousAt.2 fun H => (hasFDerivAt_wt β (lam / β) H x).continuousAt).comp hH0_cont
      exact continuous_finsetSum Finset.univ fun x _ =>
        continuous_finsetSum Finset.univ fun y _ =>
          ((hwt_cont x).mul (hwt_cont y)).mul continuous_const
    let C : ℝ := ∑ x : IL × Fin M, ∑ y : IL × Fin M, |hierBracket Lf Rf A B j x y|
    refine Integrable.of_bound hcont.aestronglyMeasurable C (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, avgPair]
    have hwt_pos : ∀ z : IL × Fin M, 0 < wt β (lam / β) (H0 X) z := fun z =>
      mul_pos (pw_pos β (lam / β) (H0 X) z.2) (om_pos β (H0 X) z.2 z.1)
    calc |∑ x, ∑ y, wt β (lam / β) (H0 X) x * wt β (lam / β) (H0 X) y * hierBracket Lf Rf A B j x y|
        ≤ ∑ x, |∑ y, wt β (lam / β) (H0 X) x * wt β (lam / β) (H0 X) y * hierBracket Lf Rf A B j x y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, ∑ y, |wt β (lam / β) (H0 X) x * wt β (lam / β) (H0 X) y * hierBracket Lf Rf A B j x y| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, ∑ y, |hierBracket Lf Rf A B j x y| := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_mul]
          have hwx : 0 ≤ wt β (lam / β) (H0 X) x := (hwt_pos x).le
          have hwy : 0 ≤ wt β (lam / β) (H0 X) y := (hwt_pos y).le
          have hwx1 : wt β (lam / β) (H0 X) x ≤ 1 := by
            rw [← wt_sum β (lam / β) (H0 X)]
            exact Finset.single_le_sum (fun z _ => (hwt_pos z).le) (Finset.mem_univ x)
          have hwy1 : wt β (lam / β) (H0 X) y ≤ 1 := by
            rw [← wt_sum β (lam / β) (H0 X)]
            exact Finset.single_le_sum (fun z _ => (hwt_pos z).le) (Finset.mem_univ y)
          rw [abs_of_nonneg hwx, abs_of_nonneg hwy]
          have hprod_le : wt β (lam / β) (H0 X) x * wt β (lam / β) (H0 X) y ≤ 1 := by nlinarith
          calc wt β (lam / β) (H0 X) x * wt β (lam / β) (H0 X) y * |hierBracket Lf Rf A B j x y|
              ≤ 1 * |hierBracket Lf Rf A B j x y| := mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
            _ = |hierBracket Lf Rf A B j x y| := one_mul _
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_const_mul]

/-- Adaptive profiles of `prop:hierad`: from rates `A_j(t)`, `B_j(t)`, `a_j(t) = ∫_t^1 A_j`, `b_j(t) = ∫_t^1 B_j`,
`c_j(t) = ∫_0^t A_jB_j`. -/
def adProf (Ar Br : ℝ → ℕ → ℝ) (t : ℝ) : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun l => ∫ s in t..1, Ar s l, fun l => ∫ s in t..1, Br s l, fun l => ∫ s in (0 : ℝ)..t, Ar s l * Br s l)

/-- Admissible rates: measurable, non-negative, non-decreasing in `j`, `B_r ≡ 1`. -/
structure AdRates (r : ℕ) (Ar Br : ℝ → ℕ → ℝ) : Prop where
  meas : ∀ l, Measurable (fun s => Ar s l) ∧ Measurable (fun s => Br s l)
  bdd : ∃ C, ∀ s l, |Ar s l| ≤ C ∧ |Br s l| ≤ C
  nonneg : ∀ s l, 0 ≤ Ar s l ∧ 0 ≤ Br s l
  mono : ∀ s l, l < r → Ar s l ≤ Ar s (l + 1) ∧ Br s l ≤ Br s (l + 1)
  Br1 : ∀ s, Br s r = 1

/-- **`prop:hierad`** (adaptive identity). With `Ā_j = a_j(0)`, `B̄_j = b_j(0)`, `C̄_j = c_j(1)`:
`E V₁ = E T₀[Ā,B̄] + (n/2) Σ_{l=1}^r κ_l(C̄_l − C̄_{l−1})
  + (λn/2) ∫₀¹ E⟨(Γ_L − A_{α¹∧α²}(t))(Γ_R − B_{α¹∧α²}(t))⟩_t dt + rem`, `|rem| ≤ 2(log|I_L|/β + log|I_R|/λ)`.
If `A` does not depend on `t`, the first two terms are `𝒫^sh_r(A, B̄, κ)`. -/
theorem prop_hierad {Lf : IL → Mat n 1} {Rf : Fin M → Mat p 1} {qL : ℝ} (hS : HierSetting Lf Rf qL)
    (f : Mat n 1 → Fin M → ℝ) {Ar Br : ℝ → ℕ → ℝ} (hR : AdRates r Ar Br) {κ : ℕ → ℝ} (hr : 1 ≤ r)
    (hκ : 0 < κ 1 ∧ ∀ l, 1 ≤ l → l < r → κ l < κ (l + 1)) {β lam : ℝ} (hβ : 0 < β) (hlam : κ r < lam) :
    let Abar := (adProf Ar Br 0).1
    let Bbar := (adProf Ar Br 0).2.1
    let Cbar := (adProf Ar Br 1).2.2
    (∃ rem, |rem| ≤ 2 * (log (Fintype.card IL) / β + log M / lam) ∧
      EV1h Lf Rf f = PshT0 r (Set.range Lf) Rf f Abar Bbar κ +
        (n : ℝ) / 2 * ∑ l ∈ Icc 1 r, κ l * (Cbar l - Cbar (l - 1)) +
        lam * n / 2 * (∫ t in (0 : ℝ)..1, hierPair (r := r) Lf Rf f κ β lam (adProf Ar Br) t
          fun j x y => (frob (Lf x.1) (Lf y.1) / n - Ar t j) * (frob (Rf x.2) (Rf y.2) / p - Br t j)) + rem) ∧
    ((∀ s l, Ar s l = Ar 0 l) →
      PshT0 r (Set.range Lf) Rf f Abar Bbar κ + (n : ℝ) / 2 * ∑ l ∈ Icc 1 r, κ l * (Cbar l - Cbar (l - 1)) =
        Psh r (Set.range Lf) Rf f (fun l => Ar 0 l) Bbar κ) := by
  sorry

end Interp

/-! ### The pure code (`r = 1`) -/

/-- The two-level profile `(x₀, x₁, x₁, …)`. -/
def two (x0 x1 : ℝ) : ℕ → ℝ := fun l => if l = 0 then x0 else x1

/-- `C₂(v,w) = −½ log(1 − v² − w²)`. -/
def C2 (v w : ℝ) : ℝ := -(1 / 2) * log (1 - v ^ 2 - w ^ 2)

/-- `v_γ = √(1 − e^{−2γ})`. -/
def vgam (γ : ℝ) : ℝ := √(1 - exp (-2 * γ))

/-- The inner rate `R_in(c,w) = (c − √B₀)²/(2(1−B₀)) + ½(w/(1−B₀) − 1 − log(w/(1−B₀)))`. -/
def Rin (B0 c w : ℝ) : ℝ := (c - √B0) ^ 2 / (2 * (1 - B0)) + (1 / 2) * (w / (1 - B0) - 1 - log (w / (1 - B0)))

/-- `𝖩_in(B₀,κ) = inf_{c, w > 0} [√(c² + w) + R_in(c,w)/κ]`, `= 1` if `B₀ = 1`. -/
def Jin (B0 κ : ℝ) : ℝ :=
  if B0 = 1 then 1 else sInf {v | ∃ c w : ℝ, 0 < w ∧ v = √(c ^ 2 + w) + Rin B0 c w / κ}

/-- `𝖩_t(A₀,τ²,κ) = sup_{0 ≤ v ≤ v_γ, w ≥ 0} [√A₀ v/√α + τ²κv²/2 + sup_{b>0}(bw/√α − (b²/τ² − 1 − log(b²/τ²))/(2ακ))
− (C₂(v,w) − γ)₊/(ακ)]` (over `v² + w² < 1`). -/
def Jt (α γ A0 τ2 κ : ℝ) : ℝ :=
  sSup {u | ∃ v w : ℝ, 0 ≤ v ∧ v ≤ vgam γ ∧ 0 ≤ w ∧ v ^ 2 + w ^ 2 < 1 ∧
    u = √A0 * v / √α + τ2 * κ * v ^ 2 / 2 +
      sSup {y | ∃ b > 0, y = b * w / √α - (b ^ 2 / τ2 - 1 - log (b ^ 2 / τ2)) / (2 * α * κ)} -
      max (C2 v w - γ) 0 / (α * κ)}

/-- `𝖯(A₀,τ²,B₀,κ) = 𝖩_in(B₀,κ) − 𝖩_t(A₀,τ²,κ) + (κ/2)(A₀ + τ² − A₀B₀)`. -/
def Pform (α γ A0 τ2 B0 κ : ℝ) : ℝ := Jin B0 κ - Jt α γ A0 τ2 κ + κ / 2 * (A0 + τ2 - A0 * B0)

/-- `𝒫^sh_1/n` for the pure random code, averaged over the code (`A = (A₀, A₀+τ²)`, `B = (B₀, 1)`, `κ₁ = κ`). -/
def PshPure (γ : ℝ) (n p : ℕ) (A0 τ2 B0 κ : ℝ) : ℝ :=
  (∫ code, Psh (n := n) (p := p) 1 (shell n one1) code (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ)
    ∂codeMeas p (Mcode γ p)) / n

/-- **`lem:hiercode`** (the shared-`X` functional of the pure code). `lim_n 𝒫^sh_1/n = 𝖯(A₀,τ²,B₀,κ)`. -/
theorem lem_hiercode {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) {A0 τ2 B0 κ : ℝ}
    (hA0 : 0 ≤ A0) (hτ : 0 < τ2) (hB0 : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) :
    Tendsto (fun j => PshPure γ (n j) (p j) A0 τ2 B0 κ) atTop (𝓝 (Pform α γ A0 τ2 B0 κ)) := by
  sorry

/-- The optimal parameters of `thm:hiersupinf`: `B₀* = 1 − αu*(s_q − z*)`, `κ* = √s_q/(α(s_q − z*))`,
`A₀* = B₀*/(ακ*²(1 − B₀*)²)`, `τ²_min = ((1 − B₀*)e^{2γ} − 1)/(ακ*²(1 − B₀*))`, with `u* = u_{s_q}`, `z* = z(u*)`. -/
def B0star (α γ : ℝ) : ℝ := 1 - α * us α (sq α γ) * (sq α γ - zu α (us α (sq α γ)))

/-- `κ*`. -/
def kstar (α γ : ℝ) : ℝ := √(sq α γ) / (α * (sq α γ - zu α (us α (sq α γ))))

/-- `A₀*`. -/
def A0star (α γ : ℝ) : ℝ := B0star α γ / (α * kstar α γ ^ 2 * (1 - B0star α γ) ^ 2)

/-- `τ²_min`. -/
def tau2min (α γ : ℝ) : ℝ := ((1 - B0star α γ) * exp (2 * γ) - 1) / (α * kstar α γ ^ 2 * (1 - B0star α γ))

/-- `inf_{A₀ ≥ 0, τ² > 0} 𝖯`. -/
def Pinf (α γ B0 κ : ℝ) : ℝ := sInf {v | ∃ A0 τ2 : ℝ, 0 ≤ A0 ∧ 0 < τ2 ∧ v = Pform α γ A0 τ2 B0 κ}

/-- **`thm:hiersupinf`** (the sup–inf is the limit). For `γ > 0`:
`sup_{κ>0, B₀∈[0,1)} inf_{A₀,τ²} 𝖯 = √s_q`, the supremum attained at `(κ*, B₀*)` and the infimum at `A₀*` and every
`τ² ≥ τ²_min`. In particular `lim E V₁/n` equals this sup–inf for the pure random code. -/
theorem thm_hiersupinf {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) :
    sSup {v | ∃ κ B0 : ℝ, 0 < κ ∧ B0 ∈ Set.Ico (0 : ℝ) 1 ∧ v = Pinf α γ B0 κ} = √(sq α γ) ∧
    0 < kstar α γ ∧ B0star α γ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < tau2min α γ ∧
    Pinf α γ (B0star α γ) (kstar α γ) = √(sq α γ) ∧
    (∀ τ2 ≥ tau2min α γ, Pform α γ (A0star α γ) τ2 (B0star α γ) (kstar α γ) = √(sq α γ)) ∧
    (1 - α ^ (-(1 / 2 : ℝ)) ≤ sq α γ → B0star α γ = 0 ∧ A0star α γ = 0) ∧
    ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => (∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j) / n j) atTop (𝓝 (√(sq α γ))) := by
  sorry

/-- The coupled code: codewords `R_i` uniform on the sphere of radius `√p` and `b_i` uniform on the sphere of
radius `β₀√n`, all independent; `f(L, i) = ⟨L, b_i⟩`. `𝒫^sh_1/n` averaged over the code. -/
def PshCoupled (γ β0 : ℝ) (n p : ℕ) (A0 τ2 B0 κ : ℝ) : ℝ :=
  (∫ cb, Psh (n := n) (p := p) 1 (shell n one1) cb.1 (fun L i => frob L (cb.2 i)) (two A0 (A0 + τ2)) (two B0 1)
    (two 0 κ) ∂(codeMeas p (Mcode γ p)).prod
      (Measure.pi fun _ : Fin (Mcode γ p) => (shellUnif n).map fun b => β0 • b)) / n

/-- `D'(B₀,c₀) = sup {½ log(1 − y) + y/(2(1 − B₀)) : 0 ≤ y ≤ 1 − e^{−2(γ − αC(c₀))}}`. -/
def Dprime (α γ B0 c0 : ℝ) : ℝ :=
  sSup {u | ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 - exp (-2 * (γ - α * Ccos c0)) ∧ u = (1 / 2) * log (1 - y) + y / (2 * (1 - B0))}

/-- **`prop:hiercoupled`** (the shared-`X` functional of the coupled code), `r = 1`: `lim_n 𝒫^sh_1/n` exists for all
parameters, and `inf_{A₀,τ²} lim_n 𝒫^sh_1/n` equals
`inf_{c, w>0, c₀, c₁} [√(c² + w + β₀² + 2β₀(c₀c + c₁√w)) + (R_in(c,w) + C₂(c₀,c₁))/κ − (γ + D'(B₀,c₀))/(ακ)]` over
`αC(c₀) ≤ γ`, `c₀² + c₁² < 1`. For `β₀ = 0` this is `inf_{A₀,τ²} 𝖯`. -/
theorem prop_hiercoupled {α γ β0 : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hβ0 : 0 ≤ β0)
    (hs : Sizes α n p) :
    ∃ Plim : ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ A0 τ2 B0 κ : ℝ, 0 ≤ A0 → 0 < τ2 → B0 ∈ Set.Ico (0 : ℝ) 1 → 0 < κ →
        Tendsto (fun j => PshCoupled γ β0 (n j) (p j) A0 τ2 B0 κ) atTop (𝓝 (Plim A0 τ2 B0 κ))) ∧
      ∀ B0 ∈ Set.Ico (0 : ℝ) 1, ∀ κ > 0,
        sInf {v | ∃ A0 τ2 : ℝ, 0 ≤ A0 ∧ 0 < τ2 ∧ v = Plim A0 τ2 B0 κ} =
          sInf {v | ∃ c w c0 c1 : ℝ, 0 < w ∧ α * Ccos c0 ≤ γ ∧ c0 ^ 2 + c1 ^ 2 < 1 ∧
            v = √(c ^ 2 + w + β0 ^ 2 + 2 * β0 * (c0 * c + c1 * √w)) + (Rin B0 c w + C2 c0 c1) / κ -
              (γ + Dprime α γ B0 c0) / (α * κ)} ∧
        (β0 = 0 → sInf {v | ∃ A0 τ2 : ℝ, 0 ≤ A0 ∧ 0 < τ2 ∧ v = Plim A0 τ2 B0 κ} = Pinf α γ B0 κ) := by
  sorry

/-- **`cor:hiersign`** (the remainder of the pure code). For the pure random code, `r = 1`, `τ² > 0`,
`δ ∈ (0,1)`, let `𝓡_n` be the integral term of `thm:hierid` with `I_L` replaced by a `δ√n`-net `N_δ ⊆ 𝕊_L`,
`|N_δ| ≤ (3/δ)^n` (averaged over the code). Then
`limsup_n |𝓡_n/n − (√s_q − 𝖯(A₀,τ²,B₀,κ))| ≤ 2 log(3/δ)/β + 2γ/(αλ) + Cδ`, with `C` depending only on `α`. -/
theorem cor_hiersign {α : ℝ} (hα : 1 < α) : ∃ C > 0, ∀ {γ A0 τ2 B0 κ β lam δ : ℝ} {n p a : ℕ → ℕ}
    [∀ j, NeZero (a j)] (NL : ∀ j, Fin (a j) → Mat (n j) 1), 0 < γ → Sizes α n p → 0 ≤ A0 → 0 < τ2 → B0 ∈ Set.Ico (0 : ℝ) 1 →
    0 < κ → 0 < β → κ < lam → δ ∈ Set.Ioo (0 : ℝ) 1 →
    (∀ j, (a j : ℝ) ≤ (3 / δ) ^ n j ∧ IsNet (n j) (shell (n j) one1) (NL j) δ) →
    let 𝓡 := fun j => ∫ code, lam * n j / 2 * (∫ t in (0 : ℝ)..1,
      hierPair (r := 1) (NL j) code
        (fun _ _ => 0) (two 0 κ) β lam (linProf (two A0 (A0 + τ2)) (two B0 1)) t
        (hierBracket (NL j) code (two A0 (A0 + τ2)) (two B0 1))) ∂codeMeas (p j) (Mcode γ (p j))
    LimsupLe (fun j => |𝓡 j / n j - (√(sq α γ) - Pform α γ A0 τ2 B0 κ)|)
      (2 * log (3 / δ) / β + 2 * γ / (α * lam) + C * δ) := by
  sorry

/-- The original nested measure of the pure code with the inner level at zero temperature: outer weights
`π(i) ∝ e^{−λ√n|XR_i|}`, inner maximiser `L_i = √n XR_i/|XR_i|`. `orig0 F = E Σ_{i,i'} π(i)π(i') F(i,i')`. -/
def orig0 (γ lam : ℝ) (n p : ℕ) (F : (Fin (Mcode γ p) → Mat p 1) → Matrix (Fin n) (Fin p) ℝ →
    Fin (Mcode γ p) → Fin (Mcode γ p) → ℝ) : ℝ :=
  ∫ code, ∫ X, ∑ i, ∑ i',
    exp (-lam * √(n : ℝ) * √(sqn (X * code i))) / (∑ i'', exp (-lam * √(n : ℝ) * √(sqn (X * code i'')))) *
    (exp (-lam * √(n : ℝ) * √(sqn (X * code i'))) / (∑ i'', exp (-lam * √(n : ℝ) * √(sqn (X * code i''))))) *
      F code X i i' ∂Xlaw n p ∂codeMeas p (Mcode γ p)

/-- `Γ_L` and `Γ_R` of two codewords at zero inner temperature. -/
def gL0 {n p M : ℕ} (code : Fin M → Mat p 1) (X : Matrix (Fin n) (Fin p) ℝ) (i i' : Fin M) : ℝ :=
  frob (X * code i) (X * code i') / (√(sqn (X * code i)) * √(sqn (X * code i')))

/-- `Γ_R = R_i · R_{i'}/p`. -/
def gR0 {p M : ℕ} (code : Fin M → Mat p 1) (i i' : Fin M) : ℝ := frob (code i) (code i') / p

private lemma continuous_mat_entry {m l : ℕ} (i : Fin m) (j : Fin l) :
    Continuous (fun A : Matrix (Fin m) (Fin l) ℝ => A i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma measurable_mat_entry {m l : ℕ} (i : Fin m) (j : Fin l) :
    Measurable (fun A : Matrix (Fin m) (Fin l) ℝ => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma sqn_mul_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) (R : Mat p 1) :
    sqn (O * R) = sqn R := by
  have h1 : ∀ M : Mat p 1, sqn M = (Mᵀ * M) 0 0 := fun M => by
    simp only [sqn, frob, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
  rw [h1, h1, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ O R, hO, Matrix.one_mul]

private lemma gaussV_map_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    (gaussV (E := Fin p × Fin 1) 1).map (fun g : Fin p × Fin 1 → ℝ => fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2) =
      gaussV (E := Fin p × Fin 1) 1 := by
  have hcont : Continuous (fun g : Fin p × Fin 1 → ℝ => fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2) := by
    refine continuous_pi fun e => ?_
    have heq : (fun g : Fin p × Fin 1 → ℝ => (O * Xof g) e.1 e.2) =
        fun g => ∑ k : Fin p, O e.1 k * g (k, e.2) :=
      funext fun g => by simp [Matrix.mul_apply, Xof]
    rw [heq]
    exact continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply (k, e.2))
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hcont.measurable.aemeasurable (by fun_prop)]
  let w : Fin p × Fin 1 → ℝ := fun e => L (Pi.single e 1)
  have hL_eq : ∀ x : Fin p × Fin 1 → ℝ, L x = ∑ e : Fin p × Fin 1, w e * x e := fun x => by
    have hx : x = ∑ e : Fin p × Fin 1, x e • Pi.single e (1 : ℝ) := by
      ext e; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let wO : Fin p × Fin 1 → ℝ := fun e => ∑ i : Fin p, w (i, e.2) * O i e.1
  have hLwO : ∀ g : Fin p × Fin 1 → ℝ,
      L (fun e => (O * Xof g) e.1 e.2) = ∑ e : Fin p × Fin 1, wO e * g e := fun g => by
    rw [hL_eq]
    simp only [Matrix.mul_apply, Xof, Matrix.of_apply, Finset.mul_sum, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [wO, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hLwO, hL_eq]
  have hnorm : ∑ e : Fin p × Fin 1, wO e ^ 2 = ∑ e : Fin p × Fin 1, w e ^ 2 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
    have h1 : ∀ k : Fin p, wO (k, 0) ^ 2 = ∑ i : Fin p, ∑ i' : Fin p, w (i, 0) * w (i', 0) * (O i k * O i' k) := fun k => by
      dsimp only [wO]
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
    have hsum : ∀ i i' : Fin p, (∑ k : Fin p, w (i, 0) * w (i', 0) * (O i k * O i' k)) =
        w (i, 0) * w (i', 0) * (1 : Matrix (Fin p) (Fin p) ℝ) i i' := fun i i' => by
      rw [← Finset.mul_sum, ← hOOt, Matrix.mul_apply]
      congr 1
    simp_rw [hsum, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcf1 := FrozenCGMT.Static.integral_exp_lin_gaussV (E := Fin p × Fin 1) 1 wO
  have hcf2 := FrozenCGMT.Static.integral_exp_lin_gaussV (E := Fin p × Fin 1) 1 w
  simp only [NNReal.coe_one, one_mul] at hcf1 hcf2
  rw [hcf1, hcf2, hnorm]

private lemma shellUnif_map_orth {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    (shellUnif p).map (fun R : Mat p 1 => O * R) = shellUnif p := by
  have hcont_O : Continuous (fun R : Mat p 1 => O * R) := by
    change Continuous (fun R : Fin p → Fin 1 → ℝ => fun i j => ∑ k : Fin p, O i k * R k j)
    refine continuous_pi fun i => continuous_pi fun j =>
      continuous_finsetSum Finset.univ fun k _ => continuous_const.mul ((continuous_apply j).comp (continuous_apply k))
  have hmeas_norm : Measurable (fun g : Fin p × Fin 1 → ℝ => (√(p : ℝ) / √(sqn (Xof g))) • Xof g) := by
    have hsqn : Measurable (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) := by
      have heq : (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) =
          fun g => ∑ i : Fin p, ∑ j : Fin 1, g (i, j) * g (i, j) :=
        funext fun g => by simp [sqn, frob, Xof]
      rw [heq]
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply (i, j)).mul (measurable_pi_apply (i, j))
    have hXof : Measurable (fun g : Fin p × Fin 1 → ℝ => Xof g) :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply (i, j)
    exact (measurable_const.div hsqn.sqrt).smul hXof
  have hcont_lin : Continuous (fun g : Fin p × Fin 1 → ℝ => fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2) := by
    refine continuous_pi fun e => ?_
    have heq : (fun g : Fin p × Fin 1 → ℝ => (O * Xof g) e.1 e.2) =
        fun g => ∑ k : Fin p, O e.1 k * g (k, e.2) :=
      funext fun g => by simp [Matrix.mul_apply, Xof]
    rw [heq]
    exact continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply (k, e.2))
  rw [shellUnif, Measure.map_map hcont_O.measurable hmeas_norm]
  conv_rhs => rw [← gaussV_map_orth hO, Measure.map_map hmeas_norm hcont_lin.measurable]
  congr 1
  funext g
  simp only [Function.comp_def, Matrix.mul_smul]
  have hXeq : Xof (fun e : Fin p × Fin 1 => (O * Xof g) e.1 e.2) = O * Xof g := by
    ext i j; simp [Xof]
  rw [hXeq, sqn_mul_orth hO]

private lemma isProbabilityMeasure_shellUnif (p : ℕ) : IsProbabilityMeasure (shellUnif p) := by
  rw [shellUnif]
  have hmeas : Measurable (fun g : Fin p × Fin 1 → ℝ => (√(p : ℝ) / √(sqn (Xof g))) • Xof g) := by
    have hsqn : Measurable (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) := by
      have heq : (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) =
          fun g => ∑ i : Fin p, ∑ j : Fin 1, g (i, j) * g (i, j) :=
        funext fun g => by simp [sqn, frob, Xof]
      rw [heq]
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply (i, j)).mul (measurable_pi_apply (i, j))
    have hXof : Measurable (fun g : Fin p × Fin 1 → ℝ => Xof g) :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply (i, j)
    exact (measurable_const.div hsqn.sqrt).smul hXof
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance

private lemma measurable_update_mul {p M : ℕ} (i : Fin M) (O : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (fun code : Fin M → Mat p 1 => Function.update code i (O * code i)) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    have heq : (fun code : Fin M → Mat p 1 => (O * code j) a b) =
        fun code => ∑ k : Fin p, O a k * code j k b :=
      funext fun code => by simp only [Matrix.mul_apply]
    rw [heq]
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul
      ((measurable_mat_entry k b).comp (measurable_pi_apply j))
  · simp only [Function.update_of_ne hji]; exact measurable_pi_apply j

private lemma codeMeas_update_orth {p M : ℕ} (i : Fin M) {O : Matrix (Fin p) (Fin p) ℝ} (hO : Oᵀ * O = 1) :
    (codeMeas p M).map (fun code : Fin M → Mat p 1 => Function.update code i (O * code i)) = codeMeas p M := by
  have : IsProbabilityMeasure (shellUnif p) := isProbabilityMeasure_shellUnif p
  have hcont_O : Continuous (fun R : Mat p 1 => O * R) := by
    change Continuous (fun R : Fin p → Fin 1 → ℝ => fun a b => ∑ k : Fin p, O a k * R k b)
    refine continuous_pi fun a => continuous_pi fun b =>
      continuous_finsetSum Finset.univ fun k _ => continuous_const.mul ((continuous_apply b).comp (continuous_apply k))
  let F : ∀ j : Fin M, Mat p 1 → Mat p 1 := fun j R => if j = i then O * R else R
  have hF_eq : (fun code : Fin M → Mat p 1 => Function.update code i (O * code i)) =
      fun code j => F j (code j) := by
    funext code j; by_cases hji : j = i
    · subst hji; simp [F]
    · simp [F, hji]
  rw [hF_eq, codeMeas]
  have hF_meas : ∀ j : Fin M, AEMeasurable (F j) (shellUnif p) := fun j => by
    by_cases hji : j = i
    · subst hji; simp only [F, ite_true]; exact hcont_O.measurable.aemeasurable
    · simp only [F, hji, ite_false]; exact aemeasurable_id
  rw [Measure.pi_map_pi hF_meas]
  congr 1
  funext j
  by_cases hji : j = i
  · subst hji; simp only [F, ite_true]; exact shellUnif_map_orth hO
  · simp only [F, hji, ite_false]; exact Measure.map_id

private lemma ae_sqn_shellUnif {p : ℕ} (hp : 0 < p) :
    ∀ᵐ R ∂shellUnif p, sqn R = p := by
  have hmeas : Measurable (fun g : Fin p × Fin 1 → ℝ => (√(p : ℝ) / √(sqn (Xof g))) • Xof g) := by
    have hsqn : Measurable (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) := by
      have heq : (fun g : Fin p × Fin 1 → ℝ => sqn (Xof g)) =
          fun g => ∑ i : Fin p, ∑ j : Fin 1, g (i, j) * g (i, j) :=
        funext fun g => by simp [sqn, frob, Xof]
      rw [heq]
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply (i, j)).mul (measurable_pi_apply (i, j))
    have hXof : Measurable (fun g : Fin p × Fin 1 → ℝ => Xof g) :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_apply (i, j)
    exact (measurable_const.div hsqn.sqrt).smul hXof
  have hms : MeasurableSet {R : Mat p 1 | sqn R = p} := by
    have hcont : Continuous (fun R : Mat p 1 => sqn R) := by
      have heq : (fun R : Mat p 1 => sqn R) = fun R => ∑ i : Fin p, ∑ j : Fin 1, R i j * R i j :=
        funext fun R => by simp [sqn, frob]
      rw [heq]
      exact continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
        (continuous_mat_entry i j).mul (continuous_mat_entry i j)
    exact isClosed_eq hcont continuous_const |>.measurableSet
  rw [shellUnif, ae_map_iff hmeas.aemeasurable hms]
  have hne0 : ∀ᵐ g ∂(gaussV (E := Fin p × Fin 1) 1), g (⟨0, hp⟩, 0) ≠ 0 := by
    have hmp : MeasurePreserving (fun g : Fin p × Fin 1 → ℝ => g (⟨0, hp⟩, 0))
        (gaussV (E := Fin p × Fin 1) 1) (ProbabilityTheory.gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin p × Fin 1 => ProbabilityTheory.gaussianReal 0 1) (⟨0, hp⟩, 0)
    have h0 : ProbabilityTheory.gaussianReal (0 : ℝ) 1 {(0 : ℝ)} = 0 := by
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
      simp
    have hpre : (gaussV (E := Fin p × Fin 1) 1) {g | g (⟨0, hp⟩, 0) = 0} = 0 := by
      have : {g : Fin p × Fin 1 → ℝ | g (⟨0, hp⟩, 0) = 0} =
          (fun g : Fin p × Fin 1 → ℝ => g (⟨0, hp⟩, 0)) ⁻¹' {(0 : ℝ)} := rfl
      rw [this, hmp.measure_preimage (MeasurableSet.singleton 0).nullMeasurableSet, h0]
    exact ae_iff.2 (by simpa using hpre)
  filter_upwards [hne0] with g hg
  have hpos : 0 < sqn (Xof g) := by
    simp only [sqn, frob, Xof, Matrix.of_apply]
    have h1 : 0 < g (⟨0, hp⟩, 0) * g (⟨0, hp⟩, 0) := mul_self_pos.2 hg
    have h2 : g (⟨0, hp⟩, 0) * g (⟨0, hp⟩, 0) ≤
        ∑ i : Fin p, ∑ j : Fin 1, g (i, j) * g (i, j) := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg (g (i, j))) (Finset.mem_univ (⟨0, hp⟩ : Fin p)))
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (g (⟨0, hp⟩, j))) (Finset.mem_univ (0 : Fin 1))
    linarith
  have hsqn_smul : ∀ (c : ℝ) (M : Mat p 1), sqn (c • M) = c ^ 2 * sqn M := fun c M => by
    simp only [sqn, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsqn_smul, div_pow, sq_sqrt (Nat.cast_nonneg p), sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']

private lemma ae_sqn_Xlaw_mul_pos {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {R : Mat p 1} (hR : sqn R = p) :
    ∀ᵐ X ∂Xlaw n p, 0 < sqn (X * R) := by
  have hcont_X : Continuous (fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x) := by
    change Continuous (fun x : Fin n × Fin p → ℝ => fun i j => (√(p : ℝ))⁻¹ * x (i, j))
    exact continuous_pi fun i => continuous_pi fun j => continuous_const.mul (continuous_apply (i, j))
  have hcont_sqn : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => sqn (X * R)) := by
    have heq : (fun X : Matrix (Fin n) (Fin p) ℝ => sqn (X * R)) =
        fun X => ∑ i : Fin n, ∑ j : Fin 1, (∑ k : Fin p, X i k * R k j) * (∑ k : Fin p, X i k * R k j) :=
      funext fun X => by simp [sqn, frob, Matrix.mul_apply]
    rw [heq]
    refine continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ => ?_
    have hlin : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => ∑ k : Fin p, X i k * R k j) :=
      continuous_finsetSum Finset.univ fun k _ => (continuous_mat_entry i k).mul continuous_const
    exact hlin.mul hlin
  rw [Xlaw, ae_map_iff hcont_X.measurable.aemeasurable (isOpen_lt continuous_const hcont_sqn).measurableSet]
  -- Look at the (0, 0) entry of `(((√p)⁻¹ • Xof x) * R)`, which is a non-degenerate Gaussian with variance 1!
  let L : (Fin n × Fin p → ℝ) → ℝ := fun x => ∑ k : Fin p, ((√(p : ℝ))⁻¹ * R k 0) * x ((⟨0, hn⟩ : Fin n), k)
  have hL_law : (gaussV (E := Fin n × Fin p) 1).map L = ProbabilityTheory.gaussianReal 0 1 := by
    have hL_cont : Continuous L :=
      continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply ((⟨0, hn⟩ : Fin n), k))
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, integral_map hL_cont.measurable.aemeasurable (by fun_prop)]
    let w : Fin n × Fin p → ℝ := fun e => if e.1 = ⟨0, hn⟩ then t * ((√(p : ℝ))⁻¹ * R e.2 0) else 0
    have htw : ∀ x : Fin n × Fin p → ℝ, t * L x = ∑ e : Fin n × Fin p, w e * x e := fun x => by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp only [L, w, ite_true, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      · intro i _ hi; exact Finset.sum_eq_zero fun k _ => by simp [w, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [← Complex.ofReal_mul, htw]
    have hcf := FrozenCGMT.Static.integral_exp_lin_gaussV (E := Fin n × Fin p) 1 w
    simp only [NNReal.coe_one, one_mul] at hcf
    rw [hcf, ProbabilityTheory.charFun_gaussianReal]
    congr 1
    have hw2 : ∑ e : Fin n × Fin p, w e ^ 2 = t ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp only [w, ite_true]
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp
        have hRsum : ∑ k : Fin p, R k 0 ^ 2 = p := by
          have h1 : sqn R = ∑ k : Fin p, R k 0 ^ 2 := by
            simp only [sqn, frob, Fin.sum_univ_one]; simp_rw [pow_two]
          linarith
        calc ∑ k : Fin p, (t * ((√(p : ℝ))⁻¹ * R k 0)) ^ 2
            = (t ^ 2 / p) * ∑ k : Fin p, R k 0 ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_pow, mul_pow, inv_pow, sq_sqrt hp_pos.le]; ring
          _ = t ^ 2 := by rw [hRsum, div_mul_cancel₀ _ hp_pos.ne']
      · intro i _ hi; exact Finset.sum_eq_zero fun k _ => by simp [w, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hw2]; push_cast; ring
  have hL_ne0 : ∀ᵐ x ∂(gaussV (E := Fin n × Fin p) 1), L x ≠ 0 := by
    have h0 : ProbabilityTheory.gaussianReal (0 : ℝ) 1 {(0 : ℝ)} = 0 := by
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
      simp
    have hL_cont : Continuous L :=
      continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply ((⟨0, hn⟩ : Fin n), k))
    have hpre : (gaussV (E := Fin n × Fin p) 1) (L ⁻¹' {(0 : ℝ)}) = 0 := by
      rw [← Measure.map_apply hL_cont.measurable (MeasurableSet.singleton 0), hL_law, h0]
    rw [ae_iff]
    have hset : {a : Fin n × Fin p → ℝ | ¬ L a ≠ 0} = L ⁻¹' {(0 : ℝ)} := by
      ext a; exact not_not
    rw [hset]; exact hpre
  filter_upwards [hL_ne0] with x hx
  have hent : (((√(p : ℝ))⁻¹ • Xof x) * R) ⟨0, hn⟩ 0 = L x := by
    simp only [L, Matrix.mul_apply, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [sqn, frob]
  have h1 : 0 < ((((√(p : ℝ))⁻¹ • Xof x) * R) ⟨0, hn⟩ 0) * ((((√(p : ℝ))⁻¹ • Xof x) * R) ⟨0, hn⟩ 0) := by
    rw [hent]; exact mul_self_pos.2 hx
  have h2 : ((((√(p : ℝ))⁻¹ • Xof x) * R) ⟨0, hn⟩ 0) * ((((√(p : ℝ))⁻¹ • Xof x) * R) ⟨0, hn⟩ 0) ≤
      ∑ i : Fin n, ∑ j : Fin 1, (((√(p : ℝ))⁻¹ • Xof x) * R) i j * (((√(p : ℝ))⁻¹ • Xof x) * R) i j := by
    refine le_trans ?_ (Finset.single_le_sum (fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ (0 : Fin 1))
  linarith

private lemma cor_hierend_params {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) :
    B0star α γ ≤ vgam γ ^ 2 ∧ vgam γ ^ 2 < 1 ∧ A0star α γ < 1 := by
  have hα0 : 0 < α := by linarith
  have hsα : 1 < √α := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one hα
  have hsqα : √α ^ 2 = α := sq_sqrt hα0.le
  have hrpow : α ^ (-(1 / 2 : ℝ)) = (√α)⁻¹ := by rw [rpow_neg hα0.le, ← sqrt_eq_rpow]
  have hwm_pos : 0 < wm α := by
    rw [wm, hrpow]
    exact sq_pos_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hsα))
  have hwm_lt1 : wm α < 1 := by
    rw [wm, hrpow]
    have h1 : 0 < 1 - (√α)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hsα)
    have h2 : 1 - (√α)⁻¹ < 1 := by linarith [inv_pos.2 (by linarith : 0 < √α)]
    nlinarith
  have hvgam_sq : vgam γ ^ 2 = 1 - exp (-2 * γ) := by
    rw [vgam, sq_sqrt (sub_nonneg.2 (exp_le_one_iff.2 (by linarith)))]
  have hvgam_lt1 : vgam γ ^ 2 < 1 := by
    rw [hvgam_sq]; linarith [exp_pos (-2 * γ)]
  have hIrate_nonneg : ∀ y > 0, 0 ≤ Irate α y := fun y hy => by
    rw [Irate]
    have := log_le_sub_one_of_pos hy
    nlinarith
  -- Show `sq α γ ∈ Ioo (wm α) 1` and `Iq α (sq α γ) ≤ γ`
  let S : Set ℝ := {s ∈ Set.Ioo (wm α) 1 | Iq α s ≤ γ}
  have hS_bdd : BddBelow S := ⟨wm α, fun s hs => hs.1.1.le⟩
  have hS_ne : S.Nonempty := by
    have hlim : Tendsto (fun s : ℝ => Irate α s) (𝓝 1) (𝓝 0) := by
      have h0 : Irate α 1 = 0 := by simp [Irate]
      rw [← h0]
      exact (ContinuousAt.mul continuousAt_const ((continuousAt_id.sub continuousAt_const).sub
        (continuousAt_log one_ne_zero)))
    have hlt := (tendsto_order.1 hlim).2 γ hγ
    rw [Metric.eventually_nhds_iff] at hlt
    obtain ⟨δ, hδ, hδ_lt⟩ := hlt
    let ystar := 1 - α ^ (-(1 / 2 : ℝ))
    have hystar_lt1 : ystar < 1 := by dsimp only [ystar]; rw [hrpow]; linarith [inv_pos.2 (by linarith : 0 < √α)]
    let s0 := max ((1 + max (wm α) ystar) / 2) (1 - δ / 2)
    have hs0_wm : wm α < s0 := lt_of_lt_of_le (by linarith [le_max_left (wm α) ystar, hwm_lt1, hystar_lt1]) (le_max_left _ _)
    have hs0_ystar : ystar ≤ s0 := le_trans (by linarith [le_max_right (wm α) ystar, hwm_lt1, hystar_lt1]) (le_max_left _ _)
    have hs0_lt1 : s0 < 1 := max_lt (by linarith [max_lt hwm_lt1 hystar_lt1]) (by linarith)
    have hs0_dist : dist s0 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right ((1 + max (wm α) ystar) / 2) (1 - δ / 2)]
    have htw := (thm_twophase hα ⟨hs0_wm, hs0_lt1⟩).2.1
    have hrr := lem_rootrep hα ⟨hs0_wm, hs0_lt1⟩
    have hcs1 : cs α s0 = 1 := by linarith [hrr.2.2.2.2.2.1.2 hs0_ystar]
    have hIq_s0 : Iq α s0 = Irate α s0 := by
      rw [htw, hcs1, max_eq_left hs0_ystar]
      simp [Ccos]
    exact ⟨s0, ⟨hs0_wm, hs0_lt1⟩, by rw [hIq_s0]; exact (hδ_lt hs0_dist).le⟩
  have hIq_ge_Ccos : ∀ s ∈ Set.Ioo (wm α) 1, -(1 / 2) * log (cs α s) ≤ Iq α s := fun s hs => by
    have htw := (thm_twophase hα hs).2.1
    have hrr := lem_rootrep hα hs
    have hcs_pos : 0 < cs α s := hrr.1
    have hcs_le : cs α s ≤ 1 := hrr.2.1
    have hmax_pos : 0 < max s (1 - α ^ (-(1 / 2 : ℝ))) := lt_of_lt_of_le (lt_trans hwm_pos hs.1) (le_max_left _ _)
    have hC : Ccos (√(1 - cs α s)) = -(1 / 2) * log (cs α s) := by
      rw [Ccos, sq_sqrt (by linarith)]; ring_nf
    linarith [htw, hC, hIrate_nonneg _ hmax_pos]
  have hue_pos : 0 < ue α := by rw [ue]; positivity
  have hzu_ue : zu α (ue α) = wm α := by
    rw [zu, ue, wm, hrpow]
    have h1 : √α - 1 ≠ 0 := by linarith
    have h2 : √α ≠ 0 := by linarith
    field_simp [h1, h2, hα0.ne']
    nlinarith [hsqα]
  -- Lower bound on `sq α γ`: for `s` close to `wm α`, `cs α s ≤ α * ue α * (s - wm α)` is tiny so `Iq α s > γ`
  have hsq_gt_wm : wm α < sq α γ := by
    let δ := min (exp (-2 * (γ + 1)) / (α * ue α)) ((1 - α ^ (-(1 / 2 : ℝ))) - wm α)
    have hystar_gt_wm : wm α < 1 - α ^ (-(1 / 2 : ℝ)) := by
      rw [wm, hrpow]
      have h1 : 0 < 1 - (√α)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hsα)
      have h2 : 1 - (√α)⁻¹ < 1 := by linarith [inv_pos.2 (by linarith : 0 < √α)]
      nlinarith
    have hδ_pos : 0 < δ := lt_min (by positivity) (sub_pos.2 hystar_gt_wm)
    have hle : wm α + δ ≤ sq α γ := by
      refine le_csInf hS_ne fun s hs => ?_
      by_contra hlt; push Not at hlt
      have hs_lt_ystar : s < 1 - α ^ (-(1 / 2 : ℝ)) := by linarith [min_le_right (exp (-2 * (γ + 1)) / (α * ue α)) ((1 - α ^ (-(1 / 2 : ℝ))) - wm α)]
      have hus_eq : us α s = ue α := by
        rw [us]
        apply min_eq_left
        have hs_pos : 0 < s := lt_trans hwm_pos hs.1.1
        rw [ue, le_sub_iff_add_le, le_div_iff₀ hs_pos]
        have h1 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
        rw [h1]
        have h2 : s < (√α - 1) / √α := by
          rw [hrpow] at hs_lt_ystar
          have : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
          linarith
        have h3 : s * √α < √α - 1 := (lt_div_iff₀ (by linarith : 0 < √α)).1 h2
        have h4 : √α / (√α - 1) * s < 1 := by
          rw [div_mul_eq_mul_div, div_lt_one (by linarith : 0 < √α - 1)]; linarith
        linarith
      have hcs_eq : cs α s = α * ue α * (s - wm α) := by rw [cs, hus_eq, hzu_ue]
      have hcs_lt : cs α s < exp (-2 * (γ + 1)) := by
        rw [hcs_eq]
        have hswm : s - wm α < exp (-2 * (γ + 1)) / (α * ue α) := by
          linarith [min_le_left (exp (-2 * (γ + 1)) / (α * ue α)) ((1 - α ^ (-(1 / 2 : ℝ))) - wm α)]
        exact (lt_div_iff₀' (mul_pos hα0 hue_pos)).1 hswm
      have hcs_pos : 0 < cs α s := (lem_rootrep hα hs.1).1
      have hlog : log (cs α s) < -2 * (γ + 1) := by
        rw [← log_exp (-2 * (γ + 1))]; exact log_lt_log hcs_pos hcs_lt
      have hIq_ge := hIq_ge_Ccos s hs.1
      linarith [hs.2]
    linarith
  have hsq_lt1 : sq α γ < 1 := by
    obtain ⟨s0, hs0⟩ := hS_ne
    exact lt_of_le_of_lt (csInf_le hS_bdd hs0) hs0.1.2
  have hsq_mem : sq α γ ∈ Set.Ioo (wm α) 1 := ⟨hsq_gt_wm, hsq_lt1⟩
  -- Continuity of `Iq α` on `Ioo (wm α) 1` implies `Iq α (sq α γ) ≤ γ`
  have hIq_cont : ContinuousOn (Iq α) (Set.Ioo (wm α) 1) := by
    have hcont_cs : ContinuousOn (cs α) (Set.Ioo (wm α) 1) := by
      have hus_cont : ContinuousOn (us α) (Set.Ioo (wm α) 1) :=
        (continuousOn_const : ContinuousOn (fun _ : ℝ => ue α) (Set.Ioo (wm α) 1)).inf
          (((continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (wm α) 1)).div
            continuousOn_id fun s hs => (lt_trans hwm_pos hs.1).ne').sub continuousOn_const)
      have hzu_cont : ContinuousOn (fun s => zu α (us α s)) (Set.Ioo (wm α) 1) := by
        have hpos : ∀ s ∈ Set.Ioo (wm α) 1, 0 < us α s := fun s hs => by
          rw [us]; exact lt_min hue_pos (sub_pos.2 ((one_lt_div (lt_trans hwm_pos hs.1)).2 hs.2))
        refine ContinuousOn.sub ?_ ?_
        · exact continuousOn_const.div (continuousOn_const.add hus_cont) fun s hs => (by linarith [hpos s hs] : 1 + us α s ≠ 0)
        · exact continuousOn_const.div (continuousOn_const.mul hus_cont) fun s hs => (mul_pos hα0 (hpos s hs)).ne'
      exact (continuousOn_const.mul hus_cont).mul (continuousOn_id.sub hzu_cont)
    have hcont_rhs : ContinuousOn (fun s => -(1 / 2) * log (cs α s) + Irate α (max s (1 - α ^ (-(1 / 2 : ℝ))))) (Set.Ioo (wm α) 1) := by
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.mul (hcont_cs.log fun s hs => (lem_rootrep hα hs).1.ne')
      · have hmax_cont : ContinuousOn (fun s => max s (1 - α ^ (-(1 / 2 : ℝ)))) (Set.Ioo (wm α) 1) :=
          continuousOn_id.sup continuousOn_const
        have hmax_pos : ∀ s ∈ Set.Ioo (wm α) 1, 0 < max s (1 - α ^ (-(1 / 2 : ℝ))) := fun s hs =>
          lt_of_lt_of_le (lt_trans hwm_pos hs.1) (le_max_left _ _)
        exact continuousOn_const.mul ((hmax_cont.sub continuousOn_const).sub (hmax_cont.log fun s hs => (hmax_pos s hs).ne'))
    refine hcont_rhs.congr fun s hs => ?_
    have htw := (thm_twophase hα hs).2.1
    have hcs_le := (lem_rootrep hα hs).2.1
    rw [htw, Ccos, sq_sqrt (by linarith)]; ring_nf
  have hIq_sq_le : Iq α (sq α γ) ≤ γ := by
    by_contra hgt; push Not at hgt
    have hopen := hIq_cont.continuousAt (isOpen_Ioo.mem_nhds hsq_mem)
    have hev := (tendsto_order.1 hopen).1 γ hgt
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_gt⟩ := hev
    obtain ⟨s, hs, hs_lt⟩ := Real.lt_sInf_add_pos hS_ne hδ
    change s < sq α γ + δ at hs_lt
    have hs_ge : sq α γ ≤ s := csInf_le hS_bdd hs
    have hdist : dist s (sq α γ) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    linarith [hδ_gt hdist, hs.2]
  -- Now `B0star α γ = 1 - cs α (sq α γ)`
  have hB0_eq : B0star α γ = 1 - cs α (sq α γ) := rfl
  have hcs_pos : 0 < cs α (sq α γ) := (lem_rootrep hα hsq_mem).1
  have hcs_le : cs α (sq α γ) ≤ 1 := (lem_rootrep hα hsq_mem).2.1
  have hB0_le : B0star α γ ≤ vgam γ ^ 2 := by
    rw [hB0_eq, hvgam_sq]
    have h1 : -(1 / 2) * log (cs α (sq α γ)) ≤ γ := le_trans (hIq_ge_Ccos _ hsq_mem) hIq_sq_le
    have h2 : -2 * γ ≤ log (cs α (sq α γ)) := by linarith
    have h3 : exp (-2 * γ) ≤ cs α (sq α γ) := by
      rw [← exp_log hcs_pos]; exact exp_le_exp.2 h2
    linarith
  -- Finally `A0star α γ < 1`
  have hA0_lt1 : A0star α γ < 1 := by
    by_cases hwin : 1 - α ^ (-(1 / 2 : ℝ)) ≤ sq α γ
    · have hcs1 : cs α (sq α γ) = 1 := by linarith [(lem_rootrep hα hsq_mem).2.2.2.2.2.1.2 hwin]
      have hB0_zero : B0star α γ = 0 := by rw [hB0_eq, hcs1, sub_self]
      rw [A0star, hB0_zero, zero_div]; exact zero_lt_one
    · push Not at hwin
      have hus_eq : us α (sq α γ) = ue α := by
        rw [us]
        apply min_eq_left
        have hs_pos : 0 < sq α γ := lt_trans hwm_pos hsq_mem.1
        rw [ue, le_sub_iff_add_le, le_div_iff₀ hs_pos]
        have h1 : 1 / (√α - 1) + 1 = √α / (√α - 1) := by field_simp [(by linarith : √α - 1 ≠ 0)]; ring
        rw [h1]
        have h2 : sq α γ < (√α - 1) / √α := by
          rw [hrpow] at hwin
          have : 1 - (√α)⁻¹ = (√α - 1) / √α := by field_simp [(by linarith : √α ≠ 0)]
          linarith
        have h3 : sq α γ * √α < √α - 1 := (lt_div_iff₀ (by linarith : 0 < √α)).1 h2
        have h4 : √α / (√α - 1) * sq α γ < 1 := by
          rw [div_mul_eq_mul_div, div_lt_one (by linarith : 0 < √α - 1)]; linarith
        linarith
      have h1B0 : 1 - B0star α γ = α * ue α * (sq α γ - wm α) := by
        rw [B0star, hus_eq, hzu_ue]; ring
      have hsz_pos : 0 < sq α γ - wm α := sub_pos.2 hsq_mem.1
      have hk1B0 : kstar α γ * (1 - B0star α γ) = √(sq α γ) * ue α := by
        rw [kstar, h1B0, hus_eq, hzu_ue]
        field_simp [hα0.ne', hsz_pos.ne']
      have hαwmue : α * wm α * ue α ^ 2 = 1 := by
        rw [wm, ue, hrpow]
        have h1 : √α - 1 ≠ 0 := by linarith
        have h2 : √α ≠ 0 := by linarith
        field_simp [h1, h2]
        nlinarith [hsqα]
      have hA0_eq : A0star α γ = B0star α γ * wm α / sq α γ := by
        rw [A0star]
        have hden : α * kstar α γ ^ 2 * (1 - B0star α γ) ^ 2 = α * (kstar α γ * (1 - B0star α γ)) ^ 2 := by ring
        rw [hden, hk1B0, mul_pow, sq_sqrt (lt_trans hwm_pos hsq_mem.1).le]
        have hden_pos : 0 < α * (sq α γ * ue α ^ 2) := mul_pos hα0 (mul_pos (lt_trans hwm_pos hsq_mem.1) (sq_pos_of_pos hue_pos))
        rw [div_eq_div_iff hden_pos.ne' (lt_trans hwm_pos hsq_mem.1).ne']
        have : B0star α γ * wm α * (α * (sq α γ * ue α ^ 2)) = B0star α γ * sq α γ * (α * wm α * ue α ^ 2) := by ring
        rw [this, hαwmue, mul_one]
      rw [hA0_eq, div_lt_one (lt_trans hwm_pos hsq_mem.1)]
      have hB0_lt1 : B0star α γ < 1 := by rw [hB0_eq]; linarith
      nlinarith [hsq_mem.1]
  exact ⟨hB0_le, hvgam_lt1, hA0_lt1⟩

private def pw0Def {n p M : ℕ} (lam : ℝ) (code : Fin M → Mat p 1) (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin M) : ℝ :=
  exp (-lam * √(n : ℝ) * √(sqn (X * code i))) / ∑ i'', exp (-lam * √(n : ℝ) * √(sqn (X * code i'')))

set_option maxHeartbeats 800000 in
/-- **`cor:hierend`** (wrong sign at `t = 1` for the pure code). With the inner level at zero temperature,
`p_d = E⟨𝟙(R¹ = R²)⟩^orig > 0` and `c = E⟨Γ_LΓ_R | R¹ ≠ R²⟩^orig ≥ 0`:
`Σ_{j=0}^r (ζ_{j+1} − ζ_j) E⟨(Γ_L − A_j)(Γ_R − B_j)⟩^orig
  = Σ_{j<r} (ζ_{j+1} − ζ_j)[p_d(1−A_j)(1−B_j) + (1−p_d)(A_jB_j + c)] + (1 − ζ_r)(1 − p_d)(A_r + c)`.
It is `> 0` whenever `A_j ≤ 1` for all `j < r` and some `j < r` has `ζ_{j+1} > ζ_j`, `A_j < 1`, `B_j < 1`. At the optimal
parameters of `thm:hiersupinf`, `B₀* ≤ v_γ² < 1` and `A₀* < 1`. -/
theorem cor_hierend {α γ : ℝ} {n p r : ℕ} (hα : 1 < α) (hγ : 0 < γ) (hn : 0 < n) (hp : 0 < p) {A B κ : ℕ → ℝ}
    (hP : CascParams r A B κ) {lam : ℝ} (hlam : κ r < lam) :
    let pd := orig0 γ lam n p fun _ _ i i' => if i = i' then 1 else 0
    let c := orig0 γ lam n p (fun code X i i' => if i = i' then 0 else gL0 code X i i' * gR0 code i i') / (1 - pd)
    let ζ := zetaC r κ lam
    let S := ∑ j ∈ range (r + 1), (ζ (j + 1) - ζ j) *
      orig0 γ lam n p fun code X i i' => (gL0 code X i i' - A j) * (gR0 code i i' - B j)
    0 < pd ∧ 0 ≤ c ∧
    S = ∑ j ∈ range r, (ζ (j + 1) - ζ j) * (pd * (1 - A j) * (1 - B j) + (1 - pd) * (A j * B j + c)) +
      (1 - ζ r) * (1 - pd) * (A r + c) ∧
    ((∀ j < r, A j ≤ 1) → (∃ j < r, ζ j < ζ (j + 1) ∧ A j < 1 ∧ B j < 1) → 0 < S) ∧
    B0star α γ ≤ vgam γ ^ 2 ∧ vgam γ ^ 2 < 1 ∧ A0star α γ < 1 := by
  intro pd c ζ S
  set M := Mcode γ p
  have hM2 : 2 ≤ M := by
    have hgp : 0 < γ * (p : ℝ) := mul_pos hγ (Nat.cast_pos.2 hp)
    have hexp : (1 : ℝ) < exp (γ * (p : ℝ)) := one_lt_exp_iff.2 hgp
    have hlt : 1 < M := by
      rw [show M = ⌈exp (γ * (p : ℝ))⌉₊ from rfl, Nat.lt_ceil]; simpa using hexp
    omega
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  have : IsProbabilityMeasure (shellUnif p) := isProbabilityMeasure_shellUnif p
  have : IsProbabilityMeasure (codeMeas p M) := by rw [codeMeas]; infer_instance
  have : IsProbabilityMeasure (Xlaw n p) := by
    rw [Xlaw]
    have hcont : Continuous (fun x : Fin n × Fin p → ℝ => (√(p : ℝ))⁻¹ • Xof x) := by
      change Continuous (fun x : Fin n × Fin p → ℝ => fun i j => (√(p : ℝ))⁻¹ * x (i, j))
      exact continuous_pi fun i => continuous_pi fun j => continuous_const.mul (continuous_apply (i, j))
    exact (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 inferInstance
  let pw0 : (Fin M → Mat p 1) → Matrix (Fin n) (Fin p) ℝ → Fin M → ℝ := pw0Def lam
  have hpw0_pos : ∀ code X i, 0 < pw0 code X i := fun code X i =>
    div_pos (exp_pos _) (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)
  have hpw0_sum : ∀ code X, ∑ i : Fin M, pw0 code X i = 1 := fun code X => by
    simp only [pw0, pw0Def, ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne'
  have hpw0_le1 : ∀ code X i, pw0 code X i ≤ 1 := fun code X i => by
    rw [← hpw0_sum code X]
    exact Finset.single_le_sum (fun j _ => (hpw0_pos code X j).le) (Finset.mem_univ i)
  -- Measurability helpers for `pw0`, `gL0`, `gR0`
  have hsqn_meas : ∀ i : Fin M, Measurable (fun (p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ) =>
      sqn (p'.2 * p'.1 i)) := fun i => by
    have heq : (fun (p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ) => sqn (p'.2 * p'.1 i)) =
        fun p' => ∑ a : Fin n, ∑ b : Fin 1, (∑ k : Fin p, p'.2 a k * p'.1 i k b) * (∑ k : Fin p, p'.2 a k * p'.1 i k b) :=
      funext fun p' => by simp only [sqn, frob, Matrix.mul_apply]
    rw [heq]
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    have hlin : Measurable (fun (p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ) =>
        ∑ k : Fin p, p'.2 a k * p'.1 i k b) :=
      Finset.measurable_sum _ fun k _ =>
        ((measurable_mat_entry a k).comp measurable_snd).mul
          ((measurable_mat_entry k b).comp ((measurable_pi_apply i).comp measurable_fst))
    exact hlin.mul hlin
  have hpw0_meas : ∀ i : Fin M, Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ => pw0 p'.1 p'.2 i) := fun i => by
    dsimp only [pw0, pw0Def]
    refine (measurable_const.mul (hsqn_meas i).sqrt).exp.div ?_
    exact Finset.measurable_sum _ fun j _ => (measurable_const.mul (hsqn_meas j).sqrt).exp
  have hgL0_meas : ∀ i i' : Fin M, Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ => gL0 p'.1 p'.2 i i') := fun i i' => by
    have hnum : Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ => frob (p'.2 * p'.1 i) (p'.2 * p'.1 i')) := by
      have heq : (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ => frob (p'.2 * p'.1 i) (p'.2 * p'.1 i')) =
          fun p' => ∑ a : Fin n, ∑ b : Fin 1, (∑ k : Fin p, p'.2 a k * p'.1 i k b) * (∑ k : Fin p, p'.2 a k * p'.1 i' k b) :=
        funext fun p' => by simp only [frob, Matrix.mul_apply]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun a _ => Finset.measurable_sum Finset.univ fun b _ => Measurable.mul ?_ ?_
      · exact Finset.measurable_sum Finset.univ fun k _ =>
          ((measurable_mat_entry a k).comp measurable_snd).mul
            ((measurable_mat_entry k b).comp ((measurable_pi_apply i).comp measurable_fst))
      · exact Finset.measurable_sum Finset.univ fun k _ =>
          ((measurable_mat_entry a k).comp measurable_snd).mul
            ((measurable_mat_entry k b).comp ((measurable_pi_apply i').comp measurable_fst))
    dsimp only [gL0]
    exact hnum.div ((hsqn_meas i).sqrt.mul (hsqn_meas i').sqrt)
  have hgR0_meas : ∀ i i' : Fin M, Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ => gR0 p'.1 i i') := fun i i' => by
    have heq : (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ => gR0 p'.1 i i') =
        fun (p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ) => (∑ k : Fin p, ∑ b : Fin 1, p'.1 i k b * p'.1 i' k b) / p :=
      funext fun p' => by simp only [gR0, frob]
    rw [heq]
    have hnum : Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
        ∑ k : Fin p, ∑ b : Fin 1, p'.1 i k b * p'.1 i' k b) :=
      Finset.measurable_sum Finset.univ fun k _ => Finset.measurable_sum Finset.univ fun b _ =>
        ((measurable_mat_entry k b).comp ((measurable_pi_apply i).comp measurable_fst)).mul
          ((measurable_mat_entry k b).comp ((measurable_pi_apply i').comp measurable_fst))
    exact hnum.div_const _
  -- Cauchy-Schwarz bounds: `|gL0| ≤ 1` everywhere, and `|gR0| ≤ 1` a.e.
  have hgL0_abs : ∀ (code : Fin M → Mat p 1) (X : Matrix (Fin n) (Fin p) ℝ) (i i' : Fin M), |gL0 code X i i'| ≤ 1 := fun code X i i' => by
    rw [gL0]
    by_cases h0 : √(sqn (X * code i)) * √(sqn (X * code i')) = 0
    · rw [h0, div_zero, abs_zero]; exact zero_le_one
    · rw [abs_div, abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)),
        div_le_one (lt_of_le_of_ne (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (Ne.symm h0))]
      have hcs : (frob (X * code i) (X * code i')) ^ 2 ≤ sqn (X * code i) * sqn (X * code i') := by
        simp only [sqn, frob, Fin.sum_univ_one]
        simp_rw [← pow_two]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => (X * code i) a 0) (fun a => (X * code i') a 0)
      have hsqn_nn : ∀ M' : Mat n 1, 0 ≤ sqn M' := fun M' => by
        simp only [sqn, frob]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hsq : |frob (X * code i) (X * code i')| ^ 2 ≤ (√(sqn (X * code i)) * √(sqn (X * code i'))) ^ 2 := by
        rw [sq_abs, mul_pow, sq_sqrt (hsqn_nn _), sq_sqrt (hsqn_nn _)]
        exact hcs
      nlinarith [abs_nonneg (frob (X * code i) (X * code i')), mul_nonneg (sqrt_nonneg (sqn (X * code i))) (sqrt_nonneg (sqn (X * code i')))]
  have hae_code : ∀ᵐ code ∂codeMeas p M, ∀ i : Fin M, sqn (code i) = p := by
    rw [ae_all_iff]
    intro i
    have hmp : MeasurePreserving (fun code : Fin M → Mat p 1 => code i) (codeMeas p M) (shellUnif p) :=
      measurePreserving_eval (fun _ : Fin M => shellUnif p) i
    exact hmp.quasiMeasurePreserving.ae (ae_sqn_shellUnif hp)
  have hgR0_abs_ae : ∀ (code : Fin M → Mat p 1), (∀ i, sqn (code i) = p) → ∀ (i i' : Fin M), |gR0 code i i'| ≤ 1 := fun code hc i i' => by
    rw [gR0, abs_div, abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p), div_le_one (Nat.cast_pos.2 hp)]
    have hcs : (frob (code i) (code i')) ^ 2 ≤ sqn (code i) * sqn (code i') := by
      simp only [sqn, frob, Fin.sum_univ_one]
      simp_rw [← pow_two]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => code i a 0) (fun a => code i' a 0)
    rw [hc i, hc i', ← pow_two] at hcs
    nlinarith [sq_abs (frob (code i) (code i')), abs_nonneg (frob (code i) (code i')), Nat.cast_nonneg (α := ℝ) p]
  -- 1. `0 < pd` and `pd < 1`
  have hpd_ge : (1 : ℝ) / M ≤ pd := by
    have hpt : ∀ code X, (1 : ℝ) / M ≤ ∑ i : Fin M, ∑ i' : Fin M, pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0) := fun code X => by
      have hdiag : (∑ i : Fin M, ∑ i' : Fin M, pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0)) =
          ∑ i : Fin M, pw0 code X i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [pow_two]
      rw [hdiag]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M)) (fun _ => (1 : ℝ)) (fun i => pw0 code X i)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hpw0_sum code X] at hcs
      exact (div_le_iff₀' (Nat.cast_pos.2 hM_pos)).2 hcs
    have hint_in : ∀ code, Integrable (fun X => ∑ i : Fin M, ∑ i' : Fin M,
        pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0)) (Xlaw n p) := fun code => by
      have hmeas : Measurable (fun X => ∑ i : Fin M, ∑ i' : Fin M,
          pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0)) :=
        Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun i' _ =>
          (((hpw0_meas i).comp (measurable_const.prodMk measurable_id)).mul
            ((hpw0_meas i').comp (measurable_const.prodMk measurable_id))).mul measurable_const
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => by
        split_ifs <;> nlinarith [hpw0_pos code X i, hpw0_pos code X i'])]
      calc ∑ i : Fin M, ∑ i' : Fin M, pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0)
          ≤ ∑ i : Fin M, ∑ i' : Fin M, pw0 code X i * pw0 code X i' :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => by
              split_ifs <;> nlinarith [hpw0_pos code X i, hpw0_pos code X i']
        _ = (∑ i : Fin M, pw0 code X i) * (∑ i' : Fin M, pw0 code X i') := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = 1 := by rw [hpw0_sum, mul_one]
    have hint_out : Integrable (fun code => ∫ X, ∑ i : Fin M, ∑ i' : Fin M,
        pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0) ∂Xlaw n p) (codeMeas p M) := by
      have hprod_int : Integrable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
          ∑ i : Fin M, ∑ i' : Fin M, pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (if i = i' then 1 else 0))
          ((codeMeas p M).prod (Xlaw n p)) := by
        have hmeas : Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
            ∑ i : Fin M, ∑ i' : Fin M, pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (if i = i' then 1 else 0)) :=
          Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun i' _ =>
            ((hpw0_meas i).mul (hpw0_meas i')).mul measurable_const
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p' => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => by
          split_ifs <;> nlinarith [hpw0_pos p'.1 p'.2 i, hpw0_pos p'.1 p'.2 i'])]
        calc ∑ i : Fin M, ∑ i' : Fin M, pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (if i = i' then 1 else 0)
            ≤ ∑ i : Fin M, ∑ i' : Fin M, pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => by
                split_ifs <;> nlinarith [hpw0_pos p'.1 p'.2 i, hpw0_pos p'.1 p'.2 i']
          _ = 1 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hpw0_sum, mul_one]
      exact hprod_int.integral_prod_left
    calc (1 : ℝ) / M = ∫ _, (1 : ℝ) / M ∂codeMeas p M := by simp [Measure.real]
      _ ≤ ∫ code, (∫ X, ∑ i : Fin M, ∑ i' : Fin M,
            pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0) ∂Xlaw n p) ∂codeMeas p M := by
          refine integral_mono (integrable_const _) hint_out fun code => ?_
          calc (1 : ℝ) / M = ∫ _, (1 : ℝ) / M ∂Xlaw n p := by simp [Measure.real]
            _ ≤ _ := integral_mono (integrable_const _) (hint_in code) (hpt code)
      _ = pd := rfl
  have hpd_pos : 0 < pd := lt_of_lt_of_le (by positivity) hpd_ge
  have hpd_lt1 : pd < 1 := by
    have hstrict : ∀ code X, 0 < 1 - ∑ i : Fin M, ∑ i' : Fin M,
        pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0) := fun code X => by
      have h1 : (1 : ℝ) = ∑ i : Fin M, ∑ i' : Fin M, pw0 code X i * pw0 code X i' := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hpw0_sum, mul_one]
      have hdiff : 1 - ∑ i : Fin M, ∑ i' : Fin M, pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0) =
          ∑ i : Fin M, ∑ i' : Fin M, (pw0 code X i * pw0 code X i' - pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0)) := by
        conv_lhs => arg 1; rw [h1]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
      rw [hdiff]
      have h01 : (⟨0, hM_pos⟩ : Fin M) ≠ ⟨1, by omega⟩ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
      refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨0, hM_pos⟩, Finset.mem_univ _, ?_⟩
      · exact Finset.sum_nonneg fun i' _ => by split_ifs <;> nlinarith [hpw0_pos code X i, hpw0_pos code X i']
      · refine Finset.sum_pos' (fun i' _ => by split_ifs <;> nlinarith [hpw0_pos code X ⟨0, hM_pos⟩, hpw0_pos code X i'])
          ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [h01, ↓reduceIte, mul_zero, sub_zero]
        exact mul_pos (hpw0_pos code X _) (hpw0_pos code X _)
    let g_off : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ → ℝ := fun p' =>
      1 - ∑ i : Fin M, ∑ i' : Fin M, pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (if i = i' then 1 else 0)
    have hprod_int : Integrable g_off ((codeMeas p M).prod (Xlaw n p)) := by
      have hsum_m : Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
          ∑ i : Fin M, ∑ i' : Fin M, pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (if i = i' then 1 else 0)) :=
        Finset.measurable_sum Finset.univ fun i _ => Finset.measurable_sum Finset.univ fun i' _ =>
          ((hpw0_meas i).mul (hpw0_meas i')).mul measurable_const
      have hmeas : Measurable g_off := measurable_const.sub hsum_m
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p' => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hstrict p'.1 p'.2).le]
      have hnn : 0 ≤ ∑ i : Fin M, ∑ i' : Fin M, pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (if i = i' then 1 else 0) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => by
          split_ifs <;> nlinarith [hpw0_pos p'.1 p'.2 i, hpw0_pos p'.1 p'.2 i']
      linarith
    have hpos_int : 0 < ∫ p', g_off p' ∂((codeMeas p M).prod (Xlaw n p)) := by
      have hg_nn : 0 ≤ g_off := fun p' => (hstrict p'.1 p'.2).le
      refine (integral_pos_iff_support_of_nonneg hg_nn hprod_int).2 ?_
      have hsupp : Function.support g_off = Set.univ := by
        ext p'; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact (hstrict p'.1 p'.2).ne'
      rw [hsupp, measure_univ]
      exact zero_lt_one
    have hprod_eq : ∫ p', g_off p' ∂((codeMeas p M).prod (Xlaw n p)) = 1 - pd := by
      rw [MeasureTheory.integral_prod g_off hprod_int]
      have hsub_int : ∀ code, Integrable (fun X => ∑ i : Fin M, ∑ i' : Fin M,
          pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0)) (Xlaw n p) := fun code => by
        have hmeas : Measurable (fun X => ∑ i : Fin M, ∑ i' : Fin M,
            pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0)) :=
          Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun i' _ =>
            (((hpw0_meas i).comp (measurable_const.prodMk measurable_id)).mul
              ((hpw0_meas i').comp (measurable_const.prodMk measurable_id))).mul measurable_const
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun X => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => by
          split_ifs <;> nlinarith [hpw0_pos code X i, hpw0_pos code X i'])]
        calc ∑ i : Fin M, ∑ i' : Fin M, pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0)
            ≤ ∑ i : Fin M, ∑ i' : Fin M, pw0 code X i * pw0 code X i' :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => by
                split_ifs <;> nlinarith [hpw0_pos code X i, hpw0_pos code X i']
          _ = 1 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hpw0_sum, mul_one]
      have hinner : ∀ code, (∫ X, g_off (code, X) ∂Xlaw n p) =
          1 - ∫ X, ∑ i : Fin M, ∑ i' : Fin M,
            pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0) ∂Xlaw n p := fun code => by
        dsimp only [g_off]
        rw [integral_sub (integrable_const _) (hsub_int code)]; simp [Measure.real]
      simp_rw [hinner]
      have hout_int : Integrable (fun code => ∫ X, ∑ i : Fin M, ∑ i' : Fin M,
          pw0 code X i * pw0 code X i' * (if i = i' then 1 else 0) ∂Xlaw n p) (codeMeas p M) := by
        have h1 : Integrable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ => 1 - g_off p')
            ((codeMeas p M).prod (Xlaw n p)) := (integrable_const (1 : ℝ)).sub hprod_int
        have heq : (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
            ∑ i : Fin M, ∑ i' : Fin M, pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (if i = i' then 1 else 0)) =
            fun p' => 1 - g_off p' := by
          funext p'; dsimp only [g_off]; ring
        rw [← heq] at h1
        exact h1.integral_prod_left
      rw [integral_sub (integrable_const _) hout_int, integral_const, smul_eq_mul, mul_one]
      have hprob1 : (codeMeas p M).real Set.univ = 1 := by simp [Measure.real]
      rw [hprob1]
      rfl
    linarith
  -- Helper: joint integrability on `(codeMeas p M).prod (Xlaw n p)` for any a.e.-bounded measurable `F`
  have hint_term : ∀ (F : (Fin M → Mat p 1) → Matrix (Fin n) (Fin p) ℝ → Fin M → Fin M → ℝ) (K : ℝ),
      (∀ i i', Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ => F p'.1 p'.2 i i')) →
      (∀ code, (∀ i, sqn (code i) = p) → ∀ X i i', |F code X i i'| ≤ K) →
      ∀ i i', Integrable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
        pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i') ((codeMeas p M).prod (Xlaw n p)) := fun F K hFm hFb i i' => by
    have hmeas : Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
        pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i') :=
      ((hpw0_meas i).mul (hpw0_meas i')).mul (hFm i i')
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max K 0) ?_
    have hae_prod : ∀ᵐ p' ∂((codeMeas p M).prod (Xlaw n p)), ∀ j : Fin M, sqn (p'.1 j) = p :=
      Measure.quasiMeasurePreserving_fst.ae hae_code
    filter_upwards [hae_prod] with p' hp'
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hpw0_pos _ _ _).le, abs_of_nonneg (hpw0_pos _ _ _).le]
    have h1 : pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' ≤ 1 := by nlinarith [hpw0_pos p'.1 p'.2 i, hpw0_pos p'.1 p'.2 i', hpw0_le1 p'.1 p'.2 i, hpw0_le1 p'.1 p'.2 i']
    calc pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * |F p'.1 p'.2 i i'|
        ≤ 1 * |F p'.1 p'.2 i i'| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |F p'.1 p'.2 i i'| := one_mul _
      _ ≤ K := hFb p'.1 hp' p'.2 i i'
      _ ≤ max K 0 := le_max_left _ _
  -- Helper: pull sums out of `orig0`
  have horig0_sum : ∀ (F : (Fin M → Mat p 1) → Matrix (Fin n) (Fin p) ℝ → Fin M → Fin M → ℝ) (K : ℝ),
      (∀ i i', Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ => F p'.1 p'.2 i i')) →
      (∀ code, (∀ i, sqn (code i) = p) → ∀ X i i', |F code X i i'| ≤ K) →
      orig0 γ lam n p F = ∑ i : Fin M, ∑ i' : Fin M,
        ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i' ∂((codeMeas p M).prod (Xlaw n p)) := fun F K hFm hFb => by
    have hsum_int : Integrable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
        ∑ i : Fin M, ∑ i' : Fin M, pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i')
        ((codeMeas p M).prod (Xlaw n p)) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hint_term F K hFm hFb i i'
    rw [orig0]
    have h1 : (∫ code, ∫ X, ∑ i : Fin M, ∑ i' : Fin M,
          pw0 code X i * pw0 code X i' * F code X i i' ∂Xlaw n p ∂codeMeas p M) =
        ∫ p', ∑ i : Fin M, ∑ i' : Fin M, pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i'
          ∂((codeMeas p M).prod (Xlaw n p)) :=
      (MeasureTheory.integral_prod _ hsum_int).symm
    change (∫ code, ∫ X, ∑ i : Fin M, ∑ i' : Fin M,
        pw0 code X i * pw0 code X i' * F code X i i' ∂Xlaw n p ∂codeMeas p M) = _
    rw [h1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hint_term F K hFm hFb i i']
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finsetSum _ fun i' _ => hint_term F K hFm hFb i i'
  -- 2. `0 ≤ c` (by sign-flip averaging in the eigenbasis of `Xᵀ * X`)
  have hc_num_nonneg : 0 ≤ orig0 γ lam n p (fun code X i i' => if i = i' then 0 else gL0 code X i i' * gR0 code i i') := by
    have hFm : ∀ i i' : Fin M, Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
        if i = i' then (0 : ℝ) else gL0 p'.1 p'.2 i i' * gR0 p'.1 i i') := fun i i' => by
      by_cases h : i = i'
      · simp [h]
      · simp only [h, ↓reduceIte]; exact (hgL0_meas i i').mul (hgR0_meas i i')
    have hFb : ∀ code, (∀ i, sqn (code i) = p) → ∀ X (i i' : Fin M),
        |if i = i' then (0 : ℝ) else gL0 code X i i' * gR0 code i i'| ≤ 1 := fun code hc X i i' => by
      split_ifs
      · simp
      · rw [abs_mul]; nlinarith [hgL0_abs code X i i', hgR0_abs_ae code hc i i', abs_nonneg (gL0 code X i i'), abs_nonneg (gR0 code i i')]
    rw [horig0_sum _ 1 hFm hFb]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => ?_
    by_cases hii' : i = i'
    · simp [hii']
    simp only [hii', ↓reduceIte]
    have hint_ii' := hint_term _ 1 hFm hFb i i'
    simp only [hii', ↓reduceIte] at hint_ii'
    rw [MeasureTheory.integral_prod_symm _ hint_ii']
    refine integral_nonneg fun X => ?_
    have hsqn_X_meas : ∀ j : Fin M, Measurable (fun code : Fin M → Mat p 1 => sqn (X * code j)) := fun j => by
      have heq : (fun code : Fin M → Mat p 1 => sqn (X * code j)) =
          fun code => ∑ a : Fin n, ∑ b : Fin 1, (∑ k : Fin p, X a k * code j k b) * (∑ k : Fin p, X a k * code j k b) :=
        funext fun code => by simp only [sqn, frob, Matrix.mul_apply]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun a _ => Finset.measurable_sum Finset.univ fun b _ => ?_
      have hlin : Measurable (fun code : Fin M → Mat p 1 => ∑ k : Fin p, X a k * code j k b) :=
        Finset.measurable_sum Finset.univ fun k _ =>
          measurable_const.mul ((measurable_mat_entry k b).comp (measurable_pi_apply j))
      exact hlin.mul hlin
    have hpw0_X_meas : ∀ j : Fin M, Measurable (fun code : Fin M → Mat p 1 => pw0 code X j) := fun j => by
      dsimp only [pw0, pw0Def]
      exact (measurable_const.mul (hsqn_X_meas j).sqrt).exp.div
        (Finset.measurable_sum Finset.univ fun l _ => (measurable_const.mul (hsqn_X_meas l).sqrt).exp)
    have hgL0_X_meas : Measurable (fun code : Fin M → Mat p 1 => gL0 code X i i') := by
      have hnum : Measurable (fun code : Fin M → Mat p 1 => frob (X * code i) (X * code i')) := by
        have heq : (fun code : Fin M → Mat p 1 => frob (X * code i) (X * code i')) =
            fun code => ∑ a : Fin n, ∑ b : Fin 1, (∑ k : Fin p, X a k * code i k b) * (∑ k : Fin p, X a k * code i' k b) :=
          funext fun code => by simp only [frob, Matrix.mul_apply]
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun a _ => Finset.measurable_sum Finset.univ fun b _ => Measurable.mul ?_ ?_
        · exact Finset.measurable_sum Finset.univ fun k _ =>
            measurable_const.mul ((measurable_mat_entry k b).comp (measurable_pi_apply i))
        · exact Finset.measurable_sum Finset.univ fun k _ =>
            measurable_const.mul ((measurable_mat_entry k b).comp (measurable_pi_apply i'))
      dsimp only [gL0]
      exact hnum.div ((hsqn_X_meas i).sqrt.mul (hsqn_X_meas i').sqrt)
    have hgR0_X_meas : Measurable (fun code : Fin M → Mat p 1 => gR0 code i i') := by
      have heq : (fun code : Fin M → Mat p 1 => gR0 code i i') =
          fun (code : Fin M → Mat p 1) => (∑ k : Fin p, ∑ b : Fin 1, code i k b * code i' k b) / p :=
        funext fun code => by simp only [gR0, frob]
      rw [heq]
      exact (Finset.measurable_sum Finset.univ fun k _ => Finset.measurable_sum Finset.univ fun b _ =>
        ((measurable_mat_entry k b).comp (measurable_pi_apply i)).mul
          ((measurable_mat_entry k b).comp (measurable_pi_apply i'))).div_const _
    have hmeas_g : Measurable (fun code : Fin M → Mat p 1 =>
        pw0 code X i * pw0 code X i' * (gL0 code X i i' * gR0 code i i')) :=
      ((hpw0_X_meas i).mul (hpw0_X_meas i')).mul (hgL0_X_meas.mul hgR0_X_meas)
    -- Spectral decomposition of `W = Xᵀ * X`
    set W : Matrix (Fin p) (Fin p) ℝ := Xᵀ * X
    have hW : W.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hW_psd : W.PosSemidef := by
      simpa [W, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self X
    set U : Matrix (Fin p) (Fin p) ℝ := (hW.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    set μ : Fin p → ℝ := hW.eigenvalues
    have hUUt : U * Uᵀ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.1 hW.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hUtU : Uᵀ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.1 hW.eigenvectorUnitary.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hW_spec : W = U * diagonal μ * Uᵀ := by
      have hspec := hW.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      simpa [U, μ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hspec
    have hμ_nn : ∀ a : Fin p, 0 ≤ μ a := hW_psd.eigenvalues_nonneg
    let σ : (Fin p → Bool) → Fin p → ℝ := fun s a => if s a then 1 else -1
    let Ds : (Fin p → Bool) → Matrix (Fin p) (Fin p) ℝ := fun s => U * diagonal (σ s) * Uᵀ
    have hDs_orth : ∀ s, (Ds s)ᵀ * Ds s = 1 := fun s => by
      have hDs_symm : (Ds s)ᵀ = Ds s := by
        simp only [Ds, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [hDs_symm]
      calc U * diagonal (σ s) * Uᵀ * (U * diagonal (σ s) * Uᵀ)
          = U * diagonal (σ s) * (Uᵀ * U) * diagonal (σ s) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (σ s) * diagonal (σ s)) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            have h1 : (fun a => σ s a * σ s a) = fun _ => (1 : ℝ) := funext fun a => by
              simp only [σ]; cases s a <;> norm_num
            rw [h1, Matrix.diagonal_one]
        _ = 1 := by rw [Matrix.mul_one, hUUt]
    have hDs_W : ∀ s, (Ds s)ᵀ * W * Ds s = W := fun s => by
      have hDs_symm : (Ds s)ᵀ = Ds s := by
        simp only [Ds, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [hDs_symm, hW_spec]
      calc U * diagonal (σ s) * Uᵀ * (U * diagonal μ * Uᵀ) * (U * diagonal (σ s) * Uᵀ)
          = U * diagonal (σ s) * (Uᵀ * U) * diagonal μ * (Uᵀ * U) * diagonal (σ s) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (σ s) * diagonal μ * diagonal (σ s)) * Uᵀ := by rw [hUtU, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal μ * Uᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; funext a; simp only [σ]; cases s a <;> simp
    have hsqn_X_Ds : ∀ s (R : Mat p 1), sqn (X * (Ds s * R)) = sqn (X * R) := fun s R => by
      have h1 : ∀ M : Mat n 1, sqn M = (Mᵀ * M) 0 0 := fun M => by
        simp only [sqn, frob, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
      rw [h1, h1]
      have h2 : (X * (Ds s * R))ᵀ * (X * (Ds s * R)) = Rᵀ * ((Ds s)ᵀ * W * Ds s) * R := by
        simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
      have h3 : (X * R)ᵀ * (X * R) = Rᵀ * W * R := by
        simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h2, hDs_W s, h3]
    have hpw0_upd : ∀ s code j, pw0 (Function.update code i (Ds s * code i)) X j = pw0 code X j := fun s code j => by
      have hsq : ∀ k, sqn (X * Function.update code i (Ds s * code i) k) = sqn (X * code k) := fun k => by
        by_cases hki : k = i
        · subst hki; simp [hsqn_X_Ds]
        · simp [hki]
      simp only [pw0, pw0Def, hsq]
    let I_val := ∫ code, pw0 code X i * pw0 code X i' * (gL0 code X i i' * gR0 code i i') ∂codeMeas p M
    have hI_eq : ∀ s : Fin p → Bool,
        I_val = ∫ code, pw0 code X i * pw0 code X i' *
          (gL0 (Function.update code i (Ds s * code i)) X i i' * gR0 (Function.update code i (Ds s * code i)) i i')
          ∂codeMeas p M := fun s => by
      dsimp only [I_val]
      conv_lhs => rw [← codeMeas_update_orth i (hDs_orth s)]
      rw [integral_map (measurable_update_mul i (Ds s)).aemeasurable hmeas_g.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun code => ?_)
      dsimp only
      rw [hpw0_upd s code i, hpw0_upd s code i']
    have hint_s : ∀ s : Fin p → Bool, Integrable (fun code => pw0 code X i * pw0 code X i' *
        (gL0 (Function.update code i (Ds s * code i)) X i i' * gR0 (Function.update code i (Ds s * code i)) i i'))
        (codeMeas p M) := fun s => by
      have hmeas : Measurable (fun code : Fin M → Mat p 1 => pw0 code X i * pw0 code X i' *
          (gL0 (Function.update code i (Ds s * code i)) X i i' * gR0 (Function.update code i (Ds s * code i)) i i')) := by
        have heq : (fun code : Fin M → Mat p 1 => pw0 code X i * pw0 code X i' *
            (gL0 (Function.update code i (Ds s * code i)) X i i' * gR0 (Function.update code i (Ds s * code i)) i i')) =
            (fun code : Fin M → Mat p 1 =>
              pw0 code X i * pw0 code X i' * (gL0 code X i i' * gR0 code i i')) ∘
              (fun code => Function.update code i (Ds s * code i)) := by
          funext code; simp only [Function.comp_def, hpw0_upd]
        rw [heq]
        exact hmeas_g.comp (measurable_update_mul i (Ds s))
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
      filter_upwards [hae_code] with code hcode
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hpw0_pos _ _ _).le, abs_of_nonneg (hpw0_pos _ _ _).le]
      have hcode_upd : ∀ j, sqn (Function.update code i (Ds s * code i) j) = p := fun j => by
        by_cases hji : j = i
        · subst hji; simp [sqn_mul_orth (hDs_orth s), hcode j]
        · simp [hji, hcode j]
      have h1 : pw0 code X i * pw0 code X i' ≤ 1 := by nlinarith [hpw0_pos code X i, hpw0_pos code X i', hpw0_le1 code X i, hpw0_le1 code X i']
      have h2 := hgL0_abs (Function.update code i (Ds s * code i)) X i i'
      have h3 := hgR0_abs_ae _ hcode_upd i i'
      calc pw0 code X i * pw0 code X i' * (|gL0 (Function.update code i (Ds s * code i)) X i i'| *
              |gR0 (Function.update code i (Ds s * code i)) i i'|)
          ≤ 1 * (1 * 1) := mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
        _ = 1 := by ring
    have hsum_I : (Fintype.card (Fin p → Bool) : ℝ) * I_val =
        ∫ code, (∑ s : Fin p → Bool, pw0 code X i * pw0 code X i' *
          (gL0 (Function.update code i (Ds s * code i)) X i i' * gR0 (Function.update code i (Ds s * code i)) i i'))
          ∂codeMeas p M := by
      rw [integral_finsetSum _ fun s _ => hint_s s]
      simp_rw [← hI_eq]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_nonneg : ∀ code, 0 ≤ ∑ s : Fin p → Bool, pw0 code X i * pw0 code X i' *
        (gL0 (Function.update code i (Ds s * code i)) X i i' * gR0 (Function.update code i (Ds s * code i)) i i') := fun code => by
      let vi : Fin p → ℝ := fun a => (Uᵀ * code i) a 0
      let vi' : Fin p → ℝ := fun a => (Uᵀ * code i') a 0
      have hfrob_X : ∀ s, frob (X * (Ds s * code i)) (X * code i') = ∑ a : Fin p, μ a * σ s a * vi a * vi' a := fun s => by
        have h1 : frob (X * (Ds s * code i)) (X * code i') = ((X * (Ds s * code i))ᵀ * (X * code i')) 0 0 := by
          simp only [frob, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
        rw [h1]
        have hDs_symm : (Ds s)ᵀ = Ds s := by
          simp only [Ds, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
        have h2 : (X * (Ds s * code i))ᵀ * (X * code i') =
            (Uᵀ * code i)ᵀ * (diagonal (σ s) * diagonal μ) * (Uᵀ * code i') := by
          calc (X * (Ds s * code i))ᵀ * (X * code i')
              = (code i)ᵀ * ((Ds s)ᵀ * W) * code i' := by simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
            _ = (code i)ᵀ * (U * diagonal (σ s) * (Uᵀ * U) * diagonal μ * Uᵀ) * code i' := by
                rw [hDs_symm, hW_spec]; simp only [Ds, Matrix.mul_assoc]
            _ = (Uᵀ * code i)ᵀ * (diagonal (σ s) * diagonal μ) * (Uᵀ * code i') := by
                rw [hUtU, Matrix.mul_one]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [h2, Matrix.diagonal_mul_diagonal]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vi, vi']
        refine Finset.sum_congr rfl fun a _ => by ring
      have hfrob_R : ∀ s, frob (Ds s * code i) (code i') = ∑ b : Fin p, σ s b * vi b * vi' b := fun s => by
        have h1 : frob (Ds s * code i) (code i') = ((Ds s * code i)ᵀ * code i') 0 0 := by
          simp only [frob, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
        rw [h1]
        have hDs_symm : (Ds s)ᵀ = Ds s := by
          simp only [Ds, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
        have h2 : (Ds s * code i)ᵀ * code i' = (Uᵀ * code i)ᵀ * diagonal (σ s) * (Uᵀ * code i') := by
          calc (Ds s * code i)ᵀ * code i'
              = (code i)ᵀ * (U * diagonal (σ s) * Uᵀ) * code i' := by rw [Matrix.transpose_mul, hDs_symm]
            _ = (Uᵀ * code i)ᵀ * diagonal (σ s) * (Uᵀ * code i') := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [h2]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vi, vi']
        refine Finset.sum_congr rfl fun b _ => by ring
      let denom : ℝ := √(sqn (X * code i)) * √(sqn (X * code i')) * p
      have hterm : ∀ s : Fin p → Bool,
          pw0 code X i * pw0 code X i' *
            (gL0 (Function.update code i (Ds s * code i)) X i i' * gR0 (Function.update code i (Ds s * code i)) i i') =
          (pw0 code X i * pw0 code X i' / denom) *
            ((∑ a : Fin p, μ a * σ s a * vi a * vi' a) * (∑ b : Fin p, σ s b * vi b * vi' b)) := fun s => by
        have hne_i' : i' ≠ i := Ne.symm hii'
        simp only [gL0, gR0, Function.update_self, Function.update_of_ne hne_i', hsqn_X_Ds, hfrob_X, hfrob_R, denom]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      refine mul_nonneg (div_nonneg (mul_nonneg (hpw0_pos _ _ _).le (hpw0_pos _ _ _).le)
        (mul_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (Nat.cast_nonneg p))) ?_
      have hexp : ∑ s : Fin p → Bool, ((∑ a : Fin p, μ a * σ s a * vi a * vi' a) * (∑ b : Fin p, σ s b * vi b * vi' b)) =
          ∑ a : Fin p, ∑ b : Fin p, (μ a * vi a * vi' a * vi b * vi' b) * ∑ s : Fin p → Bool, σ s a * σ s b := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [hexp]
      have horth_σ : ∀ a b : Fin p, ∑ s : Fin p → Bool, σ s a * σ s b =
          if a = b then (Fintype.card (Fin p → Bool) : ℝ) else 0 := fun a b => by
        by_cases hab : a = b
        · subst hab
          have h1 : ∀ s : Fin p → Bool, σ s a * σ s a = 1 := fun s => by simp only [σ]; cases s a <;> norm_num
          simp [h1]
        · simp only [hab, ↓reduceIte]
          let flip : (Fin p → Bool) → (Fin p → Bool) := fun s => Function.update s a (!(s a))
          have hinv : Function.Involutive flip := fun s => by
            ext k; by_cases hka : k = a <;> simp [flip, hka]
          have hneg : ∀ s : Fin p → Bool, σ (flip s) a * σ (flip s) b = -(σ s a * σ s b) := fun s => by
            have hba : b ≠ a := Ne.symm hab
            simp only [flip, σ, Function.update_self, Function.update_of_ne hba]
            cases s a <;> cases s b <;> norm_num
          have hsum_eq : ∑ s : Fin p → Bool, σ s a * σ s b = ∑ s : Fin p → Bool, σ (flip s) a * σ (flip s) b := by
            exact (Fintype.sum_equiv hinv.toPerm (fun s => σ (flip s) a * σ (flip s) b)
              (fun s => σ s a * σ s b) fun s => by simp [Function.Involutive.toPerm]).symm
          simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
          linarith
      simp_rw [horth_σ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      refine Finset.sum_nonneg fun a _ => ?_
      have hsq_nonneg : 0 ≤ μ a * vi a * vi' a * vi a * vi' a := by
        have : μ a * vi a * vi' a * vi a * vi' a = μ a * (vi a * vi' a) ^ 2 := by ring
        rw [this]; exact mul_nonneg (hμ_nn a) (sq_nonneg _)
      exact mul_nonneg hsq_nonneg (Nat.cast_nonneg _)
    have h2p_pos : (0 : ℝ) < Fintype.card (Fin p → Bool) := by
      have : 0 < Fintype.card (Fin p → Bool) := Fintype.card_pos
      exact_mod_cast this
    have hnonneg : 0 ≤ (Fintype.card (Fin p → Bool) : ℝ) * I_val := by
      rw [hsum_I]; exact integral_nonneg hsum_nonneg
    exact nonneg_of_mul_nonneg_right hnonneg h2p_pos
  have hc_nonneg : 0 ≤ c := div_nonneg hc_num_nonneg (by linarith)
  -- 3. Odd moments vanish (`i ≠ i'`)
  have hodd_L : ∀ i i' : Fin M, i ≠ i' →
      ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * gL0 p'.1 p'.2 i i' ∂((codeMeas p M).prod (Xlaw n p)) = 0 := fun i i' hii' => by
    have hO : ((-1 : Matrix (Fin p) (Fin p) ℝ)ᵀ * (-1 : Matrix (Fin p) (Fin p) ℝ)) = 1 := by simp
    have hupd_neg : ∀ code X,
        pw0 (Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i)) X i *
          pw0 (Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i)) X i' *
          gL0 (Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i)) X i i' =
        -(pw0 code X i * pw0 code X i' * gL0 code X i i') := fun code X => by
      have hsq : ∀ k, sqn (X * Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i) k) = sqn (X * code k) := fun k => by
        by_cases hki : k = i
        · subst hki; simp [Matrix.neg_mul, Matrix.mul_neg, sqn, frob]
        · simp [hki]
      have hpw : ∀ j, pw0 (Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i)) X j = pw0 code X j := fun j => by
        simp only [pw0, pw0Def, hsq]
      rw [hpw i, hpw i']
      have hne' : i' ≠ i := Ne.symm hii'
      have hgL_neg : gL0 (Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i)) X i i' = -gL0 code X i i' := by
        simp only [gL0, Function.update_self, Function.update_of_ne hne', Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
        have hsqn_neg : sqn (-(X * code i)) = sqn (X * code i) := by simp [sqn, frob]
        have hfrob_neg : frob (-(X * code i)) (X * code i') = -frob (X * code i) (X * code i') := by
          simp [frob, Finset.sum_neg_distrib]
        rw [hsqn_neg, hfrob_neg, neg_div]
      rw [hgL_neg]; ring
    have hI_int := hint_term (fun code X a b => gL0 code X a b) 1 hgL0_meas (fun code _ X a b => hgL0_abs code X a b) i i'
    rw [MeasureTheory.integral_prod _ hI_int]
    set J := ∫ code, ∫ X, pw0 code X i * pw0 code X i' * gL0 code X i i' ∂Xlaw n p ∂codeMeas p M
    have hJ_eq : J = -J := by
      dsimp only [J]
      conv_lhs => rw [← codeMeas_update_orth i hO]
      rw [integral_map (measurable_update_mul i (-1)).aemeasurable
        (by rw [codeMeas_update_orth i hO]; exact hI_int.integral_prod_left.aestronglyMeasurable)]
      simp_rw [hupd_neg, integral_neg]
    linarith
  have hodd_R : ∀ i i' : Fin M, i ≠ i' →
      ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * gR0 p'.1 i i' ∂((codeMeas p M).prod (Xlaw n p)) = 0 := fun i i' hii' => by
    have hO : ((-1 : Matrix (Fin p) (Fin p) ℝ)ᵀ * (-1 : Matrix (Fin p) (Fin p) ℝ)) = 1 := by simp
    have hupd_neg : ∀ code X,
        pw0 (Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i)) X i *
          pw0 (Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i)) X i' *
          gR0 (Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i)) i i' =
        -(pw0 code X i * pw0 code X i' * gR0 code i i') := fun code X => by
      have hsq : ∀ k, sqn (X * Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i) k) = sqn (X * code k) := fun k => by
        by_cases hki : k = i
        · subst hki; simp [Matrix.neg_mul, Matrix.mul_neg, sqn, frob]
        · simp [hki]
      have hpw : ∀ j, pw0 (Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i)) X j = pw0 code X j := fun j => by
        simp only [pw0, pw0Def, hsq]
      rw [hpw i, hpw i']
      have hne' : i' ≠ i := Ne.symm hii'
      have hgR_neg : gR0 (Function.update code i ((-1 : Matrix (Fin p) (Fin p) ℝ) * code i)) i i' = -gR0 code i i' := by
        simp only [gR0, Function.update_self, Function.update_of_ne hne', Matrix.neg_mul, Matrix.one_mul]
        have hfrob_neg : frob (-code i) (code i') = -frob (code i) (code i') := by
          simp [frob, Finset.sum_neg_distrib]
        rw [hfrob_neg, neg_div]
      rw [hgR_neg]; ring
    have hI_int := hint_term (fun code _ a b => gR0 code a b) 1 hgR0_meas
      (fun code hc _ a b => hgR0_abs_ae code hc a b) i i'
    rw [MeasureTheory.integral_prod _ hI_int]
    set J := ∫ code, ∫ X, pw0 code X i * pw0 code X i' * gR0 code i i' ∂Xlaw n p ∂codeMeas p M
    have hJ_eq : J = -J := by
      dsimp only [J]
      conv_lhs => rw [← codeMeas_update_orth i hO]
      rw [integral_map (measurable_update_mul i (-1)).aemeasurable
        (by rw [codeMeas_update_orth i hO]; exact hI_int.integral_prod_left.aestronglyMeasurable)]
      simp_rw [hupd_neg, integral_neg]
    linarith
  -- 4. Diagonal values a.e.: `gL0 = 1` and `gR0 = 1` when `i = i'`
  have hae_diag : ∀ i : Fin M, ∀ᵐ p' ∂((codeMeas p M).prod (Xlaw n p)),
      gL0 p'.1 p'.2 i i = 1 ∧ gR0 p'.1 i i = 1 := fun i => by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [hae_code] with code hcode
      filter_upwards [ae_sqn_Xlaw_mul_pos hn hp (hcode i)] with X hX
      constructor
      · rw [gL0, ← sqn, mul_self_sqrt hX.le, div_self hX.ne']
      · rw [gR0, ← sqn, hcode i, div_self (Nat.cast_pos.2 hp).ne']
    · exact (measurableSet_eq_fun (hgL0_meas i i) measurable_const).inter
        (measurableSet_eq_fun (hgR0_meas i i) measurable_const)
  -- 5. Expansion of each `orig0` term for fixed `j`
  have horig_j : ∀ j : ℕ,
      orig0 γ lam n p (fun code X i i' => (gL0 code X i i' - A j) * (gR0 code i i' - B j)) =
        pd * (1 - A j) * (1 - B j) + (1 - pd) * (A j * B j + c) := fun j => by
    let F : (Fin M → Mat p 1) → Matrix (Fin n) (Fin p) ℝ → Fin M → Fin M → ℝ :=
      fun code X i i' => (gL0 code X i i' - A j) * (gR0 code i i' - B j)
    have hFm : ∀ i i', Measurable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ => F p'.1 p'.2 i i') := fun i i' =>
      ((hgL0_meas i i').sub measurable_const).mul ((hgR0_meas i i').sub measurable_const)
    have hFb : ∀ code, (∀ i, sqn (code i) = p) → ∀ X i i', |F code X i i'| ≤ (1 + |A j|) * (1 + |B j|) := fun code hc X i i' => by
      dsimp only [F]
      rw [abs_mul]
      have h1 : |gL0 code X i i' - A j| ≤ 1 + |A j| := by linarith [abs_sub (gL0 code X i i') (A j), hgL0_abs code X i i']
      have h2 : |gR0 code i i' - B j| ≤ 1 + |B j| := by linarith [abs_sub (gR0 code i i') (B j), hgR0_abs_ae code hc i i']
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    rw [horig0_sum F _ hFm hFb]
    have hpd_sum : pd = ∑ i : Fin M, ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i ∂((codeMeas p M).prod (Xlaw n p)) := by
      dsimp only [pd]
      rw [horig0_sum (fun _ _ i i' => if i = i' then 1 else 0) 1
        (fun i i' => by by_cases h : i = i' <;> simp [h])
        (fun _ _ _ i i' => by split_ifs <;> norm_num)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hzero : ∑ i' ∈ Finset.univ.erase i,
          ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (if i = i' then 1 else 0) ∂((codeMeas p M).prod (Xlaw n p)) = 0 := by
        refine Finset.sum_eq_zero fun i' hi' => ?_
        have hne : i ≠ i' := Ne.symm (Finset.ne_of_mem_erase hi')
        simp [hne]
      rw [hzero, add_zero]; simp
    have h1_sum : (1 : ℝ) = ∑ i : Fin M, ∑ i' : Fin M,
        ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' ∂((codeMeas p M).prod (Xlaw n p)) := by
      have htot := horig0_sum (fun _ _ _ _ => (1 : ℝ)) 1 (fun _ _ => measurable_const) (fun _ _ _ _ _ => by norm_num)
      have htot1 : orig0 γ lam n p (fun _ _ _ _ => (1 : ℝ)) = 1 := by
        simp only [orig0, mul_one]
        have h1 : ∀ code X, (∑ i : Fin M, ∑ i' : Fin M, pw0 code X i * pw0 code X i') = 1 := fun code X => by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hpw0_sum, mul_one]
        change ∫ code, ∫ X, (∑ i : Fin M, ∑ i' : Fin M, pw0 code X i * pw0 code X i') ∂Xlaw n p ∂codeMeas p M = 1
        simp_rw [h1]; simp [Measure.real]
      rw [htot1] at htot
      simpa only [mul_one] using htot
    have hc_sum : (1 - pd) * c = ∑ i : Fin M, ∑ i' ∈ Finset.univ.erase i,
        ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (gL0 p'.1 p'.2 i i' * gR0 p'.1 i i')
          ∂((codeMeas p M).prod (Xlaw n p)) := by
      dsimp only [c]
      rw [mul_div_cancel₀ _ (by linarith : 1 - pd ≠ 0)]
      rw [horig0_sum (fun code X i i' => if i = i' then 0 else gL0 code X i i' * gR0 code i i') 1
        (fun i i' => by
          by_cases h : i = i'
          · simp [h]
          · simp only [h, ↓reduceIte]; exact (hgL0_meas i i').mul (hgR0_meas i i'))
        (fun code hc X i i' => by
          split_ifs
          · simp
          · rw [abs_mul]; nlinarith [hgL0_abs code X i i', hgR0_abs_ae code hc i i', abs_nonneg (gL0 code X i i'), abs_nonneg (gR0 code i i')])]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_zero, integral_zero, zero_add]
      refine Finset.sum_congr rfl fun i' hi' => ?_
      have hne : i ≠ i' := Ne.symm (Finset.ne_of_mem_erase hi')
      simp [hne]
    have hoff_1 : 1 - pd = ∑ i : Fin M, ∑ i' ∈ Finset.univ.erase i,
        ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' ∂((codeMeas p M).prod (Xlaw n p)) := by
      have hsplit : (∑ i : Fin M, ∑ i' : Fin M, ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' ∂((codeMeas p M).prod (Xlaw n p))) =
          (∑ i : Fin M, ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i ∂((codeMeas p M).prod (Xlaw n p))) +
          (∑ i : Fin M, ∑ i' ∈ Finset.univ.erase i, ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' ∂((codeMeas p M).prod (Xlaw n p))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      linarith
    have hsplit_F : (∑ i : Fin M, ∑ i' : Fin M, ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i'
          ∂((codeMeas p M).prod (Xlaw n p))) =
        (∑ i : Fin M, ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i * F p'.1 p'.2 i i ∂((codeMeas p M).prod (Xlaw n p))) +
        (∑ i : Fin M, ∑ i' ∈ Finset.univ.erase i,
          ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i' ∂((codeMeas p M).prod (Xlaw n p))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit_F]
    have hdiag_part : (∑ i : Fin M, ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i * F p'.1 p'.2 i i
          ∂((codeMeas p M).prod (Xlaw n p))) = pd * (1 - A j) * (1 - B j) := by
      have hterm : ∀ i : Fin M, (∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i * F p'.1 p'.2 i i
            ∂((codeMeas p M).prod (Xlaw n p))) =
          (∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i ∂((codeMeas p M).prod (Xlaw n p))) * ((1 - A j) * (1 - B j)) := fun i => by
        rw [← integral_mul_const]
        refine integral_congr_ae ?_
        filter_upwards [hae_diag i] with p' ⟨h1, h2⟩
        simp only [F, h1, h2]
      simp_rw [hterm, ← Finset.sum_mul, ← hpd_sum]; ring
    have hoff_part : (∑ i : Fin M, ∑ i' ∈ Finset.univ.erase i,
          ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i' ∂((codeMeas p M).prod (Xlaw n p))) =
        (1 - pd) * (A j * B j + c) := by
      have hterm : ∀ i : Fin M, ∀ i' ∈ Finset.univ.erase i,
          (∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i' ∂((codeMeas p M).prod (Xlaw n p))) =
          (∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (gL0 p'.1 p'.2 i i' * gR0 p'.1 i i')
            ∂((codeMeas p M).prod (Xlaw n p))) +
          A j * B j * ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' ∂((codeMeas p M).prod (Xlaw n p)) := fun i i' hi' => by
        have hne : i ≠ i' := Ne.symm (Finset.ne_of_mem_erase hi')
        have hi1 := hint_term (fun code X a b => gL0 code X a b * gR0 code a b) 1
          (fun a b => (hgL0_meas a b).mul (hgR0_meas a b))
          (fun code hc X a b => by rw [abs_mul]; nlinarith [hgL0_abs code X a b, hgR0_abs_ae code hc a b, abs_nonneg (gL0 code X a b), abs_nonneg (gR0 code a b)]) i i'
        have hi2 := hint_term (fun code _ a b => gR0 code a b) 1 hgR0_meas
          (fun code hc _ a b => hgR0_abs_ae code hc a b) i i'
        have hi3 := hint_term (fun code X a b => gL0 code X a b) 1 hgL0_meas (fun code _ X a b => hgL0_abs code X a b) i i'
        have hi4 := hint_term (fun _ _ _ _ => (1 : ℝ)) 1 (fun _ _ => measurable_const) (fun _ _ _ _ _ => by norm_num) i i'
        simp only [mul_one] at hi4
        have hi2' : Integrable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
            A j * (pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * gR0 p'.1 i i')) ((codeMeas p M).prod (Xlaw n p)) := hi2.const_mul (A j)
        have hi3' : Integrable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
            B j * (pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * gL0 p'.1 p'.2 i i')) ((codeMeas p M).prod (Xlaw n p)) := hi3.const_mul (B j)
        have hi4' : Integrable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
            A j * B j * (pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i')) ((codeMeas p M).prod (Xlaw n p)) := hi4.const_mul (A j * B j)
        have hi12 : Integrable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
            pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (gL0 p'.1 p'.2 i i' * gR0 p'.1 i i') -
              A j * (pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * gR0 p'.1 i i')) ((codeMeas p M).prod (Xlaw n p)) := hi1.sub hi2'
        have hi123 : Integrable (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
            pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (gL0 p'.1 p'.2 i i' * gR0 p'.1 i i') -
              A j * (pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * gR0 p'.1 i i') -
              B j * (pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * gL0 p'.1 p'.2 i i')) ((codeMeas p M).prod (Xlaw n p)) := hi12.sub hi3'
        have hexp : (fun p' : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ =>
            pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i') =
            fun p' => pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (gL0 p'.1 p'.2 i i' * gR0 p'.1 i i') -
              A j * (pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * gR0 p'.1 i i') -
              B j * (pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * gL0 p'.1 p'.2 i i') +
              A j * B j * (pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i') := by
          funext p'; dsimp only [F]; ring
        rw [hexp, integral_add hi123 hi4', integral_sub hi12 hi3', integral_sub hi1 hi2',
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          hodd_R i i' hne, hodd_L i i' hne]
        ring
      have hsum_eq : (∑ i : Fin M, ∑ i' ∈ Finset.univ.erase i,
            ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * F p'.1 p'.2 i i' ∂((codeMeas p M).prod (Xlaw n p))) =
          (∑ i : Fin M, ∑ i' ∈ Finset.univ.erase i,
            ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' * (gL0 p'.1 p'.2 i i' * gR0 p'.1 i i')
              ∂((codeMeas p M).prod (Xlaw n p))) +
          A j * B j * (∑ i : Fin M, ∑ i' ∈ Finset.univ.erase i,
            ∫ p', pw0 p'.1 p'.2 i * pw0 p'.1 p'.2 i' ∂((codeMeas p M).prod (Xlaw n p))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i' hi' => hterm i i' hi'
      rw [hsum_eq, ← hc_sum, ← hoff_1]; ring
    rw [hdiag_part, hoff_part]
  -- 6. Expansion of `S`
  have hS_eq : S = ∑ j ∈ range r, (ζ (j + 1) - ζ j) * (pd * (1 - A j) * (1 - B j) + (1 - pd) * (A j * B j + c)) +
      (1 - ζ r) * (1 - pd) * (A r + c) := by
    dsimp only [S]
    simp_rw [horig_j]
    rw [Finset.sum_range_succ]
    have hζr1 : ζ (r + 1) = 1 := by simp [ζ, zetaC]
    rw [hζr1, hP.Br]
    ring
  -- 7. Positivity of `S` under hypothesis
  have hS_pos : (∀ j < r, A j ≤ 1) → (∃ j < r, ζ j < ζ (j + 1) ∧ A j < 1 ∧ B j < 1) → 0 < S := by
    intro hA_le ⟨j0, hj0, hζ0, hA0, hB0⟩
    rw [hS_eq]
    have hκ_pos : ∀ l, 1 ≤ l → l ≤ r → 0 < κ l := by
      intro l hl1 hlr
      induction l with
      | zero => omega
      | succ l ih =>
        rcases eq_or_lt_of_le hl1 with hl0 | hlt
        · rw [← hl0]; exact hP.κ1
        · exact lt_trans (ih (by omega) (by omega)) (hP.κmono l (by omega) (by omega))
    have hlam_pos : 0 < lam := lt_trans (hκ_pos r hP.hr le_rfl) hlam
    have hA_nn : ∀ j ≤ r, 0 ≤ A j := by
      intro j hj
      induction j with
      | zero => exact hP.A0
      | succ j ih => exact le_trans (ih (by omega)) (hP.Amono j (by omega))
    have hB_nn : ∀ j ≤ r, 0 ≤ B j := by
      intro j hj
      induction j with
      | zero => exact hP.B0
      | succ j ih => exact le_trans (ih (by omega)) (hP.Bmono j (by omega))
    have hB_le1 : ∀ j ≤ r, B j ≤ 1 := by
      intro j hj
      have : ∀ k, j + k ≤ r → B j ≤ B (j + k) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih => intro hk; exact le_trans (ih (by omega)) (hP.Bmono (j + k) (by omega))
      have h1 := this (r - j) (by omega)
      rw [Nat.add_sub_of_le hj, hP.Br] at h1
      exact h1
    have hζ_mono : ∀ j < r, ζ j ≤ ζ (j + 1) := fun j hj => by
      simp only [ζ, zetaC]
      by_cases hj0' : j = 0
      · subst hj0'
        have h1r : 1 ≤ r := hP.hr
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, h1r]
        exact div_nonneg (hP.κ1.le) hlam_pos.le
      · have hjr : j ≤ r := hj.le
        have hj1r : j + 1 ≤ r := hj
        simp only [hj0', ↓reduceIte, hjr, Nat.add_eq_zero_iff, one_ne_zero, and_false, hj1r]
        exact div_le_div_of_nonneg_right (hP.κmono j (by omega) hj).le hlam_pos.le
    have hζr_lt1 : ζ r < 1 := by
      have hr0 : r ≠ 0 := by omega
      simp only [ζ, zetaC, hr0, ↓reduceIte, le_rfl]
      exact (div_lt_one hlam_pos).2 hlam
    have hterm_nn : ∀ j ∈ range r, 0 ≤ (ζ (j + 1) - ζ j) * (pd * (1 - A j) * (1 - B j) + (1 - pd) * (A j * B j + c)) := fun j hj => by
      have hjr : j < r := Finset.mem_range.1 hj
      refine mul_nonneg (sub_nonneg.2 (hζ_mono j hjr)) (add_nonneg ?_ ?_)
      · exact mul_nonneg (mul_nonneg hpd_pos.le (sub_nonneg.2 (hA_le j hjr))) (sub_nonneg.2 (hB_le1 j hjr.le))
      · exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (hA_nn j hjr.le) (hB_nn j hjr.le)) hc_nonneg)
    have hj0_pos : 0 < (ζ (j0 + 1) - ζ j0) * (pd * (1 - A j0) * (1 - B j0) + (1 - pd) * (A j0 * B j0 + c)) := by
      refine mul_pos (sub_pos.2 hζ0) (add_pos_of_pos_of_nonneg ?_ ?_)
      · exact mul_pos (mul_pos hpd_pos (sub_pos.2 hA0)) (sub_pos.2 hB0)
      · exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (hA_nn j0 hj0.le) (hB_nn j0 hj0.le)) hc_nonneg)
    have hsum_pos : 0 < ∑ j ∈ range r, (ζ (j + 1) - ζ j) * (pd * (1 - A j) * (1 - B j) + (1 - pd) * (A j * B j + c)) :=
      Finset.sum_pos' hterm_nn ⟨j0, Finset.mem_range.2 hj0, hj0_pos⟩
    have hlast_nn : 0 ≤ (1 - ζ r) * (1 - pd) * (A r + c) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (add_nonneg (hA_nn r le_rfl) hc_nonneg)
    linarith
  exact ⟨hpd_pos, hc_nonneg, hS_eq, hS_pos, cor_hierend_params hα hγ⟩

/-- **`cor:hierad`** (conditional adaptive upper bound), in the following reading. Pure code, `r = 1`, constant
`A = (A₀, A₁)`, `κ ≥ κ*`; along the sequence, `β_j → ∞`, `δ_j → 0`, `δ_j`-nets `N_j` of `𝕊_L` with
`|N_j| ≤ (3/δ_j)^n`, `λ_j ↓ κ`, and rates `B₀(·)` with values in `[0,1]` that are self-consistent
(`B₀(t)` is the mean `R`-overlap of replicas in different blocks); if `(1/n) ∫₀¹ Cov_{t,0}(Γ_L,Γ_R) dt → 0`, then
`limsup E V₁/n ≤ sup_{B₀ ∈ [0,1)} 𝖯(A₀, A₁ − A₀, B₀, κ)`. -/
theorem cor_hierad {α γ κ A0 A1 : ℝ} {n p a : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hκ : kstar α γ ≤ κ) (hA : 0 ≤ A0 ∧ A0 < A1) (β lams δ : ℕ → ℝ) (hβ : Tendsto β atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0)) (hlam : (∀ j, κ < lams j) ∧ Tendsto lams atTop (𝓝 κ))
    (NL : ∀ j, Fin (a j) → Mat (n j) 1) [∀ j, NeZero (a j)]
    (hNL : ∀ j, 0 < δ j ∧ (a j : ℝ) ≤ (3 / δ j) ^ n j ∧ IsNet (n j) (shell (n j) one1) (NL j) (δ j))
    (B0 : ∀ j, (Fin (Mcode γ (p j)) → Mat (p j) 1) → ℝ → ℝ)
    (hB0 : ∀ j code, Measurable (B0 j code) ∧ ∀ t, B0 j code t ∈ Set.Icc (0 : ℝ) 1)
    (hself : ∀ j code t, t ∈ Set.Icc (0 : ℝ) 1 → B0 j code t =
      hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) (lams j)
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob (code x.2) (code y.2) / p j else 0) / (κ / lams j))
    (hcov : Tendsto (fun j => (∫ code, (∫ t in (0 : ℝ)..1,
      (hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) (lams j)
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob ((NL j) x.1) ((NL j) y.1) / n j * (frob (code x.2) (code y.2) / p j)
          else 0) / (κ / lams j) -
       hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) (lams j)
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob ((NL j) x.1) ((NL j) y.1) / n j else 0) / (κ / lams j) * B0 j code t))
      ∂codeMeas (p j) (Mcode γ (p j))) / n j) atTop (𝓝 0)) :
    LimsupLe (fun j => (∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j) / n j)
      (sSup {v | ∃ B0' ∈ Set.Ico (0 : ℝ) 1, v = Pform α γ A0 (A1 - A0) B0' κ}) := by
  sorry

/-- **`prop:rootcond`** (the root is the condensate), the identities and the condensation. Below the window
(`s_q < 1 − α^{-1/2}`), with `m = 1 − c_{s_q}` the condensed fraction of `thm:twophase` and `m_L = w'₋m/s_q`:
`m = B₀*`, `m_L = A₀*`; and conditionally on `uᵀW'u ≈ s_q`, `(u·e₁)² → m` for a bottom unit eigenvector `e₁` of
`W'` (in probability over `X`, for the uniform `u`). The statements of `prop:rootcond` on the pair overlaps of the
optimal cascade and of near-minimal codewords are not stated here (see `docs/paper3.md`). -/
theorem prop_rootcond {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ))) :
    let m := 1 - cs α (sq α γ)
    m = B0star α γ ∧ wm α * m / sq α γ = A0star α γ ∧
    ∀ ε > 0, ∃ ε' > 0, ProbTo1 (fun j => Xlaw (n j) (p j)) fun j => {X |
      ∀ e₁ : Mat (p j) 1, sqn e₁ = 1 → Wprime α X * e₁ =
          (sInf (Set.range (isHermitian_conjTranspose_mul_self (α ^ (-(1 / 2 : ℝ)) • X)).eigenvalues)) • e₁ →
        (unitUnif (p j)).real {u | |quadF (Wprime α X) u - sq α γ| ≤ ε' ∧ ε < |frob u e₁ ^ 2 - m|} ≤
          ε * (unitUnif (p j)).real {u | |quadF (Wprime α X) u - sq α γ| ≤ ε'}} := by
  sorry

end FrozenCGMT.Limit
