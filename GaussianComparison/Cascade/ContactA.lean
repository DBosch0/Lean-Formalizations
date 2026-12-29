/-
Paper V, `app:contact`: `lem:contactgg` (a) and (b) (contact points), through the lift of `Lift.lean`.

The perturbation fields `Y_m` have the covariance `𝖪_v^{a₀}Ĵ^{b₀}`, a sum over the `p^{a₀}` indices of a tensor power. So the
perturbed pressure is the free energy of a lifted system (`Pn_lift`), at a state that depends on `x` through `x_m²`. The
cost of an outer field (`Sys.Good.F_cost`) gives `0 ≤ P_n(x) − P_n(0) ≤ ½n^{−1/4}|x|²`; the mean value theorem along
segments of states gives the gradient (`Pn_grad`), and `0 ≤ x_m∂_mP_n`, `|∂_mP_n| ≤ n^{−1/4}|x_m|`.

Everything here is proved.
-/
import GaussianComparison.Cascade.LiftLaw
import GaussianComparison.Cascade.LogConc
import GaussianComparison.Cascade.Lower

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Convexity of the recursion in a parameter -/

/-- If the leaf is convex in a parameter, so is every level of the recursion. -/
lemma xrec_convexOn {M D : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [AddCommGroup D] [Module ℝ D] {P : ℕ → Measure M} (hP : ExpMom P) {L : D → Branch M r → ℝ}
    (hL : ∀ x, ∃ K, 0 ≤ K ∧ LipB K (L x)) (hc : ∀ ω, ConvexOn ℝ Set.univ fun x => L x ω) :
    ∀ m ≤ r, ∀ ω, ConvexOn ℝ Set.univ fun x => Xrec P (L x) m ω
  | 0, _, ω => hc ω
  | m + 1, hm, ω => by
      have ih := xrec_convexOn hP hL hc m (by omega)
      set i : Fin (r + 1) := ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
      set ζ := zt r (r - m)
      have hζ : 0 < ζ := zt_pos (by omega)
      have := hP.prob (r - m)
      have key := convexOn_log_integral_exp (ν := P (r - m)) (g := fun x z => ζ * Xrec P (L x) m (Function.update ω i z))
        (Eventually.of_forall fun z => (ih (Function.update ω i z)).smul hζ.le)
        (fun x => by
          obtain ⟨K, hK, hLx⟩ := hL x
          exact (hLx.xrec hK hP m (by omega)).integrable_exp_update hK hP ζ ω i (r - m))
        (fun x => by
          obtain ⟨K, hK, hLx⟩ := hL x
          exact (((hLx.xrec hK hP m (by omega)).continuous.comp
            (continuous_const.update i continuous_id)).const_mul ζ).aestronglyMeasurable)
      exact key.smul (inv_nonneg.2 hζ.le)

lemma casc_convexOn {M D : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [AddCommGroup D] [Module ℝ D] {P : ℕ → Measure M} (hP : ExpMom P) {L : D → Branch M r → ℝ}
    (hL : ∀ x, ∃ K, 0 ≤ K ∧ LipB K (L x)) (hc : ∀ ω, ConvexOn ℝ Set.univ fun x => L x ω) :
    ConvexOn ℝ Set.univ fun x => casc P (L x) := by
  have hi : ∀ x, Integrable (Xrec P (L x) r) (brLaw P r) := fun x => by
    obtain ⟨K, hK, hLx⟩ := hL x
    exact (hLx.xrec hK hP r le_rfl).integrable hP
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold casc
  rw [smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi x).const_mul a) ((hi y).const_mul b)]
  refine integral_mono (hi _) (((hi x).const_mul a).add ((hi y).const_mul b)) fun ω => ?_
  exact (xrec_convexOn hP hL hc r le_rfl ω).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-! ### The tensor coefficients -/

/-- The indices of the tensors. -/
abbrev TK (p : ℕ) (κ : PertK k ι) := Σ m : ι, Fin (κ.a0 m) → Fin p

/-- The kernel to which an index belongs. -/
def grK (κ : PertK k ι) (τ : TK p κ) : ι := τ.1

/-- The entries of the normalised tensor `(Rv)^{⊗a₀}`. -/
def wK (QR : KM k) (κ : PertK k ι) (τ : TK p κ) (R : Mat p k) : ℝ :=
  ∏ j, (R *ᵥ κ.v τ.1) (τ.2 j) / √(p * dvQ QR (κ.v τ.1))

lemma continuous_wK (QR : KM k) (κ : PertK k ι) (τ : TK p κ) : Continuous (wK QR κ τ) := by
  unfold wK
  refine continuous_finsetProd _ fun j _ => Continuous.div_const ?_ _
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun a _ => ?_
  have h1 : Continuous fun R : Mat p k => R (τ.2 j) a := (continuous_apply a).comp (continuous_apply (τ.2 j))
  exact h1.mul continuous_const

lemma measurable_wK (QR : KM k) (κ : PertK k ι) (τ : TK p κ) : Measurable (wK QR κ τ) := by
  unfold wK
  refine Finset.measurable_fun_prod _ fun j _ => Measurable.div_const ?_ _
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_fun_sum _ fun a _ => ?_
  have h1 : Measurable fun R : Mat p k => R (τ.2 j) a := (measurable_pi_apply a).comp (measurable_pi_apply (τ.2 j))
  exact h1.mul_const _

/-- The covariance of the tensor field is a power of the kernel. -/
lemma Kw_wK (QR : KM k) (κ : PertK k ι) (hp : 0 < p) (m : ι) (hm : 0 < dvQ QR (κ.v m)) (R R' : Mat p k) :
    Kw (grK κ) (wK QR κ) m R R' = Kv QR (κ.v m) R R' ^ κ.a0 m := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : √(p * dvQ QR (κ.v m)) * √(p * dvQ QR (κ.v m)) = p * dvQ QR (κ.v m) := Real.mul_self_sqrt (by positivity)
  unfold Kw
  rw [Fintype.sum_sigma, Finset.sum_eq_single m (fun m' _ hm' => by simp [grK, hm']) (by simp)]
  simp only [grK, ite_true]
  have e : ∀ i : Fin (κ.a0 m) → Fin p, wK QR κ ⟨m, i⟩ R * wK QR κ ⟨m, i⟩ R' =
      ∏ j, (R *ᵥ κ.v m) (i j) * (R' *ᵥ κ.v m) (i j) / (p * dvQ QR (κ.v m)) := fun i => by
    simp only [wK]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [div_mul_div_comm, hs]
  simp only [e]
  rw [← Fintype.sum_pow (fun x => (R *ᵥ κ.v m) x * (R' *ᵥ κ.v m) x / (p * dvQ QR (κ.v m)))]
  congr 1
  simp only [Kv, dotProduct, Finset.sum_div]

/-- On the shell the kernels are `1` on the diagonal. -/
lemma Kv_self {QR : KM k} {v : Fin k → ℝ} (hp : 0 < p) (hv : 0 < dvQ QR v) {R : Mat p k} (hR : OnShell (p : ℝ) QR R) :
    Kv QR v R R = 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = p * dvQ QR v := by
    rw [dvQ, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, show Rᵀ * R = (p : ℝ) • QR from hR, Matrix.vecMul_smul,
      smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec]
  rw [Kv, e, div_self (by positivity)]

/-! ### The lifted system of the perturbed pressure -/

/-- `n^{−1/4} λ^{−2} ((l+1)δ)^{b₀}`. -/
def cK (n : ℕ) (lam : ℝ) (r : ℕ) (κ : PertK k ι) (l : ℕ) (m : ι) : ℝ :=
  (n : ℝ) ^ (-(1 / 4) : ℝ) / lam ^ 2 * (((l : ℝ) + 1) * dl r) ^ κ.b0 m

/-- The diagonal of the lifted tuple, `u_m n^{−1/4} λ^{−2} ((l+1)δ)^{b₀}` with `u_m = x_m²`. -/
def dU (n : ℕ) (lam : ℝ) (r : ℕ) (κ : PertK k ι) (u : ι → ℝ) (l : ℕ) (m : ι) : ℝ := u m * cK n lam r κ l m

lemma cK_nonneg (n : ℕ) (lam : ℝ) (r : ℕ) (κ : PertK k ι) (l : ℕ) (m : ι) : 0 ≤ cK n lam r κ l m := by
  have := dl_pos r; unfold cK; positivity

lemma cK_mono (n : ℕ) (lam : ℝ) (r : ℕ) (κ : PertK k ι) {l l' : ℕ} (h : l ≤ l') (m : ι) :
    cK n lam r κ l m ≤ cK n lam r κ l' m := by
  have := dl_pos r
  have h' : (l : ℝ) ≤ l' := by exact_mod_cast h
  unfold cK; gcongr

lemma cK_last (n : ℕ) (lam : ℝ) (r : ℕ) (κ : PertK k ι) (m : ι) :
    cK n lam r κ r m = (n : ℝ) ^ (-(1 / 4) : ℝ) / lam ^ 2 := by
  have : ((r : ℝ) + 1) * dl r = 1 := by unfold dl; field_simp
  rw [cK, this, one_pow, mul_one]

/-- The sign of `x_m`. -/
def sgK (x : ι → ℝ) (m : ι) : ℝ := if 0 ≤ x m then 1 else -1

lemma sgK_sq (x : ι → ℝ) (m : ι) : sgK x m * sgK x m = 1 := by unfold sgK; split_ifs <;> norm_num

lemma sgK_abs (x : ι → ℝ) (m : ι) : sgK x m * |x m| = x m := by
  unfold sgK; split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h)]; ring

/-- The perturbed exponent has the form of `Lift.lean`. -/
lemma Hx_eq {S : Sys n p k} (hn : 0 < n) (hl : 0 < S.lam) (QR : KM k) (κ : PertK k ι) (s : State k) (x : ι → ℝ) :
    S.Hx (r := r) QR κ s x = S.Hw (grK κ) (wK QR κ) s fun l m => sgK x m * √(incD (dU n S.lam r κ fun m => x m ^ 2) l m) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := dl_pos r
  have hinc : ∀ l m, incD (dU n S.lam r κ fun m => x m ^ 2) l m =
      x m ^ 2 * ((n : ℝ) ^ (-(1 / 4) : ℝ) / S.lam ^ 2) * Jinc r (κ.b0 m) l := fun l m => by
    simp only [incD, dU, cK, Jinc]
    rcases l with _ | l
    · simp; ring
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      push_cast; ring
  have hq : (n : ℝ) ^ (-(1 / 4) : ℝ) = ((n : ℝ) ^ (-(1 / 8) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have h38 : √(n : ℝ) * (n : ℝ) ^ (-(1 / 8) : ℝ) = (n : ℝ) ^ (3 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn']; norm_num
  have hrt : ∀ l m, S.lam * √(n : ℝ) * (sgK x m * √(incD (dU n S.lam r κ fun m => x m ^ 2) l m)) =
      (n : ℝ) ^ (3 / 8 : ℝ) * (x m * √(Jinc r (κ.b0 m) l)) := fun l m => by
    rw [hinc, hq, ← div_pow, ← mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 8) : ℝ) / S.lam)]
    rw [← h38]
    nth_rewrite 2 [← sgK_abs x m]
    field_simp
  funext ω R
  simp only [Sys.Hx, Sys.Hw]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [Fintype.sum_sigma]
  have e1 : ∀ m, (n : ℝ) ^ (3 / 8 : ℝ) * (x m * Yk QR κ m ω R) = ∑ l : Fin (r + 1), ∑ i : Fin (κ.a0 m) → Fin p,
      S.lam * √(n : ℝ) * (sgK x m * √(incD (dU n S.lam r κ fun m => x m ^ 2) l m)) * (wK QR κ ⟨m, i⟩ R * (ω l).2 ⟨m, i⟩) := by
    intro m
    simp only [hrt, Yk, Finset.mul_sum, wK]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [grK]; ring

/-- The number of columns of the lifted system. -/
def kL (k : ℕ) (ι : Type) [Fintype ι] : ℕ := Fintype.card (Fin k ⊕ ι)
/-- The number of rows of the lifted system. -/
def pL' (p : ℕ) (κ : PertK k ι) : ℕ := Fintype.card (Fin p ⊕ TK p κ)
/-- The columns. -/
def ekL : Fin k ⊕ ι ≃ Fin (kL k ι) := Fintype.equivFin _
/-- The rows. -/
def epL (κ : PertK k ι) : Fin p ⊕ TK p κ ≃ Fin (pL' p κ) := Fintype.equivFin _

lemma pL'_pos (hp : 0 < p) (κ : PertK k ι) : 0 < pL' p κ :=
  Fintype.card_pos_iff.2 ⟨Sum.inl ⟨0, hp⟩⟩

/-- The lifted system of the perturbed pressure. -/
def SL (S : Sys n p k) (QR : KM k) (κ : PertK k ι) : Sys n (pL' p κ) (kL k ι) :=
  liftSys ekL (epL κ) (grK κ) (wK QR κ) S

/-- `Q_L` of the lifted system. -/
def QLL (ι : Type) [Fintype ι] [DecidableEq ι] (QL : KM k) : KM (kL k ι) := bl (ekL (ι := ι)) QL fun _ => 0
/-- `Q_R` of the lifted system. -/
def QRL (ι : Type) [Fintype ι] [DecidableEq ι] (QR : KM k) : KM (kL k ι) := bl (ekL (ι := ι)) QR fun _ => 1
/-- The outer set of the lifted system. -/
def SRL (QR : KM k) (κ : PertK k ι) (SR : Set (Mat p k)) : Set (Mat (pL' p κ) (kL k ι)) :=
  upR ekL (epL κ) (grK κ) (wK QR κ) '' SR
/-- The state of the lifted system. -/
def stUx (n : ℕ) (lam : ℝ) (r : ℕ) (κ : PertK k ι) (s : State k) (u : ι → ℝ) : State (kL k ι) :=
  liftSt (ekL (ι := ι)) s (dU n lam r κ u)

section Lifted

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (κ : PertK k ι)
  (hκ : ∀ m, 0 < dvQ QR (κ.v m))
include h hκ

lemma Kw_one : ∀ R ∈ SR, ∀ m, Kw (grK κ) (wK QR κ) m R R = 1 := fun R hR m => by
  rw [Kw_wK QR κ h.hp m (hκ m), Kv_self h.hp (hκ m) (h.outer.shell R hR), one_pow]

lemma SL_good : (SL S QR κ).Good (QLL ι QL) (QRL ι QR) (SRL QR κ SR) :=
  liftSys_good _ _ _ _ h (pL'_pos h.hp κ) (continuous_wK QR κ) (measurable_wK QR κ) (Kw_one h κ hκ)

omit h hκ in
lemma dU_ok (n : ℕ) (lam : ℝ) {u : ι → ℝ} (hu : ∀ m, 0 ≤ u m) :
    (∀ m, 0 ≤ dU n lam r κ u 0 m) ∧ ∀ l < r, ∀ m, dU n lam r κ u l m ≤ dU n lam r κ u (l + 1) m :=
  ⟨fun m => mul_nonneg (hu m) (cK_nonneg _ _ _ _ _ _), fun l _ m =>
    mul_le_mul_of_nonneg_left (cK_mono _ _ _ _ (Nat.le_succ l) m) (hu m)⟩

omit h hκ in
lemma stU_state {s : State k} (hs : IsState r s) {n : ℕ} {lam : ℝ} {u : ι → ℝ} (hu : ∀ m, 0 ≤ u m) :
    IsState r (stUx n lam r κ s u) :=
  liftSt_isState _ hs (dU_ok κ n lam hu).1 (dU_ok κ n lam hu).2

/-- The perturbed pressure is the free energy of the lifted system. -/
theorem Pn_lift {s : State k} (hs : IsState r s) (x : ι → ℝ) :
    S.Pn r QR κ s x = (n : ℝ)⁻¹ * (SL S QR κ).CC r (stUx n S.lam r κ s fun m => x m ^ 2) := by
  have hu : ∀ m, 0 ≤ x m ^ 2 := fun m => sq_nonneg _
  have key := casc_lift (r := r) ekL (epL κ) (grK κ) (wK QR κ) h (pL'_pos h.hp κ) (continuous_wK QR κ) (measurable_wK QR κ)
    (Kw_one h κ hκ) hs (dU_ok κ n S.lam hu).1 (dU_ok κ n S.lam hu).2 (sgK_sq x)
  unfold Sys.Pn
  rw [Hx_eq h.hn h.hlam QR κ s x]
  exact congrArg _ key

/-! ### Part (a): the cost and convexity -/

/-- `P_n(𝗌;·)` is convex. -/
theorem Pn_convex {s : State k} (hs : IsState r s) : ConvexOn ℝ Set.univ (S.Pn r QR κ s) := by
  have := h.prob
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hOK := fun x : ι → ℝ => h.HwnOK (r := r) (grK κ) (wK QR κ) (continuous_wK QR κ) (measurable_wK QR κ) hs.1
    fun l m => sgK x m * √(incD (dU n S.lam r κ fun m => x m ^ 2) l m)
  have hleaf : ∀ x : ι → ℝ, lfE S.π₀ (S.Hx (r := r) QR κ s x) = lfE S.π₀ (S.Hwn (grK κ) (wK QR κ) SR s
      fun l m => sgK x m * √(incD (dU n S.lam r κ fun m => x m ^ 2) l m)) := fun x => by
    rw [Hx_eq h.hn h.hlam QR κ s x, lfE_congr (h.Hwn_ae (grK κ) (wK QR κ) s _)]
  have hP : ExpMom (pLaw n p k κ) := expMom_wLaw (T := TK p κ)
  have key : ConvexOn ℝ Set.univ fun x : ι → ℝ => casc (r := r) (pLaw n p k κ) (lfE S.π₀ (S.Hx QR κ s x)) := by
    refine casc_convexOn hP (fun x => ?_) fun ω => ?_
    · obtain ⟨K, C, hK⟩ := hOK x
      exact ⟨K, hK.hK, by rw [hleaf x]; exact hK.lfE_lip h.outer.nz⟩
    · have : NeZero S.π₀ := ⟨h.outer.nz⟩
      have hint : ∀ x : ι → ℝ, Integrable (fun R => exp (S.Hx (r := r) QR κ s x ω R)) S.π₀ ∧
          AEStronglyMeasurable (S.Hx (r := r) QR κ s x ω) S.π₀ := fun x => by
        obtain ⟨K, C, hK⟩ := hOK x
        have e : S.Hwn (r := r) (grK κ) (wK QR κ) SR s (fun l m => sgK x m * √(incD (dU n S.lam r κ fun m => x m ^ 2) l m)) ω
            =ᵐ[S.π₀] S.Hx (r := r) QR κ s x ω := by
          rw [Hx_eq h.hn h.hlam QR κ s x]
          filter_upwards [h.Hwn_ae (r := r) (grK κ) (wK QR κ) s
            fun l m => sgK x m * √(incD (dU n S.lam r κ fun m => x m ^ 2) l m)] with R hR using (hR ω).symm
        exact ⟨(hK.int (π₀ := S.π₀) ω).congr (e.mono fun R hR => congrArg exp hR),
          (hK.meas.comp measurable_prodMk_left).aestronglyMeasurable.congr e⟩
      refine convexOn_log_integral_exp (g := fun x R => S.Hx (r := r) QR κ s x ω R) (Eventually.of_forall fun R => ?_)
        (fun x => (hint x).1) fun x => (hint x).2
      refine convexOn_of_affine fun x y a b hab => ?_
      simp only [Sys.Hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have : S.H s (fun l => (ω l).1) R = (a + b) * S.H s (fun l => (ω l).1) R := by rw [hab, one_mul]
      nth_rewrite 1 [this]
      ring
  exact key.smul (inv_nonneg.2 hn.le)

omit h hκ in
lemma frob_bl_zero (d : ι → ℝ) (M : KM (kL k ι)) :
    frob (bl (ekL (k := k) (ι := ι)) 0 d) M = ∑ m, d m * M (ekL (Sum.inr m)) (ekL (Sum.inr m)) := by
  unfold Static.frob
  rw [← (ekL (k := k) (ι := ι)).sum_comp, Fintype.sum_sum_type]
  simp only [← (ekL (k := k) (ι := ι)).sum_comp (fun j => bl ekL 0 d _ j * M _ j), Fintype.sum_sum_type, bl_inl, bl_inl_inr,
    bl_inr_inl, bl_inr, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single m (fun m' _ hm => by simp [Ne.symm hm]) (by simp)]
  simp

/-- `0 ≤ P_n(𝗌;x) − P_n(𝗌;0) ≤ ½ n^{−1/4}|x|²`. -/
theorem Pn_cost (hr : 1 ≤ r) {s : State k} (hs : IsState r s) (x : ι → ℝ) :
    0 ≤ S.Pn r QR κ s x - S.Pn r QR κ s 0 ∧
      S.Pn r QR κ s x - S.Pn r QR κ s 0 ≤ 1 / 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) * ∑ m, x m ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hl := h.hlam
  have h' := SL_good h κ hκ
  have hu : ∀ m, 0 ≤ x m ^ 2 := fun m => sq_nonneg _
  have h0 := stU_state (n := n) (lam := S.lam) κ hs (u := 0) fun _ => le_rfl
  have he : MonoT r fun l => bl (ekL (k := k) (ι := ι)) 0 (dU n S.lam r κ (fun m => x m ^ 2) l) :=
    monoT_bl _ monoT_zero (dU_ok κ n S.lam hu).1 (dU_ok κ n S.lam hu).2
  obtain ⟨c1, c2⟩ := h'.F_cost hr hs.1 h0.2.1 h0.2.2 he
  have ea : (stUx n S.lam r κ s 0).2.1 + (fun l => bl (ekL (k := k) (ι := ι)) 0 (dU n S.lam r κ (fun m => x m ^ 2) l)) =
      (stUx n S.lam r κ s fun m => x m ^ 2).2.1 := by
    funext l
    have := bl_sub (ekL (k := k) (ι := ι)) (s.2.1 l) 0 (dU n S.lam r κ (fun m => x m ^ 2) l) (dU n S.lam r κ (fun m => x m ^ 2) l)
    show bl _ (s.2.1 l) (dU n S.lam r κ 0 l) + bl _ 0 _ = bl _ (s.2.1 l) _
    refine (eq_sub_iff_add_eq.1 ?_)
    rw [bl_sub, sub_zero]
    congr 1
    funext m; simp [dU]
  rw [ea, QRL, frob_bl] at c2
  rw [ea] at c1
  have e1 : ∀ u : ι → ℝ, (SL S QR κ).F r (s.1, (stUx n S.lam r κ s u).2.1, (stUx n S.lam r κ s 0).2.2) =
      -(S.lam * n)⁻¹ * (SL S QR κ).CC r (stUx n S.lam r κ s u) := fun u => rfl
  have z : (fun m : ι => (0 : ι → ℝ) m ^ 2) = 0 := by funext m; simp
  have e2 := e1 0
  have e3 := e1 fun m => x m ^ 2
  rw [e2, e3] at c1 c2
  rw [Pn_lift h κ hκ hs, Pn_lift h κ hκ hs, z]
  set A := (SL S QR κ).CC r (stUx n S.lam r κ s fun m => x m ^ 2)
  set B := (SL S QR κ).CC r (stUx n S.lam r κ s 0)
  have e4 : (n : ℝ)⁻¹ * A - (n : ℝ)⁻¹ * B = S.lam * (-(S.lam * n)⁻¹ * B - -(S.lam * n)⁻¹ * A) := by field_simp; ring
  have e5 : ∑ m, dU n S.lam r κ (fun m => x m ^ 2) r m * 1 = (n : ℝ) ^ (-(1 / 4) : ℝ) / S.lam ^ 2 * ∑ m, x m ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [dU, cK_last]; ring
  rw [e4]
  refine ⟨mul_nonneg hl.le c1, (mul_le_mul_of_nonneg_left c2 hl.le).trans (le_of_eq ?_)⟩
  rw [e5]
  have z0 : frob (0 : KM k) QR = 0 := by simp [Static.frob]
  rw [z0]
  show S.lam * (S.lam / 2 * _) = _
  field_simp
  ring

/-! ### Part (a): the gradient -/

/-- `(λ²n/2)(c_{r,m} − δ Σ_l c_{l,m} E⟨𝖪_m¹²⟩_l)`, the derivative of `E log 𝒵` in `u_m`. -/
def gU (S : Sys n p k) (r : ℕ) (QR : KM k) (κ : PertK k ι) (st : State (kL k ι)) (m : ι) : ℝ :=
  S.lam ^ 2 * n / 2 * (cK n S.lam r κ r m - dl r * ∑ l ∈ range (r + 1),
    cK n S.lam r κ l m * (SL S QR κ).rho r st l (ekL (Sum.inr m)) (ekL (Sum.inr m)))

omit h hκ in
lemma dval_U (st : State (kL k ι)) (v : ι → ℝ) :
    (SL S QR κ).dval r (QRL ι QR) st 0 (fun l => bl (ekL (k := k) (ι := ι)) 0 (dU n S.lam r κ v l)) 0 =
      ∑ m, v m * gU S r QR κ st m := by
  have hl : (SL S QR κ).lam = S.lam := rfl
  rw [Sys.dval_eq, hl]
  have e1 : ∀ l, frob ((0 : ℕ → KM (kL k ι)) l) ((SL S QR κ).ell r st l) = 0 := fun l => by simp [Static.frob]
  have e2 : ∀ m, QRL ι QR (ekL (Sum.inr m)) (ekL (Sum.inr m)) = 1 := fun m => by rw [QRL, bl_inr]; simp
  simp only [e1, zero_mul, add_zero, sub_zero, frob_bl_zero, e2, mul_one, dU, gU]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_left_comm (v m)]
  congr 1
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- `0 ≤ g_m ≤ ½ n^{3/4}`. -/
lemma gU_bd (hr : 1 ≤ r) {st : State (kL k ι)} (hst : IsState r st) (m : ι) :
    0 ≤ gU S r QR κ st m ∧ gU S r QR κ st m ≤ 1 / 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hl := h.hlam
  have hd := dl_pos r
  have hρ := (lem_cascade_iii (SL_good h κ hκ) hr hst).2.1
  have b : ∀ l ∈ range (r + 1), 0 ≤ cK n S.lam r κ l m * (SL S QR κ).rho r st l (ekL (Sum.inr m)) (ekL (Sum.inr m)) ∧
      cK n S.lam r κ l m * (SL S QR κ).rho r st l (ekL (Sum.inr m)) (ekL (Sum.inr m)) ≤ cK n S.lam r κ r m := fun l hl' => by
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl'; omega
    have p1 := (hρ.1.psd l hlr).diag_nonneg (i := ekL (Sum.inr m))
    have p2 := (hρ.2.add (hρ.1.le_last hlr)).diag_nonneg (i := ekL (Sum.inr m))
    have e2 : QRL ι QR (ekL (Sum.inr m)) (ekL (Sum.inr m)) = 1 := by rw [QRL, bl_inr]; simp
    simp only [Matrix.add_apply, Matrix.sub_apply, e2] at p2
    have p3 := cK_nonneg n S.lam r κ l m
    refine ⟨mul_nonneg p3 p1, ?_⟩
    calc _ ≤ cK n S.lam r κ l m * 1 := mul_le_mul_of_nonneg_left (by linarith) p3
      _ ≤ _ := by rw [mul_one]; exact cK_mono _ _ _ _ hlr m
  have s0 := mul_nonneg hd.le (Finset.sum_nonneg fun l hl => (b l hl).1)
  have s1 : dl r * ∑ l ∈ range (r + 1), cK n S.lam r κ l m * (SL S QR κ).rho r st l (ekL (Sum.inr m)) (ekL (Sum.inr m)) ≤
      cK n S.lam r κ r m := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl => (b l hl).2) hd.le).trans (le_of_eq ?_)
    have : dl r * ((r : ℝ) + 1) = 1 := by unfold dl; field_simp
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, this, one_mul]
  have hc : 0 ≤ S.lam ^ 2 * n / 2 := by positivity
  unfold gU
  refine ⟨mul_nonneg hc (sub_nonneg.2 s1), (mul_le_mul_of_nonneg_left (sub_le_self _ s0) hc).trans (le_of_eq ?_)⟩
  have e : (n : ℝ) ^ (3 / 4 : ℝ) = n * (n : ℝ) ^ (-(1 / 4) : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn]; norm_num
  rw [cK_last, e]; field_simp

/-- First-order expansion of `E log 𝒵` in `u = x²`. -/
lemma CC_expand (hr : 1 ≤ r) {s : State k} (hs : IsState r s) {u₀ : ι → ℝ} (hu₀ : ∀ m, 0 ≤ u₀ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 u₀, (∀ m, 0 ≤ u m) → |(SL S QR κ).CC r (stUx n S.lam r κ s u) - (SL S QR κ).CC r (stUx n S.lam r κ s u₀) -
      ∑ m, (u m - u₀ m) * gU S r QR κ (stUx n S.lam r κ s u₀) m| ≤ ε * ∑ m, |u m - u₀ m| := by
  have h' := SL_good h κ hκ
  set st := stUx n S.lam r κ s
  have hst := fun {u : ι → ℝ} (hu : ∀ m, 0 ≤ u m) => stU_state (r := r) (n := n) (lam := S.lam) κ hs hu
  -- continuity of `g` at the state
  have hg : ∀ᶠ t in 𝓝[{s | IsState r s}] (st u₀), ∀ m, |gU S r QR κ t m - gU S r QR κ (st u₀) m| < ε := by
    refine eventually_all.2 fun m => ?_
    have hc : ContinuousWithinAt (fun t => gU S r QR κ t m) {s | IsState r s} (st u₀) := by
      have h3 : ∀ l ∈ range (r + 1), Tendsto (fun t => cK n S.lam r κ l m * (SL S QR κ).rho r t l (ekL (Sum.inr m)) (ekL (Sum.inr m)))
          (𝓝[{s | IsState r s}] (st u₀))
          (𝓝 (cK n S.lam r κ l m * (SL S QR κ).rho r (st u₀) l (ekL (Sum.inr m)) (ekL (Sum.inr m)))) := fun l hl => by
        have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
        have h3 := (lem_cascade_iv h' hr hlr).1 (st u₀) (hst hu₀)
        exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h3 (ekL (Sum.inr m))) (ekL (Sum.inr m))).const_mul _
      exact ((((tendsto_finsetSum _ h3).const_mul (dl r)).const_sub (cK n S.lam r κ r m)).const_mul (S.lam ^ 2 * n / 2))
    have hc1 : ContinuousWithinAt (fun _ : State (kL k ι) => gU S r QR κ (st u₀) m) {s | IsState r s} (st u₀) :=
      continuousWithinAt_const
    have := (hc.sub hc1).abs
    have h0 : |gU S r QR κ (st u₀) m - gU S r QR κ (st u₀) m| < ε := by simpa using hε
    exact this.eventually (gt_mem_nhds h0)
  rw [eventually_nhdsWithin_iff] at hg
  -- the intermediate states tend to `st u₀`
  set Q : (ι → ℝ) × (ℕ × ℝ) → State (kL k ι) := fun q => (s.1 + q.2.2 * (s.1 - s.1),
    rg (ep q.2.1) (st u₀).2.1 + q.2.2 • (rg (ep q.2.1) (st q.1).2.1 - rg (ep q.2.1) (st u₀).2.1),
    rg (ep q.2.1) (st u₀).2.2 + q.2.2 • (rg (ep q.2.1) (st u₀).2.2 - rg (ep q.2.1) (st u₀).2.2))
  have hdiff : ∀ (N : ℕ) (u : ι → ℝ), rg (ep N) (st u).2.1 - rg (ep N) (st u₀).2.1 =
      fun l => bl (ekL (k := k) (ι := ι)) 0 (dU n S.lam r κ (fun m => u m - u₀ m) l) := fun N u => by
    funext l
    have e : (rg (ep N) (st u).2.1 - rg (ep N) (st u₀).2.1) l = bl (ekL (k := k) (ι := ι)) (s.2.1 l) (dU n S.lam r κ u l) -
        bl (ekL (k := k) (ι := ι)) (s.2.1 l) (dU n S.lam r κ u₀ l) := by
      simp only [rg, Pi.sub_apply, Pi.add_apply, add_sub_add_right_eq_sub]; rfl
    rw [e, bl_sub, sub_self]
    congr 1; funext m; simp only [dU]; ring
  have hQ : Tendsto Q (𝓝 u₀ ×ˢ (atTop ×ˢ 𝓟 (Set.Icc (0 : ℝ) 1))) (𝓝 (st u₀)) := by
    have hN : Tendsto (fun q : (ι → ℝ) × (ℕ × ℝ) => q.2.1) (𝓝 u₀ ×ˢ (atTop ×ˢ 𝓟 (Set.Icc (0 : ℝ) 1))) atTop :=
      tendsto_fst.comp tendsto_snd
    have h1 : Tendsto (fun q : (ι → ℝ) × (ℕ × ℝ) => s.1 + q.2.2 * (s.1 - s.1))
        (𝓝 u₀ ×ˢ (atTop ×ˢ 𝓟 (Set.Icc (0 : ℝ) 1))) (𝓝 s.1) := by
      simp only [sub_self, mul_zero, add_zero]; exact tendsto_const_nhds
    have h2 := (rg_tendsto (st u₀).2.1).comp hN
    have h3 := (rg_tendsto (st u₀).2.2).comp hN
    have h4 : Tendsto (fun q : (ι → ℝ) × (ℕ × ℝ) => q.2.2 • (rg (ep q.2.1) (st q.1).2.1 - rg (ep q.2.1) (st u₀).2.1))
        (𝓝 u₀ ×ˢ (atTop ×ˢ 𝓟 (Set.Icc (0 : ℝ) 1))) (𝓝 0) := by
      simp only [hdiff]
      refine tendsto_pi_nhds.2 fun l => ?_
      have h5 : Tendsto (fun u : ι → ℝ => bl (ekL (k := k) (ι := ι)) 0 (dU n S.lam r κ (fun m => u m - u₀ m) l)) (𝓝 u₀)
          (𝓝 0) := by
        have hc : Continuous fun u : ι → ℝ => bl (ekL (k := k) (ι := ι)) 0 (dU n S.lam r κ (fun m => u m - u₀ m) l) := by
          refine (continuous_bl (ekL (k := k) (ι := ι))).comp (continuous_const.prodMk ?_)
          exact continuous_pi fun m => ((continuous_apply m).sub continuous_const).mul continuous_const
        have := hc.tendsto u₀
        have e0 : bl (ekL (k := k) (ι := ι)) 0 (dU n S.lam r κ (fun m => u₀ m - u₀ m) l) = 0 := by
          rw [← bl_zero (ekL (k := k) (ι := ι))]; congr 1; funext m; simp [dU]
        rwa [e0] at this
      have h6 := h5.comp (tendsto_fst (f := 𝓝 u₀) (g := (atTop : Filter ℕ) ×ˢ 𝓟 (Set.Icc (0 : ℝ) 1)))
      refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 h6)
      have h7 : ∀ᶠ q : (ι → ℝ) × (ℕ × ℝ) in 𝓝 u₀ ×ˢ (atTop ×ˢ 𝓟 (Set.Icc (0 : ℝ) 1)), q.2.2 ∈ Set.Icc (0 : ℝ) 1 :=
        (tendsto_snd.comp tendsto_snd).eventually (eventually_principal.2 fun _ h => h)
      filter_upwards [h7] with q hq
      show ‖q.2.2 • bl _ _ _‖ ≤ ‖bl _ _ _‖
      rw [norm_smul, Real.norm_of_nonneg hq.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hq.2
    refine h1.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
    · have h9 := h2.add h4
      rw [add_zero] at h9
      exact h9
    · simp only [sub_self, smul_zero, add_zero]
      exact h3
  have hev := (hQ.eventually hg).curry
  filter_upwards [hev] with u hu hu0
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, ∀ N ≥ N0, ∀ θ ∈ Set.Icc (0 : ℝ) 1, IsState r (Q (u, N, θ)) →
      ∀ m, |gU S r QR κ (Q (u, N, θ)) m - gU S r QR κ (st u₀) m| < ε := by
    have h8 := hu.curry
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 h8
    exact ⟨N0, fun N hN θ hθ hS => (eventually_principal.1 (hN0 N hN)) θ hθ hS⟩
  -- the regularised increments
  have hreg : ∀ N ≥ N0, |(SL S QR κ).CC r (s.1, rg (ep N) (st u).2.1, rg (ep N) (st u₀).2.2) -
      (SL S QR κ).CC r (s.1, rg (ep N) (st u₀).2.1, rg (ep N) (st u₀).2.2) -
      ∑ m, (u m - u₀ m) * gU S r QR κ (st u₀) m| ≤ ε * ∑ m, |u m - u₀ m| := fun N hN => by
    obtain ⟨θ, hθ, hS, e⟩ := h'.mvt' (r := r) hs.1 hs.1 (rg_PDT (hst hu₀).2.1 (ep_pos N)) (rg_PDT (hst hu0).2.1 (ep_pos N))
      (rg_PDT (hst hu₀).2.2 (ep_pos N)) (rg_PDT (hst hu₀).2.2 (ep_pos N)) (by simp)
    have hb := hN0 N hN θ hθ hS
    rw [e, hdiff N u, sub_self (rg (ep N) (st u₀).2.2), sub_self s.1, dval_U, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [← mul_sub, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := (hb m).le
    simp only [Q, hdiff N u, sub_self (rg (ep N) (st u₀).2.2), sub_self s.1] at this
    exact this
  have hlim := (((h'.casc_rg (r := r) hs.1 (hst hu0).2.1 (hst hu₀).2.2).sub
    (h'.casc_rg (r := r) hs.1 (hst hu₀).2.1 (hst hu₀).2.2)).sub_const (∑ m, (u m - u₀ m) * gU S r QR κ (st u₀) m)).abs
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨N0, hreg⟩)

/-- **The gradient of the perturbed pressure**: `∂_mP_n = 2n⁻¹x_m g_m`. -/
theorem Pn_hasFDerivAt (hr : 1 ≤ r) {s : State k} (hs : IsState r s) (x : ι → ℝ) :
    HasFDerivAt (S.Pn r QR κ s) (∑ m, (2 * (n : ℝ)⁻¹ * x m * gU S r QR κ (stUx n S.lam r κ s fun m => x m ^ 2) m) •
      (ContinuousLinearMap.proj m : (ι → ℝ) →L[ℝ] ℝ)) x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  set g := gU S r QR κ (stUx n S.lam r κ s fun m => x m ^ 2)
  have hsq : ∀ (y : ι → ℝ) m, 0 ≤ (fun m => y m ^ 2) m := fun y m => sq_nonneg _
  have hst := stU_state (r := r) (n := n) (lam := S.lam) κ hs (hsq x)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set M : ℝ := (Fintype.card ι : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hx0 := norm_nonneg x
  -- the size of the first-order error
  set ε : ℝ := n * c / (2 * (M * (2 * ‖x‖ + 1) + 1)) with hεd
  have hε : 0 < ε := by positivity
  have hcont : Tendsto (fun (y : ι → ℝ) (m : ι) => y m ^ 2) (𝓝 x) (𝓝 fun m => x m ^ 2) := by
    have : Continuous fun (y : ι → ℝ) (m : ι) => y m ^ 2 := by fun_prop
    exact this.tendsto x
  have h1 := hcont.eventually (CC_expand h κ hκ hr hs (hsq x) hε)
  set G := ∑ m, |g m|
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ρ : ℝ := min 1 (n * c / (2 * (G + 1)))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  filter_upwards [h1, Metric.ball_mem_nhds x hρ] with y hy hyx
  have hd : ‖y - x‖ < ρ := by rwa [← dist_eq_norm]
  have hd1 : ‖y - x‖ ≤ 1 := hd.le.trans (min_le_left _ _)
  have hd2 : ‖y - x‖ ≤ n * c / (2 * (G + 1)) := hd.le.trans (min_le_right _ _)
  have hD := norm_nonneg (y - x)
  have hco : ∀ m, |y m - x m| ≤ ‖y - x‖ := fun m => norm_le_pi_norm (y - x) m
  have hxm : ∀ m, |x m| ≤ ‖x‖ := fun m => norm_le_pi_norm x m
  have key := hy (hsq y)
  have b1 : ∑ m, |y m ^ 2 - x m ^ 2| ≤ M * ((2 * ‖x‖ + 1) * ‖y - x‖) := by
    refine (Finset.sum_le_sum fun m _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, card_univ, nsmul_eq_mul]))
    have e : y m ^ 2 - x m ^ 2 = (2 * x m + (y m - x m)) * (y m - x m) := by ring
    rw [e, abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) (hco m) (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_two]
    linarith [hxm m, (hco m).trans hd1]
  have b2 : |∑ m, (y m - x m) ^ 2 * g m| ≤ G * (‖y - x‖ * ‖y - x‖) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, abs_pow, mul_comm, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hco m) (hco m) (abs_nonneg _) hD) (abs_nonneg _)
  rw [Pn_lift h κ hκ hs, Pn_lift h κ hκ hs]
  set A := (SL S QR κ).CC r (stUx n S.lam r κ s fun m => y m ^ 2)
  set B := (SL S QR κ).CC r (stUx n S.lam r κ s fun m => x m ^ 2)
  have e1 : (∑ m, (2 * (n : ℝ)⁻¹ * x m * g m) • (ContinuousLinearMap.proj m : (ι → ℝ) →L[ℝ] ℝ)) (y - x) =
      (n : ℝ)⁻¹ * ∑ m, 2 * x m * g m * (y m - x m) := by
    rw [ContinuousLinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]; ring
  have e2 : ∑ m, 2 * x m * g m * (y m - x m) = ∑ m, (y m ^ 2 - x m ^ 2) * g m - ∑ m, (y m - x m) ^ 2 * g m := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e1, e2, Real.norm_eq_abs]
  have e3 : (n : ℝ)⁻¹ * A - (n : ℝ)⁻¹ * B - (n : ℝ)⁻¹ * (∑ m, (y m ^ 2 - x m ^ 2) * g m - ∑ m, (y m - x m) ^ 2 * g m) =
      (n : ℝ)⁻¹ * ((A - B - ∑ m, (y m ^ 2 - x m ^ 2) * g m) + ∑ m, (y m - x m) ^ 2 * g m) := by ring
  rw [e3, abs_mul, abs_of_pos (inv_pos.2 hn)]
  have b3 : ε * ∑ m, |y m ^ 2 - x m ^ 2| ≤ n * c / 2 * ‖y - x‖ := by
    calc _ ≤ ε * (M * ((2 * ‖x‖ + 1) * ‖y - x‖)) := mul_le_mul_of_nonneg_left b1 hε.le
      _ ≤ ε * ((M * (2 * ‖x‖ + 1) + 1) * ‖y - x‖) := mul_le_mul_of_nonneg_left (by nlinarith) hε.le
      _ = _ := by rw [hεd]; field_simp
  have b4 : G * (‖y - x‖ * ‖y - x‖) ≤ n * c / 2 * ‖y - x‖ := by
    calc _ ≤ (G + 1) * (n * c / (2 * (G + 1)) * ‖y - x‖) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hd2 hD) (by positivity) (by positivity)
      _ = _ := by field_simp
  have b5 := (abs_add_le (A - B - ∑ m, (y m ^ 2 - x m ^ 2) * g m) (∑ m, (y m - x m) ^ 2 * g m)).trans
    (add_le_add (key.trans b3) (b2.trans b4))
  calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (n * c / 2 * ‖y - x‖ + n * c / 2 * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left b5 (inv_nonneg.2 hn.le)
    _ = c * ‖y - x‖ := by field_simp; ring

/-- `|∂_mP_n| ≤ n^{−1/4}|x_m|`. -/
theorem Pn_grad (hr : 1 ≤ r) {s : State k} (hs : IsState r s) (x : ι → ℝ) (m : ι) :
    |fderiv ℝ (S.Pn r QR κ s) x (Pi.single m 1)| ≤ (n : ℝ) ^ (-(1 / 4) : ℝ) * |x m| := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  rw [(Pn_hasFDerivAt h κ hκ hr hs x).fderiv]
  have e1 : (∑ m, (2 * (n : ℝ)⁻¹ * x m * gU S r QR κ (stUx n S.lam r κ s fun m => x m ^ 2) m) •
      (ContinuousLinearMap.proj m : (ι → ℝ) →L[ℝ] ℝ)) (Pi.single m 1) =
      2 * (n : ℝ)⁻¹ * x m * gU S r QR κ (stUx n S.lam r κ s fun m => x m ^ 2) m := by
    rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'; simp [Pi.single_apply, hm']
    · simp
  rw [e1]
  obtain ⟨g1, g2⟩ := gU_bd h κ hκ hr (stU_state (r := r) (n := n) (lam := S.lam) κ hs fun m => sq_nonneg (x m)) m
  rw [abs_mul, abs_of_nonneg g1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)⁻¹)]
  have e : (n : ℝ) ^ (3 / 4 : ℝ) = n * (n : ℝ) ^ (-(1 / 4) : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn]; norm_num
  calc _ ≤ 2 * (n : ℝ)⁻¹ * |x m| * (1 / 2 * (n : ℝ) ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left g2 (by positivity)
    _ = _ := by rw [e]; field_simp

end Lifted

end GaussianComparison.Cascade
