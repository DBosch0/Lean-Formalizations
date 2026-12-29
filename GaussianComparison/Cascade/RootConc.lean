/-
Paper V, tools for `lem:contactgg` (c): fluctuations of the random free energy of a cascade system.

* `xrec_root_lip`: if the leaf free energy changes by at most `D` when the root mark is replaced, so does the last level
  of the recursion.
* `H_root_lip`: the exponent of the setting is Lipschitz in the Euclidean norm of the root mark, with constant
  `3λ√(n tr Q_L tr Q_R)`.
* `logZT_dev`: `E|log 𝒵 − E log 𝒵| ≤ c_r + 4K`, where `K` is the Euclidean Lipschitz constant in the root mark and
  `c_r` is the constant of `lem:logZ`.

Everything here is proved.
-/
import GaussianComparison.Cascade.LiftLaw
import GaussianComparison.Cascade.LogZ
import GaussianComparison.Cascade.NucRed
import GaussianComparison.Cascade.TwoPoint
import GaussianComparison.Cascade.CascadeDer
import GaussianComparison.Cascade.HighTPrep

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

section Root

variable {M : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {r : ℕ}

lemma xrec_update_root (P : ℕ → Measure M) (L : Branch M r → ℝ) (z : M) :
    ∀ m ≤ r, ∀ ω, Xrec P (fun ω => L (Function.update ω 0 z)) m ω = Xrec P L m (Function.update ω 0 z)
  | 0, _, _ => rfl
  | m + 1, hm, ω => by
      have ih := xrec_update_root P L z m (by omega)
      have hne : (⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ : Fin (r + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
      simp only [Xrec]
      congr 2
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [ih, Function.update_comm hne]

lemma LipB.update_root {K : ℝ} {L : Branch M r → ℝ} (hK : 0 ≤ K) (hL : LipB K L) (z : M) :
    LipB K fun ω => L (Function.update ω 0 z) := fun ω ω' => by
  have h := hL (Function.update ω 0 z) (Function.update ω' 0 z)
  have h2 : ∑ i, ‖Function.update ω 0 z i - Function.update ω' 0 z i‖ ≤ ∑ i, ‖ω i - ω' i‖ := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = 0
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have := mul_le_mul_of_nonneg_left h2 hK
  dsimp only
  linarith

/-- The last level of the recursion, as a function of the root mark. -/
def rootF (P : ℕ → Measure M) (L : Branch M r → ℝ) (z : M) : ℝ := Xrec P L r fun _ => z

lemma xrec_root_lip {P : ℕ → Measure M} (hP : ExpMom P) {K : ℝ} (hK : 0 ≤ K) {L : Branch M r → ℝ} (hL : LipB K L)
    {z z' : M} {D : ℝ} (h : ∀ ω, L (Function.update ω 0 z) ≤ L (Function.update ω 0 z') + D) :
    rootF P L z ≤ rootF P L z' + D := by
  have e : ∀ z, rootF P L z = Xrec P (fun ω => L (Function.update ω 0 z)) r fun _ => 0 := fun z => by
    rw [xrec_update_root P L z r le_rfl, xrec_root_eq P L (Function.update (fun _ => 0) 0 z), Function.update_self]; rfl
  rw [e z, e z']
  exact xrec_le_add hP hK (hL.update_root hK z) (hL.update_root hK z') h r le_rfl _

lemma casc_eq_rootF {P : ℕ → Measure M} (hP : ∀ l, IsProbabilityMeasure (P l)) (L : Branch M r → ℝ)
    (hm : AEStronglyMeasurable (rootF P L) (P 0)) : casc P L = ∫ z, rootF P L z ∂P 0 := by
  unfold casc
  have e : Xrec P L r = fun ω : Branch M r => rootF P L (ω 0) := funext fun ω => xrec_root_eq P L ω
  rw [e]
  have mp := measurePreserving_eval (fun i : Fin (r + 1) => P i) 0
  have h2 : ∫ z, rootF P L z ∂((brLaw P r).map (Function.eval 0)) = ∫ ω, rootF P L (ω 0) ∂brLaw P r :=
    integral_map mp.measurable.aemeasurable (by rw [show (brLaw P r).map (Function.eval 0) = P 0 from mp.map_eq]; exact hm)
  rw [← h2, show (brLaw P r).map (Function.eval 0) = P 0 from mp.map_eq]

end Root

/-! ### The Euclidean Lipschitz constant of the exponent -/

section Exp

variable {n p k r : ℕ} {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

/-- `eq:H1_k` gives the Lipschitz constant `√(n tr Q_L)` in the Frobenius norm. -/
lemma Sys.Good.phi_nF (h : S.Good QL QR SR) {R : Mat p k} (hR : R ∈ SR) (Y Y' : Mat n k) :
    |S.Φ R Y - S.Φ R Y'| ≤ √(n * trace QL) * √(frob (Y - Y') (Y - Y')) := by
  set v := Y - Y'
  set f : ℝ → ℝ := fun t => S.Φ R (Y' + t • v)
  have hd := fun t => line_deriv (h.land.smooth R hR) Y' v t
  have hb : ∀ t, ‖deriv f t‖ ≤ √(n * trace QL) * √(frob v v) := fun t => by
    rw [(hd t).deriv, Real.norm_eq_abs]
    set Z := Y' + t • v
    have e : fderiv ℝ (S.Φ R) Z v = frob (gradM (S.Φ R) Z) v := clm_eq_frob _ _
    have htr : frob (gradM (S.Φ R) Z) (gradM (S.Φ R) Z) ≤ n * trace QL := by
      have := (h.land.grad R hR Z).trace_nonneg
      rw [trace_sub, trace_smul, trace_tmul_self, smul_eq_mul] at this
      linarith
    show |fderiv ℝ (S.Φ R) Z v| ≤ _
    refine (le_of_eq (congrArg abs e)).trans ?_
    exact (abs_frob_le_nF _ _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htr) (Real.sqrt_nonneg _))
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (s := Set.univ) (x := 0) (y := 1)
    (fun t _ => (hd t).differentiableAt) (fun t _ => hb t) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa [f, v] using this

/-- The size of the Gaussian blocks of a mark. -/
lemma nF_blocks (d : Noise n p k → ℝ) :
    √(frob (Xc d) (Xc d)) ≤ (√(p : ℝ))⁻¹ * √(∑ e, d e ^ 2) ∧ √(frob (gc d) (gc d)) ≤ √(∑ e, d e ^ 2) ∧
      √(frob (hc d) (hc d)) ≤ √(∑ e, d e ^ 2) := by
  have hs : ∑ e, d e ^ 2 = ∑ e : Fin n × Fin p, d (Sum.inl e) ^ 2 + (∑ e : Fin p × Fin k, d (Sum.inr (Sum.inl e)) ^ 2 +
      ∑ e : Fin n × Fin k, d (Sum.inr (Sum.inr e)) ^ 2) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : 0 ≤ ∑ e : Fin n × Fin p, d (Sum.inl e) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ e : Fin p × Fin k, d (Sum.inr (Sum.inl e)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ∑ e : Fin n × Fin k, d (Sum.inr (Sum.inr e)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · have e : frob (Xc d) (Xc d) = ((√(p : ℝ))⁻¹) ^ 2 * ∑ e : Fin n × Fin p, d (Sum.inl e) ^ 2 := by
      rw [frob_eq_sum_prod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Xc, Xof, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
  · have e : frob (gc d) (gc d) = ∑ e : Fin p × Fin k, d (Sum.inr (Sum.inl e)) ^ 2 := by
      rw [frob_eq_sum_prod]; exact Finset.sum_congr rfl fun e _ => by simp [gc, Xof]; ring
    rw [e]; linarith
  · have e : frob (hc d) (hc d) = ∑ e : Fin n × Fin k, d (Sum.inr (Sum.inr e)) ^ 2 := by
      rw [frob_eq_sum_prod]; exact Finset.sum_congr rfl fun e _ => by simp [hc, Xof]; ring
    rw [e]; linarith

lemma nF_msq {A : KM k} (hA : A.PosSemidef) : √(frob (msq A) (msq A)) = √(trace A) := by
  rw [← trace_tmul_self, msq_transpose, msq_mul_self hA]

lemma fieldF_update {m : ℕ} (a : ℕ → KM k) (F : (Noise n p k → ℝ) → Mat m k) (ω : Branch (Noise n p k → ℝ) r)
    (z z' : Noise n p k → ℝ) :
    ∑ l : Fin (r + 1), F (Function.update ω 0 z l) * msq (a l - prevM a l) -
      ∑ l : Fin (r + 1), F (Function.update ω 0 z' l) * msq (a l - prevM a l) = (F z - F z') * msq (a 0) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
  · simp [prevM, Matrix.sub_mul]
  · intro l _ hl; simp [Function.update_of_ne hl]
  · simp

/-- The exponent is Lipschitz in the root mark. -/
theorem Sys.Good.H_root_lip (h : S.Good QL QR SR) {s : State k} (hs : IsState r s) {cL : ℝ} (hcL : trace QL ≤ cL)
    (ha : trace (s.2.1 0) ≤ cL)
    (hb : trace (s.2.2 0) ≤ trace QR) {R : Mat p k} (hR : R ∈ SR) (ω : Branch (Noise n p k → ℝ) r)
    (z z' : Noise n p k → ℝ) :
    |S.H s (Function.update ω 0 z) R - S.H s (Function.update ω 0 z') R| ≤
      3 * S.lam * √(n * (cL * trace QR)) * √(∑ e, (z e - z' e) ^ 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hp : (0 : ℝ) < p := by exact_mod_cast h.hp
  have hl := h.hlam
  have hL := h.trQL
  have hQR := h.trQR
  set d := z - z'
  set D := √(∑ e, (z e - z' e) ^ 2) with hDd
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  obtain ⟨b1, b2, b3⟩ := nF_blocks d
  have hRn : √(frob R R) = √(p : ℝ) * √(trace QR) := by
    rw [← trace_tmul_self, show Rᵀ * R = (p : ℝ) • QR from h.outer.shell R hR, trace_smul, smul_eq_mul,
      Real.sqrt_mul hp.le]
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp
  have h1t : √(1 - s.1) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hs.1.1])
  -- the argument of the landscape
  have eY : Yst s (Function.update ω 0 z) R - Yst s (Function.update ω 0 z') R =
      √(1 - s.1) • (Xc d * R) + hc d * msq (s.2.2 0) := by
    have := fieldF_update (r := r) s.2.2 hc ω z z'
    rw [← hc_sub] at this
    simp only [Yst, hF, d]
    rw [← this, Function.update_self, Function.update_self, Xc_sub, Matrix.sub_mul, smul_sub]; abel
  have cY : √(frob (Yst s (Function.update ω 0 z) R - Yst s (Function.update ω 0 z') R)
      (Yst s (Function.update ω 0 z) R - Yst s (Function.update ω 0 z') R)) ≤ 2 * √(trace QR) * D := by
    rw [eY]
    refine (sqrt_frob_add_le' _ _).trans ?_
    have c1 : √(frob (√(1 - s.1) • (Xc d * R)) (√(1 - s.1) • (Xc d * R))) ≤ √(trace QR) * D := by
      have e : frob (√(1 - s.1) • (Xc d * R)) (√(1 - s.1) • (Xc d * R)) = √(1 - s.1) ^ 2 * frob (Xc d * R) (Xc d * R) := by
        simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
      refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) h1t).trans ((sqrt_frob_mul_le _ _).trans ?_)
      rw [hRn]
      calc _ ≤ (√(p : ℝ))⁻¹ * D * (√(p : ℝ) * √(trace QR)) := mul_le_mul_of_nonneg_right b1 (by positivity)
        _ = _ := by field_simp
    have c2 : √(frob (hc d * msq (s.2.2 0)) (hc d * msq (s.2.2 0))) ≤ √(trace QR) * D := by
      refine (sqrt_frob_mul_le _ _).trans ?_
      rw [nF_msq hs.2.2.zero, mul_comm]
      exact mul_le_mul (Real.sqrt_le_sqrt hb) b3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have cΦ := (h.phi_nF hR (Yst s (Function.update ω 0 z) R) (Yst s (Function.update ω 0 z') R)).trans
    (mul_le_mul_of_nonneg_left cY (Real.sqrt_nonneg _))
  have cL0 : 0 ≤ cL := hL.trans hcL
  -- the outer field
  have eg : gF s.2.1 (Function.update ω 0 z) - gF s.2.1 (Function.update ω 0 z') = gc d * msq (s.2.1 0) := by
    have := fieldF_update (r := r) s.2.1 gc ω z z'
    rw [← gc_sub] at this
    exact this
  have cg : |trace ((gF s.2.1 (Function.update ω 0 z))ᵀ * R) - trace ((gF s.2.1 (Function.update ω 0 z'))ᵀ * R)| ≤
      √cL * D * (√(p : ℝ) * √(trace QR)) := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.transpose_sub, eg, ← frob_eq_trace, ← hRn]
    refine (abs_frob_le_nF _ _).trans (mul_le_mul_of_nonneg_right ((sqrt_frob_mul_le _ _).trans ?_) (Real.sqrt_nonneg _))
    rw [nF_msq hs.2.1.zero, mul_comm]
    exact mul_le_mul (Real.sqrt_le_sqrt ha) b2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have e1 : √((n : ℝ) / p) * (√cL * D * (√(p : ℝ) * √(trace QR))) = √(n * (cL * trace QR)) * D := by
    rw [Real.sqrt_div hn.le, Real.sqrt_mul hn.le, Real.sqrt_mul cL0]; field_simp
  have e2 : √(n * trace QL) * (2 * √(trace QR) * D) ≤ 2 * (√(n * (cL * trace QR)) * D) := by
    rw [Real.sqrt_mul hn.le, Real.sqrt_mul hn.le, Real.sqrt_mul cL0]
    have : √(trace QL) ≤ √cL := Real.sqrt_le_sqrt hcL
    calc _ ≤ √(n : ℝ) * √cL * (2 * √(trace QR) * D) := by gcongr
      _ = _ := by ring
  replace cΦ := cΦ.trans e2
  have cg' := mul_le_mul_of_nonneg_left cg (Real.sqrt_nonneg ((n : ℝ) / p))
  rw [e1] at cg'
  have e3 : S.H s (Function.update ω 0 z) R - S.H s (Function.update ω 0 z') R =
      -S.lam * ((S.Φ R (Yst s (Function.update ω 0 z) R) - S.Φ R (Yst s (Function.update ω 0 z') R)) + √((n : ℝ) / p) *
        (trace ((gF s.2.1 (Function.update ω 0 z))ᵀ * R) - trace ((gF s.2.1 (Function.update ω 0 z'))ᵀ * R))) := by
    simp only [Sys.H]; ring
  rw [e3, abs_mul, abs_neg, abs_of_pos hl]
  have cg2 : |√((n : ℝ) / p) * (trace ((gF s.2.1 (Function.update ω 0 z))ᵀ * R) -
      trace ((gF s.2.1 (Function.update ω 0 z'))ᵀ * R))| ≤ √(n * (cL * trace QR)) * D := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact cg'
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add cΦ cg2)) hl.le).trans (le_of_eq (by ring))

end Exp

/-! ### Fluctuations of the random free energy -/

section Dev

variable {M S : Type} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace S] {r : ℕ}

/-- `E|F − E F| ≤ 4K` for a `K`-Lipschitz function of a standard Gaussian vector. -/
lemma gauss_dev {E : Type} [Fintype E] {F : (E → ℝ) → ℝ} (hFm : Measurable F) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ x y, |F x - F y| ≤ K * √(∑ e, (x e - y e) ^ 2)) :
    Integrable (fun z => |F z - ∫ y, F y ∂gaussV (E := E) 1|) (gaussV (E := E) 1) ∧
      ∫ z, |F z - ∫ y, F y ∂gaussV (E := E) 1| ∂gaussV (E := E) 1 ≤ 4 * K := by
  classical
  obtain ⟨v1, v2⟩ := GaussianComparison.Gauss.gaussian_var_le_gaussV hK hF
  set m := ∫ y, F y ∂gaussV (E := E) 1
  replace v1 : Integrable (fun z => (F z - m) ^ 2) (gaussV (E := E) 1) := v1
  replace v2 : ∫ z, (F z - m) ^ 2 ∂gaussV (E := E) 1 ≤ 4 * K ^ 2 * exp (1 / 2) := v2
  have hsm : AEStronglyMeasurable (fun z => F z - m) (gaussV (E := E) 1) := (hFm.sub_const m).aestronglyMeasurable
  have hle : ∀ t : ℝ, 0 < t → ∀ y : ℝ, |y| ≤ y ^ 2 / (2 * t) + t / 2 := fun t ht y => by
    have : 0 ≤ (|y| - t) ^ 2 := sq_nonneg _
    rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
    nlinarith [sq_abs y]
  have hI3 : Integrable (fun z => |F z - m|) (gaussV (E := E) 1) := by
    refine ((v1.div_const (2 * 1)).add (integrable_const (1 / 2 : ℝ))).mono' hsm.norm (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_abs]; exact hle 1 one_pos _
  have he : exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : exp (1 / 2 : ℝ) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (1 / 2 : ℝ)]
  refine ⟨hI3, le_of_forall_pos_le_add fun ε hε => ?_⟩
  set t := 3 * K + ε with htd
  have ht : 0 < t := by positivity
  have h1 : ∫ z, |F z - m| ∂gaussV (E := E) 1 ≤ ∫ z, ((F z - m) ^ 2 / (2 * t) + t / 2) ∂gaussV (E := E) 1 :=
    integral_mono hI3 ((v1.div_const _).add (integrable_const _)) fun z => hle t ht _
  have h2 : ∫ z, ((F z - m) ^ 2 / (2 * t) + t / 2) ∂gaussV (E := E) 1 =
      (∫ z, (F z - m) ^ 2 ∂gaussV (E := E) 1) / (2 * t) + t / 2 := by
    rw [integral_add (v1.div_const _) (integrable_const _), integral_div, integral_const, probReal_univ, one_smul]
  have h3 : ∫ z, (F z - m) ^ 2 ∂gaussV (E := E) 1 ≤ 4 * K ^ 2 * 2 := v2.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h4 : (∫ z, (F z - m) ^ 2 ∂gaussV (E := E) 1) / (2 * t) ≤ 4 * K ^ 2 * 2 / (2 * t) :=
    div_le_div_of_nonneg_right h3 (by positivity)
  have h5 : 4 * K ^ 2 * 2 / (2 * t) + t / 2 ≤ 4 * K + ε := by
    rw [div_add_div _ _ (by positivity) two_ne_zero, div_le_iff₀ (by positivity), htd]
    nlinarith [mul_nonneg hK hε.le, sq_nonneg K, sq_nonneg ε]
  linarith

/-- `E|log 𝒵 − E log 𝒵| ≤ c_r + 4K` if the root mark is an image of a standard Gaussian vector and the exponent is
`K`-Lipschitz in it. -/
theorem logZT_dev : ∃ c : ℕ → ℝ, (∀ r, 0 ≤ c r) ∧ ∀ {M S : Type} [NormedAddCommGroup M] [MeasurableSpace M]
    [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace S] {r : ℕ} (hr : 1 ≤ r) {P : ℕ → Measure M} (hP : ExpMom P)
    {π₀ : Measure S} [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ} {K0 C0 : ℝ} (hOK : HOK H K0 C0)
    {E : Type} [Fintype E] {φ : (E → ℝ) → M} (hφ : Measurable φ) (hφP : (gaussV (E := E) 1).map φ = P 0) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ ω s z z', |H (Function.update ω 0 (φ z)) s - H (Function.update ω 0 (φ z')) s| ≤
      K * √(∑ e, (z e - z' e) ^ 2)),
    ∫ x, logZT π₀ H x ∂treeLaw P = casc P (lfE π₀ H) ∧
      Integrable (fun x => |logZT π₀ H x - casc P (lfE π₀ H)|) (treeLaw P) ∧
      ∫ x, |logZT π₀ H x - casc P (lfE π₀ H)| ∂treeLaw P ≤ c r + 4 * K := by
  classical
  obtain ⟨c, hc⟩ := lem_logZ
  refine ⟨fun r => |c r|, fun r => abs_nonneg _, fun {M S _ _ _ _ _ r} hr P hP π₀ _ hπ₀ H K0 C0 hOK E _ φ hφ hφP K hK hlip => ?_⟩
  have hPp := hP.prob
  have hfin := recFin_of_lip hOK.hK hP hπ₀ (fun ω => hOK.int ω) (Eventually.of_forall hOK.lip)
  have hL := hOK.lfE_lip hπ₀
  obtain ⟨-, hI1, hI2⟩ := hc hr P hPp π₀ hπ₀ H hOK.meas hfin
  have : ∀ u : List ℕ, IsProbabilityMeasure (P u.length) := fun u => inferInstance
  have : IsProbabilityMeasure (markLaw P) := by unfold markLaw; infer_instance
  have : IsProbabilityMeasure expLaw := by unfold expLaw; infer_instance
  have : IsProbabilityMeasure (treeLaw P) := by unfold treeLaw; infer_instance
  have hint := (treeMeas_good_ae hr P π₀ hπ₀ hOK.meas hfin).1
  -- the root functional is Lipschitz
  set g := rootF P (lfE π₀ H)
  have hgc : Continuous g := (hL.xrec hOK.hK hP r le_rfl).continuous.comp (continuous_pi fun _ => continuous_id)
  have hg : ∀ z z', |g (φ z) - g (φ z')| ≤ K * √(∑ e, (z e - z' e) ^ 2) := by
    have key : ∀ z z', g (φ z) ≤ g (φ z') + K * √(∑ e, (z e - z' e) ^ 2) := fun z z' => by
      refine xrec_root_lip hP hOK.hK hL fun ω => ?_
      have hi := hOK.int (π₀ := π₀) (Function.update ω 0 (φ z))
      have hi' := hOK.int (π₀ := π₀) (Function.update ω 0 (φ z'))
      have : NeZero π₀ := ⟨hπ₀⟩
      unfold lfE
      rw [← Real.log_exp (K * _), ← Real.log_mul (integral_exp_pos hi').ne' (exp_pos _).ne']
      refine Real.log_le_log (integral_exp_pos hi) ?_
      rw [← integral_mul_const]
      refine integral_mono hi (hi'.mul_const _) fun s => ?_
      dsimp only
      rw [← exp_add]
      exact exp_le_exp.2 (by linarith [(abs_le.1 (hlip ω s z z')).2])
    refine fun z z' => abs_sub_le_iff.2 ⟨by linarith [key z z'], ?_⟩
    have e : ∑ e, (z e - z' e) ^ 2 = ∑ e, (z' e - z e) ^ 2 := Finset.sum_congr rfl fun e _ => by ring
    rw [e]; linarith [key z' z]
  have hcasc : casc P (lfE π₀ H) = ∫ z, g z ∂P 0 := casc_eq_rootF hPp _ hgc.aestronglyMeasurable
  have hm0 : ∫ z, g (φ z) ∂gaussV (E := E) 1 = casc P (lfE π₀ H) := by
    rw [hcasc, ← hφP, integral_map hφ.aemeasurable hgc.aestronglyMeasurable]
  obtain ⟨hI3, hI4⟩ := gauss_dev (F := fun z => g (φ z)) (hgc.measurable.comp hφ) hK hg
  rw [hm0] at hI3 hI4
  set m := casc P (lfE π₀ H)
  -- transfer to the tree
  have hroot : MeasurePreserving (fun x : (List ℕ → ℝ) × (List ℕ → M) => x.2 []) (treeLaw P) (P 0) :=
    (measurePreserving_eval_infinitePi (fun u : List ℕ => P u.length) []).comp measurePreserving_snd
  have hI5 : Integrable (fun z => |g z - m|) (P 0) := by
    rw [← hφP]
    exact (integrable_map_measure ((hgc.sub continuous_const).abs).aestronglyMeasurable hφ.aemeasurable).2 hI3
  have hI6 : ∫ z, |g z - m| ∂P 0 ≤ 4 * K := by
    have h := integral_map (μ := gaussV (E := E) 1) (f := fun z => |g z - m|) hφ.aemeasurable
      ((hgc.sub continuous_const).abs).aestronglyMeasurable
    rw [← hφP, h]
    exact hI4
  have hI7 : Integrable (fun x : (List ℕ → ℝ) × (List ℕ → M) => |g (x.2 []) - m|) (treeLaw P) :=
    hroot.integrable_comp_of_integrable hI5
  have hI8 : ∫ x, |g (x.2 []) - m| ∂treeLaw P ≤ 4 * K := by
    rw [← hroot.map_eq] at hI6
    have h := integral_map (μ := treeLaw P) (f := fun z => |g z - m|) hroot.measurable.aemeasurable
      ((hgc.sub continuous_const).abs).aestronglyMeasurable
    rwa [h] at hI6
  have hI9 : Integrable (fun x => |logZT π₀ H x - m|) (treeLaw P) := (hint.sub (integrable_const m)).abs
  refine ⟨ruelle_log hr P hPp π₀ hπ₀ H hOK.meas hfin, hI9, ?_⟩
  calc _ ≤ ∫ x, (|logZT π₀ H x - g (x.2 [])| + |g (x.2 []) - m|) ∂treeLaw P :=
        integral_mono hI9 (hI1.abs.add hI7) fun x => by
          have := abs_add_le (logZT π₀ H x - g (x.2 [])) (g (x.2 []) - m)
          simpa using this
    _ = _ := integral_add hI1.abs hI7
    _ ≤ _ := add_le_add (hI2.trans (le_abs_self _)) hI8

end Dev

end GaussianComparison.Cascade
