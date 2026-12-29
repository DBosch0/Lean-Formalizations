/-
Paper V, `lem:gtype` (b): `ψ_f(q) = min_ν {g_ν(q) − Σ_x ν_x f(x)}`, and the unique minimiser is `ν*(q,f)`.

Route (no second derivatives). At depth `r` let `φ_r(f) = E X₀` be the free energy with field `f` (so `φ_r = −ψ_f` on the
samples of `q`), and `ν_r(f)` the law of `x` under the cascade Gibbs measure.
* *Tangent line.* `φ_r(f') − φ_r(f) ≥ ν_r(f)·(f' − f)`: Jensen's inequality at the leaf, and `tlt_sub_le` along the
  recursion.
* *Density ratio.* The density of a replica `(branch, x)` is `exp(H − δ Σ_{i=0}^r X_i)` (`lgW_sub`). Changing `f` by `h`
  changes `H` and every `X_i` by at most `c = max|h|`, so `ν_r(f + h) ≤ e^{2c} ν_r(f)`, uniformly in `r`.
* Hence `ν_r(f)·h ≤ φ_r(f+h) − φ_r(f) ≤ ν_r(f)·h + (e^{2c} − 1) Σ|h|`. As `r → ∞` the sequence `ν_r(f)` is Cauchy; its
  limit `ν*` is a subgradient of `φ = −ψ_·(q)`, and `φ` is differentiable at `f` with gradient `ν*`. Equality in
  `ψ_f ≤ g_ν − ν·f` says that `ν` is a subgradient at `f`, so `ν = ν*`.

Convexity of `f ↦ φ(f)` is not used beyond the tangent-line inequality.
-/
import GaussianComparison.Cascade.TwoPoint

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k m : ℕ}

/-! ### Finite leaves -/

section Leaf

variable {M : Type*} {r : ℕ}

lemma av_muM {μ : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (H : Branch M r → Fin m → ℝ) (g : Branch M r × Fin m → ℝ)
    (ω : Branch M r) :
    av (muM μ) H g ω = (∑ x, μ x * exp (H ω x) * g (ω, x)) / ∑ x, μ x * exp (H ω x) := by
  simp only [av]
  rw [integral_tilted, integral_muM hμ, integral_muM hμ, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [smul_eq_mul]; ring

lemma lfE_muM {μ : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (H : Branch M r → Fin m → ℝ) (ω : Branch M r) :
    lfE (muM μ) H ω = log (∑ x, μ x * exp (H ω x)) := by
  simp only [lfE, integral_muM hμ]

lemma Z_pos {μ : Fin m → ℝ} (hm : 0 < m) (hμ : ∀ x, 0 < μ x) (H : Branch M r → Fin m → ℝ) (ω : Branch M r) :
    0 < ∑ x, μ x * exp (H ω x) :=
  Finset.sum_pos (fun x _ => mul_pos (hμ x) (exp_pos _)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

end Leaf

/-! ### One depth -/

section Depth

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {r : ℕ}

/-- `E⟨φ(x)⟩` at depth `r` with field `f`. -/
def nuR (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (r : ℕ) (q : ℕ → KM k) (f φ : Fin m → ℝ) : ℝ :=
  tlt (gK k) (lfE (muM μ) (Hq (r := r) V f q)) (av (muM μ) (Hq V f q) fun x => φ x.2)

/-- `E X₀ = −ψ_f` at depth `r`. -/
def phR (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (r : ℕ) (q : ℕ → KM k) (f : Fin m → ℝ) : ℝ :=
  casc (r := r) (gK k) (lfE (muM μ) (Hq V f q))

/-- The indicator of the label `x₀`. -/
def ind (x₀ : Fin m) : Fin m → ℝ := fun x => if x = x₀ then 1 else 0

lemma Hq_sub (f f' : Fin m → ℝ) (q : ℕ → KM k) (ω : Branch (Fin k → ℝ) r) (x : Fin m) :
    Hq V f' q ω x - Hq V f q ω x = f' x - f x := by
  simp only [Hq]; ring

lemma continuous_Hq (f : Fin m → ℝ) (q : ℕ → KM k) (x : Fin m) :
    Continuous fun ω : Branch (Fin k → ℝ) r => Hq V f q ω x := by
  have h1 : Continuous fun ω : Branch (Fin k → ℝ) r => wq q ω :=
    continuous_finsetSum _ fun l _ => Continuous.matrix_mulVec continuous_const (continuous_apply l)
  have h2 : Continuous fun ω : Branch (Fin k → ℝ) r => wq q ω ⬝ᵥ V x := h1.dotProduct continuous_const
  unfold Hq
  exact ((continuous_const.mul h2).sub continuous_const).add continuous_const

variable (hV : FinSet V μ) (hU : UnitV V) (q : ℕ → KM k)
include hV hU

lemma hint_Hq (f : Fin m → ℝ) (ω : Branch (Fin k → ℝ) r) :
    Integrable (fun s => exp (Hq V f q ω s)) (muM μ) := Integrable.of_finite

lemma nice_Hq (f φ : Fin m → ℝ) :
    Nice (muM μ) (Hq (r := r) V f q) (∑ x, |φ x|) (fun x => φ x.2) where
  sm ω := (measurable_of_finite _).aestronglyMeasurable
  bd ω := Eventually.of_forall fun s =>
    Finset.single_le_sum (f := fun x => |φ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  meas := by
    have e : av (muM μ) (Hq (r := r) V f q) (fun x => φ x.2) = fun ω =>
        (∑ x, μ x * exp (Hq V f q ω x) * φ x) / ∑ x, μ x * exp (Hq V f q ω x) :=
      funext fun ω => av_muM (fun x => (hV.pos x).le) _ _ ω
    rw [e]
    have c1 : Continuous fun ω : Branch (Fin k → ℝ) r => ∑ x, μ x * exp (Hq V f q ω x) * φ x :=
      continuous_finsetSum _ fun x _ =>
        (continuous_const.mul (continuous_exp.comp (continuous_Hq (r := r) f q x))).mul continuous_const
    have c2 : Continuous fun ω : Branch (Fin k → ℝ) r => ∑ x, μ x * exp (Hq V f q ω x) :=
      continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_exp.comp (continuous_Hq (r := r) f q x))
    exact (c1.div c2 fun ω => (Z_pos hV.ne hV.pos _ ω).ne').measurable

lemma lip_Hq (f : Fin m → ℝ) : LipB (Fintype.card (E2 k) * Bc r q q) (lfE (muM μ) (Hq (r := r) V f q)) :=
  lfE_Hq_lip hV hU f q

lemma K_nonneg : 0 ≤ (Fintype.card (E2 k) : ℝ) * Bc r q q := mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg q q)

lemma av_abs_le (f φ : Fin m → ℝ) (ω : Branch (Fin k → ℝ) r) :
    |av (muM μ) (Hq (r := r) V f q) (fun x => φ x.2) ω| ≤ ∑ x, |φ x| :=
  (nice_Hq hV hU q f φ).abs_av_le (muM_ne_zero hV.ne hV.pos) (hint_Hq hV hU q f) ω

lemma tlt_int (f φ : Fin m → ℝ) :
    Integrable (fun ω => (∏ i ∈ Icc 1 r, Wt (gK k) (lfE (muM μ) (Hq (r := r) V f q)) i ω) *
      av (muM μ) (Hq V f q) (fun x => φ x.2) ω) (brLaw (gK k) r) :=
  tlt_integrable (K_nonneg hV hU q) expMom_gauss (lip_Hq hV hU q f) (nice_Hq hV hU q f φ).meas
    (av_abs_le hV hU q f φ)

/-- Linearity: `E⟨φ⟩ = Σ_x φ(x) ν_r(f)(x)`. -/
lemma nuR_eq_sum (f φ : Fin m → ℝ) : nuR V μ r q f φ = ∑ x, φ x * nuR V μ r q f (ind x) := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have e : ∀ ω, av (muM μ) (Hq (r := r) V f q) (fun x => φ x.2) ω =
      ∑ x, φ x * av (muM μ) (Hq V f q) (fun y => ind x y.2) ω := fun ω => by
    have := av_sum hπ (hint_Hq hV hU q f) Finset.univ φ (C := 1) (g := fun x y => ind x y.2) (fun x _ =>
      { sm := fun ω => (measurable_of_finite _).aestronglyMeasurable
        bd := fun ω => Eventually.of_forall fun s => by unfold ind; split_ifs <;> simp
        meas := by
          exact (nice_Hq (r := r) hV hU q f (ind x)).meas }) ω
    rw [← this]
    congr 1; funext y
    simp only [ind]
    rw [Finset.sum_eq_single y.2 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  unfold nuR tlt
  simp only [e, Finset.mul_sum]
  rw [integral_finsetSum _ fun x _ => ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; ring)
  · have := (tlt_int (r := r) hV hU q f (ind x)).const_mul (φ x)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    dsimp only; ring

lemma nuR_one (f : Fin m → ℝ) : nuR V μ r q f (fun _ => 1) = 1 := by
  have e : av (muM μ) (Hq (r := r) V f q) (fun _ => (1 : ℝ)) = fun _ => 1 := funext fun ω => by
    rw [av_muM (fun x => (hV.pos x).le)]
    simp only [mul_one]
    exact div_self (Z_pos hV.ne hV.pos _ ω).ne'
  unfold nuR
  rw [e]
  exact tlt_const (K_nonneg hV hU q) expMom_gauss (lip_Hq hV hU q f) 1

lemma nuR_ind_nonneg (f : Fin m → ℝ) (x : Fin m) : 0 ≤ nuR V μ r q f (ind x) := by
  unfold nuR tlt
  refine integral_nonneg fun ω => mul_nonneg (Finset.prod_nonneg fun i _ => (exp_pos _).le) ?_
  rw [av_muM (fun x => (hV.pos x).le)]
  refine div_nonneg (Finset.sum_nonneg fun y _ => ?_) (Z_pos hV.ne hV.pos _ ω).le
  refine mul_nonneg (mul_nonneg (hV.pos y).le (exp_pos _).le) ?_
  unfold ind; split_ifs <;> norm_num

lemma sum_nuR_ind (f : Fin m → ℝ) : ∑ x, nuR V μ r q f (ind x) = 1 := by
  have := nuR_eq_sum (r := r) hV hU q f (fun _ => 1)
  rw [nuR_one hV hU q f] at this
  simpa using this.symm

/-- **The tangent line**: `φ_r(f') − φ_r(f) ≥ ν_r(f)·(f' − f)`. -/
lemma phR_tangent (f f' : Fin m → ℝ) :
    nuR V μ r q f (f' - f) ≤ phR V μ r q f' - phR V μ r q f := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have hK := K_nonneg hV hU q (r := r)
  have hL := lip_Hq hV hU q f (r := r)
  have hL' := lip_Hq hV hU q f' (r := r)
  have h1 := tlt_sub_le hK expMom_gauss hL hL'
  refine le_trans ?_ h1
  unfold nuR tlt
  refine integral_mono (tlt_int hV hU q f (f' - f)) ?_ fun ω => ?_
  · simp only [prod_Wt]
    exact integrable_exp_mul expMom_gauss (lgW_lip hK expMom_gauss hL subset_rfl)
      ((hL'.continuous.sub hL.continuous).measurable) (C := ∑ x, |f' x - f x|) fun ω => by
        have := leaf_abs_sub_le hπ (h := fun s => Hq V f q ω s) (h' := fun s => Hq V f' q ω s)
          (B := ∑ x, (|Hq V f q ω x| + |Hq V f' q ω x|)) (measurable_of_finite _) (measurable_of_finite _)
          (fun s => Finset.single_le_sum (f := fun x => |Hq V f q ω x| + |Hq V f' q ω x|)
            (fun _ _ => by positivity) (Finset.mem_univ s) |>.trans' (le_add_of_nonneg_right (abs_nonneg _)))
          (fun s => Finset.single_le_sum (f := fun x => |Hq V f q ω x| + |Hq V f' q ω x|)
            (fun _ _ => by positivity) (Finset.mem_univ s) |>.trans' (le_add_of_nonneg_left (abs_nonneg _)))
          (D := ∑ x, |f' x - f x|) fun s => by
            rw [Hq_sub]
            exact Finset.single_le_sum (f := fun x => |f' x - f x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
        simpa [lfE] using this
  · dsimp only
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => (exp_pos _).le)
    have := leaf_sub_le hπ (h := fun s => Hq V f q ω s) (h' := fun s => Hq V f' q ω s)
      (B := ∑ x, (|Hq V f q ω x| + |Hq V f' q ω x|)) (measurable_of_finite _) (measurable_of_finite _)
      (fun s => Finset.single_le_sum (f := fun x => |Hq V f q ω x| + |Hq V f' q ω x|)
        (fun _ _ => by positivity) (Finset.mem_univ s) |>.trans' (le_add_of_nonneg_right (abs_nonneg _)))
      (fun s => Finset.single_le_sum (f := fun x => |Hq V f q ω x| + |Hq V f' q ω x|)
        (fun _ _ => by positivity) (Finset.mem_univ s) |>.trans' (le_add_of_nonneg_left (abs_nonneg _)))
    simp only [Hq_sub] at this
    simpa [av, lfE] using this

lemma lfE_abs_sub (f f' : Fin m → ℝ) {c : ℝ} (hc : ∀ x, |f' x - f x| ≤ c) (ω : Branch (Fin k → ℝ) r) :
    |lfE (muM μ) (Hq V f' q) ω - lfE (muM μ) (Hq V f q) ω| ≤ c := by
  have hπ := muM_ne_zero hV.ne hV.pos
  have := leaf_abs_sub_le hπ (h := fun s => Hq V f q ω s) (h' := fun s => Hq V f' q ω s)
    (B := ∑ x, (|Hq V f q ω x| + |Hq V f' q ω x|)) (measurable_of_finite _) (measurable_of_finite _)
    (fun s => Finset.single_le_sum (f := fun x => |Hq V f q ω x| + |Hq V f' q ω x|)
      (fun _ _ => by positivity) (Finset.mem_univ s) |>.trans' (le_add_of_nonneg_right (abs_nonneg _)))
    (fun s => Finset.single_le_sum (f := fun x => |Hq V f q ω x| + |Hq V f' q ω x|)
      (fun _ _ => by positivity) (Finset.mem_univ s) |>.trans' (le_add_of_nonneg_left (abs_nonneg _)))
    (D := c) fun s => by rw [Hq_sub]; exact hc s
  simpa [lfE] using this

/-- **The density ratio**: `ν_r(f')(x₀) ≤ e^{2c} ν_r(f)(x₀)` if `|f' − f| ≤ c`, uniformly in the depth. -/
lemma nuR_ratio (f f' : Fin m → ℝ) {c : ℝ} (hc : ∀ x, |f' x - f x| ≤ c) (x₀ : Fin m) :
    nuR V μ r q f' (ind x₀) ≤ exp (2 * c) * nuR V μ r q f (ind x₀) := by
  have hK := K_nonneg hV hU q (r := r)
  have hL := lip_Hq hV hU q f (r := r)
  have hL' := lip_Hq hV hU q f' (r := r)
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  set L := lfE (muM μ) (Hq (r := r) V f q)
  set L' := lfE (muM μ) (Hq (r := r) V f' q)
  have hX : ∀ i ≤ r, ∀ ω, Xrec (gK k) L i ω ≤ Xrec (gK k) L' i ω + c := fun i hi ω =>
    xrec_le_add expMom_gauss hK hL hL' (fun ω => by
      have := lfE_abs_sub hV hU q f f' hc ω; rw [abs_le] at this; linarith) i hi ω
  have hI : Ioc 0 r = Icc 1 r := by ext i; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hE : ∀ ω, lgW (gK k) L' (Icc 1 r) ω - L' ω ≤ lgW (gK k) L (Icc 1 r) ω - L ω + c := fun ω => by
    have e := lgW_sub (P := gK k) L (Nat.zero_le r) ω
    have e' := lgW_sub (P := gK k) L' (Nat.zero_le r) ω
    rw [hI, Nat.sub_zero] at e e'
    rw [e, e']
    have hs : ∑ i ∈ Icc 1 r, Xrec (gK k) L (r - i) ω ≤ ∑ i ∈ Icc 1 r, Xrec (gK k) L' (r - i) ω + r * c := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Icc 1 r) => hX (r - i) (Nat.sub_le r i) ω
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc] at this
      simpa using this
    have h0 := hX r le_rfl ω
    have hz : zt r (0 + 1) = dl r := by simp [zt]
    have hd : dl r * (r * c) + dl r * c = c := by
      unfold dl; field_simp
    rw [hz]
    have hdl := dl_pos r
    nlinarith [mul_le_mul_of_nonneg_left hs hdl.le, mul_le_mul_of_nonneg_left h0 hdl.le]
  have hA : ∀ ω, ∑ x, μ x * exp (Hq V f' q ω x) * ind x₀ x ≤ exp c * ∑ x, μ x * exp (Hq V f q ω x) * ind x₀ x :=
    fun ω => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hi : 0 ≤ ind x₀ x := by unfold ind; split_ifs <;> norm_num
      have h1 : exp (Hq V f' q ω x) ≤ exp c * exp (Hq V f q ω x) := by
        rw [← exp_add]; refine exp_le_exp.2 ?_
        have := Hq_sub (V := V) (r := r) f f' q ω x
        have := (abs_le.1 (hc x)).2
        linarith
      have := mul_le_mul_of_nonneg_left h1 (hμ x)
      have := mul_le_mul_of_nonneg_right this hi
      linarith
  have key : ∀ ω, (∏ i ∈ Icc 1 r, Wt (gK k) L' i ω) * av (muM μ) (Hq V f' q) (fun x => ind x₀ x.2) ω ≤
      exp (2 * c) * ((∏ i ∈ Icc 1 r, Wt (gK k) L i ω) * av (muM μ) (Hq V f q) (fun x => ind x₀ x.2) ω) := fun ω => by
    rw [prod_Wt, prod_Wt, av_muM hμ, av_muM hμ]
    have eZ : ∀ g : Fin m → ℝ, ∑ x, μ x * exp (Hq (r := r) V g q ω x) =
        exp (lfE (muM μ) (Hq V g q) ω) := fun g => by
      rw [lfE_muM hμ, exp_log (Z_pos hV.ne hV.pos _ ω)]
    rw [eZ f, eZ f']
    have r1 : exp (lgW (gK k) L' (Icc 1 r) ω) * ((∑ x, μ x * exp (Hq V f' q ω x) * ind x₀ x) / exp (L' ω)) =
        exp (lgW (gK k) L' (Icc 1 r) ω - L' ω) * ∑ x, μ x * exp (Hq V f' q ω x) * ind x₀ x := by
      rw [exp_sub]; field_simp
    have r2 : exp (lgW (gK k) L (Icc 1 r) ω) * ((∑ x, μ x * exp (Hq V f q ω x) * ind x₀ x) / exp (L ω)) =
        exp (lgW (gK k) L (Icc 1 r) ω - L ω) * ∑ x, μ x * exp (Hq V f q ω x) * ind x₀ x := by
      rw [exp_sub]; field_simp
    rw [r1, r2]
    have hA0 : 0 ≤ ∑ x, μ x * exp (Hq V f q ω x) * ind x₀ x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hμ x) (exp_pos _).le)
        (by unfold ind; split_ifs <;> norm_num)
    calc exp (lgW (gK k) L' (Icc 1 r) ω - L' ω) * ∑ x, μ x * exp (Hq V f' q ω x) * ind x₀ x
        ≤ exp (lgW (gK k) L (Icc 1 r) ω - L ω + c) * (exp c * ∑ x, μ x * exp (Hq V f q ω x) * ind x₀ x) :=
          mul_le_mul (exp_le_exp.2 (hE ω)) (hA ω)
            (Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hμ x) (exp_pos _).le)
              (by unfold ind; split_ifs <;> norm_num)) (exp_pos _).le
      _ = exp (2 * c) * (exp (lgW (gK k) L (Icc 1 r) ω - L ω) * ∑ x, μ x * exp (Hq V f q ω x) * ind x₀ x) := by
          rw [exp_add, show 2 * c = c + c by ring, exp_add]; ring
  unfold nuR tlt
  rw [← integral_const_mul]
  exact integral_mono (tlt_int hV hU q f' (ind x₀)) ((tlt_int hV hU q f (ind x₀)).const_mul _) key

lemma nuR_ind_le_one (f : Fin m → ℝ) (x : Fin m) : nuR V μ r q f (ind x) ≤ 1 := by
  rw [← sum_nuR_ind (r := r) hV hU q f]
  exact Finset.single_le_sum (f := fun x => nuR V μ r q f (ind x)) (fun y _ => nuR_ind_nonneg hV hU q f y)
    (Finset.mem_univ x)

lemma nuR_ind_close (f f' : Fin m → ℝ) {c : ℝ} (hc : ∀ x, |f' x - f x| ≤ c) (x : Fin m) :
    |nuR V μ r q f' (ind x) - nuR V μ r q f (ind x)| ≤ exp (2 * c) - 1 := by
  have h1 := nuR_ratio hV hU q f f' hc x (r := r)
  have h2 := nuR_ratio hV hU q f' f (c := c) (fun y => by rw [abs_sub_comm]; exact hc y) x (r := r)
  have a1 := nuR_ind_le_one hV hU q f x (r := r)
  have a2 := nuR_ind_le_one hV hU q f' x (r := r)
  have b1 := nuR_ind_nonneg hV hU q f x (r := r)
  have b2 := nuR_ind_nonneg hV hU q f' x (r := r)
  have he : 1 ≤ exp (2 * c) := by
    have := (abs_nonneg _).trans (hc x)
    exact one_le_exp (by linarith)
  rw [abs_le]; constructor <;> nlinarith

/-- **The bracket**: `ν_r(f)·h ≤ φ_r(f+h) − φ_r(f) ≤ ν_r(f)·h + (e^{2c} − 1) Σ|h|` for `|h| ≤ c`. -/
lemma phR_bracket (f h : Fin m → ℝ) {c : ℝ} (hc : ∀ x, |h x| ≤ c) :
    ∑ x, h x * nuR V μ r q f (ind x) ≤ phR V μ r q (f + h) - phR V μ r q f ∧
      phR V μ r q (f + h) - phR V μ r q f ≤
        ∑ x, h x * nuR V μ r q f (ind x) + (exp (2 * c) - 1) * ∑ x, |h x| := by
  have t1 := phR_tangent hV hU q f (f + h) (r := r)
  have t2 := phR_tangent hV hU q (f + h) f (r := r)
  rw [add_sub_cancel_left, nuR_eq_sum hV hU q] at t1
  rw [nuR_eq_sum hV hU q] at t2
  refine ⟨t1, ?_⟩
  have e2 : ∑ x, (f - (f + h)) x * nuR V μ r q (f + h) (ind x) = -∑ x, h x * nuR V μ r q (f + h) (ind x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [e2] at t2
  have hd : ∑ x, h x * nuR V μ r q (f + h) (ind x) - ∑ x, h x * nuR V μ r q f (ind x) ≤
      (exp (2 * c) - 1) * ∑ x, |h x| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := nuR_ind_close hV hU q f (f + h) (c := c) (fun y => by simpa using hc y) x (r := r)
    rw [← mul_sub, mul_comm (exp (2 * c) - 1)]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left this (abs_nonneg _))
  linarith

end Depth

/-! ### The limit `r → ∞` -/

lemma tendsto_of_bracket {u : ℕ → ℝ} {a : ℝ → ℕ → ℝ} (ha : ∀ ε > 0, ∃ l, Tendsto (a ε) atTop (𝓝 l)) {e : ℝ → ℝ}
    (he : ∀ η > 0, ∃ ε > 0, e ε < η) (hb : ∀ ε > 0, ∀ R, |u R - a ε R| ≤ e ε) : ∃ L, Tendsto u atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun η hη => ?_)
  obtain ⟨ε, hε, heε⟩ := he (η / 3) (by positivity)
  obtain ⟨l, hl⟩ := ha ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (η / 3) (by positivity)
  refine ⟨N, fun i hi j hj => ?_⟩
  have h1 := hb ε hε i
  have h2 := hb ε hε j
  have h3 := hN i hi j hj
  rw [Real.dist_eq] at h3 ⊢
  calc |u i - u j| = |(u i - a ε i) + (a ε i - a ε j) - (u j - a ε j)| := by ring_nf
    _ ≤ |u i - a ε i| + |a ε i - a ε j| + |u j - a ε j| := by
        refine (abs_sub _ _).trans ?_; gcongr; exact abs_add_le _ _
    _ < η := by linarith

lemma exp_small : ∀ η > 0, ∃ ε > 0, exp (2 * ε) - 1 < η := fun η hη => by
  refine ⟨log (1 + η / 2) / 2, by have := Real.log_pos (show (1 : ℝ) < 1 + η / 2 by linarith); positivity, ?_⟩
  rw [show 2 * (log (1 + η / 2) / 2) = log (1 + η / 2) by ring, exp_log (by linarith)]
  linarith

lemma sum_ind_mul (x : Fin m) (t : ℝ) (g : Fin m → ℝ) : ∑ y, t * ind x y * g y = t * g x := by
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [ind, hy]) (by simp)]
  simp [ind]

lemma sum_abs_ind (x : Fin m) (t : ℝ) : ∑ y, |t * ind x y| = |t| := by
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [ind, hy]) (by simp)]
  simp [ind]

lemma abs_ind_le (x : Fin m) (t : ℝ) (y : Fin m) : |t * ind x y| ≤ |t| := by
  unfold ind; split_ifs <;> simp

section Limit

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {q : ℝ → KM k} (hq : q ∈ QP k)
include hV hU hq

lemma phR_tendsto (f : Fin m → ℝ) :
    Tendsto (fun R => phR V μ R (smp R q) f) atTop (𝓝 (-psiF V μ f q)) := by
  have := ((lem_functionals_a_psi hV hU f).2.1 q hq).neg
  refine this.congr fun R => ?_
  simp [psiStep, phR]

lemma nuR_tendsto (f : Fin m → ℝ) (x : Fin m) :
    Tendsto (fun R => nuR V μ R (smp R q) f (ind x)) atTop (𝓝 (nuStar V μ f q x)) := by
  set a : ℝ → ℕ → ℝ := fun ε R => (phR V μ R (smp R q) (f + fun y => ε * ind x y) - phR V μ R (smp R q) f) / ε
  have ha : ∀ ε > 0, ∃ l, Tendsto (a ε) atTop (𝓝 l) := fun ε hε =>
    ⟨_, ((phR_tendsto hV hU hq _).sub (phR_tendsto hV hU hq f)).div_const ε⟩
  have hb : ∀ ε > 0, ∀ R, |nuR V μ R (smp R q) f (ind x) - a ε R| ≤ exp (2 * ε) - 1 := fun ε hε R => by
    have hc : ∀ y, |ε * ind x y| ≤ ε := fun y => (abs_ind_le x ε y).trans (abs_of_pos hε).le
    obtain ⟨h1, h2⟩ := phR_bracket hV hU (smp R q) f (fun y => ε * ind x y) hc (r := R)
    simp only [sum_ind_mul, sum_abs_ind, abs_of_pos hε] at h1 h2
    simp only [a]
    set D := phR V μ R (smp R q) (f + fun y => ε * ind x y) - phR V μ R (smp R q) f
    set ν := nuR V μ R (smp R q) f (ind x)
    have d1 : ν ≤ D / ε := by rw [le_div_iff₀ hε]; linarith
    have d2 : D / ε ≤ ν + (exp (2 * ε) - 1) := by rw [div_le_iff₀ hε]; linarith
    rw [abs_le]; constructor <;> linarith
  obtain ⟨L, hL⟩ := tendsto_of_bracket ha exp_small hb
  have e : nuStar V μ f q x = L := by
    unfold nuStar
    exact hL.limUnder_eq
  rw [e]; exact hL

lemma nuStar_mem (f : Fin m → ℝ) : nuStar V μ f q ∈ stdSimplex ℝ (Fin m) := by
  refine ⟨fun x => ge_of_tendsto' (nuR_tendsto hV hU hq f x) fun R => nuR_ind_nonneg hV hU _ f x, ?_⟩
  have := tendsto_finsetSum Finset.univ fun x _ => nuR_tendsto hV hU hq f x
  simp only [sum_nuR_ind hV hU] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

/-- The bracket in the limit: `−ψ_·(q)` is differentiable at `f` with gradient `ν*`, with an explicit remainder. -/
lemma psiF_bracket (f h : Fin m → ℝ) {c : ℝ} (hc : ∀ x, |h x| ≤ c) :
    ∑ x, h x * nuStar V μ f q x ≤ psiF V μ f q - psiF V μ (f + h) q ∧
      psiF V μ f q - psiF V μ (f + h) q ≤ ∑ x, h x * nuStar V μ f q x + (exp (2 * c) - 1) * ∑ x, |h x| := by
  have hS := tendsto_finsetSum Finset.univ fun x (_ : x ∈ Finset.univ) =>
    (nuR_tendsto hV hU hq f x).const_mul (h x)
  have hD := (phR_tendsto hV hU hq (f + h)).sub (phR_tendsto hV hU hq f)
  have e : -psiF V μ (f + h) q - -psiF V μ f q = psiF V μ f q - psiF V μ (f + h) q := by ring
  rw [e] at hD
  constructor
  · exact le_of_tendsto_of_tendsto' hS hD fun R => (phR_bracket hV hU (smp R q) f h hc (r := R)).1
  · exact le_of_tendsto_of_tendsto' hD (hS.add_const _) fun R => (phR_bracket hV hU (smp R q) f h hc (r := R)).2

end Limit

/-- **`lem:gtype` (b)**: `ψ_f(q) = min_ν {g_ν(q) − Σ_x ν_x f(x)}`, and the unique minimiser is `ν*(q,f)`. -/
theorem lem_gtype_b {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    {q : ℝ → KM k} (hq : q ∈ QP k) :
    nuStar V μ f q ∈ stdSimplex ℝ (Fin m) ∧
    ∀ ν ∈ stdSimplex ℝ (Fin m), psiF V μ f q ≤ gnu V μ ν q - ∑ x, ν x * f x ∧
      (psiF V μ f q = gnu V μ ν q - ∑ x, ν x * f x ↔ ν = nuStar V μ f q) := by
  refine ⟨nuStar_mem hV hU hq f, fun ν hν => ⟨?_, ⟨fun heq => ?_, fun he => ?_⟩⟩⟩
  · have := le_gnu hV hU hν hq f
    linarith
  · -- `ν` is a subgradient at `f`, and `−ψ_·(q)` is differentiable at `f` with gradient `ν*`
    funext x
    have key : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ ε > 0, s * (ν x - nuStar V μ f q x) ≤ exp (2 * ε) - 1 := by
      intro s hs ε hε
      have habs : |s| = 1 := by rcases hs with h | h <;> simp [h]
      have hc : ∀ y, |s * ε * ind x y| ≤ ε := fun y => (abs_ind_le x (s * ε) y).trans
        (by rw [abs_mul, habs, one_mul, abs_of_pos hε])
      obtain ⟨-, h2⟩ := psiF_bracket hV hU hq f (fun y => s * ε * ind x y) hc
      have h3 := le_gnu hV hU hν hq (f + fun y => s * ε * ind x y)
      have e1 : ∑ y, ν y * (f + fun y => s * ε * ind x y) y = ∑ y, ν y * f y + s * ε * ν x := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [← sum_ind_mul x (s * ε) ν]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e1] at h3
      rw [sum_ind_mul, sum_abs_ind, abs_mul, habs, one_mul, abs_of_pos hε] at h2
      have h4 : s * ε * ν x ≤ s * ε * nuStar V μ f q x + (exp (2 * ε) - 1) * ε := by linarith
      have h5 : ε * (s * (ν x - nuStar V μ f q x)) ≤ ε * (exp (2 * ε) - 1) := by nlinarith
      exact le_of_mul_le_mul_left h5 hε
    have hle : ∀ s : ℝ, s = 1 ∨ s = -1 → s * (ν x - nuStar V μ f q x) ≤ 0 := fun s hs => by
      by_contra hcon
      push_neg at hcon
      obtain ⟨ε, hε, heε⟩ := exp_small _ hcon
      linarith [key s hs ε hε]
    have a1 := hle 1 (Or.inl rfl)
    have a2 := hle (-1) (Or.inr rfl)
    linarith
  · -- `ν*` attains the supremum in `g_ν*(q)`
    subst he
    have h1 := le_gnu hV hU hν hq f
    have h2 : gnu V μ (nuStar V μ f q) q ≤ psiF V μ f q + ∑ x, nuStar V μ f q x * f x := gnu_le fun f' => by
      have hc : ∀ x, |(f' - f) x| ≤ ∑ y, |(f' - f) y| := fun x =>
        Finset.single_le_sum (f := fun y => |(f' - f) y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
      obtain ⟨h3, -⟩ := psiF_bracket hV hU hq f (f' - f) hc
      rw [add_sub_cancel] at h3
      have e : ∑ x, (f' - f) x * nuStar V μ f q x = ∑ x, nuStar V μ f q x * f' x - ∑ x, nuStar V μ f q x * f x := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by simp only [Pi.sub_apply]; ring
      linarith
    linarith

end GaussianComparison.Cascade
