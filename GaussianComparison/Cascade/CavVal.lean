/-
Paper V, `app:cavity`: the value of the limit system of the new column.

The noise is integrated out exactly, and the limit is the one-body recursion `ψ_f` of `eq:onebody` with an effective field `f`.

Everything here is proved.
-/
import GaussianComparison.Cascade.CavNew
import GaussianComparison.Cascade.GTypeB
import GaussianComparison.Cascade.TinQuadK

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

variable {k m : ℕ} {B : CavB k m} {r : ℕ}

/-- `E e^{b·z} = e^{|b|²/2}`. -/
lemma gauss_lin (b : Fin k → ℝ) : ∫ z, exp (b ⬝ᵥ z) ∂gaussV (E := Fin k) 1 = exp (1 / 2 * (b ⬝ᵥ b)) := by
  have := gauss_mat (k := k) (N := 0) Matrix.PosSemidef.zero b
  simpa using this

/-- The path `q_l = (λ²α/2)(ℓ_l + c(1+lδ))`. -/
def qN (B : CavB k m) (r : ℕ) (ℓ : ℕ → KM k) (l : ℕ) : KM k := (B.lam ^ 2 * B.α / 2) • (ℓ l + (B.c * (1 + l * dl r)) • 1)

/-- The effective field on the labels. -/
def fE (B : CavB k m) (r : ℕ) (Sb Hb' : KM k) (νb : Fin m → ℝ) (x : Fin m) : ℝ := fN B r Hb' νb x + 1 / 2 * (B.V x ⬝ᵥ (bdN B r Sb *ᵥ B.V x))

lemma bN_two (ℓ : ℕ → KM k) : bN B r ℓ = fun l => (2 : ℝ) • qN B r ℓ l := by
  funext l; unfold bN qN; rw [smul_smul]; congr 1; ring

lemma qN_mono (hB : B.OK) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') : MonoT r (qN B r ℓ) := by
  have : Fact B.OK := ⟨hB⟩
  have h := (limOK_new hB hR (νb := fun _ => 0) (fun _ => by simp)).mono
  have e : qN B r ℓ = fun l => (1 / 2 : ℝ) • bN B r ℓ l := by funext l; rw [bN_two]; simp only [smul_smul]; norm_num
  rw [e]
  refine ⟨h.1.smul (by norm_num), fun l hl => ?_⟩
  rw [← smul_sub]; exact (h.2 l hl).smul (by norm_num)

lemma wq_two {q : ℕ → KM k} (hq : MonoT r q) (ω : Branch (Fin k → ℝ) r) : wq (fun l => (2 : ℝ) • q l) ω = √2 • wq q ω := by
  unfold wq
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : (2 : ℝ) • q l - prevM (fun l => (2 : ℝ) • q l) l = (2 : ℝ) • (q l - prevM q l) := by
    unfold prevM; split_ifs <;> simp [smul_sub]
  rw [e, msq_smul zero_le_two (hq.incr_psd (Nat.lt_succ_iff.1 l.2)), Matrix.smul_mulVec]

/-- **The exponent of the limit** is the exponent of `eq:onebody`. -/
lemma Hb_new (hB : B.OK) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') (νb : Fin m → ℝ) :
    Hb (r := r) (vN B) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb) = Hq B.V (fE B r Sb Hb' νb) (qN B r ℓ) := by
  have : Fact B.OK := ⟨hB⟩
  have hq := qN_mono hB hR
  have hD : (bdN B r Sb - bN B r ℓ r).PosSemidef := (limOK_new hB hR (νb := fun _ => 0) (fun _ => by simp)).psd
  funext ω x
  unfold Hb Hq lfE
  have e1 : ∀ ν : Fin k → ℝ, exp (TinLip.Hk 1 (vN B x) (bdN B r Sb) r (bN B r ℓ) ω ν) = exp (wq (bN B r ℓ) ω ⬝ᵥ B.V x) * exp ((msq (bdN B r Sb - bN B r ℓ r) *ᵥ B.V x) ⬝ᵥ ν) := fun ν => by
    unfold TinLip.Hk vN
    rw [← exp_add]; congr 1
    have h1 : (msq (bdN B r Sb - bN B r ℓ r) *ᵥ ν) ⬝ᵥ B.V x = (msq (bdN B r Sb - bN B r ℓ r) *ᵥ B.V x) ⬝ᵥ ν := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, msq_transpose]
    rw [add_dotProduct, h1]; ring
  simp only [e1]
  rw [integral_const_mul, gauss_lin, ← exp_add, Real.log_exp]
  have h2 : (msq (bdN B r Sb - bN B r ℓ r) *ᵥ B.V x) ⬝ᵥ (msq (bdN B r Sb - bN B r ℓ r) *ᵥ B.V x) = B.V x ⬝ᵥ ((bdN B r Sb - bN B r ℓ r) *ᵥ B.V x) := by
    conv_rhs => rw [← msq_mul_self hD]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (B.V x), ← Matrix.mulVec_transpose, msq_transpose]
  rw [h2, Matrix.sub_mulVec, dotProduct_sub]
  have h3 : wq (bN B r ℓ) ω = √2 • wq (qN B r ℓ) ω := by rw [bN_two, wq_two hq]
  have h4 : B.V x ⬝ᵥ (bN B r ℓ r *ᵥ B.V x) = 2 * (B.V x ⬝ᵥ (qN B r ℓ r *ᵥ B.V x)) := by rw [bN_two, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h3, h4, smul_dotProduct, smul_eq_mul]
  unfold fE; ring

/-- **The value of the new column.** -/
lemma FV_new (hB : B.OK) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') (νb : Fin m → ℝ) :
    FV r (muM B.μ) (vN B) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb) = -psiStep B.V B.μ (fE B r Sb Hb' νb) r (qN B r ℓ) := by
  unfold FV psiStep; rw [Hb_new hB hR, neg_neg]

lemma nav_const {K : ℕ} {X : Type} (v : X → (Fin K → ℝ) → ℝ) (b : ℕ → KM K) (bd : KM K) (Ψ : X → ℝ)
    (hi : ∀ (ω : Branch (Fin K → ℝ) r) x, 0 < ∫ ν, exp (TinLip.Hk 1 (v x) bd r b ω ν) ∂gaussV (E := Fin K) 1) (q : Branch (Fin K → ℝ) r × X) :
    nav (r := r) v b bd (fun x _ => Ψ x) q = Ψ q.2 := by
  unfold nav; rw [integral_const_mul]; exact mul_div_cancel_right₀ _ (hi _ _).ne'

lemma noise_pos (ω : Branch (Fin k → ℝ) r) (x : Fin m) (b : ℕ → KM k) (bd : KM k) : 0 < ∫ ν, exp (TinLip.Hk 1 (vN B x) bd r b ω ν) ∂gaussV (E := Fin k) 1 := by
  have e1 : ∀ ν : Fin k → ℝ, exp (TinLip.Hk 1 (vN B x) bd r b ω ν) = exp (wq b ω ⬝ᵥ B.V x) * exp ((msq (bd - b r) *ᵥ B.V x) ⬝ᵥ ν) := fun ν => by
    unfold TinLip.Hk vN
    rw [← exp_add]; congr 1
    have h1 : (msq (bd - b r) *ᵥ ν) ⬝ᵥ B.V x = (msq (bd - b r) *ᵥ B.V x) ⬝ᵥ ν := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, msq_transpose]
    rw [add_dotProduct, h1]; ring
  simp only [e1]
  rw [integral_const_mul, gauss_lin]; positivity

/-- **The averages of the new column.** -/
lemma FL_new (hB : B.OK) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') (νb : Fin m → ℝ) (Ψ₁ Ψ₂ : Fin m → ℝ) (l : ℕ) :
    FL r (muM B.μ) (vN B) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb) (fun x _ => Ψ₁ x) (fun x _ => Ψ₂ x) l =
      lev (r := r) (gK k) (muM B.μ) (Hq B.V (fE B r Sb Hb' νb) (qN B r ℓ)) l fun x y => Ψ₁ x.2 * Ψ₂ y.2 := by
  unfold FL
  rw [Hb_new hB hR]
  simp only [nav_const (vN B) (bN B r ℓ) (bdN B r Sb) _ fun ω x => noise_pos ω x _ _]

/-- The overlap of the new column. -/
lemma FL_new_dpsi (hB : B.OK) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') (νb : Fin m → ℝ) (a b : Fin k) (l : ℕ) :
    FL r (muM B.μ) (vN B) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb) (fun x _ => B.V x a) (fun x _ => B.V x b) l =
      dpsiStep B.V B.μ (fE B r Sb Hb' νb) r (qN B r ℓ) l a b := by
  rw [FL_new hB hR]; rfl

/-- One replica at every level. -/
lemma lev_one {M S : Type} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace S] {P : ℕ → Measure M} (hP : ExpMom P)
    {π₀ : Measure S} [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M r → S → ℝ} {K C₀ : ℝ} (h : HOK H K C₀) {l : ℕ} (hl : l ≤ r) {f : Branch M r × S → ℝ} {C : ℝ} (hf : OB C f) :
    lev P π₀ H l (fun x _ => f x) = tlt P (lfE π₀ H) (av π₀ H f) := by
  have h1 := h.tlt_mul_condB hP hπ₀ hl hf (OB.const 1)
  simp only [mul_one] at h1
  rw [← h1]
  congr 1; funext ω
  rw [h.condB_const hP hπ₀ hl, mul_one]

/-- **The type of the new column.** -/
lemma FL_new_nu (hB : B.OK) {ℓ : ℕ → KM k} {Sb Hb' : KM k} (hR : RowLim B r ℓ Sb Hb') (νb : Fin m → ℝ) (a : Fin m) {l : ℕ} (hl : l ≤ r) :
    FL r (muM B.μ) (vN B) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb) (fun x _ => ind a x) (fun _ _ => 1) l =
      nuR B.V B.μ r (qN B r ℓ) (fE B r Sb Hb' νb) (ind a) := by
  have : Fact B.OK := ⟨hB⟩
  have hμ := muM_prob hB.hV
  obtain ⟨K, C, hK⟩ := Hb_HOK (r := r) (vNOK hB) (fN B r Hb' νb) (bN B r ℓ) (bdN B r Sb)
  rw [Hb_new hB hR] at hK
  rw [FL_new hB hR (Ψ₂ := fun _ => 1)]
  simp only [mul_one]
  exact lev_one expMom_gauss (NeZero.ne _) hK hl (f := fun x => ind a x.2) (C := 1) ⟨(measurable_of_countable (ind a)).comp measurable_snd, fun x => by unfold ind; split_ifs <;> simp⟩

end GaussianComparison.Cascade.Cav
