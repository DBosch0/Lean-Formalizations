/-
Paper IV, `app:lb`: the lower bound with probability tending to one (`lb_event`).

**Status: proved.** For closed `C` and `c ≤ e` on `C`, with probability tending to one every `Q` with overlaps in `C` has
`𝓛̃_n(Q) ≥ c − ε`. Gordon's inequality (`gordon_side`) is applied to the fields with the row inputs `z` as side information;
the auxiliary problem is bounded with finitely many multipliers `β` and a finite grid of `Λ`.
-/
import GaussianComparison.Attention.PotCover
import GaussianComparison.Gaussian.GordonForm

open Finset Real MeasureTheory Matrix Filter Topology
open ProbabilityTheory
open GaussianComparison.Limit (Sizes ConvProb ProbTo1 LiminfGe LimsupLe)

noncomputable section

namespace GaussianComparison.Attention

open Explore

/-! ### The problem in coordinates -/

set_option maxHeartbeats 800000 in
lemma attn_value_expl (P : Params) (th m : ℝ) {n d p : ℕ} (hd : 0 < d) {u Qs : Fin d → ℝ} (hQ0 : 0 < Qs ⬝ᵥ Qs) {E : Matrix (Fin d) (Fin 2) ℝ}
    {E' : Matrix (Fin d) (Fin p) ℝ} (hE : Eᵀ * E = 1) (hE2 : E'ᵀ * E' = 1) (hE3 : Eᵀ * E' = 0) (hEQ : ∀ i, √(Qs ⬝ᵥ Qs) * E i 0 = Qs i)
    (hEu : ∀ i, E i 1 = u i) (z : Fin n → Fin 2 × Fin 2 → ℝ) (G : (Fin n × Fin 2) × Fin p → ℝ) (R : Fin p → Fin 1 → ℝ) (x : Data n d)
    (hx : ∀ μ l i, x μ l i = P.σ * (∑ a, z μ (a, l) * E i a + ∑ k, G ((μ, l), k) * E' i k)) :
    ∀ Q : Fin d → ℝ, Q = √(d : ℝ) • (E *ᵥ ![th, m] + E' *ᵥ fun k => (P.σ)⁻¹ * R k 0) → mOv u Q = m ∧ thOv Qs Q = √(Qs ⬝ᵥ Qs / d) * th ∧
      riskF P u Qs x Q = (n : ℝ)⁻¹ * ∑ μ, gLoss P (fun l => bvec P th m (z μ) l + ∑ k, G ((μ, l), k) * R k 0) (fun l => √(Qs ⬝ᵥ Qs / d) * hstar P (z μ) l) +
        (n : ℝ)⁻¹ * (P.lam / 2 * (d * ((th ^ 2 + m ^ 2) + (∑ k, ∑ b, R k b ^ 2) / P.σ ^ 2))) := by
  intro Q hQdef
  have hσ := P.hσ
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  set N := √(Qs ⬝ᵥ Qs) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 hQ0
  set r := √(Qs ⬝ᵥ Qs / d) with hr
  have hxv : ∀ μ l, x μ l = P.σ • (E *ᵥ (fun a => z μ (a, l)) + E' *ᵥ fun k => G ((μ, l), k)) := fun μ l => by
    funext i
    simp only [hx, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    congr 2
    · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hu : u = E *ᵥ ![0, 1] + E' *ᵥ 0 := by
    funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hEu]
  have hQs : Qs = N • (E *ᵥ ![1, 0] + E' *ᵥ 0) := by
    funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hEQ]
  have hm : mOv u Q = m := by
    unfold mOv
    have : u ⬝ᵥ Q = √(d : ℝ) * m := by
      rw [hu]; simp only [hQdef]
      rw [dotProduct_smul, frame_dot hE hE2 hE3]; simp [dotProduct, Fin.sum_univ_two]
    rw [this]; field_simp
  have hf : ∀ μ, fields u Q (x μ) = fun l => bvec P th m (z μ) l + ∑ k, G ((μ, l), k) * R k 0 := fun μ => by
    funext l
    have h1 : x μ l ⬝ᵥ Q = √(d : ℝ) * (P.σ * (z μ (0, l) * th + z μ (1, l) * m) + ∑ k, G ((μ, l), k) * R k 0) := by
      rw [hxv]; simp only [hQdef]
      rw [smul_dotProduct, dotProduct_smul, frame_dot hE hE2 hE3]
      have h2 : (fun k => G ((μ, l), k)) ⬝ᵥ (fun k => (P.σ)⁻¹ * R k 0) = (P.σ)⁻¹ * ∑ k, G ((μ, l), k) * R k 0 := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h2]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      field_simp
    simp only [fields, hm, h1, bvec, hExpl]
    field_simp; ring
  have ht : ∀ μ, tfields Qs (x μ) = fun l => r * hstar P (z μ) l := fun μ => by
    funext l
    have h1 : x μ l ⬝ᵥ Qs = N * (P.σ * z μ (0, l)) := by
      rw [hxv, hQs, smul_dotProduct, dotProduct_smul, frame_dot hE hE2 hE3]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      ring
    have h2 : r = N / √(d : ℝ) := Real.sqrt_div hQ0.le _
    simp only [tfields, h1, h2, hstar]; ring
  have hQQ : Q ⬝ᵥ Q = d * ((th ^ 2 + m ^ 2) + (∑ k, ∑ b, R k b ^ 2) / P.σ ^ 2) := by
    simp only [hQdef]
    rw [smul_dotProduct, dotProduct_smul, frame_dot hE hE2 hE3, smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hd0.le]
    congr 1
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_one, Finset.sum_div]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by field_simp
  have hth : thOv Qs Q = r * th := by
    have h1 : Q ⬝ᵥ Qs = √(d : ℝ) * (N * th) := by
      rw [hQs]; simp only [hQdef]
      rw [smul_dotProduct, dotProduct_smul, frame_dot hE hE2 hE3]
      simp [dotProduct, Fin.sum_univ_two]
    have h2 : r = N / √(d : ℝ) := Real.sqrt_div hQ0.le _
    unfold thOv; rw [h1, h2]
    rw [div_mul_eq_mul_div, div_eq_div_iff hd0.ne' hsd.ne']
    linear_combination (N * th) * Real.mul_self_sqrt hd0.le
  have hval : riskF P u Qs x Q = (n : ℝ)⁻¹ * ∑ μ, gLoss P (fun l => bvec P th m (z μ) l + ∑ k, G ((μ, l), k) * R k 0) (fun l => r * hstar P (z μ) l) +
      (n : ℝ)⁻¹ * (P.lam / 2 * (d * ((th ^ 2 + m ^ 2) + (∑ k, ∑ b, R k b ^ 2) / P.σ ^ 2))) := by
    have h1 : ∑ μ, gLoss P (fields u Q (x μ)) (tfields Qs (x μ)) = ∑ μ, gLoss P (fun l => bvec P th m (z μ) l + ∑ k, G ((μ, l), k) * R k 0) (fun l => r * hstar P (z μ) l) :=
      Finset.sum_congr rfl fun μ _ => by rw [hf, ht]
    rw [riskF, hQQ, mul_add, h1]
  exact ⟨hm, hth, hval⟩


/-- Every `Q` has coordinates. -/
lemma exists_coord {d p : ℕ} (hd : 0 < d) {σ : ℝ} (hσ : 0 < σ) {E : Matrix (Fin d) (Fin 2) ℝ} {E' : Matrix (Fin d) (Fin p) ℝ} (hE1 : E * Eᵀ + E' * E'ᵀ = 1) (Q : Fin d → ℝ) :
    ∃ (th m : ℝ) (R : Fin p → Fin 1 → ℝ), Q = √(d : ℝ) • (E *ᵥ ![th, m] + E' *ᵥ fun k => σ⁻¹ * R k 0) := by
  have hsd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hd)).ne'
  refine ⟨(√(d : ℝ))⁻¹ * (Eᵀ *ᵥ Q) 0, (√(d : ℝ))⁻¹ * (Eᵀ *ᵥ Q) 1, fun k _ => σ * ((√(d : ℝ))⁻¹ * (E'ᵀ *ᵥ Q) k), ?_⟩
  have h1 : ![(√(d : ℝ))⁻¹ * (Eᵀ *ᵥ Q) 0, (√(d : ℝ))⁻¹ * (Eᵀ *ᵥ Q) 1] = (√(d : ℝ))⁻¹ • (Eᵀ *ᵥ Q) := by
    funext i; fin_cases i <;> simp
  have h2 : (fun k => σ⁻¹ * (σ * ((√(d : ℝ))⁻¹ * (E'ᵀ *ᵥ Q) k))) = (√(d : ℝ))⁻¹ • (E'ᵀ *ᵥ Q) := by
    funext k; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  rw [h1, h2, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, smul_smul, mul_inv_cancel₀ hsd, one_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hE1, Matrix.one_mulVec]

variable (P : Params)

lemma gLoss_teacher' (h : Fin 2 → ℝ) (r : ℝ) (z : Fin 2 × Fin 2 → ℝ) :
    gLoss P h (hstar P z) ≤ gLoss P h (fun l => r * hstar P z l) + Dt P r z := by
  have hσ := sq_nonneg P.σ
  have h1 : ∀ (t t' s : ℝ), 0 ≤ t ∧ t ≤ 1 → 0 ≤ t' ∧ t' ≤ 1 → 0 ≤ s ∧ s ≤ 1 → (t - s) ^ 2 ≤ (t' - s) ^ 2 + 2 * |t - t'| := fun t t' s ht ht' hs => by
    rcases abs_cases (t - t') with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
  have c1 := h1 _ _ (s1 h) (Tm_mem P (hstar P z) 0) (Tm_mem P (fun l => r * hstar P z l) 0) ⟨logit_nonneg _, logit_le_one _⟩
  have c2 := h1 _ _ (s2 h) (Tm_mem P (hstar P z) 1) (Tm_mem P (fun l => r * hstar P z l) 1) ⟨logit_nonneg _, logit_le_one _⟩
  rw [abs_sub_comm] at c1 c2
  unfold gLoss Dt
  rw [Fin.sum_univ_two]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add c1 c2) hσ]

/-- The variables `((θ', m), R)`. -/
abbrev Wv (p : ℕ) := (ℝ × ℝ) × (Fin p → ℝ)

/-- The objective in the fields. -/
def Fr (r : ℝ) (n d : ℕ) {p : ℕ} (z : Fin n → Fin 2 × Fin 2 → ℝ) (w : Wv p) (U : Fin n × Fin 2 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ μ, gLoss P (fun l => bvec P w.1.1 w.1.2 (z μ) l + U (μ, l)) (fun l => r * hstar P (z μ) l) +
    (n : ℝ)⁻¹ * (P.lam / 2 * (d * ((w.1.1 ^ 2 + w.1.2 ^ 2) + (∑ k, w.2 k ^ 2) / P.σ ^ 2)))

/-- The parameter `(θ', m, |R|)` of `w`. -/
def pOf {p : ℕ} (w : Wv p) : ℝ × ℝ × ℝ := (w.1.1, w.1.2, nm w.2)

lemma exists_Lam {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : 0 ≤ y) : ∃ Λ > 0, Λ * (y ^ 2 / 2) + β ^ 2 / (2 * Λ) ≤ β * y + ε := by
  refine ⟨β / (y + ε / β), by positivity, ?_⟩
  set s := y + ε / β with hs
  have hs0 : 0 < s := by positivity
  have h1 : β ^ 2 / (2 * (β / s)) = β * s / 2 := by field_simp
  have h2 : β / s * (y ^ 2 / 2) ≤ β * y / 2 := by
    have h3 : y / s ≤ 1 := by rw [div_le_one hs0]; rw [hs]; have : 0 < ε / β := by positivity
                              linarith
    have : β / s * (y ^ 2 / 2) = β * y / 2 * (y / s) := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) h3
  have h3 : β * s = β * y + ε := by rw [hs]; field_simp
  rw [h1]; linarith

lemma exists_dir {ι : Type} [Fintype ι] {b : ℝ} (hb : 0 ≤ b) (v : ι → ℝ) (c : ℝ) : ∃ u : ι → ℝ, nm u ≤ b ∧ b * (nm v - |c|) ≤ nm u * c + ∑ i, u i * v i := by
  rcases eq_or_lt_of_le (nm_nonneg v) with h | h
  · refine ⟨0, by simp [nm, hb], ?_⟩
    have : nm (0 : ι → ℝ) = 0 := by simp [nm]
    rw [← h, this]; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_sub]
    nlinarith [abs_nonneg c]
  · have h1 : nm (fun i => b / nm v * v i) = b := by
      have : nm (fun i => b / nm v * v i) = √((b / nm v) ^ 2 * nm v ^ 2) := by
        unfold nm at *; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, ← mul_pow, div_mul_cancel₀ _ h.ne', Real.sqrt_sq hb]
    refine ⟨fun i => b / nm v * v i, h1.le, ?_⟩
    rw [h1]
    have h2 : ∑ i, b / nm v * v i * v i = b * nm v := by
      have : ∑ i, b / nm v * v i * v i = b / nm v * nm v ^ 2 := by
        rw [nm_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]; field_simp
    rw [h2]
    nlinarith [neg_abs_le c]

lemma dot_le_nm {p : ℕ} (g R : Fin p → ℝ) : |∑ j, g j * R j| ≤ nm g * nm R := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g R
  rw [← nm_sq, ← nm_sq, ← mul_pow] at h
  exact abs_le_of_sq_le_sq h (mul_nonneg (nm_nonneg _) (nm_nonneg _))

set_option maxHeartbeats 1600000 in
/-- **The auxiliary problem** (deterministic step): on the good event each `(w, U)` admits a multiplier of norm at most
`β√2/√n` with value at least `bracket_β − 6ε`. -/
lemma aux_good {α : ℝ} {n d p : ℕ} (hn : 0 < n) {r : ℝ} {z : Fin n → Fin 2 × Fin 2 → ℝ} {g : Fin p → ℝ} {h : Fin n × Fin 2 → ℝ}
    (w : Wv p) (U : Fin n × Fin 2 → ℝ) {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 2 * P.σ ^ 2 ≤ N * ε)
    (H1 : ∀ i < N, Me P (gridL β ε i) (pOf w) - ε ≤ (n : ℝ)⁻¹ * ∑ μ, eS P (gridL β ε i) (pOf w) (z μ, fun l => h (μ, l)))
    (H2 : (n : ℝ)⁻¹ * ∑ μ, Dt P r (z μ) ≤ ε)
    (H3 : β * (√2 / √(n : ℝ)) * (nm g * nm w.2) ≤ β * (√(2 / α) * nm w.2) + ε)
    (H4 : rid P α (pOf w) - ε ≤ (n : ℝ)⁻¹ * (P.lam / 2 * (d * ((w.1.1 ^ 2 + w.1.2 ^ 2) + (∑ k, w.2 k ^ 2) / P.σ ^ 2)))) :
    ∃ u, nm u ≤ β * (√2 / √(n : ℝ)) ∧ br P α β (pOf w) - 6 * ε ≤ aoV Prod.snd (Fr P r n d z) g h w U u := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set b := β * (√2 / √(n : ℝ)) with hb
  have hb0 : 0 ≤ b := by positivity
  set v : Fin n × Fin 2 → ℝ := fun i => nm w.2 * h i - U i with hv
  obtain ⟨u, hu1, hu2⟩ := exists_dir hb0 v (∑ j, g j * w.2 j)
  refine ⟨u, hu1, ?_⟩
  have h1 : aoV Prod.snd (Fr P r n d z) g h w U u = nm u * ∑ j, g j * w.2 j + ∑ i, u i * v i + Fr P r n d z w U := by
    unfold aoV
    have : ∑ i, u i * v i = nm w.2 * ∑ i, h i * u i - ∑ i, u i * U i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [hv]; ring
    rw [this]; ring
  have h2 := mul_le_mul_of_nonneg_left (dot_le_nm g w.2) hb0
  -- the multiplier `Λ`
  set y := √2 / √(n : ℝ) * nm v with hy
  have hy0 : 0 ≤ y := mul_nonneg (by positivity) (nm_nonneg v)
  obtain ⟨Λ, hΛ, hΛ2⟩ := exists_Lam hβ hε hy0
  have hy2 : y ^ 2 / 2 = (n : ℝ)⁻¹ * ∑ i, v i ^ 2 := by
    rw [hy, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn0.le, nm_sq]; ring
  have hby : b * nm v = β * y := by rw [hb, hy]; ring
  -- sample by sample
  have h3 : ∀ μ, eS P Λ (pOf w) (z μ, fun l => h (μ, l)) ≤
      gLoss P (fun l => bvec P w.1.1 w.1.2 (z μ) l + U (μ, l)) (fun l => r * hstar P (z μ) l) + Dt P r (z μ) + Λ * ∑ l, v (μ, l) ^ 2 := fun μ => by
    have e1 := env_le P hΛ.le (hstar P (z μ)) (wp P (pOf w) (z μ, fun l => h (μ, l))) (fun l => bvec P w.1.1 w.1.2 (z μ) l + U (μ, l))
    have e2 := gLoss_teacher' P (fun l => bvec P w.1.1 w.1.2 (z μ) l + U (μ, l)) r (z μ)
    have e3 : ∑ l, ((bvec P w.1.1 w.1.2 (z μ) l + U (μ, l)) - wp P (pOf w) (z μ, fun l => h (μ, l)) l) ^ 2 = ∑ l, v (μ, l) ^ 2 :=
      Finset.sum_congr rfl fun l _ => by simp only [wp, pOf, hv]; ring
    rw [e3] at e1
    unfold eS; linarith
  have h4 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) => h3 μ) (inv_nonneg.2 hn0.le)
  simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum] at h4
  have h5 : ∑ μ, ∑ l, v (μ, l) ^ 2 = ∑ i, v i ^ 2 := (Fintype.sum_prod_type fun i => v i ^ 2).symm
  rw [h5] at h4
  have h6 := grid_inf hβ hε hN (Me_bd P (pOf w)) (Mh := fun Λ => (n : ℝ)⁻¹ * ∑ μ, eS P Λ (pOf w) (z μ, fun l => h (μ, l)))
    (fun Λ hΛ => mul_nonneg (inv_nonneg.2 hn0.le) (Finset.sum_nonneg fun μ _ => eS_nonneg P (le_of_lt hΛ) _ _))
    (fun Λ Λ' h0 h' => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => env_mono P h0.le h' _ _) (inv_nonneg.2 hn0.le)) H1 hΛ
  rw [hy2] at hΛ2
  rw [h1]
  unfold Fr br
  have h7 : (pOf w).2.2 = nm w.2 := rfl
  rw [h7]
  have h8 : Λ * ((n : ℝ)⁻¹ * ∑ i, v i ^ 2) = (n : ℝ)⁻¹ * (Λ * ∑ i, v i ^ 2) := by ring
  rw [h8] at hΛ2
  rw [mul_sub, hby] at hu2
  linarith

/-! ### The good event -/

/-- The law of `(z, g, h)`. -/
abbrev auxLaw (n p : ℕ) : Measure ((Fin n → Fin 2 × Fin 2 → ℝ) × (Fin p → ℝ) × (Fin n × Fin 2 → ℝ)) :=
  (Measure.pi fun _ : Fin n => zLaw).prod ((gaussV (E := Fin p) 1).prod (gaussV (E := Fin n × Fin 2) 1))

lemma mp_xi_samples (n p : ℕ) : MeasurePreserving (fun (q : (Fin n → Fin 2 × Fin 2 → ℝ) × (Fin p → ℝ) × (Fin n × Fin 2 → ℝ)) (μ : Fin n) => ((q.1 μ, fun l => q.2.2 (μ, l)) : Xi))
    (auxLaw n p) (Measure.pi fun _ : Fin n => xiLaw) := by
  have h1 : MeasurePreserving (fun q : (Fin p → ℝ) × (Fin n × Fin 2 → ℝ) => fun (μ : Fin n) (l : Fin 2) => q.2 (μ, l))
      ((gaussV (E := Fin p) 1).prod (gaussV (E := Fin n × Fin 2) 1)) (Measure.pi fun _ : Fin n => gaussV (E := Fin 2) 1) :=
    (mp_curry (A := Fin n) (B := Fin 2)).comp measurePreserving_snd
  have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin n => zLaw)).prod h1
  have h3 := (measurePreserving_arrowProdEquivProdArrow (Fin 2 × Fin 2 → ℝ) (Fin 2 → ℝ) (Fin n) (fun _ => zLaw) (fun _ => gaussV (E := Fin 2) 1)).symm
  exact h3.comp h2

lemma real_preimage_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure ν] {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) (S : Set Ω') :
    μ.real (f ⁻¹' S) ≤ ν.real S := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have := Measure.le_map_apply (μ := μ) hf.measurable.aemeasurable S
  rwa [hf.map_eq] at this

/-- The bad event. -/
def badT (Ls : Finset ℝ) (K0 : Set (ℝ × ℝ × ℝ)) (ε a r : ℝ) (n p : ℕ) : Set ((Fin n → Fin 2 × Fin 2 → ℝ) × (Fin p → ℝ) × (Fin n × Fin 2 → ℝ)) :=
  ((⋃ Λ ∈ Ls, {q | ∃ t ∈ K0, ε < |(n : ℝ)⁻¹ * ∑ μ, eS P Λ t (q.1 μ, fun l => q.2.2 (μ, l)) - Me P Λ t|}) ∪
    {q | ε < (n : ℝ)⁻¹ * ∑ μ, Dt P r (q.1 μ)}) ∪ {q | a < √2 * nm q.2.1 / √(n : ℝ)}

set_option maxHeartbeats 800000 in
lemma bad_small {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hρ : Tendsto (fun j => √(p j : ℝ) / √(n j : ℝ)) atTop (𝓝 (√α)⁻¹)) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) (Ls : Finset ℝ) (hL : ∀ Λ ∈ Ls, 0 < Λ)
    {K0 : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K0) {ε a : ℝ} (hε : 0 < ε) (ha : √(2 / α) < a) :
    Tendsto (fun j => (auxLaw (n j) (p j)).real (badT P Ls K0 ε a (r j) (n j) (p j))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => ∑ Λ ∈ Ls, (Measure.pi fun _ : Fin (n j) => xiLaw).real {ξ | ∃ t ∈ K0, ε < |((n j : ℕ) : ℝ)⁻¹ * ∑ i, eS P Λ t (ξ i) - ∫ x, eS P Λ t x ∂xiLaw|}) atTop (𝓝 0) := by
    have := tendsto_finsetSum (f := fun Λ (j : ℕ) => (Measure.pi fun _ : Fin (n j) => xiLaw).real {ξ | ∃ t ∈ K0, ε < |((n j : ℕ) : ℝ)⁻¹ * ∑ i, eS P Λ t (ξ i) - ∫ x, eS P Λ t x ∂xiLaw|})
      (a := fun _ => (0 : ℝ)) (x := atTop) Ls fun Λ hΛ => (GaussianComparison.Gauss.ulln xiLaw hK (fun t => memLp_eS P (hL Λ hΛ).le t) (memLp_eLip P Λ) (eLip_nonneg P Λ)
        (fun t t' ξ => eS_lip P (hL Λ hΛ).le t t' ξ) ε hε).comp hn
    simpa using this
  have h2 : Tendsto (fun j => (∫ z, Dt P (r j) z ∂zLaw) / ε) atTop (𝓝 0) := by simpa using (tendsto_Dt P hr).div_const ε
  -- the norm of `g`
  obtain ⟨η, hη, hηa⟩ : ∃ η > 0, √2 * (1 + η) * (√α)⁻¹ < a := by
    have h0 : √2 * (√α)⁻¹ < a := by rwa [Real.sqrt_div (by norm_num), div_eq_mul_inv] at ha
    have hpos : 0 < √2 * (√α)⁻¹ := by positivity
    refine ⟨(a - √2 * (√α)⁻¹) / (2 * (√2 * (√α)⁻¹)), div_pos (by linarith) (by positivity), ?_⟩
    have : √2 * (1 + (a - √2 * (√α)⁻¹) / (2 * (√2 * (√α)⁻¹))) * (√α)⁻¹ = √2 * (√α)⁻¹ + (a - √2 * (√α)⁻¹) / 2 := by field_simp
    rw [this]; linarith
  have hY : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4)
    have h4 := h.integrable_norm_pow (by norm_num)
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine h4.congr (ae_of_all _ fun x => ?_)
    simp only [id, Real.norm_eq_abs]
    norm_num
    rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
  have hE : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at this
    simpa using this
  have h3 : Tendsto (fun j => variance (fun x : ℝ => x ^ 2) (gaussianReal 0 1) / ((p j : ℝ) * η ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp hp).atTop_mul_const (by positivity))
  have hsum := (h1.add h2).add h3
  simp only [add_zero] at hsum
  have hev : ∀ᶠ j in atTop, √2 * (1 + η) * (√(p j : ℝ) / √(n j : ℝ)) < a := (hρ.const_mul (√2 * (1 + η))).eventually (gt_mem_nhds hηa)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun j => measureReal_nonneg) ?_
  filter_upwards [hn.eventually_gt_atTop 0, hp.eventually_gt_atTop 0, hev] with j hj hpj hevj
  unfold badT
  refine (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun Λ _ => ?_)
    exact real_preimage_le (mp_xi_samples (n j) (p j)) {ξ | ∃ t ∈ K0, ε < |((n j : ℕ) : ℝ)⁻¹ * ∑ i, eS P Λ t (ξ i) - ∫ x, eS P Λ t x ∂xiLaw|}
  · refine (real_preimage_le (ν := Measure.pi fun _ : Fin (n j) => zLaw) measurePreserving_fst {z | ε < ((n j : ℕ) : ℝ)⁻¹ * ∑ i, Dt P (r j) (z i)}).trans ?_
    exact markov_avg zLaw hj (Integrable.of_bound (continuous_Dt_right P (r j)).aestronglyMeasurable (4 * P.σ ^ 2) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Dt_nonneg _ _ _)]; exact Dt_le _ _ _)) (Dt_nonneg P (r j)) hε
  · have h4 := GaussianComparison.Gauss.lln_real (gaussianReal 0 1) hY hpj hη
    rw [hE] at h4
    refine le_trans ?_ h4
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (real_preimage_le (ν := gaussV (E := Fin (p j)) 1)
      ((measurePreserving_fst (μ := gaussV (E := Fin (p j)) 1) (ν := gaussV (E := Fin (n j) × Fin 2) 1)).comp (measurePreserving_snd (μ := Measure.pi fun _ : Fin (n j) => zLaw)))
      {g | η ≤ |((p j : ℕ) : ℝ)⁻¹ * ∑ i, g i ^ 2 - 1|})
    intro q hq
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply] at hq ⊢
    by_contra hcon
    have h5 := (abs_lt.1 (not_le.1 hcon)).2
    have hp0 : (0 : ℝ) < p j := Nat.cast_pos.2 hpj
    have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hj
    have h6 : ∑ i, q.2.1 i ^ 2 < (1 + η) * p j := by
      have : ((p j : ℕ) : ℝ)⁻¹ * ∑ i, q.2.1 i ^ 2 < 1 + η := by linarith
      rwa [inv_mul_lt_iff₀ hp0, mul_comm] at this
    have h7 : nm q.2.1 ≤ (1 + η) * √(p j : ℝ) := by
      unfold nm
      refine Real.sqrt_le_iff.2 ⟨by positivity, h6.le.trans ?_⟩
      rw [mul_pow, Real.sq_sqrt hp0.le]
      nlinarith
    have h8 : √2 * nm q.2.1 / √(n j : ℝ) ≤ √2 * (1 + η) * (√(p j : ℝ) / √(n j : ℝ)) := by
      rw [show √2 * (1 + η) * (√(p j : ℝ) / √(n j : ℝ)) = √2 * ((1 + η) * √(p j : ℝ)) / √(n j : ℝ) by ring]
      gcongr
    linarith

/-! ### Assembly -/

lemma abs_le_of_sq {x M : ℝ} (h : x ^ 2 ≤ M) : |x| ≤ 1 + M := by
  rw [← sq_abs] at h; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]

lemma compact_par (σ K : ℝ) (hσ : 0 < σ) : IsCompact {t : ℝ × ℝ × ℝ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 / σ ^ 2 ≤ K} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ)) (r := max (1 + K) (1 + σ ^ 2 * K))).subset fun t ht => ?_
  have ht' : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 / σ ^ 2 ≤ K := ht
  have h0 : 0 ≤ t.2.2 ^ 2 / σ ^ 2 := by positivity
  have h1 := abs_le_of_sq (show t.1 ^ 2 ≤ K by nlinarith [sq_nonneg t.2.1])
  have h2 := abs_le_of_sq (show t.2.1 ^ 2 ≤ K by nlinarith [sq_nonneg t.1])
  have h3 := abs_le_of_sq (show t.2.2 ^ 2 ≤ σ ^ 2 * K by
    have : t.2.2 ^ 2 / σ ^ 2 ≤ K := by nlinarith [sq_nonneg t.1, sq_nonneg t.2.1]
    rwa [div_le_iff₀ (by positivity), mul_comm] at this)
  rw [mem_closedBall_zero_iff]
  exact max_le (h1.trans (le_max_left _ _)) (max_le (h2.trans (le_max_left _ _)) (h3.trans (le_max_right _ _)))

/-- The compact set of variables of the primary problem. -/
def SwC (C : Set (ℝ × ℝ)) (σ K r : ℝ) (p : ℕ) : Set (Wv p) := {w | w.1.1 ^ 2 + w.1.2 ^ 2 + (∑ k, w.2 k ^ 2) / σ ^ 2 ≤ K ∧ (r * w.1.1, w.1.2) ∈ C}

lemma compact_SwC {C : Set (ℝ × ℝ)} (hC : IsClosed C) {σ : ℝ} (hσ : 0 < σ) (K r : ℝ) (p : ℕ) : IsCompact (SwC C σ K r p) := by
  have hcl : IsClosed ({w : Wv p | w.1.1 ^ 2 + w.1.2 ^ 2 + (∑ k, w.2 k ^ 2) / σ ^ 2 ≤ K} ∩ (fun w : Wv p => (r * w.1.1, w.1.2)) ⁻¹' C) :=
    (isClosed_le (by fun_prop) continuous_const).inter (hC.preimage (by fun_prop : Continuous fun w : Wv p => (r * w.1.1, w.1.2)))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_closedBall (x := (0 : Wv p)) (r := max (1 + K) (1 + σ ^ 2 * K))).subset fun w hw => ?_
  have ht' : w.1.1 ^ 2 + w.1.2 ^ 2 + (∑ k, w.2 k ^ 2) / σ ^ 2 ≤ K := hw.1
  have hs : ∀ k, w.2 k ^ 2 ≤ ∑ k, w.2 k ^ 2 := fun k => Finset.single_le_sum (f := fun k => w.2 k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h0 : 0 ≤ (∑ k, w.2 k ^ 2) / σ ^ 2 := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have h1 := abs_le_of_sq (show w.1.1 ^ 2 ≤ K by nlinarith [sq_nonneg w.1.2])
  have h2 := abs_le_of_sq (show w.1.2 ^ 2 ≤ K by nlinarith [sq_nonneg w.1.1])
  have h3 : ∑ k, w.2 k ^ 2 ≤ σ ^ 2 * K := by
    have : (∑ k, w.2 k ^ 2) / σ ^ 2 ≤ K := by nlinarith [sq_nonneg w.1.1, sq_nonneg w.1.2]
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hK0 : 0 ≤ K := by nlinarith [sq_nonneg w.1.1, sq_nonneg w.1.2]
  rw [mem_closedBall_zero_iff]
  refine max_le (max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_left _ _))) ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (by linarith))).2 fun k => ?_)
  exact (abs_le_of_sq ((hs k).trans h3)).trans (le_max_right _ _)

lemma continuous_Fr (r : ℝ) (n d p : ℕ) : Continuous fun q : (Fin n → Fin 2 × Fin 2 → ℝ) × (Wv p × (Fin n × Fin 2 → ℝ)) => Fr P r n d q.1 q.2.1 q.2.2 := by
  have h1 : ∀ μ : Fin n, Continuous fun q : (Fin n → Fin 2 × Fin 2 → ℝ) × (Wv p × (Fin n × Fin 2 → ℝ)) =>
      gLoss P (fun l => bvec P q.2.1.1.1 q.2.1.1.2 (q.1 μ) l + q.2.2 (μ, l)) (fun l => r * hstar P (q.1 μ) l) := fun μ => by
    have a1 : Continuous fun q : (Fin n → Fin 2 × Fin 2 → ℝ) × (Wv p × (Fin n × Fin 2 → ℝ)) => (fun l => bvec P q.2.1.1.1 q.2.1.1.2 (q.1 μ) l + q.2.2 (μ, l) : Fin 2 → ℝ) :=
      continuous_pi fun l => by unfold bvec hExpl; fun_prop
    have a2 : Continuous fun q : (Fin n → Fin 2 × Fin 2 → ℝ) × (Wv p × (Fin n × Fin 2 → ℝ)) => (fun l => r * hstar P (q.1 μ) l : Fin 2 → ℝ) :=
      continuous_pi fun l => by unfold hstar; fun_prop
    exact Continuous.comp (g := fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => gLoss P p.1 p.2) (f := fun q : (Fin n → Fin 2 × Fin 2 → ℝ) × (Wv p × (Fin n × Fin 2 → ℝ)) =>
      ((fun l => bvec P q.2.1.1.1 q.2.1.1.2 (q.1 μ) l + q.2.2 (μ, l) : Fin 2 → ℝ), (fun l => r * hstar P (q.1 μ) l : Fin 2 → ℝ))) (continuous_gLoss P) (a1.prodMk a2)
  unfold Fr
  exact (continuous_const.mul (continuous_finsetSum _ fun μ _ => h1 μ)).add (by fun_prop)

lemma continuous_Fr_right (r : ℝ) (n d p : ℕ) (z : Fin n → Fin 2 × Fin 2 → ℝ) : Continuous fun q : Wv p × (Fin n × Fin 2 → ℝ) => Fr P r n d z q.1 q.2 := by
  have h : Continuous fun q : Wv p × (Fin n × Fin 2 → ℝ) => (z, q) := by fun_prop
  exact Continuous.comp (g := fun q : (Fin n → Fin 2 × Fin 2 → ℝ) × (Wv p × (Fin n × Fin 2 → ℝ)) => Fr P r n d q.1 q.2.1 q.2.2) (f := fun q => (z, q)) (continuous_Fr P r n d p) h

lemma measurableSet_primary (r : ℝ) (n d p : ℕ) (S : Set (Wv p)) (c : ℝ) :
    MeasurableSet {q : (Fin n → Fin 2 × Fin 2 → ℝ) × ((Fin n × Fin 2) × Fin p → ℝ) | ∃ w ∈ S, Fr P r n d q.1 w (fun i => ∑ k, q.2 (i, k) * w.2 k) < c} := by
  have : {q : (Fin n → Fin 2 × Fin 2 → ℝ) × ((Fin n × Fin 2) × Fin p → ℝ) | ∃ w ∈ S, Fr P r n d q.1 w (fun i => ∑ k, q.2 (i, k) * w.2 k) < c} =
      ⋃ w ∈ S, {q | Fr P r n d q.1 w (fun i => ∑ k, q.2 (i, k) * w.2 k) < c} := by
    ext q; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [this]
  refine (isOpen_biUnion fun w _ => isOpen_lt ?_ continuous_const).measurableSet
  have h : Continuous fun q : (Fin n → Fin 2 × Fin 2 → ℝ) × ((Fin n × Fin 2) × Fin p → ℝ) => (q.1, (w, (fun i => ∑ k, q.2 (i, k) * w.2 k : Fin n × Fin 2 → ℝ))) := by fun_prop
  exact Continuous.comp (g := fun q : (Fin n → Fin 2 × Fin 2 → ℝ) × (Wv p × (Fin n × Fin 2 → ℝ)) => Fr P r n d q.1 q.2.1 q.2.2) (f := fun q : (Fin n → Fin 2 × Fin 2 → ℝ) × ((Fin n × Fin 2) × Fin p → ℝ) => (q.1, (w, (fun i => ∑ k, q.2 (i, k) * w.2 k : Fin n × Fin 2 → ℝ)))) (continuous_Fr P r n d p) h

set_option maxHeartbeats 1600000 in
lemma aux_point {α : ℝ} (hα : 0 < α) {n d p : ℕ} (hn : 0 < n) {r ε1 : ℝ} (hε10 : 0 < ε1) {N : ℕ} (hN' : 2 * P.σ ^ 2 ≤ N * ε1) {B : Finset ℝ} (hB : ∀ β ∈ B, 0 < β)
    {bm η K δ c : ℝ} (hbml : ∀ β ∈ B, β ≤ bm) (hbm0 : 0 ≤ bm) (hηε : bm * (1 + P.σ ^ 2 * K) * η ≤ ε1) (hη0 : 0 < η) (hK0 : 0 ≤ K) {C : Set (ℝ × ℝ)}
    (hcov : ∀ t, (∃ t' ∈ {t : ℝ × ℝ × ℝ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 / P.σ ^ 2 ≤ K + 1 ∧ (t.1, t.2.1) ∈ C ∧ 0 ≤ t.2.2}, dist t t' < δ) → ∃ β ∈ B, c - ε1 < br P α β t)
    (h1 : |r - 1| * (1 + K) < δ) (h2 : |r ^ 2 - 1| * K < 1) (h3 : |(d : ℝ) / n - α⁻¹| * (P.lam / 2 * K) < ε1)
    {q : (Fin n → Fin 2 × Fin 2 → ℝ) × (Fin p → ℝ) × (Fin n × Fin 2 → ℝ)}
    (hq : q ∉ badT P ((B ×ˢ Finset.range N).image fun x => gridL x.1 ε1 x.2) {t : ℝ × ℝ × ℝ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 / P.σ ^ 2 ≤ K} ε1 (√(2 / α) + η) r n p)
    {w : Wv p} (hw : w ∈ SwC C P.σ K r p) (U : Fin n × Fin 2 → ℝ) :
    ∃ u, nm u ≤ bm * (√2 / √(n : ℝ)) ∧ c - 7 * ε1 ≤ aoV Prod.snd (Fr P r n d q.1) q.2.1 q.2.2 w U u := by
  have hσ := P.hσ
  have hlam := P.hlam
  have hnj : (0 : ℝ) < n := Nat.cast_pos.2 hn
  simp only [badT, Set.mem_union, not_or, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hq
  obtain ⟨⟨g1, g2⟩, g3⟩ := hq
  obtain ⟨hw1, hw2⟩ := hw
  have hpw : (pOf w).2.2 ^ 2 = ∑ k, w.2 k ^ 2 := nm_sq w.2
  have hR0 := nm_nonneg w.2
  have hwK0 : pOf w ∈ {t : ℝ × ℝ × ℝ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 / P.σ ^ 2 ≤ K} := by
    change w.1.1 ^ 2 + w.1.2 ^ 2 + (pOf w).2.2 ^ 2 / P.σ ^ 2 ≤ K
    rw [hpw]; exact hw1
  have hq0 : 0 ≤ (∑ k, w.2 k ^ 2) / P.σ ^ 2 := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hθ : w.1.1 ^ 2 ≤ K := by nlinarith [sq_nonneg w.1.2]
  have G1 : (r * w.1.1) ^ 2 + w.1.2 ^ 2 + nm w.2 ^ 2 / P.σ ^ 2 ≤ K + 1 := by
    rw [nm_sq]
    have h5 := le_abs_self (r ^ 2 - 1)
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg w.1.1)
    have h7 := mul_le_mul_of_nonneg_left hθ (abs_nonneg (r ^ 2 - 1))
    have h8 : (r * w.1.1) ^ 2 = (r ^ 2 - 1) * w.1.1 ^ 2 + w.1.1 ^ 2 := by ring
    linarith
  have G2 : dist (pOf w) (r * w.1.1, w.1.2, nm w.2) < δ := by
    have h5 : dist (pOf w) (r * w.1.1, w.1.2, nm w.2) = |w.1.1 - r * w.1.1| := by
      simp [pOf, Prod.dist_eq, Real.dist_eq]
    rw [h5, show w.1.1 - r * w.1.1 = -((r - 1) * w.1.1) by ring, abs_neg, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le_of_sq hθ) (abs_nonneg _)).trans_lt h1
  obtain ⟨β, hβB, hβ⟩ := hcov (pOf w) ⟨(r * w.1.1, w.1.2, nm w.2), ⟨G1, hw2, hR0⟩, G2⟩
  have hβ0 := hB β hβB
  have G3 : β * (√2 / √(n : ℝ)) * (nm q.2.1 * nm w.2) ≤ β * (√(2 / α) * nm w.2) + ε1 := by
    have hρ1 : nm w.2 ≤ 1 + P.σ ^ 2 * K := by
      have : nm w.2 ^ 2 ≤ P.σ ^ 2 * K := by
        rw [nm_sq]
        have h5 : (∑ k, w.2 k ^ 2) / P.σ ^ 2 ≤ K := by nlinarith [sq_nonneg w.1.1, sq_nonneg w.1.2]
        rwa [div_le_iff₀ (by positivity), mul_comm] at h5
      exact (le_abs_self _).trans (abs_le_of_sq this)
    have h6 : β * nm w.2 ≤ bm * (1 + P.σ ^ 2 * K) := mul_le_mul (hbml β hβB) hρ1 hR0 hbm0
    have h7 := mul_le_mul_of_nonneg_left g3 (mul_nonneg hβ0.le hR0)
    have h8 := mul_le_mul_of_nonneg_right h6 hη0.le
    have h9 : β * (√2 / √(n : ℝ)) * (nm q.2.1 * nm w.2) = β * nm w.2 * (√2 * nm q.2.1 / √(n : ℝ)) := by ring
    rw [h9]; linarith
  have G4 : rid P α (pOf w) - ε1 ≤ (n : ℝ)⁻¹ * (P.lam / 2 * (d * ((w.1.1 ^ 2 + w.1.2 ^ 2) + (∑ k, w.2 k ^ 2) / P.σ ^ 2))) := by
    set κ := (w.1.1 ^ 2 + w.1.2 ^ 2) + (∑ k, w.2 k ^ 2) / P.σ ^ 2 with hκ
    have hκ0 : 0 ≤ κ := by positivity
    have h5 : rid P α (pOf w) = α⁻¹ * (P.lam / 2 * κ) := by
      unfold rid; rw [hpw]; change P.lam / (2 * α) * (w.1.1 ^ 2 + w.1.2 ^ 2 + _) = _; rw [← hκ]; field_simp
    have h6 : (n : ℝ)⁻¹ * (P.lam / 2 * (d * κ)) = (d : ℝ) / n * (P.lam / 2 * κ) := by ring
    rw [h5, h6]
    have h7 := neg_abs_le ((d : ℝ) / n - α⁻¹)
    have h8 : |(d : ℝ) / n - α⁻¹| * (P.lam / 2 * κ) ≤ |(d : ℝ) / n - α⁻¹| * (P.lam / 2 * K) := by gcongr
    have h9 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ P.lam / 2 * κ by positivity)
    linarith
  obtain ⟨u, hu1, hu2⟩ := aux_good P (α := α) (d := d) hn (r := r) (z := q.1) (g := q.2.1) (h := q.2.2) w U hβ0 hε10 hN'
    (fun i hi => by
      have := (abs_le.1 (g1 (gridL β ε1 i) (Finset.mem_image.2 ⟨(β, i), Finset.mem_product.2 ⟨hβB, Finset.mem_range.2 hi⟩, rfl⟩) _ hwK0)).1
      linarith) g2 G3 G4
  exact ⟨u, hu1.trans (mul_le_mul_of_nonneg_right (hbml β hβB) (by positivity)), by linarith⟩

attribute [local irreducible] Fr badT br eS Me aoV in
set_option maxHeartbeats 1600000 in
/-- The primary problem in coordinates, with probability tending to one. -/
lemma primary_event {α : ℝ} (hα : 0 < α) {n d p : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hn0 : ∀ j, 0 < n j) (hp : Tendsto p atTop atTop)
    (hρ : Tendsto (fun j => √(p j : ℝ) / √(n j : ℝ)) atTop (𝓝 (√α)⁻¹)) (hdn : Tendsto (fun j => (d j : ℝ) / n j) atTop (𝓝 α⁻¹)) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1))
    {C : Set (ℝ × ℝ)} (hC : IsClosed C) {c : ℝ} (hc : ∀ t : ℝ × ℝ × ℝ, (t.1, t.2.1) ∈ C → 0 ≤ t.2.2 → c ≤ ePot P α t.1 t.2.1 (t.2.2 ^ 2)) {ε : ℝ} (hε : 0 < ε) (K : ℝ) (hK0 : 0 ≤ K) :
    Tendsto (fun j => ((Measure.pi fun _ : Fin (n j) => zLaw).prod (gaussV (E := (Fin (n j) × Fin 2) × Fin (p j)) 1)).real
      {q | ∃ w ∈ SwC C P.σ K (r j) (p j), Fr P (r j) (n j) (d j) q.1 w (fun i => ∑ k, q.2 (i, k) * w.2 k) < c - ε}) atTop (𝓝 0) := by
  classical
  have hσ := P.hσ
  have hlam := P.hlam
  set ε1 := ε / 9 with hε1
  have hε10 : 0 < ε1 := by positivity
  set K' : Set (ℝ × ℝ × ℝ) := {t | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 / P.σ ^ 2 ≤ K + 1 ∧ (t.1, t.2.1) ∈ C ∧ 0 ≤ t.2.2} with hK'
  have hK'c : IsCompact K' := by
    have h1 : IsClosed {t : ℝ × ℝ × ℝ | 0 ≤ t.2.2} := isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed ((fun t : ℝ × ℝ × ℝ => (t.1, t.2.1)) ⁻¹' C) := hC.preimage (by fun_prop)
    exact (compact_par P.σ (K + 1) hσ).inter_right (h2.inter h1)
  obtain ⟨B, hB, δ, hδ, hcov⟩ := pot_cover P hα hK'c (fun t ht => ht.2.2) (fun t ht => hc t ht.2.1 ht.2.2) hε10
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * P.σ ^ 2 / ε1)
  have hN' : 2 * P.σ ^ 2 ≤ N * ε1 := by rwa [div_le_iff₀ hε10] at hN
  set Ls : Finset ℝ := (B ×ˢ Finset.range N).image fun x => gridL x.1 ε1 x.2 with hLs
  have hLpos : ∀ Λ ∈ Ls, 0 < Λ := fun Λ hΛ => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hΛ
    exact gridL_pos (hB _ (Finset.mem_product.1 hx).1) hε10 _
  set K0 : Set (ℝ × ℝ × ℝ) := {t | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 / P.σ ^ 2 ≤ K} with hK0'
  set bm := ∑ β ∈ B, β with hbm
  have hbm0 : 0 ≤ bm := Finset.sum_nonneg fun β hβ => (hB β hβ).le
  have hbml : ∀ β ∈ B, β ≤ bm := fun β hβ => Finset.single_le_sum (f := fun β => β) (fun β hβ => (hB β hβ).le) hβ
  set ρm := 1 + P.σ ^ 2 * K with hρm
  have hρm0 : 0 < ρm := by positivity
  set η := ε1 / (bm * ρm + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηε : bm * ρm * η ≤ ε1 := by
    have : η * (bm * ρm + 1) = ε1 := by rw [hη]; field_simp
    nlinarith
  have hbad := bad_small P hα hn hp hρ hr Ls hLpos (compact_par P.σ K hσ) hε10 (a := √(2 / α) + η) (by linarith)
  have h2bad := hbad.const_mul 2
  rw [mul_zero] at h2bad
  -- the deterministic conditions
  have e1 : ∀ᶠ j in atTop, |r j - 1| * (1 + K) < δ := by
    have h : Tendsto (fun j => |r j - 1| * (1 + K)) atTop (𝓝 0) := by simpa using ((hr.sub_const 1).abs.mul_const (1 + K))
    exact h.eventually (gt_mem_nhds hδ)
  have e2 : ∀ᶠ j in atTop, |r j ^ 2 - 1| * K < 1 := by
    have h : Tendsto (fun j => |r j ^ 2 - 1| * K) atTop (𝓝 0) := by simpa using (((hr.pow 2).sub_const 1).abs.mul_const K)
    exact h.eventually (gt_mem_nhds one_pos)
  have e3 : ∀ᶠ j in atTop, |(d j : ℝ) / n j - α⁻¹| * (P.lam / 2 * K) < ε1 := by
    have h : Tendsto (fun j => |(d j : ℝ) / n j - α⁻¹| * (P.lam / 2 * K)) atTop (𝓝 0) := by simpa using ((hdn.sub_const α⁻¹).abs.mul_const (P.lam / 2 * K))
    exact h.eventually (gt_mem_nhds hε10)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2bad (Eventually.of_forall fun j => measureReal_nonneg) ?_
  filter_upwards [e1, e2, e3] with j h1 h2 h3
  have hnj : (0 : ℝ) < n j := Nat.cast_pos.2 (hn0 j)
  have hF := fun z => continuous_Fr_right P (r j) (n j) (d j) (p j) z
  have hSm := measurableSet_primary P (r j) (n j) (d j) (p j) (SwC C P.σ K (r j) (p j)) (c - ε)
  have hG := gordon_side (ι := Fin (n j) × Fin 2) (p := p j) (W := Wv (p j)) (Measure.pi fun _ : Fin (n j) => zLaw) (Sw := fun _ => SwC C P.σ K (r j) (p j))
    (fun _ => compact_SwC hC hσ K (r j) (p j)) (V := Prod.snd) continuous_snd (F := fun z => Fr P (r j) (n j) (d j) z) hF
    (B := bm * (√2 / √(n j : ℝ))) (by positivity) (c := c - ε) (c' := c - 7 * ε1) (by linarith) hSm
    (T := badT P Ls K0 ε1 (√(2 / α) + η) (r j) (n j) (p j)) (fun q hq w hw U => ?_)
  · have h4 := ENNReal.toReal_mono (by finiteness) hG
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h4
  · exact aux_point P hα (hn0 j) hε10 hN' hB hbml hbm0 hηε hη0 hK0 hcov h1 h2 h3 hq hw U

end GaussianComparison.Attention
