/-
Paper IV, `app:lbk`: the embedding behind `lem:offshell-u`.

**Status: proved.** An outer variable `u ∈ ℝ^m` that does not meet the Gaussian matrix is stored in `q ≥ m` extra rows of `R`,
scaled by `η`: `emb R u = [c R; η u e₀ᵀ]` with `c² = (p+q)/p`. The bilinear process and the Gordon process of `[c R; 0]` are
those of `R`, and the extra rows change them by `O(η n)`.
-/
import GaussianComparison.Static.OffShell
import GaussianComparison.Attention.Model

open Finset Real MeasureTheory Matrix Filter Topology
open scoped MatrixOrder

noncomputable section

namespace GaussianComparison.Attention

open GaussianComparison.Static GaussianComparison.Gauss

namespace EmbU

variable {n p q m k : ℕ}

/-- `u` padded by zeros. -/
def pad (q : ℕ) (u : Fin m → ℝ) (b : Fin q) : ℝ := if h : b.1 < m then u ⟨b.1, h⟩ else 0

lemma pad_sq (hmq : m ≤ q) (u : Fin m → ℝ) : ∑ b, pad q u b ^ 2 = ∑ i, u i ^ 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmq
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin m, pad (m + r) u (Fin.castAdd r i) = u i := fun i => by simp [pad]
  have h2 : ∀ i : Fin r, pad (m + r) u (Fin.natAdd m i) = 0 := fun i => by simp [pad]
  simp [h1, h2]

lemma pad_sub (u u' : Fin m → ℝ) (b : Fin q) : pad q u b - pad q u' b = pad q (fun i => u i - u' i) b := by
  unfold pad; split_ifs <;> simp

/-- `[c R; η u e₀ᵀ]`. -/
def emb (c0 : Fin k) (q : ℕ) (c η : ℝ) (R : Mat p k) (u : Fin m → ℝ) : Mat (p + q) k := fun i a =>
  Fin.addCases (fun i' => c * R i' a) (fun b => if a = c0 then η * pad q u b else 0) i

@[simp] lemma emb_top (c0 : Fin k) (c η : ℝ) (R : Mat p k) (u : Fin m → ℝ) (i : Fin p) (a : Fin k) : emb c0 q c η R u (Fin.castAdd q i) a = c * R i a := by simp [emb]
@[simp] lemma emb_bot (c0 : Fin k) (c η : ℝ) (R : Mat p k) (u : Fin m → ℝ) (b : Fin q) (a : Fin k) : emb c0 q c η R u (Fin.natAdd p b) a = if a = c0 then η * pad q u b else 0 := by simp [emb]

/-- The decoding map. -/
def dec (c0 : Fin k) (hmq : m ≤ q) (c η : ℝ) (R' : Mat (p + q) k) : Mat p k × (Fin m → ℝ) :=
  (fun i a => R' (Fin.castAdd q i) a / c, fun i => R' (Fin.natAdd p (Fin.castLE hmq i)) c0 / η)

lemma dec_emb (c0 : Fin k) (hmq : m ≤ q) {c η : ℝ} (hc : c ≠ 0) (hη : η ≠ 0) (Ru : Mat p k × (Fin m → ℝ)) :
    dec c0 hmq c η (emb c0 q c η Ru.1 Ru.2) = Ru := by
  refine Prod.ext (funext fun i => funext fun a => ?_) (funext fun i => ?_)
  · simp [dec, hc]
  · simp [dec, pad, hη]

lemma continuous_emb (c0 : Fin k) (c η : ℝ) : Continuous fun Ru : Matrix (Fin p) (Fin k) ℝ × (Fin m → ℝ) => (emb c0 q c η Ru.1 Ru.2 : Matrix (Fin (p + q)) (Fin k) ℝ) := by
  refine continuous_pi fun i => continuous_pi fun a => ?_
  refine Fin.addCases (fun i' => ?_) (fun b => ?_) i
  · simp only [emb_top]
    exact continuous_const.mul ((continuous_apply a).comp ((continuous_apply i').comp continuous_fst))
  · simp only [emb_bot]
    split_ifs with h
    · unfold pad
      split_ifs with h'
      · exact continuous_const.mul ((continuous_apply _).comp continuous_snd)
      · exact continuous_const
    · exact continuous_const

/-- (F1) Frobenius distances. -/
lemma frob_emb (c0 : Fin k) (hmq : m ≤ q) (c η : ℝ) (R R' : Mat p k) (u u' : Fin m → ℝ) :
    frob (emb c0 q c η R u - emb c0 q c η R' u') (emb c0 q c η R u - emb c0 q c η R' u') = c ^ 2 * frob (R - R') (R - R') + η ^ 2 * ∑ i, (u i - u' i) ^ 2 := by
  unfold frob
  rw [Fin.sum_univ_add]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [Matrix.sub_apply, emb_top]; ring
  · rw [← pad_sq hmq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single c0]
    · simp only [Matrix.sub_apply, emb_bot, if_true, ← pad_sub]; ring
    · intro a _ ha; simp [ha]
    · simp

/-- The matrix unit at `(c₀, c₀)`. -/
def E00 (c0 : Fin k) : Matrix (Fin k) (Fin k) ℝ := fun a b => if a = c0 ∧ b = c0 then 1 else 0

lemma E00_quad (c0 : Fin k) (w : Fin k → ℝ) : w ⬝ᵥ (E00 c0 *ᵥ w) = w c0 ^ 2 := by
  have h : ∀ a, (E00 c0 *ᵥ w) a = if a = c0 then w c0 else 0 := fun a => by
    simp only [mulVec, dotProduct, E00]
    by_cases ha : a = c0 <;> simp [ha]
  simp only [dotProduct, h]
  simp [sq]

lemma E00_psd (c0 : Fin k) : (E00 c0).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext a b; simp [E00, conjTranspose_apply, and_comm]
  · simp only [star_trivial]; rw [E00_quad]; positivity

/-- (F2) The Gram matrix. -/
lemma cg_emb (c0 : Fin k) (hmq : m ≤ q) (hp : 0 < p) {c η : ℝ} (hc : c ^ 2 = ((p + q : ℕ) : ℝ) / p) (R : Mat p k) (u : Fin m → ℝ) :
    cg ((p + q : ℕ) : ℝ) (emb c0 q c η R u) (emb c0 q c η R u) = cg (p : ℝ) R R + (η ^ 2 * (∑ i, u i ^ 2) / ((p + q : ℕ) : ℝ)) • E00 c0 := by
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hqr : (0 : ℝ) < ((p + q : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  ext a b
  simp only [cg, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul]
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin p, emb c0 q c η R u (Fin.castAdd q i) a * emb c0 q c η R u (Fin.castAdd q i) b = c ^ 2 * ∑ i, R i a * R i b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [emb_top]; ring
  have h2 : ∑ i : Fin q, emb c0 q c η R u (Fin.natAdd p i) a * emb c0 q c η R u (Fin.natAdd p i) b = η ^ 2 * (∑ i, u i ^ 2) * E00 c0 a b := by
    rw [← pad_sq hmq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [emb_bot, E00]
    by_cases ha : a = c0 <;> by_cases hb : b = c0 <;> simp [ha, hb]; ring
  rw [h1, h2, hc]
  field_simp

/-- The selection of the noise. -/
def sel (n p q k : ℕ) : Noise n p k → Noise n (p + q) k
  | Sum.inl (i, j) => Sum.inl (i, Fin.castAdd q j)
  | Sum.inr (Sum.inl (j, a)) => Sum.inr (Sum.inl (Fin.castAdd q j, a))
  | Sum.inr (Sum.inr e) => Sum.inr (Sum.inr e)

lemma sel_inj : Function.Injective (sel n p q k) := by
  rintro (⟨i, j⟩ | ⟨j, a⟩ | e) (⟨i', j'⟩ | ⟨j', a'⟩ | e') h <;> simp [sel] at h ⊢ <;> assumption

lemma mp_sel : MeasurePreserving (fun (ω : Noise n (p + q) k → ℝ) e => ω (sel n p q k e)) (gaussV 1) (gaussV 1) := mp_sel' sel_inj

/-- (F4) The bilinear process of `[cR; 0]`. -/
lemma Zc_base (c0 : Fin k) (hp : 0 < p) {c η : ℝ} (hc0 : 0 ≤ c) (hc : c ^ 2 = ((p + q : ℕ) : ℝ) / p) (L : Mat n k) (R : Mat p k) (ω : Noise n (p + q) k → ℝ) :
    Zc L (emb c0 q c η R (0 : Fin m → ℝ)) ω = Zc L R (fun e => ω (sel n p q k e)) := by
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hqr : (0 : ℝ) < ((p + q : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hcs : c = √((p + q : ℕ) : ℝ) / √(p : ℝ) := by
    rw [← Real.sqrt_div hqr.le, ← hc, Real.sqrt_sq hc0]
  have hs1 := Real.sqrt_pos.2 hpr
  have hs2 := Real.sqrt_pos.2 hqr
  have e1 : trace (Lᵀ * Xof (fun e => ω (Sum.inl e)) * emb c0 q c η R (0 : Fin m → ℝ)) = c * trace (Lᵀ * Xof (fun e => ω (sel n p q k (Sum.inl e))) * R) := by
    simp only [trace, diag_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add, Finset.mul_sum]
    have h2 : ∑ i : Fin q, (Lᵀ * Xof fun e => ω (Sum.inl e)) a (Fin.natAdd p i) * emb c0 q c η R (0 : Fin m → ℝ) (Fin.natAdd p i) a = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [pad]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [emb_top]
    have h3 : (Lᵀ * Xof fun e => ω (Sum.inl e)) a (Fin.castAdd q i) = (Lᵀ * Xof fun e => ω (sel n p q k (Sum.inl e))) a i := by
      simp only [Matrix.mul_apply]; rfl
    rw [h3]; ring
  unfold Zc
  rw [e1, hcs]; field_simp

/-- (F5) The Gordon process of `[cR; 0]` at frozen square roots. -/
lemma PsiC_base (c0 : Fin k) (hp : 0 < p) {c η : ℝ} (hc0 : 0 ≤ c) (hc : c ^ 2 = ((p + q : ℕ) : ℝ) / p) (A B : Matrix (Fin k) (Fin k) ℝ) (L : Mat n k) (R : Mat p k)
    (ω : Noise n (p + q) k → ℝ) :
    PsiC A B L (emb c0 q c η R (0 : Fin m → ℝ)) ω = PsiC A B L R (fun e => ω (sel n p q k e)) := by
  have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hqr : (0 : ℝ) < ((p + q : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hcs : c = √((p + q : ℕ) : ℝ) / √(p : ℝ) := by
    rw [← Real.sqrt_div hqr.le, ← hc, Real.sqrt_sq hc0]
  have hs1 := Real.sqrt_pos.2 hpr
  have hs2 := Real.sqrt_pos.2 hqr
  unfold PsiC PsiQ
  congr 1
  have h1 : ∀ i a, (emb c0 q c η R (0 : Fin m → ℝ) * A) (Fin.castAdd q i) a = c * (R * A) i a := fun i a => by
    simp only [Matrix.mul_apply, emb_top, Finset.mul_sum, mul_assoc]
  have h2 : ∀ i a, (emb c0 q c η R (0 : Fin m → ℝ) * A) (Fin.natAdd p i) a = 0 := fun i a => by
    simp [Matrix.mul_apply, pad]
  rw [Fintype.sum_prod_type, Fin.sum_univ_add]
  simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
  have h3 : ∑ x : Fin p, ∑ y : Fin k, ω (Sum.inr (Sum.inl (Fin.castAdd q x, y))) * (c * (R * A) x y) =
      c * ∑ e : Fin p × Fin k, ω (sel n p q k (Sum.inr (Sum.inl e))) * (R * A) e.1 e.2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp only [sel]; ring
  rw [h3, ← mul_assoc]
  congr 1
  rw [hcs, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]; field_simp

/-- `Ψ_Gor` is `Ψ` at the square roots of the Gram matrices. -/
lemma PsiGor_eq (L : Mat n k) (R : Mat p k) (ω : Noise n p k → ℝ) :
    PsiGor L R ω = PsiC (CFC.sqrt (cg (n : ℝ) L L)) (CFC.sqrt (cg (p : ℝ) R R)) L R ω := rfl

end EmbU

/-! ### The perturbation of the noise terms -/

/-- `Σ` of the three noise norms: the random factor of the perturbation bounds. -/
def nz {n p k : ℕ} (Cp Λ δ : ℝ) (ω : Noise n p k → ℝ) : ℝ :=
  √(n : ℝ) * (opn (Xof fun e => ω (Sum.inl e)) + gN ω + hN ω) * Cp * √((k : ℝ) * Λ) * (δ + δ)

/-- The constant of the expected perturbation. -/
def Cz0 (k : ℕ) (a Cp Λ : ℝ) : ℝ := 2 * (Cp * √((k : ℝ) * Λ) * (√((32 * gm 1 + 1) * (1 + a)) + √(a * k + 1) + √(k + 1)))

lemma nz_int {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) {a Cp Λ δ : ℝ} (hCp : 0 ≤ Cp) (hδ : 0 ≤ δ) (ha : (p : ℝ) ≤ a * n) :
    Integrable (nz (n := n) (p := p) (k := k) Cp Λ δ) (gaussV 1) ∧ ∫ ω, nz (n := n) (p := p) (k := k) Cp Λ δ ω ∂(gaussV 1) ≤ Cz0 k a Cp Λ * δ * n := by
  obtain ⟨⟨hiW, hEW⟩, ⟨hiG, hEG⟩, ⟨hiH, hEH⟩⟩ := noise_expect (k := k) hn hp
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM_eq : nz (n := n) (p := p) (k := k) Cp Λ δ = fun ω => (√(n : ℝ) * Cp * √((k : ℝ) * Λ) * (δ + δ)) *
      (opn (Xof fun e => ω (Sum.inl e)) + gN ω + hN ω) := by ext ω; dsimp [nz]; ring
  have hiWG : Integrable (fun ω : Noise n p k → ℝ => opn (Xof fun e => ω (Sum.inl e)) + gN ω) (gaussV 1) := hiW.add hiG
  refine ⟨by rw [hM_eq]; exact (hiWG.add hiH).const_mul _, ?_⟩
  rw [hM_eq, integral_const_mul, MeasureTheory.integral_add hiWG hiH, MeasureTheory.integral_add hiW hiG]
  have hW1 : √((32 * gm 1 + 1) * ((n : ℝ) + p)) ≤ √(n : ℝ) * √((32 * gm 1 + 1) * (1 + a)) := by
    rw [← Real.sqrt_mul hnr.le]; apply Real.sqrt_le_sqrt; have := gm_nonneg 1; nlinarith
  have hG1 : √((p : ℝ) * k + 1) ≤ √(n : ℝ) * √(a * k + 1) := by
    rw [← Real.sqrt_mul hnr.le]; apply Real.sqrt_le_sqrt; nlinarith
  have hH1 : √((n : ℝ) * k + 1) ≤ √(n : ℝ) * √(k + 1) := by
    rw [← Real.sqrt_mul hnr.le]; apply Real.sqrt_le_sqrt; nlinarith
  have hsum : ∫ ω : Noise n p k → ℝ, opn (Xof fun e => ω (Sum.inl e)) ∂(gaussV 1) + ∫ ω : Noise n p k → ℝ, gN ω ∂(gaussV 1) + ∫ ω : Noise n p k → ℝ, hN ω ∂(gaussV 1) ≤
      √(n : ℝ) * (√((32 * gm 1 + 1) * (1 + a)) + √(a * k + 1) + √(k + 1)) := by linarith
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  have hs := Real.mul_self_sqrt hnr.le
  calc √(n : ℝ) * Cp * √((k : ℝ) * Λ) * (δ + δ) * (√(n : ℝ) * (√((32 * gm 1 + 1) * (1 + a)) + √(a * k + 1) + √(k + 1)))
      = Cz0 k a Cp Λ * δ * (√(n : ℝ) * √(n : ℝ)) := by unfold Cz0; ring
    _ = _ := by rw [hs]

/-! ### Integrability of min–max values -/

lemma mm_int_Z {n p k : ℕ} {U : Type*} (hn : 0 < n) (hp : 0 < p) {Λ Mf : ℝ} (hΛ : 0 ≤ Λ) {SL : Set (Mat n k)} {SR : Set U} {ρ : U → Mat p k}
    (hSL : SL.Nonempty) (hSR : SR.Nonempty) (hL : ∀ L ∈ SL, ∀ w, w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hR : ∀ R ∈ SR, ∀ w, w ⬝ᵥ (cg (p : ℝ) (ρ R) (ρ R) *ᵥ w) ≤ Λ * (w ⬝ᵥ w)) {f : Mat n k → U → ℝ} (hf : ∀ L ∈ SL, ∀ R ∈ SR, |f L R| ≤ Mf) :
    (∀ ω, ∃ M, ∀ L ∈ SL, ∀ R ∈ SR, |Zc L (ρ R) ω + f L R| ≤ M) ∧ Integrable (fun ω => mmSet SL SR fun L R => Zc L (ρ R) ω + f L R) (gaussV 1) := by
  have hB : ∀ ω, ∃ M, ∀ L ∈ SL, ∀ R ∈ SR, |Zc L (ρ R) ω + f L R| ≤ M := fun ω => by
    refine ⟨(k : ℝ) * Λ * √(n : ℝ) * √(∑ e, (ω e) ^ 2) + Mf, fun L hL' R hR' => ?_⟩
    have h0 : Zc L (ρ R) 0 = 0 := by
      have : (Xof fun e : Fin n × Fin p => (0 : Noise n p k → ℝ) (Sum.inl e)) = 0 := by ext; simp [Xof]
      unfold Zc; rw [this]; simp
    have h := Zc_lip hn hp hΛ (hL L hL') (hR R hR') ω 0
    simp only [h0, sub_zero, Pi.zero_apply] at h
    linarith [abs_add_le (Zc L (ρ R) ω) (f L R), hf L hL' R hR']
  refine ⟨hB, integrable_of_euclid_lip (K := (k : ℝ) * Λ * √(n : ℝ)) (by positivity) (mmSet_euclid_lip hSL hSR hB fun L hL' R hR' ω₁ ω₂ => ?_)⟩
  simpa using Zc_lip hn hp hΛ (hL L hL') (hR R hR') ω₁ ω₂

lemma mm_int_P {n p k : ℕ} {U : Type*} (hn : 0 < n) (hp : 0 < p) {Λ Mf : ℝ} (hΛ : 0 ≤ Λ) {SL : Set (Mat n k)} {SR : Set U} {ρ : U → Mat p k}
    (hSL : SL.Nonempty) (hSR : SR.Nonempty) (hL : ∀ L ∈ SL, ∀ w, w ⬝ᵥ (cg (n : ℝ) L L *ᵥ w) ≤ Λ * (w ⬝ᵥ w))
    (hR : ∀ R ∈ SR, ∀ w, w ⬝ᵥ (cg (p : ℝ) (ρ R) (ρ R) *ᵥ w) ≤ Λ * (w ⬝ᵥ w)) {f : Mat n k → U → ℝ} (hf : ∀ L ∈ SL, ∀ R ∈ SR, |f L R| ≤ Mf) :
    (∀ ω, ∃ M, ∀ L ∈ SL, ∀ R ∈ SR, |PsiGor L (ρ R) ω + f L R| ≤ M) ∧ Integrable (fun ω => mmSet SL SR fun L R => PsiGor L (ρ R) ω + f L R) (gaussV 1) := by
  have hB : ∀ ω, ∃ M, ∀ L ∈ SL, ∀ R ∈ SR, |PsiGor L (ρ R) ω + f L R| ≤ M := fun ω => by
    refine ⟨2 * ((k : ℝ) * Λ * √(n : ℝ)) * √(∑ e, (ω e) ^ 2) + Mf, fun L hL' R hR' => ?_⟩
    have h0 : PsiGor L (ρ R) 0 = 0 := by simp [PsiGor, PsiQ]
    have h := PsiGor_lip hn hp hΛ (hL L hL') (hR R hR') ω 0
    simp only [h0, sub_zero, Pi.zero_apply] at h
    linarith [abs_add_le (PsiGor L (ρ R) ω) (f L R), hf L hL' R hR']
  refine ⟨hB, integrable_of_euclid_lip (K := 2 * ((k : ℝ) * Λ * √(n : ℝ))) (by positivity) (mmSet_euclid_lip hSL hSR hB fun L hL' R hR' ω₁ ω₂ => ?_)⟩
  simpa using PsiGor_lip hn hp hΛ (hL L hL') (hR R hR') ω₁ ω₂

end GaussianComparison.Attention
