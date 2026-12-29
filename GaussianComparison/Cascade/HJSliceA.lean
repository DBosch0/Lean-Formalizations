/-
Paper V, `thm:matrix_hj_slice` (a), from the bound of `thm:conc_k`.

**Two sizes along one path** (`two_sys_follow`). Two systems with the same `Q_L`, `Q_R` (of different sizes) are run
along one Euler scheme whose `A`-velocity is the level mean `ℓ'` of the second system and whose `B`-velocity is the level
mean `ρ` of the first (with `B_r = Q_R`). Along it the remainder of each system is a covariance (`lem:onesided`), so
both free energies are within their errors of the same point `(Ā, B̄)` of `𝒦_A × 𝒦_B`. This is Step 2 of the paper's
proof of (a), with an Euler scheme in place of Peano's theorem.
-/
import GaussianComparison.Cascade.HJSliceB
import GaussianComparison.Cascade.TinExt
import GaussianComparison.Cascade.CompactAB
import GaussianComparison.Cascade.StiefelT
import GaussianComparison.Cascade.NoSyncCor

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {k r : ℕ}



/-! ### Cascades of sums over blocks of coordinates -/

section Blocks

lemma gaussV_map_sel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {e : κ → ι}
    (he : Function.Injective e) : (gaussV (E := ι) 1).map (fun z j => z (e j)) = gaussV (E := κ) 1 := by
  set T : Matrix κ ι ℝ := Matrix.of fun j x => if x = e j then 1 else 0 with hTdef
  have hT : T * Tᵀ = 1 := by
    ext j j'
    simp only [hTdef, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero]
    by_cases hj : j = j'
    · subst hj; simp
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : x = e j'
      · rw [if_pos h1, if_neg]; rintro rfl; exact hj (he h1)
      · rw [if_neg h1]
  have e1 : (fun z : ι → ℝ => fun j => z (e j)) = fun z => T *ᵥ z := by
    funext z j; simp [hTdef, Matrix.mulVec, dotProduct]
  rw [e1]; exact gaussV_map_lin T hT

/-- The cascade of a sum of copies of one function, each reading its own block of coordinates. -/
theorem casc_blocks {ι κ N : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype N] [DecidableEq N]
    (e : N → κ → ι) (he : Function.Injective (fun x : N × κ => e x.1 x.2)) {K : ℝ} (hK : 0 ≤ K)
    {L₀ : Branch (κ → ℝ) r → ℝ} (hL₀ : LipB K L₀) :
    casc (r := r) (fun _ => gaussV (E := ι) 1) (fun ω => ∑ i, L₀ (fun l j => ω l (e i j))) =
      Fintype.card N * casc (r := r) (fun _ => gaussV (E := κ) 1) L₀ := by
  classical
  have hP := expMom_gauss (E := ι)
  set φ : N → (ι → ℝ) → (κ → ℝ) := fun i z j => z (e i j) with hφ
  have hφL : ∀ i, LipB K fun ω : Branch (ι → ℝ) r => L₀ (fun l => φ i (ω l)) := fun i ω ω' =>
    (hL₀ (fun l => φ i (ω l)) (fun l => φ i (ω' l))).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
        simpa [hφ] using norm_le_pi_norm (ω l - ω' l) (e i j)) hK))
  set B : N → Finset ι := fun i => Finset.univ.image (e i) with hB
  have hdisj : ∀ i i', i ≠ i' → Disjoint (B i) (B i') := fun i i' hii => by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [hB, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨j, rfl⟩ := hx; obtain ⟨j', hj'⟩ := hx'
    exact hii (congrArg Prod.fst (@he (i, j) (i', j') hj'.symm))
  have hseen : ∀ i, ∀ s : Finset N, i ∈ s → ∀ z : ι → ℝ, φ i (restr (s.biUnion B) z) = φ i z := fun i s hi z => by
    funext j
    simp only [hφ]
    refine restr_apply_mem (Finset.mem_biUnion.2 ⟨i, hi, ?_⟩) z
    simp [hB]
  have hsum : ∀ s : Finset N, Xrec (fun _ => gaussV (E := ι) 1) (fun ω => ∑ i ∈ s, L₀ (fun l => φ i (ω l))) r =
      fun ω => ∑ i ∈ s, Xrec (fun _ => gaussV (E := ι) 1) (fun ω => L₀ (fun l => φ i (ω l))) r ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using xrec_zero (r := r) hP.prob r
    | insert j s hj ih =>
      have hKc : K ≤ (Fintype.card N : ℝ) * K := le_mul_of_one_le_left hK (by
          have : 1 ≤ Fintype.card N := Fintype.card_pos_iff.2 ⟨j⟩
          exact_mod_cast this)
      have hY := LipB.mono (show (s.card : ℝ) * K ≤ Fintype.card N * K from
        mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ s)) hK) (LipB.sum s fun i _ => hφL i)
      have hadd := xrec_add (mul_nonneg (Nat.cast_nonneg _) hK) hP (LipB.mono hKc (hφL j)) hY
        (u := restr (({j} : Finset N).biUnion B)) (v := restr (s.biUnion B)) (restr_idem _) (restr_idem _)
        (fun _ => indep_restr (by
          rw [Finset.disjoint_biUnion_left]
          intro i hi
          rw [Finset.disjoint_biUnion_right]
          intro i' hi'
          rw [Finset.mem_singleton] at hi; subst hi
          exact hdisj _ _ fun h => hj (by rw [h]; exact hi')))
        (fun ω => by simp only [hseen j _ (Finset.mem_singleton_self j)])
        (fun ω => sum_congr rfl fun i hi => by simp only [hseen i s hi]) r le_rfl
      simp only [sum_insert hj]
      rw [hadd, ih]
  have hmap : ∀ i, ∀ l, (gaussV (E := ι) 1).map (φ i) = (fun _ : ℕ => gaussV (E := κ) 1) l := fun i l =>
    gaussV_map_sel fun j j' h => congrArg Prod.snd (@he (i, j) (i, j') h)
  have hφm : ∀ i, Measurable (φ i) := fun i => measurable_pi_iff.2 fun j => measurable_pi_apply _
  have h1 : ∀ i, casc (r := r) (fun _ => gaussV (E := ι) 1) (fun ω => L₀ (fun l => φ i (ω l))) =
      casc (fun _ => gaussV (E := κ) 1) L₀ := fun i =>
    casc_map expMom_gauss (hφm i) (hmap i) hK hL₀
  unfold casc at h1 ⊢
  rw [hsum univ, integral_finsetSum _ (fun i _ => ((hφL i).xrec hK hP r le_rfl).integrable hP)]
  simp only [h1, sum_const, card_univ, nsmul_eq_mul]

/-- The cascade of `L₁(first block) + L₂(second block)` is the sum of the two cascades. -/
theorem casc_two {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    [DecidableEq κ₂] {e₁ : κ₁ → ι} {e₂ : κ₂ → ι} (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (hd : ∀ a b, e₁ a ≠ e₂ b) {K : ℝ} (hK : 0 ≤ K) {L₁ : Branch (κ₁ → ℝ) r → ℝ} {L₂ : Branch (κ₂ → ℝ) r → ℝ}
    (hL₁ : LipB K L₁) (hL₂ : LipB K L₂) :
    casc (r := r) (fun _ => gaussV (E := ι) 1) (fun ω => L₁ (fun l j => ω l (e₁ j)) + L₂ (fun l j => ω l (e₂ j))) =
      casc (r := r) (fun _ => gaussV (E := κ₁) 1) L₁ + casc (r := r) (fun _ => gaussV (E := κ₂) 1) L₂ := by
  classical
  have hP := expMom_gauss (E := ι)
  set φ₁ : (ι → ℝ) → (κ₁ → ℝ) := fun z j => z (e₁ j)
  set φ₂ : (ι → ℝ) → (κ₂ → ℝ) := fun z j => z (e₂ j)
  have hφL₁ : LipB K fun ω : Branch (ι → ℝ) r => L₁ (fun l => φ₁ (ω l)) := fun ω ω' =>
    (hL₁ (fun l => φ₁ (ω l)) (fun l => φ₁ (ω' l))).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
        simpa [φ₁] using norm_le_pi_norm (ω l - ω' l) (e₁ j)) hK))
  have hφL₂ : LipB K fun ω : Branch (ι → ℝ) r => L₂ (fun l => φ₂ (ω l)) := fun ω ω' =>
    (hL₂ (fun l => φ₂ (ω l)) (fun l => φ₂ (ω' l))).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
        simpa [φ₂] using norm_le_pi_norm (ω l - ω' l) (e₂ j)) hK))
  set B₁ : Finset ι := univ.image e₁
  set B₂ : Finset ι := univ.image e₂
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [B₁, B₂, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, hb⟩ := hx'
    exact hd a b hb.symm
  have hadd := xrec_add hK hP hφL₁ hφL₂ (u := restr B₁) (v := restr B₂) (restr_idem _) (restr_idem _)
    (fun _ => indep_restr hdisj)
    (fun ω => by
      show L₁ (fun l => φ₁ (restr B₁ (ω l))) = L₁ (fun l => φ₁ (ω l))
      congr 1; funext l j
      exact restr_apply_mem (Finset.mem_image_of_mem e₁ (Finset.mem_univ j)) _)
    (fun ω => by
      show L₂ (fun l => φ₂ (restr B₂ (ω l))) = L₂ (fun l => φ₂ (ω l))
      congr 1; funext l j
      exact restr_apply_mem (Finset.mem_image_of_mem e₂ (Finset.mem_univ j)) _) r le_rfl
  have hm₁ : Measurable φ₁ := measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hm₂ : Measurable φ₂ := measurable_pi_iff.2 fun j => measurable_pi_apply _
  have c₁ := casc_map (r := r) expMom_gauss hm₁ (fun _ => gaussV_map_sel h₁) hK hL₁
  have c₂ := casc_map (r := r) expMom_gauss hm₂ (fun _ => gaussV_map_sel h₂) hK hL₂
  unfold casc at c₁ c₂ ⊢
  rw [hadd, integral_add ((hφL₁.xrec hK hP r le_rfl).integrable hP) ((hφL₂.xrec hK hP r le_rfl).integrable hP)]
  rw [← c₁, ← c₂]

end Blocks

/-! ### The inner term of a separable landscape does not depend on the size -/

section TinSep

open TinLip TinExt

variable {n p : ℕ} {u : (Fin k → ℝ) → ℝ}

lemma HJLoss.lipU {QL : KM k} {K : ℝ} (hu : HJLoss QL K u) : ∃ c : NNReal, LipschitzWith c u := by
  obtain ⟨C, hC, hL⟩ := (hu.highPhi (n := 1).landscape (Set.univ : Set (Mat 1 k))).lip
  refine ⟨⟨C, hC⟩, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
  have := hL 0 (Set.mem_univ _) (fun _ => y) (fun _ => y')
  have e1 : ∀ z : Fin k → ℝ, sepPhi 1 u (fun _ => z) = u z := fun z => by simp [sepPhi]
  rw [e1, e1] at this
  rw [Real.dist_eq, dist_eq_norm]
  refine this.trans_eq ?_
  congr 1
  exact pi_norm_const (y - y')

/-- The one-row inner term. -/
def TinRow (lam : ℝ) (u : (Fin k → ℝ) → ℝ) (r : ℕ) (b : ℕ → KM k) : ℝ :=
  -lam⁻¹ * casc (r := r) (gK k) fun η => -lam * u (wq b η)

lemma hF_row (b : ℕ → KM k) (ω : Branch (Noise n p k → ℝ) r) (i : Fin n) :
    hF b ω i = wq b (fun l a => ω l (Sum.inr (Sum.inr (i, a)))) := by
  funext j
  simp only [hF, wq, Finset.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hc, Xof, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]; congr 1; exact (congrFun (congrFun (msq_symm _) a) j).symm

/-- **`𝖳_in` of `Σ_i u(Y_i)` is the one-row term**, at every size. -/
theorem Tin_sep (hn : 0 < n) {lam : ℝ} (hlam : lam ≠ 0) {c : NNReal} (hc : LipschitzWith c u) (b : ℕ → KM k) :
    Tin p lam (sepPhi n u) r b = TinRow lam u r b := by
  classical
  set L₀ : Branch (Fin k → ℝ) r → ℝ := fun η => -lam * u (wq b η)
  have hL₀ : LipB (|lam| * c * BM r b b) L₀ := fun η η' => by
    have h1 := hc.dist_le_mul (wq b η) (wq b η')
    rw [Real.dist_eq, dist_eq_norm, wq_sub] at h1
    have h2 := norm_wq_le b (η - η')
    have h3 : |L₀ η - L₀ η'| ≤ |lam| * (c * ‖wq b (η - η')‖) := by
      simp only [L₀]; rw [← mul_sub, abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h4 : |lam| * (c * ‖wq b (η - η')‖) ≤ |lam| * c * BM r b b * ∑ l, ‖η l - η' l‖ := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg lam) c.2)
      simp only [Pi.sub_apply] at this
      have e1 : |lam| * (c * ‖wq b (η - η')‖) = |lam| * c * ‖wq b (η - η')‖ := by ring
      rw [e1]; refine this.trans (le_of_eq ?_)
      simp only [mul_comm, mul_assoc]
      exact mul_left_comm _ _ _
    linarith [le_abs_self (L₀ η - L₀ η')]
  have hK : 0 ≤ |lam| * c * BM r b b := by
    refine mul_nonneg (mul_nonneg (abs_nonneg _) c.2) ?_
    have := norm_wq_le b (r := r) 0
    unfold BM; exact Finset.sum_nonneg fun _ _ => add_nonneg (sA_nonneg _) (sA_nonneg _)
  have e : (fun ω : Branch (Noise n p k → ℝ) r => -lam * sepPhi n u (hF b ω)) =
      fun ω => ∑ i : Fin n, L₀ (fun l a => ω l ((fun (i : Fin n) (a : Fin k) => (Sum.inr (Sum.inr (i, a)) :
        Noise n p k)) i a)) := by
    funext ω
    simp only [sepPhi, Finset.mul_sum, L₀, hF_row]
  have hinj : Function.Injective (fun x : Fin n × Fin k =>
      (fun (i : Fin n) (a : Fin k) => (Sum.inr (Sum.inr (i, a)) : Noise n p k)) x.1 x.2) := fun x y h => by
    simpa using h
  unfold Tin TinRow
  rw [e, casc_blocks _ hinj hK hL₀]
  simp only [Fintype.card_fin]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  simp only [L₀, neg_mul]

end TinSep

/-! ### A Lipschitz bound in the outer state, uniform in the sizes -/

section LipA

variable {n p : ℕ} {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma psd_add_entry {M : KM k} (hM : M.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i j, |M i j| ≤ δ) :
    (M + ((k : ℝ) * δ) • (1 : KM k)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hM.add ?_) fun x => ?_
  · exact ((Matrix.PosSemidef.one).smul (by positivity)).isHermitian
  · have e : star x ⬝ᵥ ((M + ((k : ℝ) * δ) • (1 : KM k)) *ᵥ x) =
        ∑ i, ∑ j, M i j * (x i * x j) + (k * δ) * ∑ i, x i ^ 2 := by
      rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      congr 1
      · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · simp only [dotProduct, _root_.sq]
    rw [e]
    have h1 : -(δ * (∑ i, |x i|) ^ 2) ≤ ∑ i, ∑ j, M i j * (x i * x j) := by
      rw [_root_.sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul (h i j) (le_refl (|x i| * |x j|)) (by positivity) hδ
      have h2 := neg_abs_le (M i j * (x i * x j))
      rw [abs_mul, abs_mul] at h2
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) fun i => |x i|
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sq_abs] at hcs
    nlinarith [mul_le_mul_of_nonneg_left hcs hδ]

lemma etaT_incr (l : ℕ) : etaT k l - prevM (etaT k) l = 1 := by
  rcases l with _ | l
  · simp [prevM, etaT]
  · simp only [prevM, etaT, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ← sub_smul]
    push_cast; simp

/-- **`F` is Lipschitz in the outer state**, with a constant that does not depend on the sizes. -/
theorem Sys.Good.F_lipA (h : S.Good QL QR SR) (hr : 1 ≤ r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {a a' b : ℕ → KM k} (ha : MonoT r a) (ha' : MonoT r a') (hb : MonoT r b) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ l ≤ r, ∀ i j, |a l i j - a' l i j| ≤ δ) :
    |S.F r (t, a, b) - S.F r (t, a', b)| ≤ S.lam / 2 * (k * k + 2 * k * (r + 1)) * δ * trace QR := by
  set ε : ℝ := k * (2 * δ) with hε
  have hε0 : 0 ≤ ε := by positivity
  set e : ℕ → KM k := (a' - a) + ε • etaT k with he_def
  have hincr : ∀ (c : ℕ → KM k) l, c l - prevM c l = c l - (if l = 0 then 0 else c (l - 1)) := fun c l => rfl
  have he : MonoT r e := monoT_iff.2 fun l hl => by
    have e1 : e l - prevM e l = ((a' l - prevM a' l) - (a l - prevM a l)) + (k * (2 * δ)) • (1 : KM k) := by
      rw [← etaT_incr l, smul_sub]
      simp only [he_def, prevM, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      split_ifs <;> simp only [hε, smul_zero, sub_zero] <;> abel
    rw [e1]
    refine psd_add_entry (((ha'.incr_psd hl).isHermitian).sub (ha.incr_psd hl).isHermitian) (by positivity)
      fun i j => ?_
    simp only [prevM, Matrix.sub_apply]
    split_ifs with h0
    · simp only [Matrix.zero_apply, sub_zero]
      have := hδ l hl i j
      rw [abs_sub_comm] at this; linarith
    · have h1 := hδ l hl i j
      have h2 := hδ (l - 1) (by omega) i j
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  have hη : MonoT r (ε • etaT k) := (etaT_PDT (r := r)).mono.smul hε0
  have hae : a + e = a' + ε • etaT k := by simp only [he_def]; abel
  obtain ⟨c1, c2⟩ := h.F_cost hr ht ha hb he
  obtain ⟨d1, d2⟩ := h.F_cost hr ht ha' hb hη
  rw [hae] at c1 c2
  have hfη : frob ((ε • etaT k) r) QR = ε * ((r + 1) * trace QR) := by
    rw [Pi.smul_apply, etaT, smul_smul, frob_smul_one]; ring
  have hfe : frob (e r) QR = frob ((a' - a) r) QR + ε * ((r + 1) * trace QR) := by
    rw [he_def, Pi.add_apply, frob_add_left, hfη]
  have hQe : ∀ i j, |QR i j| ≤ trace QR := fun i j => entry_le_trace h.hQR (by simpa using Matrix.PosSemidef.zero) i j
  have hfa : |frob ((a' - a) r) QR| ≤ δ * (k * k * trace QR) :=
    abs_frob_le_entry hδ0 (fun i j => by
      rw [Pi.sub_apply, Matrix.sub_apply, abs_sub_comm]; exact hδ r le_rfl i j) hQe
  rw [hfe] at c2
  rw [hfη] at d2
  have hl := h.hlam
  have hT := h.hQR.trace_nonneg
  rw [abs_le] at hfa ⊢
  constructor <;> nlinarith

end LipA

/-! ### The outer term as a cascade with standard marks -/

section OG

variable {n p : ℕ}

/-- `𝒢_p(a) = E log Σ_γ v_γ ∫ e^{−tr(w_γᵀR)} ϖ(dR)`, `w` with row covariance `a_{γ∧γ'}`. -/
def OG (p : ℕ) (ϖ : Measure (Mat p k)) (r : ℕ) (a : ℕ → KM k) : ℝ :=
  casc (r := r) (gPK p k) (lfE ϖ fun ω R => -trace ((wF a ω)ᵀ * R))

/-- The leaf of `𝒢_p` is Lipschitz in the marks, for a finite measure of bounded support. -/
lemma lipB_OGleaf {ϖ : Measure (Mat p k)} [IsFiniteMeasure ϖ] (hϖ : ϖ ≠ 0) {B : ℝ}
    (hB : ∀ᵐ R ∂ϖ, ∀ i j, |R i j| ≤ B) (q : ℕ → KM k) :
    ∃ K, 0 ≤ K ∧ LipB (r := r) K (lfE ϖ fun ω R => -trace ((wF q ω)ᵀ * R)) := by
  set M : Fin (r + 1) → KM k := fun l => msq (q l - prevM q l)
  set K := ∑ l : Fin (r + 1), ∑ i : Fin p, ∑ a : Fin k, ∑ b : Fin k, |B| * |M l a b|
  have hK : 0 ≤ K := by positivity
  have hw : ∀ ω : Branch (Fin p × Fin k → ℝ) r, wF q ω = ∑ l, Xof (ω l) * M l := fun ω => rfl
  have hlin : ∀ (ω ω' : Branch (Fin p × Fin k → ℝ) r) (R : Mat p k),
      trace ((wF q ω')ᵀ * R) - trace ((wF q ω)ᵀ * R) = ∑ l, trace ((Xof (ω' l - ω l) * M l)ᵀ * R) := by
    intro ω ω' R
    rw [hw, hw, ← trace_sub, ← Matrix.sub_mul, ← transpose_sub, ← Finset.sum_sub_distrib]
    simp only [Xof_sub, Matrix.sub_mul, transpose_sum]
    rw [Matrix.sum_mul, trace_sum]
  have hbd : ∀ (ω ω' : Branch (Fin p × Fin k → ℝ) r) (R : Mat p k), (∀ i j, |R i j| ≤ B) →
      -trace ((wF q ω)ᵀ * R) ≤ -trace ((wF q ω')ᵀ * R) + K * ∑ l, ‖ω l - ω' l‖ := by
    intro ω ω' R hR
    have hR' : ∀ i j, |R i j| ≤ |B| := fun i j => (hR i j).trans (le_abs_self B)
    have h1 := hlin ω ω' R
    have h2 : ∑ l, trace ((Xof (ω' l - ω l) * M l)ᵀ * R) ≤ K * ∑ l, ‖ω l - ω' l‖ := by
      refine (Finset.sum_le_sum fun l _ => (le_abs_self _).trans (trace_Xof_le _ (M l) R hR')).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_sub_rev]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Finset.single_le_sum (f := fun l : Fin (r + 1) => ∑ i : Fin p, ∑ a : Fin k, ∑ b : Fin k,
        |B| * |M l a b|) (fun _ _ => by positivity) (Finset.mem_univ l)
    linarith
  refine ⟨K, hK, lfE_lip hϖ (fun ω => ?_) (hB.mono fun R hR => fun ω ω' => hbd ω ω' R hR)⟩
  have hc : Continuous fun R : Mat p k => Real.exp (-trace ((wF q ω)ᵀ * R)) := by fun_prop
  refine (integrable_const (Real.exp (K * ∑ l, ‖ω l - 0‖))).mono' hc.aestronglyMeasurable
    (hB.mono fun R hR => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  have h0 : -trace ((wF q (0 : Branch (Fin p × Fin k → ℝ) r))ᵀ * R) = 0 := by
    have : Xof (0 : Fin p × Fin k → ℝ) = 0 := by ext; simp [Xof]
    simp [wF, this]
  have := hbd ω 0 R hR
  rw [h0, zero_add] at this
  exact this.trans_eq (by simp)

/-- **`𝖳_out[A] = −(λn)⁻¹ 𝒢_p(λ²(n/p) A)`**, exactly, at every size. -/
theorem Tout_OG {lam : ℝ} (hlam : 0 < lam) {A : ℕ → KM k} (hA : MonoT r A) {ϖ : Measure (Mat p k)}
    [IsFiniteMeasure ϖ] (hϖ : ϖ ≠ 0) {B : ℝ} (hB : ∀ᵐ R ∂ϖ, ∀ i j, |R i j| ≤ B) :
    Tout n lam ϖ r A = -(lam * n)⁻¹ * OG p ϖ r ((lam ^ 2 * ((n : ℝ) / p)) • A) := by
  set c : ℝ := lam * √((n : ℝ) / p) with hc
  have hc0 : 0 ≤ c := by positivity
  set q : ℕ → KM k := (lam ^ 2 * ((n : ℝ) / p)) • A
  have hD : ∀ l : ℕ, l ≤ r → (A l - prevM A l).PosSemidef := fun l hl => hA.incr_psd hl
  have hsq : √(lam ^ 2 * ((n : ℝ) / p)) = c := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
  set φ : (Noise n p k → ℝ) → (Fin p × Fin k → ℝ) := fun z e => z (Sum.inr (Sum.inl e))
  have hφm : Measurable φ := measurable_pi_iff.2 fun e => measurable_pi_apply _
  have hXφ : ∀ z, Xof (φ z) = gc z := fun z => rfl
  obtain ⟨K, hK, hL⟩ := lipB_OGleaf (r := r) hϖ hB q
  have hw : ∀ ω : Branch (Noise n p k → ℝ) r, wF q (fun i => φ (ω i)) = c • gF A ω := fun ω => by
    simp only [wF, gF, hXφ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e1 : q l - prevM q l = (lam ^ 2 * ((n : ℝ) / p)) • (A l - prevM A l) := by
      simp only [q, prevM_smul, Pi.smul_apply, smul_sub]
    rw [e1, msq_smul (by positivity) (hD l (by omega)), hsq, Matrix.mul_smul]
  have hleaf : lfE (r := r) ϖ (fun ω R => -lam * (√((n : ℝ) / p) * trace ((gF A ω)ᵀ * R))) =
      fun ω => lfE (r := r) ϖ (fun ω R => -trace ((wF q ω)ᵀ * R)) fun i => φ (ω i) := by
    funext ω
    simp only [lfE]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun R => ?_)
    simp only
    rw [hw ω, transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, hc]
    ring_nf
  unfold Tout OG
  rw [hleaf]
  exact congrArg _ (casc_map (expMom_gPK p k) hφm (fun _ => map_blk) hK hL)

end OG

/-! ### Superadditivity of `𝒢_p` over the type classes -/

section Super

variable {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}

/-- A bound on the entries of the points of `Λ`. -/
def BV (V : Fin m → Fin k → ℝ) : ℝ := ∑ x, ∑ a, |V x a|

lemma abs_V_le (x : Fin m) (a : Fin k) : |V x a| ≤ BV V :=
  (Finset.single_le_sum (f := fun a => |V x a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun x => ∑ a, |V x a|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ x))

lemma typeM_fin {p : ℕ} {ν : Fin m → ℝ} (hpos : ∀ x, 0 < μ x) (hν : IsType p ν) :
    IsFiniteMeasure (typeM p V μ ν) := by
  have := typeU_prob (V := V) hpos hν
  rw [typeM_eq hpos hν]
  exact ⟨by simp [ENNReal.mul_lt_top, measure_lt_top]⟩

lemma typeM_ne {p : ℕ} {ν : Fin m → ℝ} (hpos : ∀ x, 0 < μ x) (hν : IsType p ν) : typeM p V μ ν ≠ 0 := by
  intro h
  have := typeU_prob (V := V) hpos hν
  have h1 := typeM_eq (V := V) hpos hν
  rw [h] at h1
  have h2 := congrArg (fun ϖ : Measure (Mat p k) => ϖ Set.univ) h1
  simp only [Measure.coe_zero, Pi.zero_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h2
  exact (ENNReal.ofReal_pos.2 (Wty_pos hpos hν)).ne' h2.symm

lemma typeM_bdd {p : ℕ} {ν : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    ∀ᵐ R ∂typeM p V μ ν, ∀ i j, |R i j| ≤ BV V := by
  rw [ae_iff]
  refine measure_mono_null ?_ (typeM_compl (V := V) (ν := ν) (p := p) hμ)
  intro R hR hR'
  obtain ⟨c, -, rfl⟩ := hR'
  exact hR fun i j => by simpa [rowsV] using abs_V_le (V := V) (c i) j

lemma typ_append {p p' : ℕ} (hp : 0 < p) (hp' : 0 < p') (c₁ : Fin p → Fin m) (c₂ : Fin p' → Fin m) (x : Fin m) :
    ((p + p' : ℕ) : ℝ) * typ (Fin.append c₁ c₂) x = p * typ c₁ x + p' * typ c₂ x := by
  have hcard : ∀ {q : ℕ} (c : Fin q → Fin m), ((univ.filter fun i => c i = x).card : ℝ) =
      ∑ i, if c i = x then (1 : ℝ) else 0 := fun c => by
    rw [Finset.card_filter]; push_cast; rfl
  have hq : ∀ {q : ℕ} (hq : 0 < q) (c : Fin q → Fin m), (q : ℝ) * typ c x = ∑ i, if c i = x then (1 : ℝ) else 0 :=
    fun hq c => by
      rw [typ, ← hcard]; field_simp
  rw [hq (by omega), hq hp, hq hp', Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma trace_rowsV {p : ℕ} (w : Mat p k) (c : Fin p → Fin m) :
    trace (wᵀ * rowsV V c) = ∑ i, ∑ b, w i b * V (c i) b := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, rowsV, Matrix.of_apply]
  rw [Finset.sum_comm]

/-- **`𝒢` is superadditive**: stacking two type classes gives a subset of the type class of the mixture. -/
theorem OG_superadd (hpos : ∀ x, 0 < μ x) {p p' : ℕ} (hp : 0 < p) (hp' : 0 < p') {ν ν₁ ν₂ : Fin m → ℝ}
    (h₁ : IsType p ν₁) (h₂ : IsType p' ν₂) (hmix : ∀ x, ((p + p' : ℕ) : ℝ) * ν x = p * ν₁ x + p' * ν₂ x)
    (a : ℕ → KM k) :
    OG p (typeM p V μ ν₁) r a + OG p' (typeM p' V μ ν₂) r a ≤ OG (p + p') (typeM (p + p') V μ ν) r a := by
  classical
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hpos x).le
  have hpp : (0 : ℝ) < ((p + p' : ℕ) : ℝ) := by exact_mod_cast (show 0 < p + p' by omega)
  have hν : IsType (p + p') ν := by
    obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
    refine ⟨Fin.append c₁ c₂, funext fun x => ?_⟩
    have := typ_append hp hp' c₁ c₂ x
    rw [hc₁, hc₂, ← hmix x] at this
    exact mul_left_cancel₀ hpp.ne' this
  have := typeM_fin (V := V) hpos h₁; have := typeM_fin (V := V) hpos h₂; have := typeM_fin (V := V) hpos hν
  obtain ⟨K₁, hK₁, hL₁⟩ := lipB_OGleaf (r := r) (typeM_ne hpos h₁) (typeM_bdd (V := V) (ν := ν₁) hμ) a
  obtain ⟨K₂, hK₂, hL₂⟩ := lipB_OGleaf (r := r) (typeM_ne hpos h₂) (typeM_bdd (V := V) (ν := ν₂) hμ) a
  obtain ⟨K₃, hK₃, hL₃⟩ := lipB_OGleaf (r := r) (typeM_ne hpos hν) (typeM_bdd (V := V) (ν := ν) hμ) a
  set K := K₁ + K₂ + K₃
  have hK : 0 ≤ K := by positivity
  set L₁ := lfE (r := r) (typeM p V μ ν₁) fun ω R => -trace ((wF a ω)ᵀ * R)
  set L₂ := lfE (r := r) (typeM p' V μ ν₂) fun ω R => -trace ((wF a ω)ᵀ * R)
  set L := lfE (r := r) (typeM (p + p') V μ ν) fun ω R => -trace ((wF a ω)ᵀ * R)
  set e₁ : Fin p × Fin k → Fin (p + p') × Fin k := fun x => (Fin.castAdd p' x.1, x.2)
  set e₂ : Fin p' × Fin k → Fin (p + p') × Fin k := fun x => (Fin.natAdd p x.1, x.2)
  have hi₁ : Function.Injective e₁ := fun x y h => by
    simp only [e₁, Prod.mk.injEq] at h; exact Prod.ext (Fin.castAdd_injective _ _ h.1) h.2
  have hi₂ : Function.Injective e₂ := fun x y h => by
    simp only [e₂, Prod.mk.injEq] at h; exact Prod.ext (Fin.natAdd_injective _ _ h.1) h.2
  have hd : ∀ x y, e₁ x ≠ e₂ y := fun x y h => by
    simp only [e₁, e₂, Prod.mk.injEq] at h
    have := congrArg Fin.val h.1
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  -- the leaf inequality
  have hrow : ∀ (ω : Branch (Fin (p + p') × Fin k → ℝ) r),
      (∀ i b, wF a ω (Fin.castAdd p' i) b = wF a (fun l j => ω l (e₁ j)) i b) ∧
      ∀ i b, wF a ω (Fin.natAdd p i) b = wF a (fun l j => ω l (e₂ j)) i b := fun ω =>
    ⟨fun i b => by simp [wF, Matrix.sum_apply, Matrix.mul_apply, Xof, e₁],
     fun i b => by simp [wF, Matrix.sum_apply, Matrix.mul_apply, Xof, e₂]⟩
  have hleaf : ∀ ω, L₁ (fun l j => ω l (e₁ j)) + L₂ (fun l j => ω l (e₂ j)) ≤ L ω + 0 := fun ω => by
    rw [add_zero]
    set w := wF a ω
    set w₁ := wF a (fun l j => ω l (e₁ j))
    set w₂ := wF a (fun l j => ω l (e₂ j))
    set t₁ : (Fin p → Fin m) → ℝ := fun c => (∏ i, μ (c i)) * exp (-trace (w₁ᵀ * rowsV V c))
    set t₂ : (Fin p' → Fin m) → ℝ := fun c => (∏ i, μ (c i)) * exp (-trace (w₂ᵀ * rowsV V c))
    set t : (Fin (p + p') → Fin m) → ℝ := fun c => (∏ i, μ (c i)) * exp (-trace (wᵀ * rowsV V c))
    set F₁ := univ.filter fun c : Fin p → Fin m => typ c = ν₁
    set F₂ := univ.filter fun c : Fin p' → Fin m => typ c = ν₂
    set F := univ.filter fun c : Fin (p + p') → Fin m => typ c = ν
    have eL₁ : L₁ (fun l j => ω l (e₁ j)) = log (∑ c ∈ F₁, t₁ c) := by
      simp only [L₁, lfE]; rw [integral_typeM hμ]; rfl
    have eL₂ : L₂ (fun l j => ω l (e₂ j)) = log (∑ c ∈ F₂, t₂ c) := by
      simp only [L₂, lfE]; rw [integral_typeM hμ]; rfl
    have eL : L ω = log (∑ c ∈ F, t c) := by
      simp only [L, lfE]; rw [integral_typeM hμ]; rfl
    have hr₁ : ∀ i b, w (Fin.castAdd p' i) b = w₁ i b := (hrow ω).1
    have hr₂ : ∀ i b, w (Fin.natAdd p i) b = w₂ i b := (hrow ω).2
    have hsplit : ∀ c₁ c₂, t (Fin.append c₁ c₂) = t₁ c₁ * t₂ c₂ := fun c₁ c₂ => by
      simp only [t, t₁, t₂, trace_rowsV, Fin.prod_univ_add, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        neg_add, Real.exp_add, hr₁, hr₂]
      ring
    have hinj : Set.InjOn (fun x : (Fin p → Fin m) × (Fin p' → Fin m) => Fin.append x.1 x.2) ↑(F₁ ×ˢ F₂) :=
      fun x _ y _ h => by
        simp only at h
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simpa using congrFun h (Fin.castAdd p' i)
        · simpa using congrFun h (Fin.natAdd p i)
    have hsub : (F₁ ×ˢ F₂).image (fun x => Fin.append x.1 x.2) ⊆ F := fun c hc => by
      simp only [Finset.mem_image, Finset.mem_product, F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨⟨c₁, c₂⟩, ⟨hc₁, hc₂⟩, rfl⟩ := hc
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      funext x
      have := typ_append hp hp' c₁ c₂ x
      rw [hc₁, hc₂, ← hmix x] at this
      exact mul_left_cancel₀ hpp.ne' this
    have hnn : ∀ c, 0 ≤ t c := fun c => mul_nonneg (Finset.prod_nonneg fun i _ => hμ _) (exp_pos _).le
    have hle : (∑ c ∈ F₁, t₁ c) * (∑ c ∈ F₂, t₂ c) ≤ ∑ c ∈ F, t c := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      calc ∑ x ∈ F₁ ×ˢ F₂, t₁ x.1 * t₂ x.2 = ∑ x ∈ F₁ ×ˢ F₂, t (Fin.append x.1 x.2) :=
            Finset.sum_congr rfl fun x _ => (hsplit x.1 x.2).symm
        _ = ∑ c ∈ (F₁ ×ˢ F₂).image (fun x => Fin.append x.1 x.2), t c := (Finset.sum_image hinj).symm
        _ ≤ ∑ c ∈ F, t c := Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hnn c
    have hpos₁ : 0 < ∑ c ∈ F₁, t₁ c := by
      obtain ⟨c, hc⟩ := h₁
      exact Finset.sum_pos (fun c _ => mul_pos (Finset.prod_pos fun i _ => hpos _) (exp_pos _))
        ⟨c, by simp [F₁, hc]⟩
    have hpos₂ : 0 < ∑ c ∈ F₂, t₂ c := by
      obtain ⟨c, hc⟩ := h₂
      exact Finset.sum_pos (fun c _ => mul_pos (Finset.prod_pos fun i _ => hpos _) (exp_pos _))
        ⟨c, by simp [F₂, hc]⟩
    rw [eL₁, eL₂, eL, ← Real.log_mul hpos₁.ne' hpos₂.ne']
    exact Real.log_le_log (mul_pos hpos₁ hpos₂) hle
  -- the cascades
  have hL₁' : LipB K L₁ := hL₁.mono (by linarith)
  have hL₂' : LipB K L₂ := hL₂.mono (by linarith)
  have hsumL : LipB (K + K) fun ω : Branch (Fin (p + p') × Fin k → ℝ) r =>
      L₁ (fun l j => ω l (e₁ j)) + L₂ (fun l j => ω l (e₂ j)) := fun ω ω' => by
    have b1 := hL₁' (fun l j => ω l (e₁ j)) (fun l j => ω' l (e₁ j))
    have b2 := hL₂' (fun l j => ω l (e₂ j)) (fun l j => ω' l (e₂ j))
    have n1 : ∀ (e : Fin p × Fin k → Fin (p + p') × Fin k) l,
        ‖(fun j => ω l (e j)) - fun j => ω' l (e j)‖ ≤ ‖ω l - ω' l‖ := fun e l =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by simpa using norm_le_pi_norm (ω l - ω' l) (e j)
    have n2 : ∀ (e : Fin p' × Fin k → Fin (p + p') × Fin k) l,
        ‖(fun j => ω l (e j)) - fun j => ω' l (e j)‖ ≤ ‖ω l - ω' l‖ := fun e l =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by simpa using norm_le_pi_norm (ω l - ω' l) (e j)
    have s1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l (_ : l ∈ univ) => n1 e₁ l) hK
    have s2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l (_ : l ∈ univ) => n2 e₂ l) hK
    simp only [Pi.sub_apply] at b1 b2 s1 s2 ⊢
    linarith
  have hL' : LipB (K + K) L := hL₃.mono (by linarith)
  have hc := casc_le_add (expMom_gPK (p + p') k) (by linarith) hsumL hL' hleaf
  rw [add_zero, casc_two hi₁ hi₂ hd hK hL₁' hL₂'] at hc
  exact hc

end Super

/-! ### Values and Lipschitz bounds of `𝒢_p` on the type classes -/

section OGBounds

variable {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}

lemma Wty_le_one (hV : FinSet V μ) {p : ℕ} {ν : Fin m → ℝ} : Wty p μ ν ≤ 1 := by
  classical
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  calc Wty p μ ν ≤ ∑ c : Fin p → Fin m, ∏ i, μ (c i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ =>
          Finset.prod_nonneg fun i _ => hμ _
    _ = ∏ _i : Fin p, ∑ x, μ x := (Finset.prod_univ_sum (fun _ : Fin p => (univ : Finset (Fin m)))
          fun _ x => μ x).symm
    _ = 1 := by rw [hV.sum]; simp

lemma log_Wty_ge (hV : FinSet V μ) {p : ℕ} {ν : Fin m → ℝ} (hν : IsType p ν) :
    p * log (∏ y, μ y) ≤ log (Wty p μ ν) := by
  classical
  obtain ⟨c, hc⟩ := hν
  have hP : 0 < ∏ y, μ y := Finset.prod_pos fun y _ => hV.pos y
  have hle : ∀ x, μ x ≤ 1 := fun x => by
    rw [← hV.sum]; exact Finset.single_le_sum (f := μ) (fun y _ => (hV.pos y).le) (mem_univ x)
  have h1 : ∀ x, ∏ y, μ y ≤ μ x := fun x => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ x)]
    exact mul_le_of_le_one_left (hV.pos x).le (Finset.prod_le_one₀ (fun y _ => (hV.pos y).le) fun y _ => hle y)
  have h2 : (∏ y, μ y) ^ p ≤ Wty p μ ν := by
    calc (∏ y, μ y) ^ p = ∏ _i : Fin p, ∏ y, μ y := by simp
      _ ≤ ∏ i, μ (c i) := Finset.prod_le_prod₀ (fun _ _ => hP.le) fun i _ => h1 (c i)
      _ ≤ Wty p μ ν := Finset.single_le_sum (f := fun c : Fin p → Fin m => ∏ i, μ (c i))
            (fun c _ => Finset.prod_nonneg fun i _ => (hV.pos _).le) (by simp [hc])
  have := Real.log_le_log (pow_pos hP p) h2
  rwa [Real.log_pow] at this

lemma wF_zero {p : ℕ} (ω : Branch (Fin p × Fin k → ℝ) r) : wF (0 : ℕ → KM k) ω = 0 := by
  have : ∀ l, msq ((0 : ℕ → KM k) l - prevM 0 l) = 0 := fun l => by
    have h0 : msq (0 : KM k) = 0 := CFC.sqrt_zero
    simp only [Pi.zero_apply, prevM]; split_ifs <;> simp [h0]
  simp only [wF]
  exact Finset.sum_eq_zero fun l _ => by rw [this l, Matrix.mul_zero]

lemma casc_const {M : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {P : ℕ → Measure M} (hP : ExpMom P) (C : ℝ) :
    casc (r := r) P (fun _ => C) = C := by
  have h0 : LipB (r := r) (M := M) 0 fun _ => (0 : ℝ) := fun ω ω' => by simp
  have := casc_add_const hP le_rfl h0 C
  simp only [zero_add] at this
  rw [this]
  have := brLaw_prob (r := r) hP
  simp [casc, xrec_zero hP.prob r]

lemma OG_zero {p : ℕ} {ϖ : Measure (Mat p k)} [IsFiniteMeasure ϖ] :
    OG p ϖ r 0 = log (ϖ.real Set.univ) := by
  unfold OG
  have e : (lfE ϖ fun (ω : Branch (Fin p × Fin k → ℝ) r) (R : Mat p k) => -trace ((wF (0 : ℕ → KM k) ω)ᵀ * R)) =
      fun _ => log (ϖ.real Set.univ) := by
    funext ω
    simp only [lfE, wF_zero, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, neg_zero, Real.exp_zero,
      integral_const, smul_eq_mul, mul_one]
  calc _ = casc (r := r) (gPK p k) (fun _ => log (ϖ.real Set.univ)) := congrArg _ e
    _ = _ := casc_const (expMom_gPK p k) _

lemma typeM_real_univ (hμ : ∀ x, 0 ≤ μ x) {p : ℕ} {ν : Fin m → ℝ} :
    (typeM p V μ ν).real Set.univ = Wty p μ ν := by
  rw [measureReal_def, typeM_univ hμ, ENNReal.toReal_ofReal]
  classical
  exact Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun i _ => hμ _

/-- `HJLoss` for the zero loss. -/
lemma hjloss_zero : HJLoss (0 : KM k) 0 (fun _ => (0 : ℝ)) where
  hK := le_rfl
  conv := convexOn_const 0 convex_univ
  smooth := contDiff_const
  grad y := by
    have : gradU (fun _ : Fin k → ℝ => (0 : ℝ)) y = 0 := by funext a; simp [gradU]
    rw [this]; simpa using Matrix.PosSemidef.zero
  hess := by simpa using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set (Fin k → ℝ)))

/-- `𝒢_p` on the normalised type measure, at `λ = 1`, `n = p`, is `−p 𝖳_out`. -/
lemma OG_typeU_eq (hV : FinSet V μ) {p : ℕ} (hp : 0 < p) {ν : Fin m → ℝ} (hν : IsType p ν) {q : ℕ → KM k}
    (hq : MonoT r q) : OG p (typeU p V μ ν) r q = -(p : ℝ) * Tout p 1 (typeU p V μ ν) r q := by
  have := typeU_prob (V := V) hV.pos hν
  have hB : ∀ᵐ R ∂typeU p V μ ν, ∀ i j, |R i j| ≤ BV V :=
    Measure.ae_smul_measure (typeM_bdd (V := V) (ν := ν) (p := p) fun x => (hV.pos x).le) _
  rw [Tout_OG one_pos hq (IsProbabilityMeasure.ne_zero _) hB]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show (1 : ℝ) ^ 2 * ((p : ℝ) / p) = 1 by field_simp, one_smul]
  field_simp

/-- `𝒢_p[typeM] = 𝒢_p[typeU] + log Z_{p,ν}`. -/
lemma OG_typeM_eq (hV : FinSet V μ) {p : ℕ} (hp : 0 < p) {ν : Fin m → ℝ} (hν : IsType p ν) {q : ℕ → KM k}
    (hq : MonoT r q) : OG p (typeM p V μ ν) r q = OG p (typeU p V μ ν) r q + log (Wty p μ ν) := by
  have := typeU_prob (V := V) hV.pos hν
  have := typeM_fin (V := V) hV.pos hν
  have hμ : ∀ x, 0 ≤ μ x := fun x => (hV.pos x).le
  have hB := typeM_bdd (V := V) (ν := ν) (p := p) hμ
  have hBU : ∀ᵐ R ∂typeU p V μ ν, ∀ i j, |R i j| ≤ BV V := Measure.ae_smul_measure hB _
  have h0 : (Sys.mk 1 (typeU p V μ ν) fun _ => sepPhi p (fun _ => (0 : ℝ))).Good 0 (Qty V ν) (typeSet p V ν) :=
    typeU_good hp hp one_pos Matrix.PosSemidef.zero hjloss_zero hV hν
  have hs := Tout_smul (r := r) h0 (Wty_pos hV.pos hν) q
  rw [← typeM_eq hV.pos hν] at hs
  rw [Tout_OG one_pos hq (typeM_ne hV.pos hν) hB, Tout_OG one_pos hq (IsProbabilityMeasure.ne_zero _) hBU] at hs
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show (1 : ℝ) ^ 2 * ((p : ℝ) / p) = 1 by field_simp, one_smul] at hs
  field_simp at hs
  linarith

/-- **`𝒢_p/p` is Lipschitz in `q`, uniformly in `p`.** -/
theorem OG_lip (hV : FinSet V μ) (hr : 1 ≤ r) {p : ℕ} (hp : 0 < p) {ν : Fin m → ℝ} (hν : IsType p ν)
    {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ l ≤ r, ∀ i j, |q l i j - q' l i j| ≤ δ) :
    |OG p (typeM p V μ ν) r q - OG p (typeM p V μ ν) r q'| ≤
      p * (1 / 2 * (k * k + 2 * k * (r + 1)) * δ * trace (Qty V ν)) := by
  have h0 : (Sys.mk 1 (typeU p V μ ν) fun _ => sepPhi p (fun _ => (0 : ℝ))).Good 0 (Qty V ν) (typeSet p V ν) :=
    typeU_good hp hp one_pos Matrix.PosSemidef.zero hjloss_zero hV hν
  have hz : (Sys.mk 1 (typeU p V μ ν) fun _ (_ : Mat p k) => (0 : ℝ)).Good 0 (Qty V ν) (typeSet p V ν) :=
    ⟨h0.hn, h0.hp, h0.hlam, h0.hQL, h0.hQR, h0.outer, h0.prob, landscape_zero h0.hQL _⟩
  have hl := hz.F_lipA hr ⟨zero_le_one, le_rfl⟩ hq hq' monoT_zero hδ0 hδ
  rw [OG_typeM_eq hV hp hν hq, OG_typeM_eq hV hp hν hq', OG_typeU_eq hV hp hν hq, OG_typeU_eq hV hp hν hq',
    Tout_eq_F0 _ _ q 0, Tout_eq_F0 _ _ q' 0]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  calc |-(p : ℝ) * (Sys.mk 1 (typeU p V μ ν) fun _ (_ : Mat p k) => (0 : ℝ)).F r (1, q, 0) + log (Wty p μ ν) -
        (-(p : ℝ) * (Sys.mk 1 (typeU p V μ ν) fun _ (_ : Mat p k) => (0 : ℝ)).F r (1, q', 0) + log (Wty p μ ν))|
        = p * |(Sys.mk 1 (typeU p V μ ν) fun _ (_ : Mat p k) => (0 : ℝ)).F r (1, q, 0) -
            (Sys.mk 1 (typeU p V μ ν) fun _ (_ : Mat p k) => (0 : ℝ)).F r (1, q', 0)| := by
          rw [← abs_of_nonneg hp0, ← abs_mul, abs_of_nonneg hp0, ← abs_neg]
          congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using hl) hp0

end OGBounds

/-! ### Fekete's lemma along the multiples of a denominator -/

section Fekete

variable {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}

lemma IsType.mul {d : ℕ} {ν : Fin m → ℝ} (hd : 0 < d) (hν : IsType d ν) : ∀ j, 0 < j → IsType (j * d) ν
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simpa using hν
  | j + 2, _ => by
    obtain ⟨c₁, hc₁⟩ := IsType.mul hd hν (j + 1) (by omega)
    obtain ⟨c₂, hc₂⟩ := hν
    have e : (j + 2) * d = (j + 1) * d + d := by ring
    rw [e]
    refine ⟨Fin.append c₁ c₂, funext fun x => ?_⟩
    have := typ_append (Nat.mul_pos (by omega) hd) hd c₁ c₂ x
    rw [hc₁, hc₂] at this
    have hpp : (0 : ℝ) < (((j + 1) * d + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < (j + 1) * d + d by positivity)
    refine mul_left_cancel₀ hpp.ne' (this.trans ?_)
    push_cast; ring

/-- `−𝒢_{jd}` (zero at `j = 0`). -/
def vF (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) (d r : ℕ) (q : ℕ → KM k) (j : ℕ) : ℝ :=
  if j = 0 then 0 else -OG (j * d) (typeM (j * d) V μ ν) r q

/-- The limit `g(q) = lim 𝒢_{jd}(q)/(jd)`. -/
def gL (V : Fin m → Fin k → ℝ) (μ ν : Fin m → ℝ) (d r : ℕ) (q : ℕ → KM k) : ℝ :=
  -sInf ((fun j : ℕ => vF V μ ν d r q j / j) '' Set.Ici 1) / d

/-- The Lipschitz constant of `𝒢/p`. -/
def LG (k r : ℕ) (V : Fin m → Fin k → ℝ) (ν : Fin m → ℝ) : ℝ := 1 / 2 * (k * k + 2 * k * (r + 1)) * trace (Qty V ν)

lemma LG_nonneg {ν : Fin m → ℝ} (hν : ∀ x, 0 ≤ ν x) : 0 ≤ LG k r V ν := by
  have : (Qty V ν).PosSemidef := Matrix.posSemidef_sum _ fun x _ =>
    (Matrix.posSemidef_vecMulVec_self_star (V x)).smul (hν x)
  unfold LG; have := this.trace_nonneg; positivity

lemma OG_le (hV : FinSet V μ) (hr : 1 ≤ r) {p : ℕ} (hp : 0 < p) {ν : Fin m → ℝ} (hν : IsType p ν)
    {q : ℕ → KM k} (hq : MonoT r q) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ l ≤ r, ∀ i j, |q l i j| ≤ M) :
    OG p (typeM p V μ ν) r q ≤ p * (LG k r V ν * M) := by
  have := typeM_fin (V := V) hV.pos hν
  have h := OG_lip hV hr hp hν hq monoT_zero hM0 (fun l hl i j => by simpa using hM l hl i j)
  rw [OG_zero, typeM_real_univ fun x => (hV.pos x).le] at h
  have hW := Real.log_nonpos (Wty_pos hV.pos hν).le (Wty_le_one hV)
  have e : p * (1 / 2 * (k * k + 2 * k * (r + 1)) * M * trace (Qty V ν)) = p * (LG k r V ν * M) := by
    unfold LG; ring
  rw [abs_le] at h; linarith [h.2]

lemma OG_ge (hV : FinSet V μ) (hr : 1 ≤ r) {p : ℕ} (hp : 0 < p) {ν : Fin m → ℝ} (hν : IsType p ν)
    {q : ℕ → KM k} (hq : MonoT r q) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ l ≤ r, ∀ i j, |q l i j| ≤ M) :
    p * (log (∏ y, μ y) - LG k r V ν * M) ≤ OG p (typeM p V μ ν) r q := by
  have := typeM_fin (V := V) hV.pos hν
  have h := OG_lip hV hr hp hν hq monoT_zero hM0 (fun l hl i j => by simpa using hM l hl i j)
  rw [OG_zero, typeM_real_univ fun x => (hV.pos x).le] at h
  have hW := log_Wty_ge hV hν
  have e : p * (1 / 2 * (k * k + 2 * k * (r + 1)) * M * trace (Qty V ν)) = p * (LG k r V ν * M) := by
    unfold LG; ring
  rw [abs_le] at h; nlinarith [h.1]

/-- **Fekete**: `𝒢_{jd}(q)/(jd)` increases to its limit `g(q)` in the sense that every term is below it. -/
theorem OG_fekete (hV : FinSet V μ) (hr : 1 ≤ r) {d : ℕ} (hd : 0 < d) {ν : Fin m → ℝ} (hν : IsType d ν)
    {q : ℕ → KM k} (hq : MonoT r q) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ l ≤ r, ∀ i j, |q l i j| ≤ M) :
    (∀ j, 0 < j → OG (j * d) (typeM (j * d) V μ ν) r q / (j * d : ℕ) ≤ gL V μ ν d r q) ∧
      Tendsto (fun j : ℕ => OG (j * d) (typeM (j * d) V μ ν) r q / (j * d : ℕ)) atTop (𝓝 (gL V μ ν d r q)) := by
  set v := vF V μ ν d r q
  have hsub : Subadditive v := fun a b => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [v, vF]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [v, vF]
    have hs := OG_superadd (r := r) (V := V) hV.pos (Nat.mul_pos ha hd) (Nat.mul_pos hb hd)
      (IsType.mul hd hν a ha) (IsType.mul hd hν b hb) (ν := ν) (fun x => by push_cast; ring) q
    simp only [v, vF, if_neg (show a + b ≠ 0 by omega), if_neg ha.ne', if_neg hb.ne']
    rw [Nat.add_mul]
    linarith
  have hbdd : BddBelow (Set.range fun j => v j / j) := by
    refine ⟨-(d * (LG k r V ν * M)), ?_⟩
    rintro _ ⟨j, rfl⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [v, vF, if_pos rfl, Nat.cast_zero, div_zero, Left.neg_nonpos_iff]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (LG_nonneg (IsType.nonneg hν)) hM0)
    · have := OG_le hV hr (Nat.mul_pos hj hd) (IsType.mul hd hν j hj) hq hM0 hM
      have hj' : (0 : ℝ) < j := by exact_mod_cast hj
      simp only [v, vF, if_neg hj.ne']
      rw [le_div_iff₀ hj']
      push_cast at this
      nlinarith
  have hlim := hsub.tendsto_lim hbdd
  have hgl : gL V μ ν d r q = -hsub.lim / d := by rw [Subadditive.lim]; rfl
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ j, 0 < j → OG (j * d) (typeM (j * d) V μ ν) r q / (j * d : ℕ) = -(v j / j) / d := fun j hj => by
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    simp only [v, vF, if_neg hj.ne']
    push_cast
    field_simp
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [key j hj, hgl]
    have := hsub.lim_le_div hbdd hj.ne'
    exact div_le_div_of_nonneg_right (by linarith) hd'.le
  · rw [hgl]
    refine ((hlim.neg.div_const (d : ℝ))).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with j hj
    exact (key j hj).symm

/-- `g` is Lipschitz. -/
lemma gL_lip (hV : FinSet V μ) (hr : 1 ≤ r) {d : ℕ} (hd : 0 < d) {ν : Fin m → ℝ} (hν : IsType d ν)
    {q q' : ℕ → KM k} (hq : MonoT r q) (hq' : MonoT r q') {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l ≤ r, ∀ i j, |q l i j| ≤ M) (hM' : ∀ l ≤ r, ∀ i j, |q' l i j| ≤ M) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ l ≤ r, ∀ i j, |q l i j - q' l i j| ≤ δ) :
    |gL V μ ν d r q - gL V μ ν d r q'| ≤ LG k r V ν * δ := by
  have h1 := (OG_fekete hV hr hd hν hq hM0 hM).2
  have h2 := (OG_fekete hV hr hd hν hq' hM0 hM').2
  refine le_of_tendsto ((h1.sub h2).abs) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with j hj
  have hp := Nat.mul_pos hj hd
  have hl := OG_lip hV hr hp (IsType.mul hd hν j hj) hq hq' hδ0 hδ
  have hp' : (0 : ℝ) < ((j * d : ℕ) : ℝ) := by exact_mod_cast hp
  rw [← sub_div, abs_div, abs_of_pos hp', div_le_iff₀ hp']
  calc _ ≤ _ := hl
    _ = _ := by unfold LG; ring

end Fekete

/-! ### A finite net of a bounded set of tuples -/

lemma exists_net (r : ℕ) {M δ : ℝ} (hδ : 0 < δ) (Q : Set (ℕ → KM k)) (hQ : ∀ q ∈ Q, ∀ l ≤ r, ∀ i j, |q l i j| ≤ M) :
    ∃ T : Finset (ℕ → KM k), (∀ t ∈ T, t ∈ Q) ∧ ∀ q ∈ Q, ∃ t ∈ T, ∀ l ≤ r, ∀ i j, |q l i j - t l i j| ≤ δ := by
  classical
  set zf : (ℕ → KM k) → (Fin (r + 1) → Fin k → Fin k → ℤ) := fun q l i j => ⌊q l i j / δ⌋
  have hfin : (zf '' Q).Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin (r + 1) => Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ
      fun _ : Fin k => Set.Icc ⌊-M / δ⌋ ⌊M / δ⌋) fun _ => Set.Finite.pi fun _ => Set.Finite.pi fun _ =>
        Set.finite_Icc _ _).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro l i j
    have h := hQ q hq l (Nat.lt_succ_iff.1 l.2) i j
    rw [abs_le] at h
    exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h.1 hδ.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right h.2 hδ.le)⟩
  set ch : (Fin (r + 1) → Fin k → Fin k → ℤ) → (ℕ → KM k) := fun z =>
    if h : ∃ q ∈ Q, zf q = z then h.choose else 0
  have hch : ∀ q ∈ Q, ch (zf q) ∈ Q ∧ zf (ch (zf q)) = zf q := fun q hq => by
    have h : ∃ q' ∈ Q, zf q' = zf q := ⟨q, hq, rfl⟩
    simp only [ch, dif_pos h]
    exact h.choose_spec
  refine ⟨hfin.toFinset.image ch, fun t ht => ?_, fun q hq => ⟨ch (zf q), ?_, fun l hl i j => ?_⟩⟩
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset] at ht
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := ht
    exact (hch q hq).1
  · exact Finset.mem_image.2 ⟨zf q, hfin.mem_toFinset.2 ⟨q, hq, rfl⟩, rfl⟩
  · have e := congrFun (congrFun (congrFun (hch q hq).2 ⟨l, Nat.lt_succ_of_le hl⟩) i) j
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor e.symm
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h1
    exact h1.le

/-- **Uniform convergence of `𝒢_{jd}/(jd)` on a bounded set of monotone tuples.** -/
theorem OG_unif {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hr : 1 ≤ r) {d : ℕ}
    (hd : 0 < d) {ν : Fin m → ℝ} (hν : IsType d ν) {Q : Set (ℕ → KM k)} (hQm : ∀ q ∈ Q, MonoT r q) {M : ℝ}
    (hM0 : 0 ≤ M) (hQ : ∀ q ∈ Q, ∀ l ≤ r, ∀ i j, |q l i j| ≤ M) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ q ∈ Q,
      |OG (j * d) (typeM (j * d) V μ ν) r q / (j * d : ℕ) - gL V μ ν d r q| ≤ ε := by
  intro ε hε
  have hL := LG_nonneg (k := k) (r := r) (V := V) (IsType.nonneg hν)
  set δ := ε / (3 * (LG k r V ν + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨T, hTQ, hTn⟩ := exists_net r hδ Q hQ
  have hev : ∀ᶠ j in atTop, ∀ t ∈ T,
      |OG (j * d) (typeM (j * d) V μ ν) r t / (j * d : ℕ) - gL V μ ν d r t| ≤ ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro t ht
    have := (OG_fekete hV hr hd hν (hQm t (hTQ t ht)) hM0 (hQ t (hTQ t ht))).2
    have h3 : (0 : ℝ) < ε / 3 := by positivity
    filter_upwards [(Metric.tendsto_atTop.1 this) (ε / 3) h3 |> fun ⟨N, hN⟩ => Filter.eventually_atTop.2 ⟨N, hN⟩]
      with j hj
    exact (le_of_lt (by simpa [Real.dist_eq] using hj))
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with j hj hj0 q hq
  obtain ⟨t, ht, hqt⟩ := hTn q hq
  have htQ := hTQ t ht
  have hp := Nat.mul_pos hj0 hd
  have hp' : (0 : ℝ) < ((j * d : ℕ) : ℝ) := by exact_mod_cast hp
  have h1 := OG_lip hV hr hp (IsType.mul hd hν j hj0) (hQm q hq) (hQm t htQ) hδ.le hqt
  have h2 := gL_lip hV hr hd hν (hQm q hq) (hQm t htQ) hM0 (hQ q hq) (hQ t htQ) hδ.le hqt
  have h3 := hj t ht
  have h1' : |OG (j * d) (typeM (j * d) V μ ν) r q / (j * d : ℕ) - OG (j * d) (typeM (j * d) V μ ν) r t / (j * d : ℕ)|
      ≤ LG k r V ν * δ := by
    rw [← sub_div, abs_div, abs_of_pos hp', div_le_iff₀ hp']
    calc _ ≤ _ := h1
      _ = _ := by unfold LG; ring
  have hLδ : LG k r V ν * δ ≤ ε / 3 := by
    have : LG k r V ν * δ = ε / 3 * (LG k r V ν / (LG k r V ν + 1)) := by simp only [δ]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  calc _ ≤ |OG (j * d) (typeM (j * d) V μ ν) r q / (j * d : ℕ) - OG (j * d) (typeM (j * d) V μ ν) r t / (j * d : ℕ)|
        + |OG (j * d) (typeM (j * d) V μ ν) r t / (j * d : ℕ) - gL V μ ν d r t| + |gL V μ ν d r t - gL V μ ν d r q| := by
        have := abs_sub_le (OG (j * d) (typeM (j * d) V μ ν) r q / (j * d : ℕ))
          (OG (j * d) (typeM (j * d) V μ ν) r t / (j * d : ℕ)) (gL V μ ν d r q)
        have := abs_sub_le (OG (j * d) (typeM (j * d) V μ ν) r t / (j * d : ℕ)) (gL V μ ν d r t) (gL V μ ν d r q)
        linarith
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm (gL V μ ν d r t)]
        linarith
    _ = ε := by ring

lemma gL_bound {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hr : 1 ≤ r) {d : ℕ}
    (hd : 0 < d) {ν : Fin m → ℝ} (hν : IsType d ν) {q : ℕ → KM k} (hq : MonoT r q) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l ≤ r, ∀ i j, |q l i j| ≤ M) :
    |gL V μ ν d r q| ≤ |log (∏ y, μ y)| + LG k r V ν * M := by
  have ht := (OG_fekete hV hr hd hν hq hM0 hM).2
  have hL := LG_nonneg (k := k) (r := r) (V := V) (IsType.nonneg hν)
  have hup : gL V μ ν d r q ≤ LG k r V ν * M := by
    refine le_of_tendsto ht ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with j hj
    have hp := Nat.mul_pos hj hd
    have hp' : (0 : ℝ) < ((j * d : ℕ) : ℝ) := by exact_mod_cast hp
    rw [div_le_iff₀ hp']
    have := OG_le hV hr hp (IsType.mul hd hν j hj) hq hM0 hM
    linarith
  have hlo : log (∏ y, μ y) - LG k r V ν * M ≤ gL V μ ν d r q := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with j hj
    have hp := Nat.mul_pos hj hd
    have hp' : (0 : ℝ) < ((j * d : ℕ) : ℝ) := by exact_mod_cast hp
    rw [le_div_iff₀ hp']
    have := OG_ge hV hr hp (IsType.mul hd hν j hj) hq hM0 hM
    linarith
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg (log (∏ y, μ y)), neg_abs_le (log (∏ y, μ y)), le_abs_self (log (∏ y, μ y)),
    mul_nonneg hL hM0]

/-- **The outer term converges, uniformly on `𝒦_A`**, along sizes whose `p` are multiples of `d`:
`𝖳_out[A] → −(λα)⁻¹ g(λ²αA)`. -/
theorem Tout_lim {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hr : 1 ≤ r) {d : ℕ}
    (hd : 0 < d) {ν : Fin m → ℝ} (hν : IsType d ν) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {QL : KM k}
    (hQL : QL.PosSemidef) {n p : ℕ → ℕ} (hs : Sizes α n p) (hdp : ∀ j, d ∣ p j) :
    ∀ η > 0, ∀ᶠ j in atTop, ∀ A ∈ KA r QL,
      |Tout (n j) lam (typeM (p j) V μ ν) r A + (lam * α)⁻¹ * gL V μ ν d r ((lam ^ 2 * α) • A)| ≤ η := by
  intro η hη
  set cs := lam ^ 2 * α with hcs
  have hcs0 : 0 < cs := by positivity
  set tQ := trace QL
  have htQ : 0 ≤ tQ := hQL.trace_nonneg
  set M := 2 * cs * tQ
  have hM0 : 0 ≤ M := by positivity
  set Q : Set (ℕ → KM k) := {q | ∃ A ∈ KA r QL, ∃ c ∈ Set.Icc (cs / 2) (2 * cs), q = c • A}
  have hQm : ∀ q ∈ Q, MonoT r q := by
    rintro _ ⟨A, hA, c, hc, rfl⟩; exact hA.1.smul (by linarith [hc.1])
  have hentA : ∀ A ∈ KA r QL, ∀ l ≤ r, ∀ i j, |A l i j| ≤ tQ := fun A hA l hl i j => by
    have := KA_entry hA l i j; rwa [trunc_le hl] at this
  have hQb : ∀ q ∈ Q, ∀ l ≤ r, ∀ i j, |q l i j| ≤ M := by
    rintro _ ⟨A, hA, c, hc, rfl⟩ l hl i j
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, abs_mul]
    have := hentA A hA l hl i j
    have hc0 : 0 ≤ c := by linarith [hc.1]
    rw [abs_of_nonneg hc0]
    calc c * |A l i j| ≤ (2 * cs) * tQ := mul_le_mul hc.2 this (abs_nonneg _) (by positivity)
      _ = M := rfl
  have hL := LG_nonneg (k := k) (r := r) (V := V) (IsType.nonneg hν)
  set Bg := |log (∏ y, μ y)| + LG k r V ν * M
  have hBg : 0 ≤ Bg := by positivity
  -- the target constants
  set R0 := 2 / (lam * α)
  have hR0 : 0 < R0 := by positivity
  set η₃ := η / (3 * R0)
  have hη₃ : 0 < η₃ := by positivity
  set η₁ := η / (3 * R0 * (LG k r V ν * tQ + 1))
  have hη₁ : 0 < η₁ := by positivity
  set η₂ := η / (3 * (Bg + 1))
  have hη₂ : 0 < η₂ := by positivity
  -- the sequences
  set c : ℕ → ℝ := fun j => lam ^ 2 * ((n j : ℝ) / p j)
  have hc : Tendsto c atTop (𝓝 cs) := hs.ratio.const_mul _
  set w : ℕ → ℝ := fun j => (p j : ℝ) / (lam * n j)
  have hw : Tendsto w atTop (𝓝 (lam * α)⁻¹) := by
    have h1 : Tendsto (fun j => lam * ((n j : ℝ) / p j)) atTop (𝓝 (lam * α)) := hs.ratio.const_mul _
    have h2 := h1.inv₀ (by positivity)
    refine h2.congr fun j => ?_
    have := (hs.pos j).1; have := (hs.pos j).2
    simp only [w]; field_simp
  set t : ℕ → ℕ := fun j => p j / d
  have hpt : ∀ j, p j = t j * d := fun j => (Nat.div_mul_cancel (hdp j)).symm
  have ht : Tendsto t atTop atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun b => ?_
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 hs.tend (b * d)
    exact ⟨N, fun j hj => by
      have := hN j hj
      rw [hpt j] at this
      exact Nat.le_of_mul_le_mul_right this hd⟩
  have hunif := ht.eventually (OG_unif hV hr hd hν hQm hM0 hQb η₃ hη₃)
  have hc1 : ∀ᶠ j in atTop, c j ∈ Set.Icc (cs / 2) (2 * cs) ∧ |c j - cs| ≤ η₁ := by
    have h1 := (Metric.tendsto_atTop.1 hc) (min (cs / 2) η₁) (by positivity)
    obtain ⟨N, hN⟩ := h1
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    have := hN j hj
    rw [Real.dist_eq, lt_min_iff] at this
    rw [abs_lt] at this
    exact ⟨⟨by linarith [this.1.1], by linarith [this.1.2]⟩, this.2.le⟩
  have hw1 : ∀ᶠ j in atTop, |w j - (lam * α)⁻¹| ≤ min η₂ (lam * α)⁻¹ := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hw) (min η₂ (lam * α)⁻¹) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    exact (hN j hj).le
  filter_upwards [hunif, hc1, hw1] with j hj hcj hwj A hA
  have hp := (hs.pos j).2
  have hn := (hs.pos j).1
  have hpr : (0 : ℝ) < p j := by exact_mod_cast hp
  have hnr : (0 : ℝ) < n j := by exact_mod_cast hn
  have hνp : IsType (p j) ν := by
    rw [hpt j]; exact IsType.mul hd hν (t j) (Nat.pos_of_ne_zero fun h => by
      have := hpt j; rw [h, zero_mul] at this; omega)
  have := typeM_fin (V := V) hV.pos hνp
  have hTo := Tout_OG (n := n j) hlam hA.1 (typeM_ne hV.pos hνp)
    (typeM_bdd (V := V) (ν := ν) (p := p j) fun x => (hV.pos x).le)
  -- `𝒢` at `c_j A`
  have hqj : c j • A ∈ Q := ⟨A, hA, c j, hcj.1, rfl⟩
  have hqs : cs • A ∈ Q := ⟨A, hA, cs, ⟨by linarith, by linarith⟩, rfl⟩
  have h3 := hj (c j • A) hqj
  rw [← hpt j] at h3
  have hg := gL_lip hV hr hd hν (hQm _ hqj) (hQm _ hqs) hM0 (hQb _ hqj) (hQb _ hqs)
    (mul_nonneg (abs_nonneg (c j - cs)) htQ) (fun l hl a b => by
      simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hentA A hA l hl a b) (abs_nonneg _))
  have hgb := gL_bound hV hr hd hν (hQm _ hqs) hM0 (hQb _ hqs)
  set h := OG (p j) (typeM (p j) V μ ν) r (c j • A) / (p j : ℕ)
  set G := gL V μ ν d r (cs • A)
  have eT : Tout (n j) lam (typeM (p j) V μ ν) r A + (lam * α)⁻¹ * G =
      -(w j) * (h - G) - (w j - (lam * α)⁻¹) * G := by
    rw [hTo]
    simp only [h, w, c]
    field_simp
    ring
  rw [eT]
  have hwle : w j ≤ R0 := by
    have := (abs_le.1 hwj).2
    have : w j ≤ 2 * (lam * α)⁻¹ := by linarith [min_le_right η₂ (lam * α)⁻¹]
    simpa [R0, div_eq_mul_inv] using this
  have hw0 : 0 ≤ w j := by simp only [w]; positivity
  have hhG : |h - G| ≤ η₃ + LG k r V ν * (|c j - cs| * tQ) := by
    have := abs_sub_le h (gL V μ ν d r (c j • A)) G
    linarith
  have e1 : |-(w j) * (h - G)| ≤ R0 * (η₃ + LG k r V ν * (η₁ * tQ)) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hw0]
    refine mul_le_mul hwle (hhG.trans ?_) (abs_nonneg _) hR0.le
    have := mul_le_mul_of_nonneg_right hcj.2 htQ
    nlinarith
  have e2 : |(w j - (lam * α)⁻¹) * G| ≤ η₂ * Bg := by
    rw [abs_mul]
    exact mul_le_mul ((hwj).trans (min_le_left _ _)) hgb (abs_nonneg _) hη₂.le
  have f1 : R0 * η₃ = η / 3 := by simp only [η₃]; field_simp
  have f2 : R0 * (LG k r V ν * (η₁ * tQ)) ≤ η / 3 := by
    have : R0 * (LG k r V ν * (η₁ * tQ)) = η / 3 * (LG k r V ν * tQ / (LG k r V ν * tQ + 1)) := by
      simp only [η₁]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have f3 : η₂ * Bg ≤ η / 3 := by
    have : η₂ * Bg = η / 3 * (Bg / (Bg + 1)) := by simp only [η₂]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  calc _ ≤ |-(w j) * (h - G)| + |(w j - (lam * α)⁻¹) * G| := abs_sub _ _
    _ ≤ η := by nlinarith

/-! ### The error at a general `ε` -/

section ErrGen

/-- `errB_unif` with any `ε_j → 0` such that `ε_j p_j → ∞`. -/
lemma errB_gen {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {ε : ℕ → ℝ} (hεpos : ∀ j, 0 < ε j)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hεp : Tendsto (fun j => ε j * p j) atTop atTop) {Cc lam b : ℝ} (hCc : 0 ≤ Cc)
    (hlam : 0 < lam) (hb : 0 ≤ b) {QL : KM k} (hQL : QL.PosSemidef) (r : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ j, ∀ QR : KM k, 0 ≤ trace QR → trace QR ≤ b →
      errB (n j) (p j) r QL QR lam (ε j) (Cc * trace QR ^ 2 *
        ((lam ^ 2 * ((n j : ℝ) / p j) * ε j * p j * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ))) ≤
      (√(Cc + 10 * √k) + 1) / 2 * lam * trace QL * b * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) + e j := by
  set A : ℕ → ℝ := fun j => lam ^ 2 * ((n j : ℝ) / p j) * ε j * p j with hAdef
  have hApos : ∀ j, 0 < A j := fun j => by
    have : (0 : ℝ) < p j := by exact_mod_cast (hs.pos j).2
    have : (0 : ℝ) < n j := by exact_mod_cast (hs.pos j).1
    have := hεpos j
    simp only [hAdef]; positivity
  set a := trace QL
  have ha : 0 ≤ a := hQL.trace_nonneg
  set e : ℕ → ℝ := fun j => lam * ε j * b +
    lam / 2 * a * √((Cc + 5 * √k) * (b ^ (5 / 3 : ℝ) * A j ^ (-(1 / 3) : ℝ))) with hedef
  refine ⟨e, ?_, fun j QR ht htb => ?_⟩
  · have hAt : Tendsto A atTop atTop := by
      have h1 : Tendsto (fun j => lam ^ 2 * ((n j : ℝ) / p j)) atTop (𝓝 (lam ^ 2 * α)) := hs.ratio.const_mul _
      have := h1.pos_mul_atTop (by positivity) hεp
      refine this.congr fun j => ?_
      simp only [hAdef]; ring
    have hAinv : Tendsto (fun j => A j ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp hAt
    have h1 : Tendsto (fun j => lam * ε j * b) atTop (𝓝 0) := by
      simpa using (hε0.const_mul lam).mul_const b
    have h2 : Tendsto (fun j => lam / 2 * a * √((Cc + 5 * √k) * (b ^ (5 / 3 : ℝ) * A j ^ (-(1 / 3) : ℝ))))
        atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto _).comp ((hAinv.const_mul (b ^ (5 / 3 : ℝ))).const_mul
        (Cc + 5 * √k))).const_mul (lam / 2 * a)
      simpa using this
    have h12 := h1.add h2
    rw [add_zero] at h12
    exact h12
  · have hd : 0 ≤ dl r := by simp only [dl]; positivity
    have hX := tpow_le (hApos j) ht htb
    have hX0 : 0 ≤ trace QR ^ 2 * (A j * trace QR) ^ (-(1 / 3) : ℝ) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (mul_nonneg (hApos j).le ht) _)
    have hk : 0 ≤ √(k : ℝ) := Real.sqrt_nonneg _
    have hZ : Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ) ≤
        Cc * b ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * b ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ) := by
      have : trace QR ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht htb 2
      have h1 : 0 ≤ Cc * dl r ^ (1 / 3 : ℝ) := by positivity
      have h2 : 0 ≤ 5 * √(k : ℝ) * (2 * dl r) ^ (1 / 3 : ℝ) := by positivity
      nlinarith
    have hZ0 : 0 ≤ Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ) := by
      positivity
    have hA' : lam ^ 2 * ((n j : ℝ) / p j) * ε j * p j * trace QR = A j * trace QR := rfl
    have hθ : Cc * trace QR ^ 2 * ((A j * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ)) +
        thetaP (n j) (p j) r QR lam (ε j) =
        (Cc + 5 * √k) * (trace QR ^ 2 * (A j * trace QR) ^ (-(1 / 3) : ℝ)) +
          (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ)) := by
      unfold thetaP
      rw [hA']
      ring
    have herr : errB (n j) (p j) r QL QR lam (ε j) (Cc * trace QR ^ 2 *
        ((A j * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ))) =
        lam * ε j * trace QR + lam / 2 * a * (√((Cc + 5 * √k) *
          (trace QR ^ 2 * (A j * trace QR) ^ (-(1 / 3) : ℝ)) + (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) +
            5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ))) + dl r * trace QR) := by
      unfold errB; rw [hθ]
    rw [hA', herr]
    have hs1 : √((Cc + 5 * √k) * (trace QR ^ 2 * (A j * trace QR) ^ (-(1 / 3) : ℝ)) +
        (Cc * trace QR ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * trace QR ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ))) ≤
        √((Cc + 5 * √k) * (b ^ (5 / 3 : ℝ) * A j ^ (-(1 / 3) : ℝ))) +
          √(Cc * b ^ 2 * dl r ^ (1 / 3 : ℝ) + 5 * √k * b ^ 2 * (2 * dl r) ^ (1 / 3 : ℝ)) :=
      (sqrt_add_le' (by positivity) hZ0).trans (add_le_add
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hX (by positivity))) (Real.sqrt_le_sqrt hZ))
    have hL := errLim_le (k := k) hCc hlam.le ha hb r
    have hε : 0 ≤ lam * ε j := mul_nonneg hlam.le (hεpos j).le
    have h1 : lam * ε j * trace QR ≤ lam * ε j * b := mul_le_mul_of_nonneg_left htb hε
    have h2 : dl r * trace QR ≤ dl r * b := mul_le_mul_of_nonneg_left htb hd
    have hc : 0 ≤ lam / 2 * a := by positivity
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hs1 h2) hc
    simp only [hedef]
    nlinarith

end ErrGen

section TwoSys

variable {n₁ p₁ n₂ p₂ : ℕ} {S₁ : Sys n₁ p₁ k} {S₂ : Sys n₂ p₂ k} {QL QR : KM k} {SR₁ : Set (Mat p₁ k)}
  {SR₂ : Set (Mat p₂ k)} {ε om₁ om₂ : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Two sizes along one path.** -/
theorem two_sys_follow (h₁ : S₁.Good QL QR SR₁) (h₂ : S₂.Good QL QR SR₂) (hlam : S₁.lam = S₂.lam) (hr : 1 ≤ r)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hW₁ : ∀ s : State k, SEps r QL QR ε s → S₁.Wbr r s ≤ om₁)
    (hW₂ : ∀ s : State k, SEps r QL QR ε s → S₂.Wbr r s ≤ om₂) {κ : ℝ} (hκ : 0 < κ) :
    ∃ A ∈ KA r QL, ∃ B ∈ KB r QR, ∃ c : ℝ,
      |S₁.FF - (S₁.T r A B + c)| ≤ errB n₁ p₁ r QL QR S₁.lam ε om₁ + κ ∧
      |S₂.FF - (S₂.T r A B + c)| ≤ errB n₂ p₂ r QL QR S₂.lam ε om₂ + κ := by
  have hQL := h₁.hQL
  have hQR := h₁.hQR
  have hl := h₁.hlam
  set VA : State k → ℕ → KM k := fun s => trunc r (S₂.ell r s) with hVAdef
  set VB : State k → ℕ → KM k := fun s => Brho S₁ r QR s with hVBdef
  have hVA : VelOK r VA (trace QL) := ⟨fun s hs => monoT_trunc (lem_cascade_iii h₂ hr hs).2.2.1,
    fun s hs l i j => KA_entry (lem_cascade_iii h₂ hr hs).2.2 l i j⟩
  have hVB : VelOK r VB (trace QR) := ⟨fun s hs => (Brho_KB h₁ hr hs).1, fun s hs l i j => by
    have := KB_entry (Brho_KB h₁ hr hs) l i j
    by_cases hlr : l ≤ r
    · rwa [trunc_le hlr] at this
    · simp only [hVBdef, Brho, if_neg (show ¬ l < r by omega), if_neg (show l ≠ r by omega), Matrix.zero_apply,
        abs_zero]; exact hQR.trace_nonneg⟩
  have hVAr : ∀ s, IsState r s → (QL - VA s r).PosSemidef := fun s hs => by
    simp only [hVAdef, trunc_le le_rfl]; exact (lem_cascade_iii h₂ hr hs).2.2.2
  have hVBr : ∀ s, IsState r s → VB s r = QR := fun s _ => Brho_r s
  set M := 2 + 2 * trace QL + 2 * trace QR
  set c₀ := S₁.lam * (k * k) * (trace QL + trace QR) + 1 with hc₀
  have hden : 0 < c₀ := by have := hQL.trace_nonneg; have := hQR.trace_nonneg; positivity
  set κ₀ := κ / c₀ with hκ₀def
  have hκ₀ : 0 < κ₀ := div_pos hκ hden
  have hu : ∀ l ≤ r, ∃ δ > 0, ∀ δ' ∈ Set.Ioc 0 δ, ∀ x ∈ boxS r M, ∀ y ∈ boxS r M, SClose δ' x y →
      (∀ i j, |S₁.rho r x l i j - S₁.rho r y l i j| ≤ κ₀) ∧ ∀ i j, |S₂.ell r x l i j - S₂.ell r y l i j| ≤ κ₀ :=
    fun l hl => by
    obtain ⟨δ, hδ, H⟩ := unif_cont_state (isCompact_boxS (k := k) (r := r) M)
      ((lem_cascade_iv h₁ hr hl).1.mono fun x hx => hx.1) hκ₀
    obtain ⟨δ', hδ', H'⟩ := unif_cont_state (isCompact_boxS (k := k) (r := r) M)
      ((lem_cascade_iv h₂ hr hl).2.mono fun x hx => hx.1) hκ₀
    refine ⟨min δ δ', lt_min hδ hδ', fun δ'' hδ'' x hx y hy hxy => ⟨H x hx y hy (hxy.mono (hδ''.2.trans
      (min_le_left _ _))), H' x hx y hy (hxy.mono (hδ''.2.trans (min_le_right _ _)))⟩⟩
  obtain ⟨δ₀, hδ₀, hU⟩ := exists_pos_le_all r hu
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + trace QL + trace QR) / δ₀)
  have hN0 : 0 < N := by
    have : 0 < (1 + trace QL + trace QR) / δ₀ := by have := hQL.trace_nonneg; have := hQR.trace_nonneg; positivity
    exact_mod_cast this.trans hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNδ : (N : ℝ)⁻¹ * (1 + trace QL + trace QR) ≤ δ₀ := by
    rw [div_lt_iff₀ hδ₀] at hN
    rw [inv_mul_le_iff₀ hN']; linarith
  have he := eps0_mono (k := k) (r := r) hε
  have hst : ∀ i < N + 1, IsState r (eSt VA VB (eps0 r ε) N i) := fun i hi => eSt_state hN0 hVA hVB he (by omega)
  -- the frozen `A`-velocity is in `𝒦_A`
  have hAK : ∀ t ∈ Set.Icc (0 : ℝ) 1, eA VA VB (eps0 r ε) N t ∈ KA r QL := fun t ht => by
    have hs := hst _ (Nat.lt_succ_of_le (floor_le_N hN0 ht.1 ht.2))
    exact ⟨hVA.mono _ hs, hVAr _ hs⟩
  -- system 1
  set X₁ := trace QL * (√(om₁ + thetaP n₁ p₁ r QR S₁.lam ε) + dl r * trace QR) + (k * k) * (2 * trace QL) * κ₀
  have hX₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, dl r * ∑ l ∈ range (r + 1),
      |S₁.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤ X₁ := by
    intro t ht
    obtain ⟨hcl, hbs, hbj⟩ := euler_close hN0 hε hVA hVB hQL.trace_nonneg hQR.trace_nonneg ht
    set s := ePath VA VB (eps0 r ε) N t
    set sj := eSt VA VB (eps0 r ε) N ⌊t * N⌋₊
    have hs : IsState r s := hbs.1
    have hSE := ePath_SEps hN0 hε hQL hVA hVB hVAr hVBr ht
    obtain ⟨o1, -, -, o4⟩ := lem_onesided h₁ hr hs
    have hth := lem_skew_vanish_theta h₁ hε hSE
    have hW' : S₁.W r s ≤ om₁ + thetaP n₁ p₁ r QR S₁.lam ε := by linarith [hth.2, hW₁ _ hSE]
    have hℓ := (lem_cascade_iii h₁ hr hs).2.2
    have hAKt := hAK t ht
    have h4 := o4 (eA VA VB (eps0 r ε) N t) hAKt (Brho S₁ r QR s) (fun l hl => Brho_lt s hl) (Brho_r s)
    have hlev : ∀ l ∈ range (r + 1), |S₁.Rem r s (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤
        |S₁.Rem r s (eA VA VB (eps0 r ε) N t) (Brho S₁ r QR s) l| + (k * k) * (2 * trace QL) * κ₀ := fun l hl => by
      have hlr : l ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have e : S₁.Rem r s (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l =
          S₁.Rem r s (eA VA VB (eps0 r ε) N t) (Brho S₁ r QR s) l +
            frob (S₁.ell r s l - eA VA VB (eps0 r ε) N t l) (Brho S₁ r QR s l - Brho S₁ r QR sj l) := by
        rw [o1 _ _ l hlr, o1 _ _ l hlr]
        show S₁.cl r s l + frob (S₁.ell r s l - eA VA VB (eps0 r ε) N t l) (S₁.rho r s l - Brho S₁ r QR sj l) = _
        simp only [frob_sub_right]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl (frob_entry_le (fun a b => ?_) fun a b => ?_))
      · rw [Matrix.sub_apply]
        have h1 := KA_entry hℓ l a b
        have h2 := KA_entry hAKt l a b
        rw [trunc_le hlr] at h1 h2
        linarith [abs_sub (S₁.ell r s l a b) (eA VA VB (eps0 r ε) N t l a b)]
      · rcases hlr.lt_or_eq with h1 | h1
        · rw [Brho_lt s h1, Brho_lt sj h1]; exact (hU l hlr _ hbs _ hbj (hcl.mono hNδ)).1 a b
        · subst h1; rw [Brho_r, Brho_r, sub_self, Matrix.zero_apply, abs_zero]; exact hκ₀.le
    calc dl r * ∑ l ∈ range (r + 1), |S₁.Rem r s (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l|
        ≤ dl r * ∑ l ∈ range (r + 1), (|S₁.Rem r s (eA VA VB (eps0 r ε) N t) (Brho S₁ r QR s) l| +
            (k * k) * (2 * trace QL) * κ₀) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlev) (dl_pos r).le
      _ = dl r * ∑ l ∈ range (r + 1), |S₁.Rem r s (eA VA VB (eps0 r ε) N t) (Brho S₁ r QR s) l| +
            (k * k) * (2 * trace QL) * κ₀ := by
          rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            dl_mul_succ, one_mul]
      _ ≤ X₁ := add_le_add (h4.trans (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hW') le_rfl)
            hQL.trace_nonneg)) le_rfl
  -- system 2
  set X₂ := trace QL * √(om₂ + thetaP n₂ p₂ r QR S₂.lam ε) + (k * k) * κ₀ * (2 * trace QR)
  have hX₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, dl r * ∑ l ∈ range (r + 1),
      |S₂.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤ X₂ := by
    intro t ht
    obtain ⟨hcl, hbs, hbj⟩ := euler_close hN0 hε hVA hVB hQL.trace_nonneg hQR.trace_nonneg ht
    have hs : IsState r (ePath VA VB (eps0 r ε) N t) := hbs.1
    have hSE := ePath_SEps hN0 hε hQL hVA hVB hVAr hVBr ht
    obtain ⟨o1, o2, -, -⟩ := lem_onesided h₂ hr hs
    have hth := lem_skew_vanish_theta h₂ hε hSE
    have hW' : S₂.W r (ePath VA VB (eps0 r ε) N t) ≤ om₂ + thetaP n₂ p₂ r QR S₂.lam ε := by
      linarith [hth.2, hW₂ _ hSE]
    have hρ := (lem_cascade_iii h₂ hr hs).2.1
    have hBK : eB VA VB (eps0 r ε) N t ∈ KB r QR :=
      Brho_KB h₁ hr (hst _ (Nat.lt_succ_of_le (floor_le_N hN0 ht.1 ht.2)))
    have hlev : ∀ l ∈ range (r + 1),
        |S₂.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t) (eB VA VB (eps0 r ε) N t) l| ≤
          |S₂.cl r (ePath VA VB (eps0 r ε) N t) l| + (k * k) * κ₀ * (2 * trace QR) := fun l hl => by
      have hlr : l ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      rw [o1 _ _ l hlr]
      refine (abs_add_le _ _).trans (add_le_add le_rfl (frob_entry_le (fun a b => ?_) fun a b => ?_))
      · show |(S₂.ell r _ l - trunc r (S₂.ell r (eSt VA VB (eps0 r ε) N ⌊t * N⌋₊)) l) a b| ≤ κ₀
        rw [trunc_le hlr, Matrix.sub_apply]
        exact (hU l hlr _ hbs _ hbj (hcl.mono hNδ)).2 a b
      · rw [Matrix.sub_apply]
        have h1 := KA_entry hρ l a b
        have h2 := KB_entry hBK l a b
        rw [trunc_le hlr] at h1 h2
        linarith [abs_sub (S₂.rho r (ePath VA VB (eps0 r ε) N t) l a b) (eB VA VB (eps0 r ε) N t l a b)]
    calc dl r * ∑ l ∈ range (r + 1), |S₂.Rem r (ePath VA VB (eps0 r ε) N t) (eA VA VB (eps0 r ε) N t)
          (eB VA VB (eps0 r ε) N t) l|
        ≤ dl r * ∑ l ∈ range (r + 1), (|S₂.cl r (ePath VA VB (eps0 r ε) N t) l| + (k * k) * κ₀ * (2 * trace QR)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlev) (dl_pos r).le
      _ = dl r * ∑ l ∈ range (r + 1), |S₂.cl r (ePath VA VB (eps0 r ε) N t) l| + (k * k) * κ₀ * (2 * trace QR) := by
          rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            dl_mul_succ, one_mul]
      _ ≤ X₂ := add_le_add ((o2).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW') hQL.trace_nonneg)) le_rfl
  have core₁ := euler_core' h₁ hr hN0 hε hVA hVB hVBr hX₁
  have core₂ := euler_core' h₂ hr hN0 hε hVA hVB hVBr hX₂
  have hAbar : ∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j ∈ KA r QL :=
    KA_avg hN0 hQL fun j hj => by
      have hs := eSt_state hN0 hVA hVB he (Finset.mem_range.1 hj).le
      exact ⟨hVA.mono _ hs, hVAr _ hs⟩
  have hBbar : ∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j ∈ KB r QR := by
    refine ⟨monoT_sum _ fun j hj => (hVB.mono _ (eSt_state hN0 hVA hVB he (Finset.mem_range.1 hj).le)).smul
      (inv_nonneg.2 hN'.le), ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [show eVB VA VB (eps0 r ε) N j r = QR from hVBr _ (eSt_state hN0 hVA hVB he (Finset.mem_range.1 hj).le)],
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN'.ne', one_smul]
  rw [← hlam] at core₂
  refine ⟨_, hAbar, _, hBbar, _, core₁.trans ?_, core₂.trans ?_⟩
  · have hk : S₁.lam / 2 * ((k * k) * (2 * trace QL) * κ₀) ≤ κ := by
      rw [hκ₀def]
      have : S₁.lam / 2 * ((k * k) * (2 * trace QL) * (κ / c₀)) = κ * (S₁.lam * (k * k) * trace QL / c₀) := by
        field_simp
      rw [this]
      exact mul_le_of_le_one_right hκ.le ((div_le_one hden).2 (by
        have := hQR.trace_nonneg; have : 0 ≤ S₁.lam * (k * k) * trace QR := by positivity
        simp only [hc₀]; nlinarith))
    unfold errB
    nlinarith
  · have hk : S₁.lam / 2 * ((k * k) * κ₀ * (2 * trace QR)) ≤ κ := by
      rw [hκ₀def]
      have : S₁.lam / 2 * ((k * k) * (κ / c₀) * (2 * trace QR)) = κ * (S₁.lam * (k * k) * trace QR / c₀) := by
        field_simp
      rw [this]
      exact mul_le_of_le_one_right hκ.le ((div_le_one hden).2 (by
        have := hQL.trace_nonneg; have : 0 ≤ S₁.lam * (k * k) * trace QL := by positivity
        simp only [hc₀]; nlinarith))
    have hpos : 0 ≤ S₁.lam / 2 * trace QL * (dl r * trace QR) := by
      have := hQL.trace_nonneg; have := hQR.trace_nonneg; have := (dl_pos r).le; positivity
    have hX₂' : X₂ = trace QL * √(om₂ + thetaP n₂ p₂ r QR S₁.lam ε) + (k * k) * κ₀ * (2 * trace QR) := by
      simp only [X₂, hlam]
    rw [← hlam]
    unfold errB
    rw [hX₂']
    nlinarith

end TwoSys

end GaussianComparison.Cascade

namespace GaussianComparison.Cascade

section Close

variable {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {QL : KM k} {K lam α : ℝ}

/-- The hypothesis carrying the bound of `thm:conc_k`. -/
def ConcBound (k : ℕ) (Cc : ℝ) : Prop :=
  ∀ {n p r : ℕ} {QL QR : KM k} {SR : Set (Mat p k)} {lam K ε : ℝ} {π₀ : Measure (Mat p k)}
      {Φ : Mat n k → ℝ} {𝒪 : Subgroup (Matrix.orthogonalGroup (Fin p) ℝ)},
      (Sys.mk lam π₀ fun _ => Φ).Good QL QR SR → 1 ≤ r → ε ∈ Set.Ioc (0 : ℝ) 1 → ConvexOn ℝ Set.univ Φ → 0 ≤ K →
      HessLe K Φ → (1 - (lam * K) • QR).PosSemidef → SymSet SR π₀ 𝒪 → ∀ s : State k, SEps r QL QR ε s →
        (Sys.mk lam π₀ fun _ => Φ).Wbr r s ≤ Cc * trace QR ^ 2 *
          ((lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR) ^ (-(1 / 3) : ℝ) + dl r ^ (1 / 3 : ℝ))

lemma tendsto_r6 : Tendsto (fun r : ℕ => ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- **Two sizes at one rational type**: along two sequences of sizes whose `p` are multiples of the denominator of
`ν`, the free energies `F_{n,ν}` have the same asymptotics. -/
theorem fnu_close {Cc : ℝ} (hCc : 0 ≤ Cc) (hconc : ConcBound k Cc) (hV : FinSet V μ) (hα : 0 < α) (hlam : 0 < lam)
    (hQL : QL.PosSemidef) (hu : HJLoss QL K u) (hT : ∀ x, lam * K * (V x ⬝ᵥ V x) ≤ 1) {d : ℕ} (hd : 0 < d)
    {ν : Fin m → ℝ} (hν : IsType d ν) {n p n' p' : ℕ → ℕ} (hs : Sizes α n p) (hs' : Sizes α n' p')
    (hdp : ∀ j, d ∣ p j) (hdp' : ∀ j, d ∣ p' j) :
    Tendsto (fun j => Fnu (n j) (p j) lam V μ u ν - Fnu (n' j) (p' j) lam V μ u ν) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨cu, hcu⟩ := hu.lipU
  set b := s2V V
  have hb : 0 ≤ b := s2V_nonneg V
  set C0 := (√(Cc + 10 * √k) + 1) / 2 * lam * trace QL * b
  have hC0 : 0 ≤ C0 := by have := hQL.trace_nonneg; positivity
  -- the depth
  obtain ⟨r, hr, hrC⟩ : ∃ r : ℕ, 1 ≤ r ∧ C0 * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) ≤ ε / 8 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 tendsto_r6) (ε / (8 * (C0 + 1))) (by positivity)
    refine ⟨max N 1, le_max_right _ _, ?_⟩
    have h1 := hN (max N 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    calc C0 * _ ≤ C0 * (ε / (8 * (C0 + 1))) := mul_le_mul_of_nonneg_left h1.le hC0
      _ = ε / 8 * (C0 / (C0 + 1)) := by field_simp
      _ ≤ ε / 8 := mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  -- the common `ε`
  set mp : ℕ → ℕ := fun j => min (p j) (p' j)
  have hmp : ∀ j, 1 ≤ mp j := fun j => le_min (hs.pos j).2 (hs'.pos j).2
  have hmpt : Tendsto mp atTop atTop := Filter.tendsto_atTop_atTop.2 fun c => by
    obtain ⟨N₁, h₁⟩ := Filter.tendsto_atTop_atTop.1 hs.tend c
    obtain ⟨N₂, h₂⟩ := Filter.tendsto_atTop_atTop.1 hs'.tend c
    exact ⟨max N₁ N₂, fun j hj => le_min (h₁ j (le_of_max_le_left hj)) (h₂ j (le_of_max_le_right hj))⟩
  set εc : ℕ → ℝ := fun j => (√(mp j : ℝ))⁻¹
  have hεpos : ∀ j, 0 < εc j := fun j => by
    have : (1 : ℝ) ≤ mp j := by exact_mod_cast hmp j
    exact inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hεI : ∀ j, εc j ∈ Set.Ioc (0 : ℝ) 1 := fun j => by
    have hm : (1 : ℝ) ≤ mp j := by exact_mod_cast hmp j
    refine ⟨hεpos j, inv_le_one_of_one_le₀ ?_⟩
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hm
  have hε0 : Tendsto εc atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hmpt))
  have hεp : ∀ {q : ℕ → ℕ}, (∀ j, mp j ≤ q j) → Tendsto (fun j => εc j * q j) atTop atTop := fun {q} hq => by
    refine Filter.tendsto_atTop_mono (fun j => ?_) (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hmpt))
    have hm : (1 : ℝ) ≤ mp j := by exact_mod_cast hmp j
    have hq' : (mp j : ℝ) ≤ q j := by exact_mod_cast hq j
    have hs1 : 0 < √(mp j : ℝ) := Real.sqrt_pos.2 (by linarith)
    simp only [Function.comp_apply, εc]
    have e1 : (√(mp j : ℝ))⁻¹ * (mp j : ℝ) = √(mp j : ℝ) := by
      rw [inv_mul_eq_div, div_eq_iff hs1.ne', Real.mul_self_sqrt (by linarith)]
    calc √(mp j : ℝ) = (√(mp j : ℝ))⁻¹ * (mp j : ℝ) := e1.symm
      _ ≤ (√(mp j : ℝ))⁻¹ * q j := mul_le_mul_of_nonneg_left hq' (inv_nonneg.2 hs1.le)
  obtain ⟨e, he, hebd⟩ := errB_gen hα hs hεpos hε0 (hεp fun j => min_le_left _ _) hCc hlam hb hQL r
  obtain ⟨e', he', hebd'⟩ := errB_gen hα hs' hεpos hε0 (hεp fun j => min_le_right _ _) hCc hlam hb hQL r
  have hT1 := Tout_lim hV hr hd hν hα hlam hQL hs hdp (ε / 8) (by positivity)
  have hT2 := Tout_lim hV hr hd hν hα hlam hQL hs' hdp' (ε / 8) (by positivity)
  have he8 : ∀ᶠ j in atTop, e j ≤ ε / 8 ∧ e' j ≤ ε / 8 := by
    have h1 := (Metric.tendsto_atTop.1 he) (ε / 8) (by positivity)
    have h2 := (Metric.tendsto_atTop.1 he') (ε / 8) (by positivity)
    obtain ⟨N₁, h₁⟩ := h1; obtain ⟨N₂, h₂⟩ := h2
    filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with j hj
    have a1 := h₁ j (le_of_max_le_left hj); have a2 := h₂ j (le_of_max_le_right hj)
    rw [Real.dist_eq, sub_zero] at a1 a2
    exact ⟨(le_abs_self _).trans a1.le, (le_abs_self _).trans a2.le⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hT1.and (hT2.and he8))
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨hA1, hA2, he1, he2⟩ := hN j hj
  -- the two systems
  have hp := (hs.pos j).2; have hn := (hs.pos j).1
  have hp' := (hs'.pos j).2; have hn' := (hs'.pos j).1
  have hpt : p j = (p j / d) * d := (Nat.div_mul_cancel (hdp j)).symm
  have hpt' : p' j = (p' j / d) * d := (Nat.div_mul_cancel (hdp' j)).symm
  have hν₁ : IsType (p j) ν := by
    rw [hpt]; exact IsType.mul hd hν _ (Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hpt; omega)
  have hν₂ : IsType (p' j) ν := by
    rw [hpt']; exact IsType.mul hd hν _ (Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hpt'; omega)
  have hG₁ := typeU_good hn hp hlam hQL hu hV hν₁
  have hG₂ := typeU_good hn' hp' hlam hQL hu hV hν₂
  have hKl : 0 ≤ lam * K := mul_nonneg hlam.le hu.hK
  have hW₁ := fun s hs₁ => hconc hG₁ hr (hεI j) (hu.highPhi (n := n j)).conv hu.hK (hu.highPhi (n := n j)).hess
    (one_sub_Qty_psd hp hν₁ hKl hT) (typeU_symSet hp fun x => (hV.pos x).le) s hs₁
  have hW₂ := fun s hs₂ => hconc hG₂ hr (hεI j) (hu.highPhi (n := n' j)).conv hu.hK (hu.highPhi (n := n' j)).hess
    (one_sub_Qty_psd hp' hν₂ hKl hT) (typeU_symSet hp' fun x => (hV.pos x).le) s hs₂
  obtain ⟨A, hA, B, hB, c, h1, h2⟩ := two_sys_follow hG₁ hG₂ rfl hr (hεI j) hW₁ hW₂ (κ := ε / 16) (by positivity)
  have htr0 : 0 ≤ trace (Qty V ν) := hG₁.hQR.trace_nonneg
  have eb1 := hebd j _ htr0 (trace_Qty_le hp hν₁)
  have eb2 := hebd' j _ htr0 (trace_Qty_le hp' hν₂)
  simp only at h1 h2 eb1 eb2
  rw [eq_split hG₁ hr hA.1 hB.1, Tin_sep hn hlam.ne' hcu, FF_typeU hn hp hlam hu hV hν₁] at h1
  rw [eq_split hG₂ hr hA.1 hB.1, Tin_sep hn' hlam.ne' hcu, FF_typeU hn' hp' hlam hu hV hν₂] at h2
  have hs1 := Tout_smul (r := r) hG₁ (Wty_pos hV.pos hν₁) A
  have hs2 := Tout_smul (r := r) hG₂ (Wty_pos hV.pos hν₂) A
  rw [← typeM_eq hV.pos hν₁] at hs1
  rw [← typeM_eq hV.pos hν₂] at hs2
  have a1 := hA1 A hA
  have a2 := hA2 A hA
  have hrC' : (√(Cc + 10 * √k) + 1) / 2 * lam * trace QL * b * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ) ≤ ε / 8 := hrC
  rw [Real.dist_eq, sub_zero]
  rw [abs_le] at h1 h2 a1 a2
  rw [abs_lt]
  constructor <;> linarith

end Close

end GaussianComparison.Cascade
