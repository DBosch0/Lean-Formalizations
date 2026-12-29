/-
Paper V, `thm:lowerall_k`, Step 2: block estimates for the lifted system of the perturbed pressure.

The lifted system `SL` (`ContactA.lean`) has `k + |ι|` columns. Only its first `k` columns matter for the remainder: the
inner overlap `Γ_L` vanishes on the others (`Rem_blk`). The skew part of the first block of `Γ_R` is small by the field
retained in these columns (`blk_skew`, from the abstract bounds of `Skew.lean`).

Everything here is proved.
-/
import GaussianComparison.Cascade.ContactC
import GaussianComparison.Cascade.SkewTheta

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The first `k × k` block. -/
def blk (M : KM (kL k ι)) : KM k := M.submatrix (fun a => ekL (Sum.inl a)) fun a => ekL (Sum.inl a)

lemma blk_apply (M : KM (kL k ι)) (a b : Fin k) : blk M a b = M (ekL (Sum.inl a)) (ekL (Sum.inl b)) := rfl

lemma blk_sub (M N : KM (kL k ι)) : blk (M - N) = blk M - blk N := rfl

/-- If `M` vanishes off the first block, only the first blocks contribute to `⟨M, D⟩`. -/
lemma frob_blk {M : KM (kL k ι)} (h1 : ∀ m j, M (ekL (Sum.inr m)) j = 0) (h2 : ∀ i m, M i (ekL (Sum.inr m)) = 0)
    (D : KM (kL k ι)) : frob M D = frob (blk M) (blk D) := by
  unfold Static.frob
  rw [← (ekL (k := k) (ι := ι)).sum_comp, Fintype.sum_sum_type]
  simp only [← (ekL (k := k) (ι := ι)).sum_comp (fun j => M _ j * D _ j), Fintype.sum_sum_type, h1, h2, zero_mul,
    Finset.sum_const_zero, add_zero, blk_apply]

lemma frob_blk_le (M : KM (kL k ι)) : frob (blk M) (blk M) ≤ frob M M := by
  unfold Static.frob
  rw [← (ekL (k := k) (ι := ι)).sum_comp (fun i => ∑ j, M i j * M i j), Fintype.sum_sum_type]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun a _ => ?_)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [← (ekL (k := k) (ι := ι)).sum_comp (fun j => M (ekL (Sum.inl a)) j * M (ekL (Sum.inl a)) j), Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma blk_bl (A : KM k) (d : ι → ℝ) : blk (bl ekL A d) = A := by ext a b; rw [blk_apply, bl_inl]

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (κ : PertK k ι)
  (hκ : ∀ m, 0 < dvQ QR (κ.v m))
include h hκ

/-! ### The inner overlap vanishes off the first block -/

lemma Gn_inr (st : State (kL k ι)) (x : Rep n (pL' p κ) (kL k ι) r) (i : Fin n) (m : ι) :
    (SL S QR κ).Gn (SRL QR κ SR) st x i (ekL (Sum.inr m)) = 0 := by
  have h' := SL_good h κ hκ
  unfold Sys.Gn
  split_ifs with hx
  · have h1 := h'.land.grad _ hx (Yst st x.1 x.2)
    have h2 := h1.diag_nonneg (i := ekL (Sum.inr m))
    have e : QLL ι QL (ekL (Sum.inr m)) (ekL (Sum.inr m)) = 0 := by rw [QLL, bl_inr]; simp
    simp only [Matrix.sub_apply, Matrix.smul_apply, e, smul_zero, zero_sub, Matrix.mul_apply, Matrix.transpose_apply] at h2
    have h3 : ∑ i, gradM ((SL S QR κ).Φ x.2) (Yst st x.1 x.2) i (ekL (Sum.inr m)) ^ 2 ≤ 0 := by
      simp only [pow_two]; linarith
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
      (le_antisymm h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) i (mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.1 h4
  · rfl

lemma GLn_inr (st : State (kL k ι)) (x y : Rep n (pL' p κ) (kL k ι) r) :
    (∀ m j, (SL S QR κ).GLn (SRL QR κ SR) st x y (ekL (Sum.inr m)) j = 0) ∧
      ∀ i m, (SL S QR κ).GLn (SRL QR κ SR) st x y i (ekL (Sum.inr m)) = 0 :=
  ⟨fun m j => by simp [Sys.GLn, cg_apply, Gn_inr h κ hκ], fun i m => by simp [Sys.GLn, cg_apply, Gn_inr h κ hκ]⟩

set_option maxHeartbeats 1600000 in
/-- **The remainder when `A` is the mean of `Γ_L`**: `|𝖱_l| ≤ tr Q_L √E⟨‖(Γ_R − ρ_l)_{11}‖²⟩_l`, whatever `B` is. -/
lemma Rem_blk (hr : 1 ≤ r) {st : State (kL k ι)} (hst : IsState r st) {A B : ℕ → KM (kL k ι)} {l : ℕ} (hl : l ≤ r)
    (hA : A l = (SL S QR κ).ell r st l) :
    |(SL S QR κ).Rem r st A B l| ≤ trace QL * √((SL S QR κ).lev r st l fun x y =>
      frob (blk (ovRR x y) - blk ((SL S QR κ).rho r st l)) (blk (ovRR x y) - blk ((SL S QR κ).rho r st l))) := by
  have h' := SL_good h κ hκ
  have := h'.prob
  obtain ⟨K, C₀, hH⟩ := h'.HnOK (r := r) hst.1
  obtain ⟨C, hC⟩ := h'.GLn_PB (r := r)
  obtain ⟨D, hD⟩ := h'.GRn_PB (r := r)
  have hP := expMom_mkL n (pL' p κ) (kL k ι)
  set S' := SL S QR κ
  set SR' := SRL QR κ SR
  set ρ := S'.rho r st l
  have e0 : S'.Rem r st A B l = S'.cl r st l := by
    rw [(lem_onesided h' hr hst).1 A B l hl, hA, sub_self, frob_zero_left, add_zero]
  have e1 : S'.Rem r st A B l = Cascade.lev (r := r) (mkL n (pL' p κ) (kL k ι)) S'.π₀ (S'.Hn SR' st) l fun x y =>
      frob (blk (S'.GLn SR' st x y)) (blk (GRn SR' x y - ρ)) := by
    have h1 := hH.lev_frob_expand hP h'.outer.nz hl (hC st) hD (S'.ell r st l) ρ
    have h2 := hH.lev_frob_expand hP h'.outer.nz hl (hC st) hD 0 ρ
    rw [← h'.rho_eq, ← h'.ell_eq] at h1 h2
    simp only [sub_zero, frob_zero_left] at h2
    have e : (fun x y : Rep n (pL' p κ) (kL k ι) r => frob (blk (S'.GLn SR' st x y)) (blk (GRn SR' x y - ρ))) =
        fun x y => frob (S'.GLn SR' st x y) (GRn SR' x y - ρ) := by
      funext x y
      exact (frob_blk (GLn_inr h κ hκ st x y).1 (GLn_inr h κ hκ st x y).2 _).symm
    rw [e0, Sys.cl, h'.Rem_n, h1, e, h2]; ring
  have hC' : ∀ i j, PB C fun x y : Rep n (pL' p κ) (kL k ι) r => blk (S'.GLn SR' st x y) i j := fun i j => hC st _ _
  have hD' : ∃ D', ∀ i j, PB D' fun x y : Rep n (pL' p κ) (kL k ι) r => blk (GRn SR' x y - ρ) i j := by
    refine ⟨D + ∑ i, ∑ j, |blk ρ i j|, fun i j => ?_⟩
    have h1 := (hD (ekL (Sum.inl i)) (ekL (Sum.inl j))).sub_const (blk ρ i j)
    refine ⟨h1.1, fun x y => (h1.2 x y).trans (add_le_add le_rfl ?_)⟩
    rw [abs_neg]
    exact (Finset.single_le_sum (f := fun j => |blk ρ i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |blk ρ i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ i))
  obtain ⟨D', hD'⟩ := hD'
  have hu2 := PB.frob hD' hD'
  set E := ∑ _i : Fin k, ∑ _j : Fin k, D' * D'
  have hu : PB √E fun x y : Rep n (pL' p κ) (kL k ι) r => √(frob (blk (GRn SR' x y - ρ)) (blk (GRn SR' x y - ρ))) :=
    ⟨hu2.1.sqrt, fun x y => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hu2.2 x y))⟩
  have htr : trace (QLL ι QL) = trace QL := by rw [QLL, trace_bl]; simp
  have key := hH.lev_abs_le_sqrt hP h'.outer.nz hl (PB.frob hC' hD') hu h.trQL fun x y => by
    refine (abs_frob_le_nF _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine Real.sqrt_le_iff.2 ⟨h.trQL, (frob_blk_le _).trans ?_⟩
    rw [← htr]; exact h'.frob_GLn st x y
  simp only [Real.sq_sqrt (frob_self_nonneg _)] at key
  rw [e1, h'.lev_n st l (F' := fun x y => frob (blk (GRn SR' x y - ρ)) (blk (GRn SR' x y - ρ))) fun x y hx hy => by
    rw [GRn_eq hx hy, ← blk_sub]]
  exact key

/-! ### The skew part of the first block -/

/-- The first `k` columns of the outer variable, as observables. -/
def svB (QR : KM k) (κ : PertK k ι) (SR : Set (Mat p k)) (α : Fin (pL' p κ) × Fin k) (x : Rep n (pL' p κ) (kL k ι) r) : ℝ :=
  thSv (SRL QR κ SR) (α.1, ekL (Sum.inl α.2)) x

omit h hκ in
lemma GmS_svB (x y : Rep n (pL' p κ) (kL k ι) r) : GmS (svB QR κ SR) x y = blk (GRn (SRL QR κ SR) x y) := by
  ext a b
  rw [blk_apply, GRn_eq_GmS]; rfl

lemma svB_sq (x : Rep n (pL' p κ) (kL k ι) r) : ∑ α, svB QR κ SR α x ^ 2 ≤ (pL' p κ : ℝ) * trace QR := by
  have h' := SL_good h κ hκ
  by_cases hx : x.2 ∈ SRL QR κ SR
  · have h1 : x.2ᵀ * x.2 = (pL' p κ : ℝ) • QRL ι QR := h'.outer.shell _ hx
    refine le_of_eq ?_
    simp only [svB, thSv, Rn, hx, if_true, Fintype.sum_prod_type]
    rw [Finset.sum_comm, trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 := congrFun (congrFun h1 (ekL (Sum.inl a))) (ekL (Sum.inl a))
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, QRL, bl_inl, smul_eq_mul] at h2
    simpa only [pow_two, Matrix.diag] using h2
  · have : ∑ α, svB (n := n) (r := r) QR κ SR α x ^ 2 = 0 := Finset.sum_eq_zero fun α _ => by simp [svB, thSv, Rn, hx]
    rw [this]; exact mul_nonneg (Nat.cast_nonneg _) h.trQR

/-- The directions of the retained field act on the first block only. -/
lemma Hp_svB {s : State k} (hs : IsState r s) {u : ι → ℝ} (hu : ∀ m, 0 ≤ u m) (j : Fin (r + 1)) (α : Fin (pL' p κ) × Fin k) :
    Hp (thTt (SL S QR κ) (stUx n S.lam r κ s u)) (thSv (n := n) (r := r) (SRL QR κ SR)) j (α.1, ekL (Sum.inl α.2)) =
      Hp (thTt (Sys.mk S.lam (0 : Measure (Mat (pL' p κ) k)) fun _ (_ : Mat n k) => 0) s) (svB QR κ SR) j α := by
  have hj : (j : ℕ) ≤ r := Nat.lt_succ_iff.1 j.2
  have hd := dU_ok (r := r) κ n S.lam hu
  have hT : skT (stUx n S.lam r κ s u).2.1 j = bl ekL (skT s.2.1 j) fun m => √(incD (dU n S.lam r κ u) j m) := by
    have e : (stUx n S.lam r κ s u).2.1 j - prevM (stUx n S.lam r κ s u).2.1 j =
        bl (ekL (ι := ι)) (s.2.1 j - prevM s.2.1 j) (incD (dU n S.lam r κ u) j) := by
      show bl ekL (s.2.1 j) (dU n S.lam r κ u j) - prevM (fun l => bl ekL (s.2.1 l) (dU n S.lam r κ u l)) j = _
      rw [prevM_bl, bl_sub]; rfl
    unfold skT
    rw [e, msq_bl _ (monoT_iff.1 hs.2.1 j hj)]
    intro m
    unfold incD
    split_ifs with h0
    · rw [h0, sub_zero]; exact hd.1 m
    · have := hd.2 (j - 1) (by omega) m
      rw [Nat.sub_add_cancel (by omega)] at this; linarith
  funext x
  simp only [Hp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (ekL (k := k) (ι := ι)).sum_comp, Fintype.sum_sum_type]
  have z : ∑ m : ι, thTt (SL S QR κ) (stUx n S.lam r κ s u) j (α.1, ekL (Sum.inl α.2)) (i, ekL (Sum.inr m)) *
      thSv (n := n) (r := r) (SRL QR κ SR) (i, ekL (Sum.inr m)) x = 0 := Finset.sum_eq_zero fun m _ => by
    simp only [thTt, skTt, hT, bl_inl_inr, ite_self, mul_zero, zero_mul]
  rw [z, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [thTt, skTt, hT, bl_inl, svB]; rfl

set_option maxHeartbeats 1000000 in
/-- **The skew part of the first block is small**: `δ Σ_l E⟨‖skw (Γ_R)_{11}‖²⟩_l ≤ θ_p` at every perturbed state. -/
lemma blk_skew {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {s : State k} (hs : IsState r s)
    (hainc : ∀ l < r, (s.2.1 (l + 1) - s.2.1 l - (ε * dl r) • (1 : KM k)).PosSemidef) {u : ι → ℝ} (hu : ∀ m, 0 ≤ u m) :
    pairB (mkL n (pL' p κ) (kL k ι)) (SL S QR κ).π₀ ((SL S QR κ).Hn (r := r) (SRL QR κ SR) (stUx n S.lam r κ s u))
      (fun _ x y => frob (skewPart (blk (GRn (SRL QR κ SR) x y))) (skewPart (blk (GRn (SRL QR κ SR) x y)))) ≤
      thetaP n p r QR S.lam ε := by
  have h' := SL_good h κ hκ
  haveI := h'.prob
  have hst := stU_state (r := r) (n := n) (lam := S.lam) κ hs hu
  obtain ⟨K, C₀, hH⟩ := h'.HnOK (r := r) hst.1
  have hP : ExpMom (mkL n (pL' p κ) (kL k ι)) := expMom_gauss
  have hsm : ∀ α, Measurable (svB (n := n) (r := r) QR κ SR α) := fun α => th_hsm h' _
  have hsB := svB_sq (n := n) (r := r) h κ hκ
  have hp' := pL'_pos h.hp κ
  have hB : (0 : ℝ) ≤ (pL' p κ : ℝ) * trace QR := mul_nonneg (Nat.cast_nonneg _) h.trQR
  simp only [← GmS_svB]
  refine (skew_le_thermal hH hP h'.outer.nz hB hsm hsB).trans ?_
  rcases (h.trQR).lt_or_eq with hQ | hQ
  · have hlam := h.hlam
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.hn
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.hp
    have hpr : (0 : ℝ) < (pL' p κ : ℝ) := Nat.cast_pos.2 hp'
    set S'' : Sys n (pL' p κ) k := Sys.mk S.lam (0 : Measure (Mat (pL' p κ) k)) fun _ (_ : Mat n k) => 0
    have hμ : 0 < S.lam ^ 2 * ((n : ℝ) / (pL' p κ : ℝ)) * ε := by have := hε.1; positivity
    have hlow : ∀ j, 1 ≤ j → j ≤ r → ∀ w : Fin (pL' p κ) × Fin k → ℝ,
        (S.lam ^ 2 * ((n : ℝ) / (pL' p κ : ℝ)) * ε * dl r) * ∑ γ, w γ ^ 2 ≤ ∑ q, (∑ γ, w γ * thTt S'' s j γ q) ^ 2 :=
      fun j hj hjr w => by
      have h1 := thTt_low S'' s (mul_pos hε.1 (dl_pos r)).le hj (by
        have := hainc (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this) w
      have e : S.lam ^ 2 * ((n : ℝ) / (pL' p κ : ℝ)) * (ε * dl r) = S.lam ^ 2 * ((n : ℝ) / (pL' p κ : ℝ)) * ε * dl r := by ring
      rwa [show S''.lam = S.lam from rfl, e] at h1
    have hglv : ∀ (j : ℕ) (γ α : Fin (pL' p κ) × Fin k) (z : Noise n (pL' p κ) (kL k ι) → ℝ) (t : ℝ),
        (z + t • vg (n := n) (α.1, ekL (ι := ι) (Sum.inl α.2))) (Sum.inr (Sum.inl (γ.1, ekL (Sum.inl γ.2)))) =
          z (Sum.inr (Sum.inl (γ.1, ekL (Sum.inl γ.2)))) + t * (if γ = α then 1 else 0) :=
      fun j γ α z t => by simp [vg, Pi.single_apply, Prod.ext_iff]
    have := skew_thermal_bound hH hP h'.outer.nz hQ hp' hsm hsB (v := fun _ α => vg (α.1, ekL (Sum.inl α.2)))
      (gl := fun _ α z => z (Sum.inr (Sum.inl (α.1, ekL (Sum.inl α.2))))) (Tt := thTt S'' s) (fun j _ α => ibpDir_gauss _)
      (fun j γ => continuous_apply _) (fun j γ z => norm_le_pi_norm z _) hglv
      (fun j _ α => by rw [← Hp_svB (r := r) h κ hκ hs hu j α]; exact dirD_Hn _ _ _ j _)
      (fun j _ α γ => dirD_thSv _ j _ _) hμ hlow (thTt_symm S'' s)
    refine this.trans (le_of_eq ?_)
    have e : S.lam ^ 2 * ((n : ℝ) / (pL' p κ : ℝ)) * ε * (pL' p κ : ℝ) * trace QR =
        S.lam ^ 2 * ((n : ℝ) / p) * ε * p * trace QR := by field_simp
    simp only [thetaP, e]
  · refine le_trans (le_of_eq ?_) (le_of_eq (show (0 : ℝ) = thetaP n p r QR S.lam ε by simp [thetaP, ← hQ]))
    have hz : ∀ x : Rep n (pL' p κ) (kL k ι) r, ∀ α, svB QR κ SR α x = 0 := fun x α => by
      have h1 := hsB x
      rw [← hQ, mul_zero] at h1
      have h2 : ∑ α, svB QR κ SR α x ^ 2 = 0 := le_antisymm h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 α (mem_univ α))
    have hG : ∀ x y : Rep n (pL' p κ) (kL k ι) r, GmS (svB QR κ SR) x y = 0 := fun x y => by
      ext a b; simp only [GmS, Matrix.of_apply, hz, zero_mul, Finset.sum_const_zero, mul_zero, Matrix.zero_apply]
    set S' := SL S QR κ
    set Hs := S'.Hn (r := r) (SRL QR κ SR) (stUx n S.lam r κ s u)
    have hSl : ∀ l ≤ r, ∀ ω, Sl (mkL n (pL' p κ) (kL k ι)) S'.π₀ Hs (svB QR κ SR) l ω = 0 := fun l hl ω => by
      ext a b
      have e : (fun x y : Rep n (pL' p κ) (kL k ι) r => GmS (svB QR κ SR) x y a b) = fun _ _ => 0 := by
        funext x y; rw [hG]; rfl
      rw [Matrix.zero_apply, show Sl (mkL n (pL' p κ) (kL k ι)) S'.π₀ Hs (svB QR κ SR) l ω a b =
        condPair (mkL n (pL' p κ) (kL k ι)) S'.π₀ Hs l (fun x y : Rep n (pL' p κ) (kL k ι) r =>
          GmS (svB QR κ SR) x y a b) ω from rfl, e]
      exact hH.condPair_const hP h'.outer.nz hl 0 ω
    rw [pairB, Finset.sum_eq_zero, mul_zero]
    intro l hl
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
    have e2 : (fun (x y : Rep n (pL' p κ) (kL k ι) r) =>
        frob (GmS (svB QR κ SR) x y - Sl (mkL n (pL' p κ) (kL k ι)) S'.π₀ Hs (svB QR κ SR) l x.1)
          (GmS (svB QR κ SR) x y - Sl (mkL n (pL' p κ) (kL k ι)) S'.π₀ Hs (svB QR κ SR) l x.1)) = fun _ _ => 0 := by
      funext x y; rw [hG, hSl l hlr]; simp [Static.frob]
    rw [e2]; exact hH.lev_const hP h'.outer.nz hlr 0

end GaussianComparison.Cascade
