/-
Paper V, `thm:lowerall_k`, Step 2: at a contact point the first block of `Γ_R` is close to its level means,
`δ Σ_l E⟨‖(Γ_R − ρ_l)_{11}‖²⟩_l ≤ 36 k² (tr Q_R)² (δ/4 + η) + θ_p` (`contact_W`).

The symmetric part is controlled by `contact_var` and polarisation, the skew part by `blk_skew`.

-/
import GaussianComparison.Cascade.LowerSync

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### Quadratic forms -/

/-- `vᵀMv`. -/
def qv (v : Fin k → ℝ) (M : KM k) : ℝ := v ⬝ᵥ (M *ᵥ v)

lemma qv_eq (v : Fin k → ℝ) (M : KM k) : qv v M = ∑ i, ∑ j, v i * v j * M i j := by
  simp only [qv, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma qv_sub (v : Fin k → ℝ) (M N : KM k) : qv v (M - N) = qv v M - qv v N := by
  simp only [qv_eq, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma qv_single (a : Fin k) (M : KM k) : qv (Pi.single a 1) M = M a a := by simp [qv]

lemma qv_pair (a b : Fin k) (M : KM k) : qv (Pi.single a 1 + Pi.single b 1) M = M a a + M b b + M a b + M b a := by
  simp only [qv, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  simp; ring

/-- Polarisation: the entries of the symmetric part, from the quadratic forms at `e_a`, `e_a + e_b`. -/
lemma sym_sq_le (M : KM k) (a b : Fin k) :
    symPart M a b ^ 2 ≤ 3 / 4 * (qv (vab (a, b)) M ^ 2 + qv (vab (a, a)) M ^ 2 + qv (vab (b, b)) M ^ 2) := by
  have h1 : ∀ c : Fin k, qv (vab (c, c)) M = M c c := fun c => by simp only [vab, if_true, qv_single]
  have e : symPart M a b = 1 / 2 * (M a b + M b a) := by simp [symPart, Matrix.add_apply, Matrix.transpose_apply]
  rw [h1, h1, e]
  by_cases hab : a = b
  · subst hab
    rw [h1]; nlinarith [sq_nonneg (M a a)]
  · have h2 : qv (vab (a, b)) M = M a a + M b b + M a b + M b a := by simp only [vab, hab, if_false, qv_pair]
    rw [h2]
    set u := M a a + M b b + M a b + M b a
    have e2 : 1 / 2 * (M a b + M b a) = 1 / 2 * (u - M a a - M b b) := by simp only [u]; ring
    rw [e2]
    nlinarith [sq_nonneg (u + M a a), sq_nonneg (u + M b b), sq_nonneg (M a a - M b b)]

lemma frob_sym_skew {M ρ : KM k} (hρ : ρᵀ = ρ) : frob (M - ρ) (M - ρ) =
    frob (symPart (M - ρ)) (symPart (M - ρ)) + frob (skewPart M) (skewPart M) := by
  have e1 : skewPart M = skewPart (M - ρ) := by
    ext i j
    have := congrFun (congrFun hρ i) j
    simp only [Matrix.transpose_apply] at this
    simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, this]
    simp
  rw [e1]
  set N := M - ρ
  have h0 : ∑ i, ∑ j, N j i * N j i = ∑ i, ∑ j, N i j * N i j := Finset.sum_comm
  simp only [Static.frob, symPart, skewPart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  have e : ∀ i j, 1 / 2 * (N i j + N j i) * (1 / 2 * (N i j + N j i)) + 1 / 2 * (N i j - N j i) * (1 / 2 * (N i j - N j i)) =
      1 / 2 * (N i j * N i j) + 1 / 2 * (N j i * N j i) := fun i j => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h0]; ring

lemma frob_sym_le (M : KM k) : frob (symPart M) (symPart M) ≤
    ∑ a, ∑ b, 3 / 4 * (qv (vab (a, b)) M ^ 2 + qv (vab (a, a)) M ^ 2 + qv (vab (b, b)) M ^ 2) :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by rw [← pow_two]; exact sym_sq_le M a b

lemma dvQ_le {Q : KM k} (hQ : Q.PosSemidef) (q : Fin k × Fin k) : 0 ≤ dvQ Q (vab q) ∧ dvQ Q (vab q) ≤ 4 * trace Q := by
  have h0 : 0 ≤ dvQ Q (vab q) := by simpa [dvQ] using hQ.dotProduct_mulVec_nonneg (vab q)
  have hent : ∀ i j, |Q i j| ≤ trace Q := fun i j => entry_le_trace hQ (by simpa using Matrix.PosSemidef.zero) i j
  refine ⟨h0, ?_⟩
  have e : dvQ Q (vab q) = qv (vab q) Q := rfl
  rw [e]
  have ht := hQ.trace_nonneg
  unfold vab
  split_ifs with hq
  · rw [qv_single]; linarith [le_of_abs_le (hent q.1 q.1)]
  · rw [qv_pair]
    linarith [le_of_abs_le (hent q.1 q.1), le_of_abs_le (hent q.2 q.2), le_of_abs_le (hent q.1 q.2), le_of_abs_le (hent q.2 q.1)]

lemma qv_cg (v : Fin k → ℝ) (R R' : Mat p k) : qv v (cg (p : ℝ) R R') = (p : ℝ)⁻¹ * ((R *ᵥ v) ⬝ᵥ (R' *ᵥ v)) := by
  rw [qv, cg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

section Split

variable {M T : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace T] {P : ℕ → Measure M} {π₀ : Measure T} [IsFiniteMeasure π₀] {H : Branch M r → T → ℝ} {A C₀ : ℝ}

lemma qv_PB' {X : Type*} [MeasurableSpace X] {Γ : X → X → KM k} {D : ℝ} (hΓ : ∀ i j, PB D fun x y => Γ x y i j) (ρ : KM k)
    (v : Fin k → ℝ) : ∃ D', PB D' fun x y => qv v (Γ x y - ρ) ^ 2 := by
  have h1 : PB (∑ i, ∑ j, |v i * v j| * D) fun x y => qv v (Γ x y) := by
    have := PB.sum univ (F := fun i (x y : X) => ∑ j, v i * v j * Γ x y i j) (C := fun i => ∑ j, |v i * v j| * D) fun i _ =>
      PB.sum univ fun j _ => (hΓ i j).const_mul (v i * v j)
    simpa only [qv_eq] using this
  have h2 := h1.sub_const (qv v ρ)
  have e : ∀ x y, qv v (Γ x y - ρ) ^ 2 = (qv v (Γ x y) - qv v ρ) * (qv v (Γ x y) - qv v ρ) := fun x y => by rw [qv_sub, pow_two]
  simp only [e]
  exact ⟨_, h2.mul h2⟩

/-- The mean square of `Γ − ρ`, from quadratic forms and the skew part. -/
lemma lev_split_sym (hH : HOK H A C₀) (hP : ExpMom P) (hπ : π₀ ≠ 0) {l : ℕ} (hlr : l ≤ r)
    {Γ : Branch M r × T → Branch M r × T → KM k} {D : ℝ} (hΓ : ∀ i j, PB D fun x y => Γ x y i j) {ρ : KM k} (hρ : ρᵀ = ρ) :
    lev P π₀ H l (fun x y => frob (Γ x y - ρ) (Γ x y - ρ)) ≤
      (∑ a, ∑ b, 3 / 4 * (lev P π₀ H l (fun x y => qv (vab (a, b)) (Γ x y - ρ) ^ 2) +
        lev P π₀ H l (fun x y => qv (vab (a, a)) (Γ x y - ρ) ^ 2) + lev P π₀ H l (fun x y => qv (vab (b, b)) (Γ x y - ρ) ^ 2))) +
      lev P π₀ H l (fun x y => frob (skewPart (Γ x y)) (skewPart (Γ x y))) := by
  choose Dq hDq using qv_PB' hΓ ρ
  have hskb : ∀ i j, PB (|1 / 2| * (D + |(-1 : ℝ)| * D)) fun x y => skewPart (Γ x y) i j := fun i j => by
    have := ((hΓ i j).add ((hΓ j i).const_mul (-1))).const_mul (1 / 2)
    have e : ∀ x y, skewPart (Γ x y) i j = 1 / 2 * (Γ x y i j + -1 * Γ x y j i) := fun x y => by
      simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]; ring
    simp only [e]; exact this
  have hsk2 := PB.frob hskb hskb
  have hterm : ∀ a b, PB (|(3 / 4 : ℝ)| * (Dq (vab (a, b)) + Dq (vab (a, a)) + Dq (vab (b, b)))) fun x y =>
      3 / 4 * (qv (vab (a, b)) (Γ x y - ρ) ^ 2 + qv (vab (a, a)) (Γ x y - ρ) ^ 2 + qv (vab (b, b)) (Γ x y - ρ) ^ 2) :=
    fun a b => (((hDq _).add (hDq _)).add (hDq _)).const_mul _
  have hsumb := PB.sum univ fun a (_ : a ∈ univ) => PB.sum univ fun b (_ : b ∈ univ) => hterm a b
  obtain ⟨E, hE⟩ : ∃ E, ∀ i j, PB E fun x y => (Γ x y - ρ) i j := by
    refine ⟨D + ∑ i, ∑ j, |ρ i j|, fun i j => ⟨((hΓ i j).sub_const (ρ i j)).1, fun x y =>
      (((hΓ i j).sub_const (ρ i j)).2 x y).trans (add_le_add le_rfl ?_)⟩⟩
    rw [abs_neg]
    exact (Finset.single_le_sum (f := fun j => |ρ i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |ρ i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  refine (hH.lev_mono hP hπ hlr (PB.frob hE hE) (hsumb.add hsk2) fun x y => ?_).trans (le_of_eq ?_)
  · rw [frob_sym_skew hρ]
    exact add_le_add (frob_sym_le _) le_rfl
  · rw [hH.lev_add hP hπ hlr hsumb hsk2]
    congr 1
    rw [hH.lev_sum hP hπ hlr univ fun a _ => PB.sum univ fun b _ => hterm a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hH.lev_sum hP hπ hlr univ fun b _ => hterm a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hH.lev_const_mul hP hπ hlr (((hDq _).add (hDq _)).add (hDq _)),
      hH.lev_add hP hπ hlr ((hDq _).add (hDq _)) (hDq _), hH.lev_add hP hπ hlr (hDq _) (hDq _)]

end Split

/-! ### The bound -/

section W

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) {ι : Type} [Fintype ι] [DecidableEq ι]
  (κ : PertK k ι) (hκ : ∀ m, 0 < dvQ QR (κ.v m)) {s : State k} (hs : IsState r s) {R0 : Mat p k} (hR0 : R0 ∈ SR)
include h hκ hs hR0

omit hs hR0 in
lemma qv_PB (v : Fin k → ℝ) : ∃ D, PB D fun X Y : Rep n (pL' p κ) (kL k ι) r => qv v (blk (GRn (SRL QR κ SR) X Y)) := by
  obtain ⟨D, hD⟩ := (SL_good h κ hκ).GRn_PB (r := r)
  have := PB.sum univ (F := fun i (X Y : Rep n (pL' p κ) (kL k ι) r) => ∑ j, v i * v j * blk (GRn (SRL QR κ SR) X Y) i j)
    (C := fun i => ∑ j, |v i * v j| * D) fun i _ =>
    PB.sum univ fun j _ => (hD (ekL (Sum.inl i)) (ekL (Sum.inl j))).const_mul (v i * v j)
  exact ⟨_, by simpa only [qv_eq] using this⟩

omit hs hR0 in
/-- The mean of `vᵀ(Γ_R)_{11}v` at level `l`. -/
lemma qv_mean {st : State (kL k ι)} (hst : IsState r st) (v : Fin k → ℝ) {l : ℕ} (hl : l ≤ r) :
    (SL S QR κ).lev r st l (fun X Y => qv v (blk (GRn (SRL QR κ SR) X Y))) = qv v (blk ((SL S QR κ).rho r st l)) := by
  have h' := SL_good h κ hκ
  haveI := h'.prob
  obtain ⟨A, C₀, hH⟩ := h'.HnOK (r := r) hst.1
  obtain ⟨D, hD⟩ := h'.GRn_PB (r := r)
  have hP : ExpMom (mkL n (pL' p κ) (kL k ι)) := expMom_gauss
  rw [h'.lev_n st l (F' := fun X Y => qv v (blk (GRn (SRL QR κ SR) X Y))) fun _ _ _ _ => rfl]
  simp only [qv_eq]
  rw [hH.lev_sum hP h'.outer.nz hl univ (F := fun i (X Y : Rep n (pL' p κ) (kL k ι) r) =>
      ∑ j, v i * v j * blk (GRn (SRL QR κ SR) X Y) i j) (C := fun i => ∑ j, |v i * v j| * D) fun i _ =>
    PB.sum univ fun j _ => (hD (ekL (Sum.inl i)) (ekL (Sum.inl j))).const_mul (v i * v j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hH.lev_sum hP h'.outer.nz hl univ (F := fun j (X Y : Rep n (pL' p κ) (kL k ι) r) =>
      v i * v j * blk (GRn (SRL QR κ SR) X Y) i j) (C := fun j => |v i * v j| * D) fun j _ =>
    (hD (ekL (Sum.inl i)) (ekL (Sum.inl j))).const_mul (v i * v j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hH.lev_const_mul hP h'.outer.nz hl (F := fun (X Y : Rep n (pL' p κ) (kL k ι) r) => blk (GRn (SRL QR κ SR) X Y) i j)
    (hD (ekL (Sum.inl i)) (ekL (Sum.inl j)))]
  rw [blk_apply, h'.rho_n]; rfl

/-- The level average of `(vᵀ(Γ_R − ρ_l)_{11}v)²` in the lifted system is `d_v²` times the variance of `𝖪_v`. -/
lemma qv_var (x : ι → ℝ) (v : Fin k → ℝ) (hv : 0 < dvQ QR v) {l : ℕ} (hl : l ≤ r) :
    (SL S QR κ).lev r (stUx n S.lam r κ s fun m => x m ^ 2) l (fun X Y =>
      qv v (blk (GRn (SRL QR κ SR) X Y) - blk ((SL S QR κ).rho r (stUx n S.lam r κ s fun m => x m ^ 2) l)) ^ 2) =
    dvQ QR v ^ 2 * (Cascade.lev (r := r) (pLaw n p k κ) S.π₀ (HpK S QR κ s SR R0 x ()) l
        (fun X Y => Kv QR v (prj SR R0 X.2) (prj SR R0 Y.2) ^ 2) -
      Cascade.lev (r := r) (pLaw n p k κ) S.π₀ (HpK S QR κ s SR R0 x ()) l
        (fun X Y => Kv QR v (prj SR R0 X.2) (prj SR R0 Y.2)) ^ 2) := by
  have h' := SL_good h κ hκ
  haveI := h'.prob
  have hu : ∀ m, 0 ≤ x m ^ 2 := fun m => sq_nonneg _
  have hst := stU_state (r := r) (n := n) (lam := S.lam) κ hs hu
  set st := stUx n S.lam r κ s fun m => x m ^ 2
  set L := SL S QR κ
  set d := dvQ QR v
  obtain ⟨A, C₀, hH⟩ := h'.HnOK (r := r) hst.1
  obtain ⟨D, hD⟩ := h'.GRn_PB (r := r)
  have hP : ExpMom (mkL n (pL' p κ) (kL k ι)) := expMom_gauss
  set Γ : Rep n (pL' p κ) (kL k ι) r → Rep n (pL' p κ) (kL k ι) r → KM k := fun X Y => blk (GRn (SRL QR κ SR) X Y)
  obtain ⟨D₁, hq⟩ : ∃ D, PB D fun X Y => qv v (Γ X Y) := qv_PB h κ hκ v
  have ln : ∀ F : Rep n (pL' p κ) (kL k ι) r → Rep n (pL' p κ) (kL k ι) r → ℝ,
      L.lev r st l F = Cascade.lev (r := r) (mkL n (pL' p κ) (kL k ι)) L.π₀ (L.Hn (SRL QR κ SR) st) l F := fun F =>
    h'.lev_n st l fun _ _ _ _ => rfl
  have hm : L.lev r st l (fun X Y => qv v (Γ X Y)) = qv v (blk (L.rho r st l)) := qv_mean h κ hκ hst v hl
  -- the variance
  set c := qv v (blk (L.rho r st l))
  have hv1 : L.lev r st l (fun X Y => qv v (Γ X Y - blk (L.rho r st l)) ^ 2) =
      L.lev r st l (fun X Y => qv v (Γ X Y) ^ 2) - c ^ 2 := by
    have e : ∀ X Y, qv v (Γ X Y - blk (L.rho r st l)) ^ 2 = (qv v (Γ X Y) ^ 2 + (-2 * c) * qv v (Γ X Y)) + c ^ 2 :=
      fun X Y => by rw [qv_sub]; ring
    have hq2 : PB (D₁ * D₁) fun X Y => qv v (Γ X Y) ^ 2 := by
      simpa only [pow_two] using hq.mul hq
    rw [ln, ln]
    simp only [e]
    rw [hH.lev_add hP h'.outer.nz hl (hq2.add (hq.const_mul _)) (PB.const _),
      hH.lev_add hP h'.outer.nz hl hq2 (hq.const_mul _), hH.lev_const_mul hP h'.outer.nz hl hq, hH.lev_const hP h'.outer.nz hl,
      ← ln, ← ln, hm]
    ring
  -- transfer to the perturbed system
  have hpr := prj_mem hR0
  have hKg := Kv_gram (SR := SR) h.hp hv h.outer.shell hR0
  have hKm := measurable_Kv (QR := QR) h.outer.cpt R0 v
  have tr : ∀ (j : ℕ), Cascade.lev (r := r) (pLaw n p k κ) S.π₀ (HpK S QR κ s SR R0 x ()) l
      (fun X Y => Kv QR v (prj SR R0 X.2) (prj SR R0 Y.2) ^ j) = L.lev r st l fun X Y => (d⁻¹ * qv v (Γ X Y)) ^ j := fun j => by
    have hF : PB 1 fun X Y : Branch (WMark n p k (TK p κ)) r × Mat p k => Kv QR v (prj SR R0 X.2) (prj SR R0 Y.2) ^ j :=
      ⟨(hKm.comp (f := fun q : (Branch (WMark n p k (TK p κ)) r × Mat p k) × (Branch (WMark n p k (TK p κ)) r × Mat p k) =>
        (q.1.2, q.2.2)) (by fun_prop)).pow_const _, fun X Y => by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hKg.abs_le_one _ _)⟩
    have hF' : PB ((|d⁻¹| * D₁) ^ j) fun X Y => (d⁻¹ * qv v (Γ X Y)) ^ j :=
      ⟨(hq.const_mul d⁻¹).1.pow_const _, fun X Y => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hq.const_mul d⁻¹).2 X Y) _⟩
    have key := lev_lift (r := r) ekL (epL κ) (grK κ) (wK QR κ) h (pL'_pos h.hp κ) (continuous_wK QR κ) (measurable_wK QR κ)
      (Kw_one h κ hκ) hs (dU_ok κ n S.lam hu).1 (dU_ok κ n S.lam hu).2 (sgK_sq x) hl hF hF' (fun ω ω' R hR R' hR' => by
        have h1 : upR ekL (epL κ) (grK κ) (wK QR κ) R ∈ SRL QR κ SR := ⟨R, hR, rfl⟩
        have h2 : upR ekL (epL κ) (grK κ) (wK QR κ) R' ∈ SRL QR κ SR := ⟨R', hR', rfl⟩
        have e1 : Γ (ω, upR ekL (epL κ) (grK κ) (wK QR κ) R) (ω', upR ekL (epL κ) (grK κ) (wK QR κ) R') = cg (p : ℝ) R R' := by
          show blk (GRn _ _ _) = _
          rw [← GRn_eq (SR := SRL QR κ SR) h1 h2]
          show blk (cg (pL' p κ : ℝ) _ _) = _
          rw [cg_upR ekL (epL κ) (grK κ) (wK QR κ) h.hp (pL'_pos h.hp κ), blk_bl]
        show (d⁻¹ * qv v (Γ _ _)) ^ j = Kv QR v (prj SR R0 R) (prj SR R0 R') ^ j
        rw [e1, qv_cg, prj_of hR, prj_of hR', Kv]
        congr 1
        rw [div_eq_inv_mul, mul_inv]; ring)
    rw [← Hx_eq h.hn h.hlam QR κ s x] at key
    refine Eq.trans ?_ key
    exact lev_congr (P := pLaw n p k κ) (h.outer.ae_mem.mono fun R hR ω => by simp only [HpK, prj_of hR]) h.outer.ae_mem
      (fun _ _ _ _ => rfl) l
  have t1 := tr 1
  have t2 := tr 2
  simp only [pow_one] at t1
  rw [hv1, t1, t2]
  have hd : d ≠ 0 := hv.ne'
  have e3 : L.lev r st l (fun X Y => (d⁻¹ * qv v (Γ X Y)) ^ 2) = (d⁻¹) ^ 2 * L.lev r st l fun X Y => qv v (Γ X Y) ^ 2 := by
    have hq2 : PB (D₁ * D₁) fun X Y => qv v (Γ X Y) ^ 2 := by
      simpa only [pow_two] using hq.mul hq
    simp only [mul_pow]
    rw [ln, ln, hH.lev_const_mul hP h'.outer.nz hl hq2]
  have e4 : L.lev r st l (fun X Y => d⁻¹ * qv v (Γ X Y)) = d⁻¹ * c := by
    rw [← hm, ln, ln, hH.lev_const_mul hP h'.outer.nz hl hq]
  rw [e3, e4]
  field_simp

omit hs hR0 in
/-- If `d_v = 0` the overlap in direction `v` vanishes. -/
lemma qv_zero {st : State (kL k ι)} (hst : IsState r st) (v : Fin k → ℝ) (hv : dvQ QR v = 0) {l : ℕ} (hl : l ≤ r) :
    (SL S QR κ).lev r st l (fun X Y => qv v (blk (GRn (SRL QR κ SR) X Y) - blk ((SL S QR κ).rho r st l)) ^ 2) = 0 := by
  have h' := SL_good h κ hκ
  haveI := h'.prob
  obtain ⟨A, C₀, hH⟩ := h'.HnOK (r := r) hst.1
  have hP : ExpMom (mkL n (pL' p κ) (kL k ι)) := expMom_gauss
  have hz : ∀ R ∈ SR, R *ᵥ v = 0 := fun R hR => by
    have e : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = p * dvQ QR v := by
      rw [dvQ, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, show Rᵀ * R = (p : ℝ) • QR from h.outer.shell R hR,
        Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, ← Matrix.dotProduct_mulVec]
    rw [hv, mul_zero] at e
    exact dotProduct_self_eq_zero.1 e
  have h0 : ∀ X Y : Rep n (pL' p κ) (kL k ι) r, X.2 ∈ SRL QR κ SR → Y.2 ∈ SRL QR κ SR →
      qv v (blk (GRn (SRL QR κ SR) X Y)) = 0 := fun X Y hX hY => by
    rw [← GRn_eq hX hY]
    obtain ⟨R, hR, e1⟩ := hX
    obtain ⟨R', hR', e2⟩ := hY
    have : ovRR X Y = cg (pL' p κ : ℝ) (upR ekL (epL κ) (grK κ) (wK QR κ) R) (upR ekL (epL κ) (grK κ) (wK QR κ) R') := by
      rw [ovRR, ← e1, ← e2]
    rw [this, cg_upR ekL (epL κ) (grK κ) (wK QR κ) h.hp (pL'_pos h.hp κ), blk_bl, qv_cg, hz R hR, zero_dotProduct, mul_zero]
  have hm := qv_mean h κ hκ hst v hl
  rw [h'.lev_n st l (F' := fun _ _ => 0) h0, hH.lev_const hP h'.outer.nz hl] at hm
  rw [h'.lev_n st l (F' := fun _ _ => 0) fun X Y hX hY => by rw [qv_sub, h0 X Y hX hY, ← hm]; ring,
    hH.lev_const hP h'.outer.nz hl]

end W

lemma dl_sum_const (r : ℕ) (c : ℝ) : dl r * ∑ _l ∈ range (r + 1), c = c := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold dl; push_cast; field_simp

/-- The mean square of the first block of `Γ_R − ρ_l`. -/
def Wb (S : Sys n p k) {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (QR : KM k) (κ : PertK k ι) (st : State (kL k ι)) (l : ℕ) : ℝ :=
  (SL S QR κ).lev r st l fun x y =>
    frob (blk (ovRR x y) - blk ((SL S QR κ).rho r st l)) (blk (ovRR x y) - blk ((SL S QR κ).rho r st l))

set_option maxHeartbeats 800000 in
/-- **Concentration at contact points** (Step 2 of `thm:lowerall_k`): at every maximiser of `Ψ_𝗌`,
`δ Σ_l E⟨‖(Γ_R − ρ_l)_{11}‖²⟩_l ≤ 36k²(tr Q_R)²(δ/4 + η) + θ_p`. -/
theorem contact_W (hr : 1 ≤ r) (k : ℕ) (tL tR : ℝ) {lam ab ε η : ℝ} (hlam : 0 < lam)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hη : 0 < η) : ∃ T : Finset DIdx, ∃ n0 : ℕ,
    ∀ (QL QR : KM k), trace QL ≤ tL → trace QR ≤ tR → ∀ {n p : ℕ} {S : Sys n p k} {SR : Set (Mat p k)}, S.Good QL QR SR → S.lam = lam →
      (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab → n0 ≤ n → ∀ s : State k, SEps r QL QR ε s →
      (∃ x, IsMaxOn (S.Psn r QR (Kfam QR T) s) Set.univ x) ∧
      ∀ x, IsMaxOn (S.Psn r QR (Kfam QR T) s) Set.univ x → (∀ m, x m ∈ Set.Icc (1 / 2 : ℝ) 2) ∧
        dl r * ∑ l ∈ range (r + 1), Wb S r QR (Kfam QR T) (stUx n S.lam r (Kfam QR T) s fun m => x m ^ 2) l ≤
          36 * k ^ 2 * trace QR ^ 2 * (dl r / 4 + η) + thetaP n p r QR lam ε := by
  obtain ⟨T, n0, key⟩ := contact_var (r := r) hr k tL tR (ab := ab) hlam hε hη
  refine ⟨T, n0, fun QL QR hL hR {n p S SR} h hSl h1 h2 hn s hsE => ?_⟩
  obtain ⟨-, k2, k3⟩ := key QL QR hL hR h hSl h1 h2 hn s hsE
  refine ⟨k2, fun x hx => ⟨(k3 x hx).1, ?_⟩⟩
  subst hSl
  have hvar := (k3 x hx).2
  set κ := Kfam QR T
  have hκ : ∀ m, 0 < dvQ QR (κ.v m) := fun m => m.1.2
  have hs := hsE.state hε.1.le
  have h' := SL_good h κ hκ
  haveI := h'.prob
  have hu : ∀ m, 0 ≤ x m ^ 2 := fun m => sq_nonneg _
  have hst := stU_state (r := r) (n := n) (lam := S.lam) κ hs hu
  have hsk := blk_skew (r := r) h κ hκ hε hs hsE.ainc hu
  obtain ⟨R0, hR0⟩ := h.outer.ne
  set st := stUx n S.lam r κ s fun m => x m ^ 2
  set L := SL S QR κ
  obtain ⟨A, C₀, hH⟩ := h'.HnOK (r := r) hst.1
  obtain ⟨D, hD⟩ := h'.GRn_PB (r := r)
  have hP : ExpMom (mkL n (pL' p κ) (kL k (Kix QR T))) := expMom_gauss
  have hd := dl_pos r
  set Vv : (Fin k → ℝ) → ℕ → ℝ := fun v l => L.lev r st l fun X Y =>
    qv v (blk (GRn (SRL QR κ SR) X Y) - blk (L.rho r st l)) ^ 2 with hVv
  -- each direction
  have hV : ∀ q : Fin k × Fin k, dl r * ∑ l ∈ range (r + 1), Vv (vab q) l ≤ 16 * trace QR ^ 2 * (dl r / 4 + η) := fun q => by
    have hdq := dvQ_le h.hQR q
    have hpos : 0 ≤ dl r / 4 + η := by positivity
    rcases hdq.1.lt_or_eq with h0 | h0
    · have e : ∑ l ∈ range (r + 1), Vv (vab q) l = _ := (Finset.sum_congr rfl fun l hl =>
        qv_var h κ hκ hs hR0 x (vab q) h0 (l := l) (by have := Finset.mem_range.1 hl; omega)).trans (Finset.mul_sum _ _ _).symm
      rw [e, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (hvar q h0 R0 hR0) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right ?_ hpos)
      calc dvQ QR (vab q) ^ 2 ≤ (4 * trace QR) ^ 2 := pow_le_pow_left₀ hdq.1 hdq.2 2
        _ = _ := by ring
    · rw [Finset.sum_eq_zero fun l hl => qv_zero h κ hκ hst (vab q) h0.symm (by have := Finset.mem_range.1 hl; omega), mul_zero]
      positivity
  -- each level
  have hlev : ∀ l ∈ range (r + 1), Wb S r QR κ st l ≤
      (∑ a, ∑ b, 3 / 4 * (Vv (vab (a, b)) l + Vv (vab (a, a)) l + Vv (vab (b, b)) l)) +
        Cascade.lev (mkL n (pL' p κ) (kL k (Kix QR T))) L.π₀ (L.Hn (r := r) (SRL QR κ SR) st) l
          (fun X Y => frob (skewPart (blk (GRn (SRL QR κ SR) X Y))) (skewPart (blk (GRn (SRL QR κ SR) X Y)))) := fun l hl => by
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
    set ρ := blk (L.rho r st l)
    have hρ : ρᵀ = ρ := by
      have := h'.rho_symm hst.1 hlr
      ext a b
      exact congrFun (congrFun this (ekL (Sum.inl a))) (ekL (Sum.inl b))
    have e1 : Wb S r QR κ st l = Cascade.lev (mkL n (pL' p κ) (kL k (Kix QR T))) L.π₀ (L.Hn (r := r) (SRL QR κ SR) st) l
        fun X Y => frob (blk (GRn (SRL QR κ SR) X Y) - ρ) (blk (GRn (SRL QR κ SR) X Y) - ρ) :=
      h'.lev_n st l fun X Y hX hY => by rw [GRn_eq hX hY]
    rw [e1]
    have ln : ∀ v, Vv v l = Cascade.lev (mkL n (pL' p κ) (kL k (Kix QR T))) L.π₀ (L.Hn (r := r) (SRL QR κ SR) st) l
        fun X Y => qv v (blk (GRn (SRL QR κ SR) X Y) - ρ) ^ 2 := fun v => h'.lev_n st l fun _ _ _ _ => rfl
    simp only [ln]
    exact lev_split_sym hH hP h'.outer.nz hlr (Γ := fun X Y => blk (GRn (SRL QR κ SR) X Y)) (D := D) (fun i j => hD _ _) hρ
  -- sum
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlev) hd.le).trans ?_
  rw [Finset.sum_add_distrib, mul_add]
  refine add_le_add ?_ hsk
  rw [Finset.sum_comm, Finset.mul_sum]
  have e : ∀ a, dl r * ∑ l ∈ range (r + 1), ∑ b, 3 / 4 * (Vv (vab (a, b)) l + Vv (vab (a, a)) l + Vv (vab (b, b)) l) =
      ∑ b, 3 / 4 * (dl r * ∑ l ∈ range (r + 1), Vv (vab (a, b)) l + dl r * ∑ l ∈ range (r + 1), Vv (vab (a, a)) l +
        dl r * ∑ l ∈ range (r + 1), Vv (vab (b, b)) l) := fun a => by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  simp only [e]
  calc _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, 3 / 4 * (3 * (16 * trace QR ^ 2 * (dl r / 4 + η))) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (by linarith [hV (a, b), hV (a, a), hV (b, b)]) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end GaussianComparison.Cascade
