/-
Paper V, `sec:nosync`: the consequences of `thm:sympath_nosync` (`cor:gordon_nosync`, `cor:kbounds_nosync`).

**Status: proved.** `cor_gordon_nosync` takes `Λ ≡ Q_L`, `λ₀ = Σ|Q_L,ij|`, minimal nets at `η = p^{-1/12}`,
`β = λ = p^{1/12}`, `ε = p^{-1/6}` and `r = p`; the kernel is non-negative (`pairB_gordon_nonneg`). `cor_kbounds_nosync`
fixes `η`, `λ = β`, `ε`, `r` from the target accuracy and lets `n → ∞`; the kernel is non-positive (`pairB_kb_nonpos`),
using that both replicas of a pair share the root of the cascade (`lev_congr_root`), so that their inner fields are
`sigN` at the same realisation. See `docs/paper5.md`.
-/
import GaussianComparison.Cascade.SymPathNS

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### Helpers for `cor:gordon_nosync` -/

section GordonHelpers

lemma exists_isNet {m : ℕ} (hm : 0 < m) {S : Set (Mat m k)} {C : ℝ} (hS : ∀ L ∈ S, frob L L ≤ m * C)
    {η : ℝ} (hη : 0 < η) : ∃ a, ∃ N : Fin a → Mat m k, IsNet (m : ℝ) S N η := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsm := Real.sqrt_pos.2 hm'
  obtain ⟨T, hTS, -, hTcov⟩ := net_of_bounded (E := EuclideanSpace ℝ (Fin m × Fin k)) (S := vecE '' S)
    (R := √(m : ℝ) * √C) (s := η * √(m : ℝ)) (by positivity) (by positivity) (by
      rintro _ ⟨L, hL, rfl⟩
      rw [← Real.sqrt_sq (norm_nonneg (vecE L)), norm_vecE_sq, ← Real.sqrt_mul hm'.le]
      exact Real.sqrt_le_sqrt (by simpa [frob] using hS L hL))
  set T' := T.image unvecE
  let N' : Fin T'.card → Mat m k := fun i => (T'.equivFin.symm i : Mat m k)
  refine ⟨T'.card, N', fun i => ?_, fun L hL => ?_⟩
  · obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 (T'.equivFin.symm i).2
    obtain ⟨L', hL', rfl⟩ := hTS hc
    simp only [N']; rw [← hce]; exact hL'
  · obtain ⟨c, hc, hd⟩ := hTcov (vecE L) ⟨L, hL, rfl⟩
    obtain ⟨L', hL', rfl⟩ := hTS hc
    have hmem : L' ∈ T' := Finset.mem_image.2 ⟨vecE L', hc, rfl⟩
    refine ⟨T'.equivFin ⟨L', hmem⟩, ?_⟩
    simp only [N', Equiv.symm_apply_apply]
    rw [dist_vecE] at hd
    rw [div_le_iff₀ hsm]
    simpa [frob] using hd

lemma exists_minNet {m : ℕ} (hm : 0 < m) {S : Set (Mat m k)} {C : ℝ} (hS : ∀ L ∈ S, frob L L ≤ m * C)
    {η : ℝ} (hη : 0 < η) : ∃ a, ∃ N : Fin a → Mat m k, MinNet (m : ℝ) S N η := by
  classical
  have hex := exists_isNet hm hS hη
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, N, hN, fun b N' hN' => Nat.find_min' hex ⟨N', hN'⟩⟩

lemma psd_absSum_sub (Q : KM k) (hQ : Qᵀ = Q) : ((∑ i, ∑ j, |Q i j|) • (1 : KM k) - Q).PosSemidef := by
  set c := ∑ i, ∑ j, |Q i j|
  refine psd_of_quad (fun i j => ?_) fun v => ?_
  · have := congr_fun (congr_fun hQ i) j
    simp only [transpose_apply] at this
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, this, eq_comm (a := i)]
  · have hv : ∀ i, v i ^ 2 ≤ ∑ l, v l ^ 2 := fun i =>
      Finset.single_le_sum (f := fun l => v l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hq : ∀ i j, v i * Q i j * v j ≤ |Q i j| * ∑ l, v l ^ 2 := fun i j => by
      have h1 : v i * Q i j * v j ≤ |Q i j| * |v i * v j| := by
        rw [show v i * Q i j * v j = Q i j * (v i * v j) by ring]
        exact (le_abs_self _).trans (by rw [abs_mul])
      have h2 : |v i * v j| ≤ ∑ l, v l ^ 2 := by
        rw [abs_mul]
        nlinarith [hv i, hv j, abs_nonneg (v i), abs_nonneg (v j), sq_abs (v i), sq_abs (v j),
          sq_nonneg (|v i| - |v j|)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have e : ∑ i, ∑ j, v i * ((c • (1 : KM k) - Q) i j) * v j = c * ∑ l, v l ^ 2 - ∑ i, ∑ j, v i * Q i j * v j := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_sub, sub_mul,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, sub_nonneg]
    calc ∑ i, ∑ j, v i * Q i j * v j ≤ ∑ i, ∑ j, |Q i j| * ∑ l, v l ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hq i j
      _ = c * ∑ l, v l ^ 2 := by simp only [c, Finset.sum_mul]

lemma pathLam_const {Q : KM k} (hQ : Q.PosSemidef) : PathLam fun _ : ℝ => Q where
  meas := measurable_const
  bdd := ⟨∑ i, ∑ j, |Q i j|, fun _ a b => abs_entry_le_sum Q a b⟩
  symm := fun _ => hQ.isHermitian.eq
  psd := fun t ht => by
    have e : (Matrix.of fun a b => ∫ _ in t..1, Q a b) = (1 - t) • Q := by
      ext a b; simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [e]; exact hQ.smul (sub_nonneg.2 ht.2)

lemma Apath_const (Q : KM k) (t : ℝ) : Apath (fun _ : ℝ => Q) t = (1 - t) • Q := by
  ext a b; simp [Apath, intervalIntegral.integral_const, smul_eq_mul]

/-- `Q − sym(G₁ᵀG₂)/c ⪰ 0` when `GᵢᵀGᵢ ⪯ cQ`. -/
lemma psd_sub_symPart_cg {m : ℕ} {c : ℝ} (hc : 0 < c) {Q : KM k} {G1 G2 : Mat m k}
    (h1 : (c • Q - G1ᵀ * G1).PosSemidef) (h2 : (c • Q - G2ᵀ * G2).PosSemidef) :
    (Q - symPart (cg c G1 G2)).PosSemidef := by
  have e : Q - symPart (cg c G1 G2) = (1 / (2 * c)) • ((G1 - G2)ᵀ * (G1 - G2)) +
      (1 / (2 * c)) • ((c • Q - G1ᵀ * G1) + (c • Q - G2ᵀ * G2)) := by
    simp only [symPart, cg, transpose_smul, transpose_mul, transpose_transpose, transpose_sub, Matrix.sub_mul,
      Matrix.mul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [e]
  have hG : ((G1 - G2)ᵀ * (G1 - G2)).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (G1 - G2)
  exact (hG.smul (by positivity)).add ((h1.add h2).smul (by positivity))

lemma psd_gradM_PhiB {n a : ℕ} (ha : 0 < a) {NL : Fin a → Mat n k} {QL : KM k} (hNL : ∀ i, OnShell (n : ℝ) QL (NL i))
    (f : Mat n k → Mat p k → ℝ) {β : ℝ} (hβ : 0 < β) (R : Mat p k) (Y : Mat n k) :
    ((n : ℝ) • QL - (gradM (PhiB NL f β R) Y)ᵀ * gradM (PhiB NL f β R) Y).PosSemidef := by
  rw [gradM_PhiB ha NL f hβ R Y]
  have J := gram_jensen NL (wB NL f β R Y) (wB_nonneg NL f β R Y) (wB_sum ha NL f β R Y)
  have e : ∑ i, wB NL f β R Y i • ((NL i)ᵀ * NL i) = (n : ℝ) • QL := by
    simp_rw [show ∀ i, (NL i)ᵀ * NL i = (n : ℝ) • QL from hNL]
    rw [← Finset.sum_smul, wB_sum ha, one_smul]
  rwa [e] at J

/-- The kernel of `eq:sympath_nosync` with `Λ ≡ Q_L` is non-negative. -/
lemma pairB_gordon_nonneg {a b : ℕ} (hn : 0 < n) (hp : 0 < p) (ha : 0 < a) {NL : Fin a → Mat n k}
    {NR : Fin b → Mat p k} {QL QR : KM k} (hNL : ∀ i, OnShell (n : ℝ) QL (NL i))
    (hNR : ∀ j, OnShell (p : ℝ) QR (NR j)) (f : Mat n k → Mat p k → ℝ) {β : ℝ} (hβ : 0 < β) (lam : ℝ)
    (s : State k) :
    0 ≤ pairB (r := r) (mkL n p k) (unifNet NR) ((Sys.mk lam (unifNet NR) (PhiB NL f β)).H s) fun _ x y =>
      frob (symPart ((Sys.mk lam (unifNet NR) (PhiB NL f β)).ovLL s x y) - QL) (symPart (ovRR x y) - QR) := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  set S : Sys n p k := Sys.mk lam (unifNet NR) (PhiB NL f β)
  refine mul_nonneg (dl_pos r).le (Finset.sum_nonneg fun l _ => ?_)
  have hT : ∀ᵐ R ∂unifNet NR, R ∈ Set.range NR := by
    rw [ae_iff]; simpa only [Set.compl_def] using unifNet_compl NR
  set F : Rep n p k r → Rep n p k r → ℝ := fun x y =>
    frob (symPart (S.ovLL s x y) - QL) (symPart (ovRR x y) - QR)
  set F' : Rep n p k r → Rep n p k r → ℝ := fun x y =>
    if x.2 ∈ Set.range NR ∧ y.2 ∈ Set.range NR then F x y else 0
  rw [lev_congr (P := mkL n p k) (H' := S.H s) (Eventually.of_forall fun _ _ => rfl) hT (F := F) (F' := F')
    (fun x y hx hy => by simp only [F', hx, hy, and_self, if_true]) l]
  refine lev_nonneg_of _ _ l fun x y => ?_
  simp only [F']
  split_ifs with hxy
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hxy
    have hL := psd_sub_symPart_cg hnr (psd_gradM_PhiB ha hNL f hβ x.2 (Yst s x.1 x.2))
      (psd_gradM_PhiB ha hNL f hβ y.2 (Yst s y.1 y.2))
    have hR0 : ∀ R ∈ Set.range NR, ((p : ℝ) • QR - Rᵀ * R).PosSemidef := by
      rintro _ ⟨j, rfl⟩; rw [hNR j, sub_self]; exact PosSemidef.zero
    have hR := psd_sub_symPart_cg hpr (hR0 x.2 ⟨i, hi⟩) (hR0 y.2 ⟨j, hj⟩)
    have e : F x y = frob (QL - symPart (S.ovLL s x y)) (QR - symPart (ovRR x y)) := by
      simp only [F, Static.frob, Matrix.sub_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact frob_psd_nonneg hL hR
  · exact le_rfl

/-- The rate of `cor:gordon_nosync`. -/
lemma gordon_rate {C0 : ℝ} (hC0 : 0 < C0) {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ) {p : ℕ} (hp : 2 ≤ p) :
    C0 * ((p : ℝ) ^ (-(1 / 12) : ℝ) + ϖ ((p : ℝ) ^ (-(1 / 12) : ℝ)) +
        (1 / (p : ℝ) ^ (1 / 12 : ℝ) + 1 / (p : ℝ) ^ (1 / 12 : ℝ)) * log (C0 / (p : ℝ) ^ (-(1 / 12) : ℝ)) +
        (p : ℝ) ^ (1 / 12 : ℝ) * (p : ℝ) ^ (-(1 / 6) : ℝ) +
        (p : ℝ) ^ (1 / 12 : ℝ) * ((((p : ℝ) ^ (1 / 12 : ℝ)) ^ 2 * (p : ℝ) ^ (-(1 / 6) : ℝ) * p) ^ (-(1 / 6) : ℝ) +
          ((p : ℕ) + 1 : ℝ) ^ (-(1 / 6) : ℝ))) ≤
      (C0 * (9 + 4 * |log C0|) + C0 + 1) *
        ((p : ℝ) ^ (-(1 / 12) : ℝ) * log p + ϖ ((C0 * (9 + 4 * |log C0|) + C0 + 1) * (p : ℝ) ^ (-(1 / 12) : ℝ))) := by
  have hpr : (0 : ℝ) < p := by have : (0 : ℕ) < p := by omega
                               exact_mod_cast this
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set y := (p : ℝ) ^ (-(1 / 12) : ℝ) with hy
  set L := log (p : ℝ) with hL
  set K := C0 * (9 + 4 * |log C0|) + C0 + 1 with hK
  have hy0 : 0 < y := by positivity
  have hL2 : 1 / 2 ≤ L := by
    have h1 := Real.log_le_log (by norm_num) hp2
    have h2 := Real.log_two_gt_d9
    linarith
  have e1 : 1 / (p : ℝ) ^ (1 / 12 : ℝ) = y := by
    rw [hy, Real.rpow_neg hpr.le, one_div]
  have e2 : log (C0 / y) = log C0 + L / 12 := by
    rw [Real.log_div hC0.ne' hy0.ne', hy, Real.log_rpow hpr]; ring
  have e3 : (p : ℝ) ^ (1 / 12 : ℝ) * (p : ℝ) ^ (-(1 / 6) : ℝ) = y := by
    rw [← Real.rpow_add hpr, hy]; norm_num
  have e4 : ((p : ℝ) ^ (1 / 12 : ℝ)) ^ 2 * (p : ℝ) ^ (-(1 / 6) : ℝ) * p = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpr.le, ← Real.rpow_add hpr]; norm_num
  have e5 : ((p : ℕ) + 1 : ℝ) ^ (-(1 / 6) : ℝ) ≤ (p : ℝ) ^ (-(1 / 6) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hpr (by linarith) (by norm_num)
  have hp12 : 0 ≤ (p : ℝ) ^ (1 / 12 : ℝ) := by positivity
  have e6 : (p : ℝ) ^ (1 / 12 : ℝ) * ((p : ℝ) ^ (-(1 / 6) : ℝ) + ((p : ℕ) + 1 : ℝ) ^ (-(1 / 6) : ℝ)) ≤ 2 * y := by
    have := mul_le_mul_of_nonneg_left e5 hp12
    rw [mul_add]; linarith
  rw [e1, e2, e3, e4]
  have hϖy : ϖ y ≤ ϖ (K * y) := hϖ.mono (by
    have : 1 ≤ K := by rw [hK]; have := abs_nonneg (log C0); nlinarith
    nlinarith)
  have hϖ0 := hϖ.nonneg y
  have hlog : log C0 ≤ |log C0| := le_abs_self _
  have hyL : y ≤ 2 * (y * L) := by nlinarith
  have hE : y + ϖ y + (y + y) * (log C0 + L / 12) + y +
      (p : ℝ) ^ (1 / 12 : ℝ) * ((p : ℝ) ^ (-(1 / 6) : ℝ) + ((p : ℕ) + 1 : ℝ) ^ (-(1 / 6) : ℝ)) ≤
      (9 + 4 * |log C0|) * (y * L) + ϖ y := by
    have h1 : (y + y) * (log C0 + L / 12) ≤ 2 * y * |log C0| + y * L / 6 := by nlinarith
    have h2 : y * (4 + 2 * |log C0|) ≤ 2 * (y * L) * (4 + 2 * |log C0|) :=
      mul_le_mul_of_nonneg_right hyL (by positivity)
    nlinarith [abs_nonneg (log C0)]
  have hyL0 : 0 ≤ y * L := by nlinarith
  calc C0 * (y + ϖ y + (y + y) * (log C0 + L / 12) + y +
        (p : ℝ) ^ (1 / 12 : ℝ) * ((p : ℝ) ^ (-(1 / 6) : ℝ) + ((p : ℕ) + 1 : ℝ) ^ (-(1 / 6) : ℝ)))
      ≤ C0 * ((9 + 4 * |log C0|) * (y * L) + ϖ y) := mul_le_mul_of_nonneg_left hE hC0.le
    _ ≤ K * (y * L + ϖ (K * y)) := by
      have hKc : C0 * (9 + 4 * |log C0|) ≤ K := by rw [hK]; linarith
      have hKc' : C0 ≤ K := by rw [hK]; have := abs_nonneg (log C0); nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hKc hyL0, mul_le_mul_of_nonneg_right hKc' hϖ0,
        mul_le_mul_of_nonneg_left hϖy (by linarith : (0 : ℝ) ≤ K)]

end GordonHelpers

/-- **`cor:gordon_nosync`** (matrix Gordon inequality with a rate): for every `k` and all `p ≥ 2`,
`(E V₁ − E V₀^{Q_L})/n ≥ −C(p^{−1/12} log p + ϖ(C p^{−1/12}))`, without synchronization. -/
theorem cor_gordon_nosync {k : ℕ} (hk : 1 ≤ k) (ab : ℝ) (QL QR : KM k) : ∃ C > 0, ∀ (n p : ℕ)
    (SL : Set (Mat n k)) (SR : Set (Mat p k)) (ϖ : ℝ → ℝ) (f : Mat n k → Mat p k → ℝ),
    ShellSets n p QL QR SL SR ϖ f → (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab → 2 ≤ p →
    ∀ (Ah Bh : KM k), Ah * Ahᵀ = QL → Bh * Bhᵀ = QR →
      -(C * ((p : ℝ) ^ (-(1 / 12) : ℝ) * log p + ϖ (C * (p : ℝ) ^ (-(1 / 12) : ℝ)))) ≤
        (EV1 SL SR f - EVc Ah Bh SL SR f 0) / n := by
  obtain ⟨C0, hC0, hT⟩ := thm_sympath_nosync ab (∑ i, ∑ j, |QL i j|) QL QR
  refine ⟨C0 * (9 + 4 * |log C0|) + C0 + 1, by positivity, ?_⟩
  intro n p SL SR ϖ f hS hnp hpn hp2 Ah Bh hAh hBh
  have hn := hS.hn
  have hp := hS.hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set η := (p : ℝ) ^ (-(1 / 12) : ℝ) with hηdef
  set x := (p : ℝ) ^ (1 / 12 : ℝ) with hxdef
  set ε := (p : ℝ) ^ (-(1 / 6) : ℝ) with hεdef
  have hx1 : 1 ≤ x := Real.one_le_rpow hp1 (by norm_num)
  have hη : η ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)⟩
  have hε : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)⟩
  obtain ⟨a, NL, hNL⟩ := exists_minNet hn (fun L hL => (frob_of_shell (hS.shL L hL)).le) hη.1
  obtain ⟨b, NR, hNR⟩ := exists_minNet hp (fun R hR => (frob_of_shell (hS.shR R hR)).le) hη.1
  have ha : 0 < a := (hNL.1.2 _ hS.neL.some_mem).choose.pos
  have hNLs : ∀ i, OnShell (n : ℝ) QL (NL i) := fun i => hS.shL _ (hNL.1.1 i)
  have hNRs : ∀ j, OnShell (p : ℝ) QR (NR j) := fun j => hS.shR _ (hNR.1.1 j)
  have hQLs : QLᵀ = QL := hS.hQL.isHermitian.eq
  have hΛ := pathLam_const hS.hQL
  have hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((∑ i, ∑ j, |QL i j|) • (1 : KM k) - (fun _ : ℝ => QL) t).PosSemidef ∧
      ((∑ i, ∑ j, |QL i j|) • (1 : KM k) + (fun _ : ℝ => QL) t).PosSemidef := fun _ _ =>
    ⟨psd_absSum_sub QL hQLs, (PosSemidef.one.smul (by positivity)).add hS.hQL⟩
  have hA : Ah * Ahᵀ = Apath (fun _ : ℝ => QL) 0 := by rw [Apath_const, sub_zero, one_smul]; exact hAh
  have key := hT n p SL SR ϖ f hS hnp hpn (fun _ => QL) hΛ hl Ah Bh hA hBh η hη x hx1 x hx1 ε hε p (by omega)
    a b NL NR hNL hNR
  have hJ := intervalIntegral.integral_nonneg (μ := volume) (a := 0) (b := 1) zero_le_one fun t _ =>
    pairB_gordon_nonneg (r := p) hn hp ha hNLs hNRs f (by linarith : (0 : ℝ) < x) x (trSt p (fun _ => QL) QR ε t)
  have hrate := gordon_rate hC0 hS.modu hp2
  have hJ' := mul_nonneg (by linarith : (0 : ℝ) ≤ x / 2) hJ
  rw [abs_le] at key
  linarith [key.1]

/-! ### Helpers for `cor:kbounds_nosync` -/

section KbHelpers

variable {M S : Type*} [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace S] {P : ℕ → Measure M}

/-- Two replicas of a pair average share the root of the branch. -/
lemma condPair_congr_root (π₀ : Measure S) (H : Branch M r → S → ℝ) {F F' : Branch M r × S → Branch M r × S → ℝ}
    (hF : ∀ x y, x.1 0 = y.1 0 → F x y = F' x y) (l : ℕ) :
    condPair P π₀ H l F = condPair P π₀ H l F' := by
  funext ω
  have h0 : ∀ ω' : Branch M r, spl ω ω' l 0 = ω 0 := fun ω' => spl_le ω ω' (Nat.zero_le l)
  unfold condPair condB
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  simp only
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  refine integral_congr_ae (Eventually.of_forall fun ω'' => ?_)
  simp only
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s' => ?_)
  exact hF _ _ (by simp only [h0])

lemma lev_congr_root (π₀ : Measure S) (H : Branch M r → S → ℝ) {F F' : Branch M r × S → Branch M r × S → ℝ}
    (hF : ∀ x y, x.1 0 = y.1 0 → F x y = F' x y) (l : ℕ) :
    lev P π₀ H l F = lev P π₀ H l F' := by
  rw [lev_eq_tlt, lev_eq_tlt, condPair_congr_root π₀ H hF l]

lemma lev_neg' (π₀ : Measure S) (H : Branch M r → S → ℝ) (F : Branch M r × S → Branch M r × S → ℝ) (l : ℕ) :
    lev P π₀ H l (fun x y => -F x y) = -lev P π₀ H l F := by
  simp only [lev, condPair, condB, integral_neg, mul_neg]

end KbHelpers

lemma msq_smul {t : ℝ} (ht : 0 ≤ t) {Q : KM k} (hQ : Q.PosSemidef) : msq (t • Q) = √t • msq Q := by
  unfold msq
  refine CFC.sqrt_unique ?_ ?_
  · rw [smul_mul_smul_comm, Real.mul_self_sqrt ht, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  · exact smul_nonneg (Real.sqrt_nonneg t) (CFC.sqrt_nonneg Q)

lemma Yst_trSt {Λ : ℝ → KM k} {QR : KM k} (hQR : QR.PosSemidef) {ε t : ℝ} (ht : 0 ≤ t)
    (ω : Branch (Noise n p k → ℝ) r) (R : Mat p k) :
    Yst (trSt r Λ QR ε t) ω R = √(1 - t) • (Xc (ω 0) * R) + √t • (hc (ω 0) * msq QR) := by
  have e : hF (fun _ => t • QR) ω = hc (ω 0) * msq (t • QR) := by
    unfold hF
    rw [Fin.sum_univ_succ]
    have : ∀ i : Fin r, hc (ω i.succ) * msq ((fun _ => t • QR) (i.succ : ℕ) - prevM (fun _ => t • QR) (i.succ : ℕ)) = 0 :=
      fun i => by
        simp only [prevM, Fin.val_succ, Nat.add_one_ne_zero, ite_false, sub_self]
        rw [show msq (0 : KM k) = 0 from CFC.sqrt_zero, Matrix.mul_zero]
    rw [Finset.sum_eq_zero fun i _ => this i, add_zero]
    simp [prevM]
  show √(1 - t) • (Xc (ω 0) * R) + hF (fun _ => t • QR) ω = _
  rw [e, msq_smul ht hQR, Matrix.mul_smul]

/-- The inner solution `σ_R = ∇Φ_{R,β}(√(1−t) XR + √t hQ_R^{1/2})` of an outer net point, for a realisation of the
field. -/
def sigN {a : ℕ} (NL : Fin a → Mat n k) (f : Mat n k → Mat p k → ℝ) (β : ℝ) (QR : KM k) (t : ℝ)
    (ω : Noise n p k → ℝ) (R : Mat p k) : Mat n k :=
  gradM (PhiB NL f β R) (√(1 - t) • (Xc ω * R) + √t • (hc ω * msq QR))

lemma symPart_smul' (c : ℝ) (A : KM k) : symPart (c • A) = c • symPart A := by
  simp only [symPart, transpose_smul, ← smul_add, smul_comm c]

lemma cg_self_shell {m : ℕ} (hm : (m : ℝ) ≠ 0) {Q : KM k} {R : Mat m k} (h : OnShell (m : ℝ) Q R) : cg (m : ℝ) R R = Q := by
  rw [cg, h, smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- Under inner positivity the kernel of `eq:sympath_nosync` is non-positive. -/
lemma pairB_kb_nonpos {a b : ℕ} (hn : 0 < n) (hp : 0 < p) {NL : Fin a → Mat n k} {NR : Fin b → Mat p k}
    {QR : KM k} (hQR : QR.PosSemidef) (hNR : ∀ j, OnShell (p : ℝ) QR (NR j)) {Λ : ℝ → KM k}
    (f : Mat n k → Mat p k → ℝ) (β lam : ℝ) {ε t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ (ω : Noise n p k → ℝ) (i i' : Fin b), i ≠ i' →
      ((n : ℝ)⁻¹ • symPart ((sigN NL f β QR t ω (NR i))ᵀ * sigN NL f β QR t ω (NR i')) - Λ (1 - t)).PosSemidef) :
    pairB (r := r) (mkL n p k) (unifNet NR) ((Sys.mk lam (unifNet NR) (PhiB NL f β)).H (trSt r Λ QR ε t))
      (fun _ x y => frob (symPart ((Sys.mk lam (unifNet NR) (PhiB NL f β)).ovLL (trSt r Λ QR ε t) x y) - Λ (1 - t))
        (symPart (ovRR x y) - QR)) ≤ 0 := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  set S : Sys n p k := Sys.mk lam (unifNet NR) (PhiB NL f β)
  set s := trSt r Λ QR ε t
  refine mul_nonpos_of_nonneg_of_nonpos (dl_pos r).le (Finset.sum_nonpos fun l _ => ?_)
  have hT : ∀ᵐ R ∂unifNet NR, R ∈ Set.range NR := by
    rw [ae_iff]; simpa only [Set.compl_def] using unifNet_compl NR
  set F : Rep n p k r → Rep n p k r → ℝ := fun x y =>
    frob (symPart (S.ovLL s x y) - Λ (1 - t)) (symPart (ovRR x y) - QR)
  set F1 : Rep n p k r → Rep n p k r → ℝ := fun x y =>
    if x.2 ∈ Set.range NR ∧ y.2 ∈ Set.range NR then F x y else 0
  set F2 : Rep n p k r → Rep n p k r → ℝ := fun x y => if x.1 0 = y.1 0 then F1 x y else 0
  show Cascade.lev (mkL n p k) (unifNet NR) (S.H s) l F ≤ 0
  rw [lev_congr (P := mkL n p k) (H' := S.H s) (Eventually.of_forall fun _ _ => rfl) hT (F := F) (F' := F1)
    (fun x y hx hy => by simp only [F1, hx, hy, and_self, if_true]) l,
    lev_congr_root (P := mkL n p k) (unifNet NR) (S.H s) (F := F1) (F' := F2)
      (fun x y h => by simp only [F2, h, if_true]) l]
  have hneg : ∀ x y, 0 ≤ -F2 x y := fun x y => by
    simp only [F2, F1]
    split_ifs with h0 h1
    · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h1
      rw [neg_nonneg]
      by_cases hij : x.2 = y.2
      · have : ovRR x y = QR := by
          show cg (p : ℝ) x.2 y.2 = QR
          rw [← hij, ← hi]; exact cg_self_shell hpr.ne' (hNR i)
        have hQs : QRᵀ = QR := hQR.isHermitian.eq
        simp only [F, this, symPart, hQs]
        rw [show (1 / 2 : ℝ) • (QR + QR) - QR = 0 by module]
        simp [Static.frob]
      · have hii : i ≠ j := fun e => hij (by rw [← hi, ← hj, e])
        have hgx : S.gr s x = sigN NL f β QR t (x.1 0) (NR i) := by
          simp only [Sys.gr, S, sigN, hi]
          exact congrArg _ (Yst_trSt hQR ht x.1 x.2)
        have hgy : S.gr s y = sigN NL f β QR t (x.1 0) (NR j) := by
          simp only [Sys.gr, S, sigN, hj]
          rw [h0]
          exact congrArg _ (Yst_trSt hQR ht y.1 y.2)
        have hL : (symPart (S.ovLL s x y) - Λ (1 - t)).PosSemidef := by
          have := hpos (x.1 0) i j hii
          simp only [Sys.ovLL, cg, hgx, hgy, symPart_smul']
          exact this
        have hR0 : ∀ R ∈ Set.range NR, ((p : ℝ) • QR - Rᵀ * R).PosSemidef := by
          rintro _ ⟨j, rfl⟩; rw [hNR j, sub_self]; exact PosSemidef.zero
        have hR := psd_sub_symPart_cg hpr (hR0 x.2 ⟨i, hi⟩) (hR0 y.2 ⟨j, hj⟩)
        have e : F x y = -frob (symPart (S.ovLL s x y) - Λ (1 - t)) (QR - symPart (ovRR x y)) := by
          simp only [F, Static.frob, Matrix.sub_apply, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [e, neg_nonpos]
        exact frob_psd_nonneg hL hR
    · simp
    · simp
  have := lev_nonneg_of (P := mkL n p k) (unifNet NR) (S.H s) l hneg
  rw [lev_neg'] at this
  linarith

lemma psd_pm_of_bdd {M : KM k} (hM : Mᵀ = M) {B : ℝ} (hB : ∀ a b, |M a b| ≤ B) :
    (((k : ℝ) * k * B) • (1 : KM k) - M).PosSemidef ∧ (((k : ℝ) * k * B) • (1 : KM k) + M).PosSemidef := by
  have hs : ∀ N : KM k, (∀ a b, |N a b| ≤ B) → ∑ i, ∑ j, |N i j| ≤ (k : ℝ) * k * B := fun N hN => by
    calc ∑ i, ∑ j, |N i j| ≤ ∑ _i : Fin k, ∑ _j : Fin k, B := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hN i j
      _ = (k : ℝ) * k * B := by simp; ring
  have key : ∀ N : KM k, Nᵀ = N → (∀ a b, |N a b| ≤ B) → (((k : ℝ) * k * B) • (1 : KM k) - N).PosSemidef :=
    fun N hN hNB => by
      have e : ((k : ℝ) * k * B) • (1 : KM k) - N = ((k : ℝ) * k * B - ∑ i, ∑ j, |N i j|) • (1 : KM k) +
          ((∑ i, ∑ j, |N i j|) • (1 : KM k) - N) := by rw [sub_smul]; abel
      rw [e]
      exact (PosSemidef.one.smul (sub_nonneg.2 (hs N hNB))).add (psd_absSum_sub N hN)
  refine ⟨key M hM hB, ?_⟩
  have := key (-M) (by rw [transpose_neg, hM]) (fun a b => by simpa using hB a b)
  simpa [sub_neg_eq_add] using this

/-- **`cor:kbounds_nosync`** (upper bound under inner positivity), without synchronization. If for all large `n`, all
`β ≥ 1`, `η ∈ (0,1)`, `t ∈ [0,1]`, every realisation of the field and all `R ≠ R'` in a minimal net,
`sym(σ_Rᵀσ_{R'})/n ⪰ Λ(1−t)`, then `limsup (E V₁ − E V₀^{A(0)})/n ≤ 0`. -/
theorem cor_kbounds_nosync_selected {α : ℝ} (hα : 0 < α) {QL QR : KM k} {n p : ℕ → ℕ} (hs : Sizes α n p)
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)} {ϖ : ℝ → ℝ}
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hS : ∀ j, ShellSets (n j) (p j) QL QR (SL j) (SR j) ϖ (f j))
    {Λ : ℝ → KM k} (hΛ : PathLam Λ) {Ah0 Bh : KM k} (hA : Ah0 * Ah0ᵀ = Apath Λ 0) (hB : Bh * Bhᵀ = QR)
    (hpos : ∀ᶠ j in atTop, ∀ β ≥ (1 : ℝ), ∀ η ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (a b : ℕ) (NL : Fin a → Mat (n j) k) (NR : Fin b → Mat (p j) k), MinNet (n j) (SL j) NL η ∧
        MinNet (p j) (SR j) NR η ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (ω : Noise (n j) (p j) k → ℝ) (i i' : Fin b), i ≠ i' →
          ((n j : ℝ)⁻¹ • symPart ((sigN NL (f j) β QR t ω (NR i))ᵀ * sigN NL (f j) β QR t ω (NR i')) -
            Λ (1 - t)).PosSemidef) :
    LimsupLe (fun j => (EV1 (SL j) (SR j) (f j) - EVc Ah0 Bh (SL j) (SR j) (f j) 0) / n j) 0 := by
  obtain ⟨B, hB0, hBb⟩ := hΛ.bdd'
  set lam0 : ℝ := (k : ℝ) * k * B
  have hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, (lam0 • (1 : KM k) - Λ t).PosSemidef ∧ (lam0 • (1 : KM k) + Λ t).PosSemidef :=
    fun t _ => psd_pm_of_bdd (hΛ.symm t) (hBb t)
  set ab : ℝ := 2 * α + 2 / α
  obtain ⟨C0, hC0, hT⟩ := thm_sympath_nosync ab lam0 QL QR
  intro δ hδ
  have hϖ := (hS 0).modu
  -- `η`
  obtain ⟨η0, hη0, hη0b⟩ : ∃ η0 > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η0, ϖ η < δ / (5 * C0) := by
    have h := (hϖ.tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / (5 * C0))))
    obtain ⟨u, hu, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨u, hu, fun η hη => hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]; exact hη.2, hη.1⟩⟩
  set η : ℝ := min (η0 / 2) (min (δ / (5 * C0)) (1 / 2))
  have hηpos : 0 < η := by positivity
  have hηlt : η < η0 := (min_le_left _ _).trans_lt (by linarith)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hηδ : C0 * η ≤ δ / 5 := by
    have : η ≤ δ / (5 * C0) := (min_le_right _ _).trans (min_le_left _ _)
    calc C0 * η ≤ C0 * (δ / (5 * C0)) := mul_le_mul_of_nonneg_left this hC0.le
      _ = δ / 5 := by field_simp
  have hϖδ : C0 * ϖ η ≤ δ / 5 := by
    have := hη0b η ⟨hηpos, hηlt⟩
    calc C0 * ϖ η ≤ C0 * (δ / (5 * C0)) := mul_le_mul_of_nonneg_left this.le hC0.le
      _ = δ / 5 := by field_simp
  -- `λ = β`
  set Lg := |log (C0 / η)|
  set L : ℝ := 10 * C0 * Lg / δ + 1
  have hL1 : 1 ≤ L := by have : 0 ≤ 10 * C0 * Lg / δ := by positivity
                         linarith
  have hL0 : 0 < L := by linarith
  have hlogδ : C0 * ((1 / L + 1 / L) * log (C0 / η)) ≤ δ / 5 := by
    have h1 : (1 / L + 1 / L) * log (C0 / η) ≤ 2 / L * Lg := by
      rw [show 1 / L + 1 / L = 2 / L by ring]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have h2 : C0 * (2 / L * Lg) ≤ δ / 5 := by
      rw [show C0 * (2 / L * Lg) = 2 * C0 * Lg / L by ring, div_le_iff₀ hL0]
      have : δ * L = 10 * C0 * Lg + δ := by simp only [L]; field_simp
      nlinarith [abs_nonneg (log (C0 / η))]
    calc _ ≤ C0 * (2 / L * Lg) := mul_le_mul_of_nonneg_left h1 hC0.le
      _ ≤ δ / 5 := h2
  -- `ε`
  set ε : ℝ := min 1 (δ / (5 * C0 * L))
  have hεpos : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : C0 * (L * ε) ≤ δ / 5 := by
    have : ε ≤ δ / (5 * C0 * L) := min_le_right _ _
    calc C0 * (L * ε) ≤ C0 * (L * (δ / (5 * C0 * L))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hL0.le) hC0.le
      _ = δ / 5 := by field_simp
  -- `r`
  have hrt : Tendsto (fun r : ℕ => ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨r, hrδ, hr1⟩ := (((tendsto_order.1 hrt).2 (δ / (10 * C0 * L)) (by positivity)).and
    (eventually_ge_atTop 1)).exists
  -- large `j`
  have hpt : Tendsto (fun j => (L ^ 2 * ε * (p j : ℝ)) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      (Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hs.tend))
  have hp_ev := (tendsto_order.1 hpt).2 (δ / (10 * C0 * L)) (by positivity)
  have hr_up : ∀ᶠ j in atTop, (n j : ℝ) / p j < 2 * α := (tendsto_order.1 hs.ratio).2 _ (by linarith)
  have hr_lo : ∀ᶠ j in atTop, α / 2 < (n j : ℝ) / p j := (tendsto_order.1 hs.ratio).1 _ (by linarith)
  filter_upwards [hpos, hp_ev, hr_up, hr_lo] with j hposj hpj hup hlo
  have hn := (hS j).hn
  have hp := (hS j).hp
  have hnr : (0 : ℝ) < n j := by exact_mod_cast hn
  have hpr : (0 : ℝ) < p j := by exact_mod_cast hp
  have hnp : (n j : ℝ) / p j ≤ ab := by
    have : 0 ≤ 2 / α := by positivity
    simp only [ab]; linarith
  have hpn : (p j : ℝ) / n j ≤ ab := by
    have h1 : (p j : ℝ) / n j = ((n j : ℝ) / p j)⁻¹ := by rw [inv_div]
    have h2 : ((n j : ℝ) / p j)⁻¹ ≤ (α / 2)⁻¹ := inv_anti₀ (by positivity) hlo.le
    have h3 : (α / 2)⁻¹ = 2 / α := by rw [inv_div]
    have : 0 ≤ 2 * α := by positivity
    simp only [ab]; linarith
  obtain ⟨a,b,NL,NR,hNL,hNR,hchosen⟩ := hposj L hL1 η ⟨hηpos,hη1⟩
  have hNRs : ∀ i, OnShell (p j : ℝ) QR (NR i) := fun i => (hS j).shR _ (hNR.1.1 i)
  have key := hT (n j) (p j) (SL j) (SR j) ϖ (f j) (hS j) hnp hpn Λ hΛ hl Ah0 Bh hA hB η ⟨hηpos, hη1.le⟩ L hL1 L hL1
    ε ⟨hεpos, hε1⟩ r hr1 a b NL NR hNL hNR
  have hJ : (∫ t in (0 : ℝ)..1, pairB (r := r) (mkL (n j) (p j) k) (unifNet NR)
      ((Sys.mk L (unifNet NR) (PhiB NL (f j) L)).H (trSt r Λ QR ε t)) fun _ x y =>
        frob (symPart ((Sys.mk L (unifNet NR) (PhiB NL (f j) L)).ovLL (trSt r Λ QR ε t) x y) - Λ (1 - t))
          (symPart (ovRR x y) - QR)) ≤ 0 := by
    have h := intervalIntegral.integral_nonneg (μ := volume) (a := 0) (b := 1) zero_le_one fun t ht =>
      neg_nonneg.2 (pairB_kb_nonpos (r := r) hn hp (hS j).hQR hNRs (f j) L L (ε := ε) ht.1
        (hchosen t ht))
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hJ' : L / 2 * (∫ t in (0 : ℝ)..1, pairB (r := r) (mkL (n j) (p j) k) (unifNet NR)
      ((Sys.mk L (unifNet NR) (PhiB NL (f j) L)).H (trSt r Λ QR ε t)) fun _ x y =>
        frob (symPart ((Sys.mk L (unifNet NR) (PhiB NL (f j) L)).ovLL (trSt r Λ QR ε t) x y) - Λ (1 - t))
          (symPart (ovRR x y) - QR)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hJ
  rw [abs_le] at key
  have hpδ : C0 * (L * (L ^ 2 * ε * (p j : ℝ)) ^ (-(1 / 6) : ℝ)) ≤ δ / 10 := by
    calc C0 * (L * (L ^ 2 * ε * (p j : ℝ)) ^ (-(1 / 6) : ℝ)) ≤ C0 * (L * (δ / (10 * C0 * L))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpj.le hL0.le) hC0.le
      _ = δ / 10 := by field_simp
  have hrδ' : C0 * (L * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ)) ≤ δ / 10 := by
    calc C0 * (L * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ)) ≤ C0 * (L * (δ / (10 * C0 * L))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrδ.le hL0.le) hC0.le
      _ = δ / 10 := by field_simp
  have e : C0 * (η + ϖ η + (1 / L + 1 / L) * log (C0 / η) + L * ε +
      L * ((L ^ 2 * ε * (p j : ℝ)) ^ (-(1 / 6) : ℝ) + ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ))) =
      C0 * η + C0 * ϖ η + C0 * ((1 / L + 1 / L) * log (C0 / η)) + C0 * (L * ε) +
        C0 * (L * (L ^ 2 * ε * (p j : ℝ)) ^ (-(1 / 6) : ℝ)) + C0 * (L * ((r : ℝ) + 1) ^ (-(1 / 6) : ℝ)) := by ring
  rw [e] at key
  show _ ≤ 0 + δ
  linarith [key.2]

/-- The version with positivity for every choice of minimal nets. -/
theorem cor_kbounds_nosync {α : ℝ} (hα : 0 < α) {QL QR : KM k} {n p : ℕ → ℕ} (hs : Sizes α n p)
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)} {ϖ : ℝ → ℝ}
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hS : ∀ j, ShellSets (n j) (p j) QL QR (SL j) (SR j) ϖ (f j))
    {Λ : ℝ → KM k} (hΛ : PathLam Λ) {Ah0 Bh : KM k} (hA : Ah0 * Ah0ᵀ = Apath Λ 0) (hB : Bh * Bhᵀ = QR)
    (hpos : ∀ᶠ j in atTop, ∀ β ≥ (1 : ℝ), ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ (a b : ℕ) (NL : Fin a → Mat (n j) k) (NR : Fin b → Mat (p j) k), MinNet (n j) (SL j) NL η →
        MinNet (p j) (SR j) NR η → ∀ (ω : Noise (n j) (p j) k → ℝ) (i i' : Fin b), i ≠ i' →
          ((n j : ℝ)⁻¹ • symPart ((sigN NL (f j) β QR t ω (NR i))ᵀ * sigN NL (f j) β QR t ω (NR i')) -
            Λ (1 - t)).PosSemidef) :
    LimsupLe (fun j => (EV1 (SL j) (SR j) (f j) - EVc Ah0 Bh (SL j) (SR j) (f j) 0) / n j) 0 := by
  apply cor_kbounds_nosync_selected hα hs hS hΛ hA hB
  filter_upwards [hpos] with j hj
  intro β hβ η hη
  have hn := (hS j).hn
  have hp := (hS j).hp
  have hηpos := hη.1
  obtain ⟨a, NL, hNL⟩ := exists_minNet hn (fun L hL => (frob_of_shell ((hS j).shL L hL)).le) hηpos
  obtain ⟨b, NR, hNR⟩ := exists_minNet hp (fun R hR => (frob_of_shell ((hS j).shR R hR)).le) hηpos
  exact ⟨a,b,NL,NR,hNL,hNR,fun t ht => hj β hβ η hη t ht a b NL NR hNL hNR⟩

/-- **`cor:kbounds_nosync`**, last claim: `Λ ≡ 0` is allowed if `sym(LᵀL')/n ⪰ 0` for all `L, L'` in the convex hull of
`I_L`. -/
theorem cor_kbounds_nosync_hull {α : ℝ} (hα : 0 < α) {QL QR : KM k} {n p : ℕ → ℕ} (hs : Sizes α n p)
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)} {ϖ : ℝ → ℝ}
    {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} (hS : ∀ j, ShellSets (n j) (p j) QL QR (SL j) (SR j) ϖ (f j))
    {Bh : KM k} (hB : Bh * Bhᵀ = QR)
    (hpos : ∀ j, ∀ L ∈ convexHull ℝ (SL j), ∀ L' ∈ convexHull ℝ (SL j), (symPart (Lᵀ * L')).PosSemidef) :
    LimsupLe (fun j => (EV1 (SL j) (SR j) (f j) - EVc 0 Bh (SL j) (SR j) (f j) 0) / n j) 0 := by
  have hΛ := pathLam_const (PosSemidef.zero : (0 : KM k).PosSemidef)
  have hA : (0 : KM k) * (0 : KM k)ᵀ = Apath (fun _ : ℝ => (0 : KM k)) 0 := by rw [Apath_const]; simp
  refine cor_kbounds_nosync hα hs hS hΛ hA hB (Eventually.of_forall fun j β hβ η hη t ht a b NL NR hNL hNR ω i i' _ => ?_)
  have ha : 0 < a := (hNL.1.2 _ (hS j).neL.some_mem).choose.pos
  have hmem : ∀ R Y, gradM (PhiB NL (f j) β R) Y ∈ convexHull ℝ (SL j) := fun R Y => by
    rw [gradM_PhiB ha NL (f j) (by linarith) R Y]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => wB_nonneg NL (f j) β R Y i) (wB_sum ha NL (f j) β R Y)
      (fun i _ => subset_convexHull ℝ _ (hNL.1.1 i))
  have h := hpos j _ (hmem (NR i) (√(1 - t) • (Xc ω * NR i) + √t • (hc ω * msq QR))) _
    (hmem (NR i') (√(1 - t) • (Xc ω * NR i') + √t • (hc ω * msq QR)))
  rw [sub_zero]
  exact h.smul (inv_nonneg.2 (Nat.cast_nonneg _))

end GaussianComparison.Cascade
