import GaussianComparison.Limit.HierCodeFin
import GaussianComparison.Limit.RemClassQ

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

variable {n p : ℕ}

/-! ### A net in place of the inner sphere -/

/-- The inner value of a finite set. -/
def netV {a : ℕ} (NL : Fin a → Mat n 1) (H : Mat n 1) : ℝ := ⨆ i, frob H (NL i)

lemma measurable_netV {a : ℕ} (NL : Fin a → Mat n 1) : Measurable (netV NL) := by
  unfold netV
  refine Measurable.iSup fun i => ?_
  simp only [frob, Fin.sum_univ_one]
  exact Finset.measurable_sum _ fun k _ => (measurable_mat_entry k 0).mul_const _

lemma innerVal_net {a : ℕ} [NeZero a] (NL : Fin a → Mat n 1) : InnerVal (Set.range NL) (netV NL) := by
  intro H s0
  rw [← Set.range_comp]
  change (⨆ i, (s0 + frob H (NL i) + 0)) = _
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · have := le_ciSup (Set.finite_range fun i => frob H (NL i)).bddAbove i
    simp only [netV]; linarith
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => frob H (NL i))
    refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range fun i => s0 + frob H (NL i) + 0).bddAbove i)
    simp only [netV]; rw [← hi]; ring

lemma netV_bounds {a : ℕ} [NeZero a] {NL : Fin a → Mat n 1} {δ : ℝ} (hn : 0 < n) (hN : IsNet n (shell n one1) NL δ)
    (H : Mat n 1) : (1 - δ) * √(n * sqn H) ≤ netV NL H ∧ netV NL H ≤ √(n * sqn H) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcs : ∀ A B : Mat n 1, frob A B ≤ √(sqn A) * √(sqn B) := fun A B => by
    rw [← Real.sqrt_mul (show 0 ≤ sqn A from frob_self_nonneg A)]
    refine Real.le_sqrt_of_sq_le ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A k 0) fun k => B k 0
    simp only [sqn_eq, frob, Fin.sum_univ_one]; exact this
  have hs : ∀ i, sqn (NL i) = n := fun i => (mem_shell_one1_iff _).1 (hN.1 i)
  constructor
  · rcases (frob_self_nonneg H).eq_or_lt with h0 | h0
    · have h1 : sqn H = 0 := h0.symm
      have h2 : ∀ L, frob H L = 0 := fun L => by
        have h3 : ∀ k, H k 0 = 0 := fun k => by
          rw [sqn_eq] at h1
          exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 k (Finset.mem_univ _))
        simp [frob, h3]
      simp [netV, h1, h2]
    · have hs0 : 0 < √(sqn H) := Real.sqrt_pos.2 h0
      have hs2 : √(sqn H) ^ 2 = sqn H := Real.sq_sqrt h0.le
      have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
      set L : Mat n 1 := (√n / √(sqn H)) • H with hL
      have hLs : L ∈ shell n one1 (m := n) := by
        rw [mem_shell_one1_iff]
        simp only [sqn_eq, hL, Matrix.smul_apply, smul_eq_mul, mul_pow]
        rw [← Finset.mul_sum, ← sqn_eq, div_pow, hs2, hsn2]
        exact div_mul_cancel₀ _ h0.ne'
      obtain ⟨i, hi⟩ := hN.2 L hLs
      rw [div_le_iff₀ (Real.sqrt_pos.2 hn0)] at hi
      have h1 : frob H (L - NL i) ≤ √(sqn H) * (δ * √n) := (hcs _ _).trans (mul_le_mul_of_nonneg_left hi hs0.le)
      have h2 : frob H L = √n * √(sqn H) := by
        have : frob H L = (√n / √(sqn H)) * sqn H := by
          simp only [hL, frob, sqn, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [this, div_mul_eq_mul_div, div_eq_iff hs0.ne']; linear_combination (-√n) * hs2
      have h3 : frob H (L - NL i) = frob H L - frob H (NL i) := by
        simp only [frob, Fin.sum_univ_one, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have h4 := le_ciSup (Set.finite_range fun i => frob H (NL i)).bddAbove i
      rw [Real.sqrt_mul hn0.le]
      simp only [netV] at h4 ⊢
      nlinarith
  · refine ciSup_le fun i => ?_
    rw [Real.sqrt_mul hn0.le, mul_comm, ← hs i, hs i]
    have := hcs H (NL i); rwa [hs i] at this

lemma measurable_ZinG {ψ : Mat n 1 → ℝ} (hψ : Measurable ψ) (κ B0 : ℝ) : Measurable (ZinG ψ κ B0) := by
  have h1 : Measurable fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
      (Matrix.of fun k _ => √B0 * x.1 k + √(1 - B0) * x.2 k : Mat n 1) :=
    measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun _ => by simp only [Matrix.of_apply]; fun_prop
  exact (((hψ.comp h1).const_mul (-κ)).exp.stronglyMeasurable.integral_prod_right' (ν := gaussPi n)).measurable

/-- `log Zin ≤ log Zin^δ ≤ (1−δ) log Zin`. -/
lemma logZinG_bounds {ψ : Mat n 1 → ℝ} (hn : 0 < n) (hψ : Measurable ψ) {κ B0 δ : ℝ} (hκ : 0 < κ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hb : ∀ H, (1 - δ) * √(n * sqn H) ≤ ψ H ∧ ψ H ≤ √(n * sqn H)) (h0 : Fin n → ℝ) :
    0 < ZinG ψ κ B0 h0 ∧ log (Zin κ B0 h0) ≤ log (ZinG ψ κ B0 h0) ∧
      log (ZinG ψ κ B0 h0) ≤ (1 - δ) * log (Zin κ B0 h0) := by
  set Y : (Fin n → ℝ) → ℝ := fun z => √n * √(hsq B0 h0 z) with hY
  have hYe : ∀ z, √(n * sqn (Matrix.of fun k _ => √B0 * h0 k + √(1 - B0) * z k : Mat n 1)) = Y z := fun z => by
    simp only [hY, sqn_eq, Matrix.of_apply, hsq, Real.sqrt_mul (Nat.cast_nonneg n)]
  have hY0 : ∀ z, 0 ≤ Y z := fun z => by simp only [hY]; positivity
  have hZi := Zin_integrable (B0 := B0) hκ h0
  have hZ := Zin_pos B0 hκ h0
  have hpt1 : ∀ z, exp (-κ * Y z) ≤ exp (-κ * ψ (Matrix.of fun k _ => √B0 * h0 k + √(1 - B0) * z k)) := fun z => by
    refine exp_le_exp.2 ?_
    have := (hb (Matrix.of fun k _ => √B0 * h0 k + √(1 - B0) * z k)).2
    rw [hYe] at this; nlinarith
  have hGi : Integrable (fun z => exp (-κ * ψ (Matrix.of fun k _ => √B0 * h0 k + √(1 - B0) * z k))) (gaussPi n) := by
    have h1 : Measurable fun z : Fin n → ℝ => (Matrix.of fun k _ => √B0 * h0 k + √(1 - B0) * z k : Mat n 1) :=
      measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun _ => by simp only [Matrix.of_apply]; fun_prop
    refine Integrable.of_bound ((hψ.comp h1).const_mul (-κ)).exp.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    have h2 := (hb (Matrix.of fun k _ => √B0 * h0 k + √(1 - B0) * z k)).1
    rw [hYe] at h2
    have h3 := mul_nonneg (sub_pos.2 hδ.2).le (hY0 z)
    nlinarith
  have hle : Zin κ B0 h0 ≤ ZinG ψ κ B0 h0 := integral_mono hZi hGi hpt1
  refine ⟨hZ.trans_le hle, Real.log_le_log hZ hle, ?_⟩
  set m := log (Zin κ B0 h0) with hm
  have hem : exp m = Zin κ B0 h0 := Real.exp_log hZ
  have hpt2 : ∀ z, exp (-κ * ψ (Matrix.of fun k _ => √B0 * h0 k + √(1 - B0) * z k)) ≤
      exp (-(δ * m)) * ((1 - δ) * exp (-κ * Y z) + δ * exp m) := fun z => by
    have h2 := (hb (Matrix.of fun k _ => √B0 * h0 k + √(1 - B0) * z k)).1
    rw [hYe] at h2
    have h3 := convexOn_exp.2 (Set.mem_univ (-κ * Y z)) (Set.mem_univ m) (sub_pos.2 hδ.2).le hδ.1.le (by ring)
    simp only [smul_eq_mul] at h3
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (exp_pos _).le)
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    nlinarith
  have hint := integral_mono hGi (((hZi.const_mul (1 - δ)).add (integrable_const (δ * exp m))).const_mul (exp (-(δ * m)))) hpt2
  rw [integral_const_mul, integral_add' (hZi.const_mul (1 - δ)) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hint
  have h4 : ZinG ψ κ B0 h0 ≤ exp ((1 - δ) * m) := by
    refine hint.trans (le_of_eq ?_)
    change exp (-(δ * m)) * ((1 - δ) * Zin κ B0 h0 + δ * exp m) = _
    rw [← hem, ← add_mul, sub_add_cancel, one_mul, ← exp_add]; congr 1; ring
  have := Real.log_le_log (hZ.trans_le hle) h4
  rwa [Real.log_exp] at this

/-! ### Measurability in the code -/

lemma measurable_Trec {Ω : Type*} [MeasurableSpace Ω] {r : ℕ} (κ : ℕ → ℝ) {leaf : Ω → HPath n p r → ℝ}
    (h : Measurable (Function.uncurry leaf)) : ∀ m, Measurable (Function.uncurry fun ω => Trec κ (leaf ω) m)
  | 0 => h
  | m + 1 => by
    have ih := measurable_Trec κ h m
    have h1 : Measurable fun x : (Ω × HPath n p r) × (DNoise n p → ℝ) =>
        exp (-κ (r - m) * Trec κ (leaf x.1.1) m (Function.update x.1.2 ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ x.2)) := by
      have h2 : Measurable fun x : (Ω × HPath n p r) × (DNoise n p → ℝ) =>
          (x.1.1, Function.update x.1.2 ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩ x.2) := by
        refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun l => ?_)
        by_cases hl : l = ⟨r - m, Nat.lt_succ_of_le (Nat.sub_le r m)⟩
        · subst hl; simp only [Function.update_self]; exact measurable_snd
        · simp only [Function.update_of_ne hl]
          exact (measurable_pi_apply l).comp (measurable_snd.comp measurable_fst)
      exact ((ih.comp h2).const_mul _).exp
    exact ((h1.stronglyMeasurable.integral_prod_right' (ν := dGauss n p)).measurable.log).const_mul _

lemma measurable_Fnest {Ω IL IR : Type*} [MeasurableSpace Ω] [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
    [Nonempty IL] [Nonempty IR] (β m : ℝ)
    {H : Ω → IL × IR → ℝ} (h : ∀ x, Measurable fun ω => H ω x) : Measurable fun ω => Fnest β m (H ω) := by
  unfold Fnest lo lz
  refine Measurable.const_mul (Measurable.log (Finset.measurable_sum _ fun R _ => ?_)) _
  refine (Measurable.const_mul (Measurable.log (Finset.measurable_sum _ fun L _ => ?_)) _).exp
  exact ((h (L, R)).const_mul β).exp

lemma measurable_GT {a M : ℕ} [NeZero a] [NeZero M] {r : ℕ} (NL : Fin a → Mat n 1) (A B : ℕ → ℝ) (β m : ℝ) (κ : ℕ → ℝ) (θ : ℝ) :
    Measurable fun c : Fin M → Mat p 1 => GT (r := r) NL c (fun _ _ => 0) A B β m κ θ := by
  have hent : ∀ (i : Fin M) (j : Fin p) (q : Fin 1), Measurable fun x : ((Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ) × HPath n p r =>
      x.1.1 i j q := fun i j q => (measurable_mat_entry j q).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have hX : ∀ (i : Fin n) (j : Fin p), Measurable fun x : ((Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ) × HPath n p r =>
      x.1.2 i j := fun i j => (measurable_mat_entry i j).comp (measurable_snd.comp measurable_fst)
  have hξ : ∀ l e, Measurable fun x : ((Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ) × HPath n p r => x.2 l e := fun l e =>
    (measurable_pi_apply e).comp ((measurable_pi_apply l).comp measurable_snd)
  have hleaf : Measurable (Function.uncurry fun (y : (Fin M → Mat p 1) × Matrix (Fin n) (Fin p) ℝ) =>
      leafT (r := r) NL y.1 (fun _ _ => 0) A B β m θ y.2) := by
    refine measurable_Fnest β m fun x => ?_
    simp only [Pi.add_apply, baseT, uX, Lin, phiT, frob, Matrix.mul_apply]
    refine ((Measurable.const_mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun q _ =>
      (Finset.measurable_sum _ fun j _ => (hX i j).mul (hent _ j q)).const_mul _) _).add_const _).add ?_
    refine Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun e _ => Measurable.mul ?_ (hξ l e)
    refine measurable_const.add (Measurable.const_mul ?_ _)
    rcases e with q | q | u
    · exact (hent _ _ _).const_mul _
    · exact measurable_const
    · exact measurable_const
  have h1 := (measurable_Trec κ hleaf r).stronglyMeasurable.integral_prod_right' (ν := pathGauss n p r)
  exact (h1.integral_prod_right' (ν := Xlaw n p)).measurable

/-! ### The remainder at finite size -/

lemma casc_two {A0 τ2 B0 κ : ℝ} (hA0 : 0 ≤ A0) (hτ : 0 < τ2) (hB : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) :
    CascParams 1 (two A0 (A0 + τ2)) (two B0 1) (two 0 κ) where
  hr := le_rfl
  A0 := by simpa [two] using hA0
  Amono := fun l hl => by
    have : l = 0 := by omega
    subst this; simp [two, hτ.le]
  B0 := by simpa [two] using hB.1
  Bmono := fun l hl => by
    have : l = 0 := by omega
    subst this; simpa [two] using hB.2
  Br := by simp [two]
  κ1 := by simpa [two] using hκ
  κmono := fun l h1 h2 => by omega

/-- The integral term of `thm:hierid` for a net and a code (`r = 1`). -/
def Rcode {a M : ℕ} [NeZero a] [NeZero M] (NL : Fin a → Mat n 1) (A0 τ2 B0 κ β lam : ℝ) (c : Fin M → Mat p 1) : ℝ :=
  lam * n / 2 * (∫ t in (0 : ℝ)..1, hierPair (r := 1) NL c (fun _ _ => 0) (two 0 κ) β lam
    (linProf (two A0 (A0 + τ2)) (two B0 1)) t (hierBracket NL c (two A0 (A0 + τ2)) (two B0 1)))

lemma net_onShell {a : ℕ} {NL : Fin a → Mat n 1} {δ : ℝ} (hN : IsNet n (shell n one1) NL δ) (i : Fin a) :
    OnShell (n : ℝ) (sc 1) (NL i) := by
  have := hN.1 i
  simpa [shell, sc] using this

lemma setting_net {a M : ℕ} {NL : Fin a → Mat n 1} {δ : ℝ} (hn : 0 < n) (hp : 0 < p) (hN : IsNet n (shell n one1) NL δ)
    {c : Fin M → Mat p 1} (hc : ∀ i, sqn (c i) = p) : HierSetting NL c 1 where
  hn := hn
  hp := hp
  hqL := one_pos
  hL := net_onShell hN
  hR := fun i => by
    have := (mem_shell_one1_iff _).2 (hc i)
    simpa [shell, sc] using this

lemma aesm_Rcode {a M : ℕ} [NeZero a] [NeZero M] {NL : Fin a → Mat n 1} {δ : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hN : IsNet n (shell n one1) NL δ) {A0 τ2 B0 κ β lam : ℝ} (hA0 : 0 ≤ A0) (hτ : 0 < τ2)
    (hB : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) (hβ : 0 < β) (hlam : 0 < lam) :
    AEStronglyMeasurable (Rcode (p := p) (M := M) NL A0 τ2 B0 κ β lam) (codeMeas p M) := by
  have hP := casc_two hA0 hτ hB hκ
  obtain ⟨hA, hB', hAB⟩ := hP.incr
  refine ((measurable_GT (r := 1) (M := M) NL (two A0 (A0 + τ2)) (two B0 1) β (lam / β) (two 0 κ) (π / 2)).sub
    (measurable_GT (r := 1) NL (two A0 (A0 + τ2)) (two B0 1) β (lam / β) (two 0 κ) 0)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_code_shell hp] with c hc
  have hS := setting_net hn hp hN hc
  exact GT_diff (Lf := NL) (Rf := c) (f := fun _ _ => 0) hn hp hβ.ne' hP.kappa_pos hlam.ne' hA hB' hAB
    (fun x y hxy => by
      have hp' : (p : ℝ) ≠ 0 := by positivity
      simp only [hierBracket, ← hxy, frob_self_shell (hS.hR x.2), hP.Br, div_self hp', sub_self, mul_zero])

/-- `E V₁` on the net against `E V₁` on the sphere, for a fixed code. -/
lemma EV1h_net {γ : ℝ} {n p : ℕ → ℕ} (j : ℕ) {a : ℕ} [NeZero a] {NL : Fin a → Mat (n j) 1} {δ : ℝ} (hn : 0 < n j) (hp : 0 < p j)
    (hN : IsNet (n j) (shell (n j) one1) NL δ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) [NeZero (Mcode γ (p j))]
    {c : Fin (Mcode γ (p j)) → Mat (p j) 1} (hc : ∀ i, sqn (c i) = p j) :
    (1 - δ) * ∫ ω, PureCode.v1 γ n p j (ω, c) ∂gam (n j) (p j) 1 ≤ EV1h NL c (fun _ _ => 0) ∧
      EV1h NL c (fun _ _ => 0) ≤ ∫ ω, PureCode.v1 γ n p j (ω, c) ∂gam (n j) (p j) 1 := by
  obtain ⟨hm, hi, hle⟩ := PureCode.slice_v1 j hn hp (γ := γ) (c := c) fun i => (mem_shell_one1_iff _).2 (hc i)
  set V : Matrix (Fin (n j)) (Fin (p j)) ℝ → ℝ := fun X => ⨅ i, netV NL (X * c i) with hV
  have hVm : Measurable V := by
    refine Measurable.iInf fun i => (measurable_netV NL).comp ?_
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (measurable_mat_entry a k).mul_const _
  have hXc : Measurable (Xc (n := n j) (p := p j) (k := 1)) := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [Xc, Matrix.smul_apply, Xof, Matrix.of_apply, smul_eq_mul]; fun_prop
  have hEV : EV1h NL c (fun _ _ => 0) = ∫ ω, V (Xc ω) ∂gam (n j) (p j) 1 := by
    rw [← integral_map (φ := Xc) hXc.aemeasurable hVm.aestronglyMeasurable, map_Xc_gam, EV1h]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [Vmm_eq_iInf, hV, netV, add_zero, frob_comm]
  have hb : ∀ ω, (1 - δ) * PureCode.v1 γ n p j (ω, c) ≤ V (Xc ω) ∧ V (Xc ω) ≤ PureCode.v1 γ n p j (ω, c) := fun ω => by
    rw [PureCode.v1_eq j hn]
    constructor
    · refine le_ciInf fun i => ?_
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_pos.2 hδ.2).le) (netV_bounds hn hN _).1
      exact ciInf_le (Set.finite_range _).bddBelow i
    · refine le_ciInf fun i => ?_
      exact (ciInf_le (Set.finite_range fun i => netV NL (Xc ω * c i)).bddBelow i).trans (netV_bounds hn hN _).2
  have hVi : Integrable (fun ω => V (Xc ω)) (gam (n j) (p j) 1) := by
    refine hi.mono' (hVm.comp hXc).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h0 := mul_nonneg (sub_pos.2 hδ.2).le (PureCode.v1_nonneg j hn (ω, c))
    rw [Real.norm_eq_abs, abs_of_nonneg (h0.trans (hb ω).1)]; exact (hb ω).2
  rw [hEV, ← integral_const_mul]
  exact ⟨integral_mono (hi.const_mul _) hVi fun ω => (hb ω).1, integral_mono hVi hi fun ω => (hb ω).2⟩

lemma measurable_shellVal : Measurable fun H : Mat n 1 => √(n * sqn H) := by
  simp only [sqn_eq]
  exact ((Finset.measurable_sum _ fun k _ => (measurable_mat_entry k 0).pow_const 2).const_mul _).sqrt

/-- The averaged inner term on the net against the sphere. -/
lemma inner_net {a : ℕ} [NeZero a] {NL : Fin a → Mat n 1} {δ κ B0 : ℝ} (hn : 0 < n) (hN : IsNet n (shell n one1) NL δ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hκ : 0 < κ) (hi2 : Integrable (fun h : Fin n → ℝ => log (Zin κ B0 h)) (gaussPi n)) :
    Integrable (fun h : Fin n → ℝ => log (ZinG (netV NL) κ B0 h)) (gaussPi n) ∧
      ∫ h, log (Zin κ B0 h) ∂gaussPi n ≤ ∫ h, log (ZinG (netV NL) κ B0 h) ∂gaussPi n ∧
      ∫ h, log (ZinG (netV NL) κ B0 h) ∂gaussPi n ≤ (1 - δ) * ∫ h, log (Zin κ B0 h) ∂gaussPi n := by
  have hψ := measurable_netV NL
  have hG := fun h0 => logZinG_bounds (B0 := B0) hn hψ hκ hδ (netV_bounds hn hN) h0
  have hneg : ∀ h0 : Fin n → ℝ, log (Zin κ B0 h0) ≤ 0 := fun h0 => by
    have h1 := (hG h0).2.1; have h2 := (hG h0).2.2; nlinarith [hδ.1]
  have hGi : Integrable (fun h : Fin n → ℝ => log (ZinG (netV NL) κ B0 h)) (gaussPi n) := by
    refine hi2.abs.mono' (measurable_ZinG hψ κ B0).log.aestronglyMeasurable (ae_of_all _ fun h0 => ?_)
    have h1 := (hG h0).2.1; have h2 := (hG h0).2.2; have h3 := hneg h0
    have h4 : log (ZinG (netV NL) κ B0 h0) ≤ 0 := h2.trans (mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hδ.2).le h3)
    rw [Real.norm_eq_abs, abs_of_nonpos h4, abs_of_nonpos h3]; linarith
  refine ⟨hGi, integral_mono hi2 hGi fun h0 => (hG h0).2.1, ?_⟩
  rw [← integral_const_mul]; exact integral_mono hGi (hi2.const_mul _) fun h0 => (hG h0).2.2

lemma Psh_shell {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {A0 τ2 B0 κ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ2)
    (hi2 : Integrable (fun h : Fin n → ℝ => log (Zin κ B0 h)) (gaussPi n)) {c : Fin M → Mat p 1} (hc : ∀ i, sqn (c i) = p) :
    Psh (n := n) (p := p) 1 (shell n one1) c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ) =
      -κ⁻¹ * ((∫ g, log (ZtG (κ * √((n : ℝ) / p)) A0 τ2 g c) ∂gaussPi p) + ∫ h, log (Zin κ B0 h) ∂gaussPi n) +
        n / 2 * (κ * (A0 + τ2 - A0 * B0)) := by
  have hZ : ZinG (fun H : Mat n 1 => √(n * sqn H)) κ B0 = Zin κ B0 := funext fun h0 => ZinG_shell hn κ B0 h0
  have h3 := Psh_gen (B0 := B0) (A0 := A0) hp (innerVal_shell hn) measurable_shellVal hκ hτ.le (by rw [hZ]; exact Zin_pos B0 hκ)
    (by rw [hZ]; exact measurable_Zin κ B0) (by rw [hZ]; exact hi2) hc
  rw [hZ] at h3; exact h3

lemma integrable_Psh_shell {M : ℕ} [Nonempty (Fin M)] (hn : 0 < n) (hp : 0 < p) {A0 τ2 B0 κ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ2)
    (hi2 : Integrable (fun h : Fin n → ℝ => log (Zin κ B0 h)) (gaussPi n)) :
    Integrable (fun c : Fin M → Mat p 1 =>
      Psh (n := n) (p := p) 1 (shell n one1) c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ)) (codeMeas p M) := by
  have := isProbabilityMeasure_shellUnif p
  have hk0 : 0 ≤ κ * √((n : ℝ) / p) := by positivity
  have hA := (integrable_logZtG_prod (M := M) (A0 := A0) hp hk0 hτ.le).integral_prod_left
  refine (((hA.add (integrable_const (∫ h, log (Zin κ B0 h) ∂gaussPi n))).const_mul (-κ⁻¹)).add
    (integrable_const ((n : ℝ) / 2 * (κ * (A0 + τ2 - A0 * B0))))).congr ?_
  filter_upwards [ae_code_shell hp] with c hc
  rw [Psh_shell hn hp hκ hτ hi2 hc]; rfl

/-- The remainder for a fixed code. -/
lemma remainder_pt {γ : ℝ} {n p : ℕ → ℕ} (j : ℕ) {a : ℕ} [NeZero a] {NL : Fin a → Mat (n j) 1} {δ : ℝ} (hn : 0 < n j)
    (hp : 0 < p j) (hN : IsNet (n j) (shell (n j) one1) NL δ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) [NeZero (Mcode γ (p j))]
    {A0 τ2 B0 κ β lam : ℝ} (hA0 : 0 ≤ A0) (hτ : 0 < τ2)
    (hB : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) (hβ : 0 < β) (hlam : κ < lam)
    (hi2 : Integrable (fun h : Fin (n j) → ℝ => log (Zin κ B0 h)) (gaussPi (n j)))
    {c : Fin (Mcode γ (p j)) → Mat (p j) 1} (hc : ∀ i, sqn (c i) = p j) :
    |Rcode NL A0 τ2 B0 κ β lam c - ((∫ ω, PureCode.v1 γ n p j (ω, c) ∂gam (n j) (p j) 1) -
      Psh (n := n j) (p := p j) 1 (shell (n j) one1) c (fun _ _ => 0) (two A0 (A0 + τ2)) (two B0 1) (two 0 κ))| ≤
      (2 * (log a / β + log (Mcode γ (p j)) / lam) + δ * (-κ⁻¹ * ∫ h, log (Zin κ B0 h) ∂gaussPi (n j))) +
        δ * ∫ ω, PureCode.v1 γ n p j (ω, c) ∂gam (n j) (p j) 1 := by
  obtain ⟨hGi, hL01, hL10⟩ := inner_net (B0 := B0) hn hN hδ hκ hi2
  have hψ := measurable_netV NL
  obtain ⟨rem, hrem, hid⟩ := thm_hierid (setting_net hn hp hN hc) (fun _ _ => 0) (casc_two hA0 hτ hB hκ) hβ
    (show two 0 κ 1 < lam by simpa [two] using hlam)
  rw [Fintype.card_fin] at hrem
  have h1 := EV1h_net (γ := γ) j hn hp hN hδ hc
  rw [Psh_gen (B0 := B0) (A0 := A0) hp (innerVal_net NL) hψ hκ hτ.le
    (fun h0 => (logZinG_bounds (B0 := B0) hn hψ hκ hδ (netV_bounds hn hN) h0).1) (measurable_ZinG hψ κ B0) hGi hc] at hid
  rw [Psh_shell hn hp hκ hτ hi2 hc]
  have h7 : 0 ≤ ∫ ω, PureCode.v1 γ n p j (ω, c) ∂gam (n j) (p j) 1 := integral_nonneg fun ω => PureCode.v1_nonneg j hn _
  change EV1h NL c (fun _ _ => 0) = _ + Rcode NL A0 τ2 B0 κ β lam c + rem at hid
  revert h7; revert h1; revert hid; revert hrem; revert hL10; revert hL01
  generalize Rcode NL A0 τ2 B0 κ β lam c = R
  generalize EV1h NL c (fun _ _ => 0) = E
  generalize ∫ ω, PureCode.v1 γ n p j (ω, c) ∂gam (n j) (p j) 1 = W
  generalize ∫ h, log (ZinG (netV NL) κ B0 h) ∂gaussPi (n j) = L1
  generalize ∫ h, log (Zin κ B0 h) ∂gaussPi (n j) = L0
  generalize ∫ g, log (ZtG (κ * √((n j : ℝ) / p j)) A0 τ2 g c) ∂gaussPi (p j) = T
  intro hL01 hL10 hrem hid h1 h7
  have h4 : R - (W - (-κ⁻¹ * (T + L0) + (n j : ℝ) / 2 * (κ * (A0 + τ2 - A0 * B0)))) = (E - W) + κ⁻¹ * (L1 - L0) - rem := by
    rw [hid]; ring
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  have h5 : κ⁻¹ * (L1 - L0) ≤ δ * (-κ⁻¹ * L0) := by
    have := mul_le_mul_of_nonneg_left (show L1 - L0 ≤ -(δ * L0) by linarith) hκi.le; linarith
  have h6 : 0 ≤ κ⁻¹ * (L1 - L0) := mul_nonneg hκi.le (by linarith)
  have h8 : 0 ≤ δ * W := mul_nonneg hδ.1.le h7
  have h9 := abs_le.1 hrem
  have h10 := h1.1
  have h11 := h1.2
  rw [h4, abs_le]; constructor <;> linarith

/-- Integrating a pointwise bound. -/
lemma integrate_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {R W S : Ω → ℝ} {K δ : ℝ}
    (hR : AEStronglyMeasurable R μ) (hW : Integrable W μ) (hS : Integrable S μ)
    (h : ∀ᵐ c ∂μ, |R c - (W c - S c)| ≤ K + δ * W c) :
    |∫ c, R c ∂μ - (∫ c, W c ∂μ - ∫ c, S c ∂μ)| ≤ K + δ * ∫ c, W c ∂μ := by
  have hbd : Integrable (fun c => K + δ * W c) μ := (integrable_const _).add (hW.const_mul δ)
  have hWS : Integrable (fun c => W c - S c) μ := hW.sub hS
  have hD : Integrable (fun c => R c - (W c - S c)) μ := hbd.mono' (hR.sub hWS.aestronglyMeasurable) h
  have hRi : Integrable R μ := (hD.add hWS).congr (ae_of_all _ fun c => by simp)
  have h1 := norm_integral_le_of_norm_le (f := fun c => R c - (W c - S c)) hbd h
  rwa [integral_sub hRi hWS, integral_sub hW hS, integral_add (integrable_const _) (hW.const_mul δ), integral_const,
    probReal_univ, one_smul, integral_const_mul, Real.norm_eq_abs] at h1

/-- The remainder at finite size. -/
lemma remainder_bound {γ : ℝ} {n p : ℕ → ℕ} (j : ℕ) {a : ℕ} [NeZero a] {NL : Fin a → Mat (n j) 1} {δ : ℝ} (hn : 0 < n j)
    (hp : 0 < p j) (hN : IsNet (n j) (shell (n j) one1) NL δ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) [NeZero (Mcode γ (p j))]
    {A0 τ2 B0 κ β lam : ℝ} (hA0 : 0 ≤ A0) (hτ : 0 < τ2)
    (hB : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) (hβ : 0 < β) (hlam : κ < lam)
    (hi2 : Integrable (fun h : Fin (n j) → ℝ => log (Zin κ B0 h)) (gaussPi (n j))) :
    |(∫ c, Rcode NL A0 τ2 B0 κ β lam c ∂codeMeas (p j) (Mcode γ (p j))) / n j -
      ((∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j) / n j - PshPure γ (n j) (p j) A0 τ2 B0 κ)| ≤
      δ * ((∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j) / n j) + δ * (-κ⁻¹ * I2 κ B0 (n j)) +
        2 * (log a / β + log (Mcode γ (p j)) / lam) / n j := by
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  have := isProbabilityMeasure_shellUnif (p j)
  have hv := PureCode.integrable_v1 (γ := γ) j hn hp
  have hpt := (ae_code_shell (M := Mcode γ (p j)) hp).mono fun c hc =>
    remainder_pt (γ := γ) (A0 := A0) (β := β) j hn hp hN hδ hA0 hτ hB hκ hβ hlam hi2 hc
  have h1 := integrate_bound (aesm_Rcode (B0 := B0) (β := β) hn hp hN hA0 hτ hB hκ hβ (hκ.trans hlam))
    hv.integral_prod_right (integrable_Psh_shell hn hp hκ hτ hi2) hpt
  have hWe : ∫ c, ∫ ω, PureCode.v1 γ n p j (ω, c) ∂gam (n j) (p j) 1 ∂codeMeas (p j) (Mcode γ (p j)) =
      ∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j := (integral_prod_symm _ hv).symm
  rw [hWe] at h1
  rw [PshPure, I2, integral_div, ← sub_div, ← sub_div, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

end HierCode

open HierCode in
/-- **`cor:hiersign`** (the remainder of the pure code). For the pure random code, `r = 1`, `τ² > 0`,
`δ ∈ (0,1)`, let `𝓡_n` be the integral term of `thm:hierid` with `I_L` replaced by a `δ√n`-net `N_δ ⊆ 𝕊_L`,
`|N_δ| ≤ (3/δ)^n` (averaged over the code). Then
`limsup_n |𝓡_n/n − (√s_q − 𝖯(A₀,τ²,B₀,κ))| ≤ 2 log(3/δ)/β + 2γ/(αλ) + 2δ`. -/
theorem cor_hiersign {α γ A0 τ2 B0 κ β lam δ : ℝ} {n p a : ℕ → ℕ}
    [∀ j, NeZero (a j)] (NL : ∀ j, Fin (a j) → Mat (n j) 1) (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) (hA0 : 0 ≤ A0)
    (hτ : 0 < τ2) (hB0 : B0 ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (hβ : 0 < β) (hlam : κ < lam) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hN : ∀ j, (a j : ℝ) ≤ (3 / δ) ^ n j ∧ IsNet (n j) (shell (n j) one1) (NL j) δ) :
    let 𝓡 := fun j => ∫ code, lam * n j / 2 * (∫ t in (0 : ℝ)..1,
      hierPair (r := 1) (NL j) code
        (fun _ _ => 0) (two 0 κ) β lam (linProf (two A0 (A0 + τ2)) (two B0 1)) t
        (hierBracket (NL j) code (two A0 (A0 + τ2)) (two B0 1))) ∂codeMeas (p j) (Mcode γ (p j))
    LimsupLe (fun j => |𝓡 j / n j - (√(sq α γ) - Pform α γ A0 τ2 B0 κ)|)
      (2 * log (3 / δ) / β + 2 * γ / (α * lam) + 2 * δ) := by
  intro 𝓡 ε hε
  have hα0 : 0 < α := by linarith
  have hlam0 := hκ.trans hlam
  have hnt : Tendsto n atTop atTop := by
    have h1 : Tendsto (fun j => (n j : ℝ) / p j * p j) atTop atTop :=
      hs.ratio.pos_mul_atTop hα0 (tendsto_natCast_atTop_atTop.comp hs.tend)
    refine tendsto_natCast_atTop_iff.1 (h1.congr fun j => ?_)
    have : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hs.pos j).2.ne'
    field_simp
  have hsq := (sq_spec hα hγ).1
  have hsq1 : √(sq α γ) ≤ 1 := Real.sqrt_le_one.2 hsq.2.le
  have hJ1 : Jin B0 κ ≤ 1 := by
    rcases hB0.2.eq_or_lt with h | h
    · rw [h, Jin, ite_eq_left rfl]
    · exact Jin_le_one hB0.1 h hκ
  set e : ℕ → ℝ := fun j => (∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j) / n j with he
  have h1 : Tendsto e atTop (𝓝 √(sq α γ)) := thm_hiersupinf_lim hα hγ hs
  have h2 := lem_hiercode hα hγ hs hA0 hτ hB0 hκ
  have h3 : Tendsto (fun j => log (Mcode γ (p j)) / n j) atTop (𝓝 (γ * α⁻¹)) := by
    refine ((PureCode.log_Mcode_rate hγ hs.tend).mul (hs.ratio.inv₀ hα0.ne')).congr fun j => ?_
    have : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hs.pos j).2.ne'
    have : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hs.pos j).1.ne'
    field_simp
  have hη : 0 < ε / 8 := by positivity
  filter_upwards [(Metric.tendsto_nhds.1 h1) _ hη, (Metric.tendsto_nhds.1 h2) _ hη,
    (Metric.tendsto_nhds.1 (h3.const_mul (2 / lam))) _ hη, hnt.eventually (I2_lim hB0 hκ (show 0 < κ * (ε / 8) by positivity))]
    with j e1 e2 e3 e4
  have hn := (hs.pos j).1
  have hn0 : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  have : NeZero (Mcode γ (p j)) := ⟨(Mcode_pos γ (p j)).ne'⟩
  have hb := remainder_bound (γ := γ) (n := n) (p := p) j (A0 := A0) (τ2 := τ2) (β := β) (lam := lam) hn (hs.pos j).2 (hN j).2 hδ
    hA0 hτ hB0 hκ hβ hlam e4.1
  change |𝓡 j / n j - (e j - _)| ≤ δ * e j + _ + _ at hb
  rw [Real.dist_eq] at e1 e2 e3
  have hin : -κ⁻¹ * I2 κ B0 (n j) ≤ 1 + ε / 8 := by
    have h5 := (abs_le.1 e4.2).1
    have h6 : -I2 κ B0 (n j) ≤ κ * (1 + ε / 8) := by
      have := mul_le_mul_of_nonneg_left hJ1 hκ.le; linarith
    calc -κ⁻¹ * I2 κ B0 (n j) = κ⁻¹ * -I2 κ B0 (n j) := by ring
      _ ≤ κ⁻¹ * (κ * (1 + ε / 8)) := mul_le_mul_of_nonneg_left h6 (inv_pos.2 hκ).le
      _ = _ := by field_simp
  have hNc : log (a j) / n j ≤ log (3 / δ) := by
    have h5 := Real.log_le_log (Nat.cast_pos.2 (NeZero.pos (a j))) (hN j).1
    rw [Real.log_pow] at h5
    rw [div_le_iff₀ hn0]; linarith
  have hent : 2 * (log (a j) / β + log (Mcode γ (p j)) / lam) / n j ≤ 2 * log (3 / δ) / β + 2 * γ / (α * lam) + ε / 8 := by
    have h5 : 2 * (log (a j) / β + log (Mcode γ (p j)) / lam) / n j =
        2 / β * (log (a j) / n j) + 2 / lam * (log (Mcode γ (p j)) / n j) := by field_simp
    have h6 : 2 / β * (log (a j) / n j) ≤ 2 / β * log (3 / δ) := mul_le_mul_of_nonneg_left hNc (by positivity)
    have h7 := (abs_lt.1 e3).2
    have h8 : 2 / lam * (γ * α⁻¹) = 2 * γ / (α * lam) := by field_simp
    have h9 : 2 / β * log (3 / δ) = 2 * log (3 / δ) / β := by ring
    rw [h5]; linarith
  have e1' := abs_lt.1 e1
  have e2' := abs_lt.1 e2
  have hδe : δ * e j ≤ δ * 1 + ε / 8 := by nlinarith [hδ.1, hδ.2]
  have hδi : δ * (-κ⁻¹ * I2 κ B0 (n j)) ≤ δ * 1 + ε / 8 := by
    have := mul_le_mul_of_nonneg_left hin hδ.1.le; nlinarith [hδ.1, hδ.2]
  have hb' := abs_le.1 hb
  show |𝓡 j / n j - _| ≤ _
  rw [abs_le]; constructor <;> linarith

end GaussianComparison.Limit
