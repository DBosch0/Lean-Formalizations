/-
Paper V, `lem:functionals` (b)–(c): the level averages do not depend on the depth.

If the exponent on the tree of depth `N`, `N + 1 = (r+1)M`, sees only the marks at the depths `jM`, then the weight `W_i` is
`1` unless `M ∣ i`, and `W_{jM}` is the weight `W_j` of the tree of depth `r` (`wt_refine`). So the average over two
replicas that split at depth `l` is that of the tree of depth `r` at depth `⌊l/M⌋` (`lev_refine`). The identity needs no
integrability.
-/
import GaussianComparison.Cascade.PsiLip

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

section Refine

variable {M' S : Type*} [NormedAddCommGroup M'] [MeasurableSpace M'] [BorelSpace M'] [SecondCountableTopology M']
  [MeasurableSpace S] {P₀ : Measure M'} [IsProbabilityMeasure P₀] {N r M : ℕ} (hM : 1 ≤ M) (hN : N + 1 = (r + 1) * M)
  (ι : Fin (r + 1) → Fin (N + 1)) (hι : ∀ j, (ι j : ℕ) = j * M)

include hM hN hι

lemma wt_refine {L : Branch M' N → ℝ} {L₀ : Branch M' r → ℝ} (hL : ∀ ω, L ω = L₀ fun j => ω (ι j)) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ N) (ω : Branch M' N) :
    Wt (fun _ => P₀) L i ω = if i % M = 0 then Wt (fun _ => P₀) L₀ (i / M) fun j => ω (ι j) else 1 := by
  unfold Wt
  rw [xrec_refine (P₀ := P₀) hM hN ι hι hL (N - i) (by omega), xrec_refine (P₀ := P₀) hM hN ι hι hL (N - i + 1) (by omega),
    show N - (N - i) = i by omega, show N - (N - i + 1) = i - 1 by omega]
  split_ifs with h
  · obtain ⟨j, hj⟩ : ∃ j, i = j * M := ⟨i / M, by rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]⟩
    have hj1 : 1 ≤ j := by
      rcases j with _ | j
      · simp at hj; omega
      · omega
    have hjr : j ≤ r := by
      by_contra h
      have : (r + 1) * M ≤ j * M := Nat.mul_le_mul_right _ (by omega)
      omega
    have h1 : i / M = j := by rw [hj, Nat.mul_div_cancel _ (by omega)]
    have h2 : (i - 1) / M = j - 1 := by rw [hj]; exact div_pred_of_dvd hM hj1
    rw [h1, h2, show r - (j - 1) = r - j + 1 by omega, show gridZ N i = gridZ r j by rw [hj]; exact zt_refine hM hN]
  · rw [div_pred_of_not_dvd hM h, sub_self, mul_zero, exp_zero]

lemma prod_wt_refine {L : Branch M' N → ℝ} {L₀ : Branch M' r → ℝ} (hL : ∀ ω, L ω = L₀ fun j => ω (ι j)) (l : ℕ)
    (ω : Branch M' N) :
    ∏ i ∈ Ioc l N, Wt (fun _ => P₀) L i ω = ∏ i ∈ Ioc (l / M) r, Wt (fun _ => P₀) L₀ i fun j => ω (ι j) := by
  have hM0 : 0 < M := by omega
  rw [Finset.prod_congr rfl fun i hi => wt_refine (P₀ := P₀) hM hN ι hι hL (by have := Finset.mem_Ioc.1 hi; omega)
    (Finset.mem_Ioc.1 hi).2 ω, ← Finset.prod_filter]
  have hs : (Ioc l N).filter (fun i => i % M = 0) = (Ioc (l / M) r).image fun j => j * M := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have e : i / M * M = i := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h3)
      refine ⟨i / M, ⟨?_, ?_⟩, e⟩
      · by_contra h
        have h4 : i / M * M ≤ l / M * M := Nat.mul_le_mul_right _ (by omega)
        have := Nat.div_mul_le_self l M
        omega
      · by_contra h
        have : (r + 1) * M ≤ i / M * M := Nat.mul_le_mul_right _ (by omega)
        omega
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨(Nat.div_lt_iff_lt_mul hM0).1 h1, ?_⟩, by simp⟩
      have : (j + 1) * M ≤ (r + 1) * M := Nat.mul_le_mul_right _ (by omega)
      have e : (j + 1) * M = j * M + M := by ring
      omega
  rw [hs, Finset.prod_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hM0 h]
  exact Finset.prod_congr rfl fun j _ => by rw [Nat.mul_div_cancel _ hM0]

lemma measurePreserving_sel :
    MeasurePreserving (fun (ω : Branch M' N) j => ω (ι j)) (brLaw (fun _ => P₀) N) (brLaw (fun _ => P₀) r) := by
  have hinj : Function.Injective ι := fun a b h => by
    have h' : (a : ℕ) * M = b * M := by rw [← hι, ← hι, h]
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) h')
  refine ⟨by fun_prop, ?_⟩
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin (N + 1) => P₀) hinj
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at h
  exact h

lemma spl_sel (l : ℕ) (ω ω' : Branch M' N) :
    (fun j => spl ω ω' l (ι j)) = spl (fun j => ω (ι j)) (fun j => ω' (ι j)) (l / M) := by
  funext j
  simp only [spl, hι, Nat.le_div_iff_mul_le (show 0 < M by omega)]

lemma integral_sel (F : Branch M' r → ℝ) (hF : AEStronglyMeasurable F (brLaw (fun _ => P₀) r)) :
    ∫ ω, F (fun j => ω (ι j)) ∂brLaw (fun _ => P₀) N = ∫ ω, F ω ∂brLaw (fun _ => P₀) r := by
  have h := measurePreserving_sel (P₀ := P₀) hM hN ι hι
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by rwa [h.map_eq])]

/-- `Ẽ[g | 𝒢_l]` for a function of the point `s` only. -/
lemma condB_refine (hP : ExpMom fun _ : ℕ => P₀) {π₀ : Measure S} [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M' N → S → ℝ}
    {H₀ : Branch M' r → S → ℝ} (hH : ∀ ω s, H ω s = H₀ (fun j => ω (ι j)) s) {K C₀ : ℝ} (hOK : HOK H₀ K C₀) {C : ℝ}
    {g : S → ℝ} (hg : OB C fun x : Branch M' r × S => g x.2) (l : ℕ) (ω : Branch M' N) :
    condB (fun _ => P₀) π₀ H l (fun x => g x.2) ω =
      condB (fun _ => P₀) π₀ H₀ (l / M) (fun x => g x.2) fun j => ω (ι j) := by
  have hL : ∀ ω, lfE π₀ H ω = lfE π₀ H₀ fun j => ω (ι j) := fun ω => by simp only [lfE, hH]
  have hHf : ∀ ω, H ω = H₀ fun j => ω (ι j) := fun ω => funext (hH ω)
  have hav := hg.av hOK hπ₀
  have hi := dcond_integrable hOK.hK hP (hOK.lfE_lip hπ₀) hav.1 hav.2 (l / M) fun j => ω (ι j)
  have h := integral_sel (P₀ := P₀) hM hN ι hι _ hi.aestronglyMeasurable
  refine Eq.trans ?_ h
  unfold condB
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  dsimp only
  rw [prod_wt_refine (P₀ := P₀) hM hN ι hι hL, hHf, spl_sel hM hN ι hι]
  rfl

/-- **The level averages do not depend on the depth.** -/
theorem lev_refine (hP : ExpMom fun _ : ℕ => P₀) {π₀ : Measure S} [IsFiniteMeasure π₀] (hπ₀ : π₀ ≠ 0) {H : Branch M' N → S → ℝ}
    {H₀ : Branch M' r → S → ℝ} (hH : ∀ ω s, H ω s = H₀ (fun j => ω (ι j)) s) {K C₀ : ℝ} (hOK : HOK H₀ K C₀) {C D : ℝ}
    {g h : S → ℝ} (hg : OB C fun x : Branch M' r × S => g x.2) (hh : OB D fun x : Branch M' r × S => h x.2) {l : ℕ}
    (hl : l ≤ N) :
    lev (fun _ => P₀) π₀ H l (fun x y => g x.2 * h y.2) = lev (fun _ => P₀) π₀ H₀ (l / M) fun x y => g x.2 * h y.2 := by
  have hL : ∀ ω, lfE π₀ H ω = lfE π₀ H₀ fun j => ω (ι j) := fun ω => by simp only [lfE, hH]
  have hlr : l / M ≤ r := by
    have : l / M < r + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    omega
  have e : ∀ {R : ℕ} (H' : Branch M' R → S → ℝ) (l' : ℕ) (ω : Branch M' R),
      condPair (fun _ => P₀) π₀ H' l' (fun x y => g x.2 * h y.2) ω =
        condB (fun _ => P₀) π₀ H' l' (fun x => g x.2) ω * condB (fun _ => P₀) π₀ H' l' (fun x => h x.2) ω := fun H' l' ω => by
    have h1 : ∀ (c : ℝ) (f : S → ℝ), condB (fun _ => P₀) π₀ H' l' (fun x => c * f x.2) ω =
        c * condB (fun _ => P₀) π₀ H' l' (fun x => f x.2) ω := fun c f => by
      simp only [condB, integral_const_mul]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω' => by dsimp only; ring)
    unfold condPair
    simp only [h1]
    simp only [mul_comm (g _) _]
    rw [h1, mul_comm]
  have hF := hOK.condPair_OB hP hπ₀ hlr (hg.pair hh)
  have hi := hOK.tlt_int hP hπ₀ hF
  simp only [← prod_Wt] at hi
  have key := integral_sel (P₀ := P₀) hM hN ι hι _ hi.aestronglyMeasurable
  refine Eq.trans ?_ key
  unfold lev
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  have hIcc : ∀ R : ℕ, Icc 1 R = Ioc 0 R := fun R => by ext i; simp [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  rw [hIcc, hIcc, prod_wt_refine (P₀ := P₀) hM hN ι hι hL, Nat.zero_div, e, e, condB_refine hM hN ι hι hP hπ₀ hH hOK hg,
    condB_refine hM hN ι hι hP hπ₀ hH hOK hh]

end Refine

lemma Hq_OK {k m r : ℕ} {V : Fin m → Fin k → ℝ} (hU : UnitV V) (f : Fin m → ℝ) (q : ℕ → KM k) :
    HOK (Hq (r := r) V f q) (Fintype.card (E2 k) * Bc r q q) (C0I f r q q) := by
  have h := HI_OK (r := r) hU f q q (θ := 0) ⟨le_rfl, zero_le_one⟩
  have e : ∀ (ω : Branch (Fin k → ℝ) r) x, Hq V f q ω x = HI V f q q 0 (fun i => Sum.elim (ω i) 0) x := fun ω x => by
    simp only [HI_zero, Sum.elim_inl]
  refine ⟨h.hK, ?_, fun s ω ω' => ?_, fun s => ?_⟩
  · refine measurable_from_prod_countable_left fun x => ?_
    show Measurable fun ω : Branch (Fin k → ℝ) r => Hq V f q ω x
    unfold Hq wq; fun_prop
  · dsimp only
    rw [e, e]
    refine (h.lip s _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) h.hK))
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
    rcases a with a | a
    · exact norm_le_pi_norm (ω i - ω' i) a
    · simp
  · rw [e]
    have e0 : (fun i : Fin (r + 1) => Sum.elim ((0 : Branch (Fin k → ℝ) r) i) (0 : Fin k → ℝ)) = 0 := by
      funext i a; rcases a with a | a <;> rfl
    rw [e0]; exact h.bd0 s

/-- `E⟨x¹(x²)ᵀ⟩_l` for a refined tuple. -/
theorem dpsiStep_refine {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) (f : Fin m → ℝ)
    (q : ℕ → KM k) {N r M : ℕ} (hM : 1 ≤ M) (hN : N + 1 = (r + 1) * M) {l : ℕ} (hl : l ≤ N) :
    dpsiStep V μ f N (rfq M q) l = dpsiStep V μ f r q (l / M) := by
  let ι : Fin (r + 1) → Fin (N + 1) := fun j => ⟨j * M, by have := j.2; nlinarith⟩
  have hι : ∀ j, (ι j : ℕ) = j * M := fun j => rfl
  have hNM : N / M = r := by
    have : (r + 1) * M = r * M + M := by ring
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hH : ∀ ω s, Hq (r := N) V f (rfq M q) ω s = Hq (r := r) V f q (fun j => ω (ι j)) s := fun ω s => by
    simp only [Hq, wq_refine hM hN ι hι q ω]
    simp only [rfq, hNM]
  have hob : ∀ i, OB 1 fun x : Branch (Fin k → ℝ) r × Fin m => V x.2 i := fun i =>
    ⟨(measurable_of_finite (fun s : Fin m => V s i)).comp measurable_snd, fun x => abs_coord_le_of_unit hU x.2 i⟩
  ext i j
  exact lev_refine (P₀ := gaussV (E := Fin k) 1) hM hN ι hι expMom_gauss (muM_ne_zero hV.ne hV.pos) hH (Hq_OK hU f q)
    (g := fun s => V s i) (h := fun s => V s j) (hob i) (hob j) hl

end GaussianComparison.Cascade
