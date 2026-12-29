/-
Paper V: averages of a perturbed system are averages of the lifted system (tools for `lem:contactgg` and
`thm:lowerall_k`; no claim of the paper).

* `mkφ_map`: the change of variables `mkφ` of `Lift.lean` maps the law of the lifted noise to the law of the marks of the
  perturbed system.
* `casc_lift`, `lev_lift`: the free energy and the two-replica averages of the perturbed system are those of the lifted
  system.

Everything here is proved.
-/
import GaussianComparison.Cascade.Lift

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r p' k' : ℕ} {T ι : Type} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]

/-! ### Laws -/

/-- Selected coordinates of a standard Gaussian vector, with signs, are a standard Gaussian vector. -/
lemma gauss_sel {E E' : Type*} [Fintype E] [Fintype E'] {f : E → E'} (hf : Function.Injective f) {s : E → ℝ}
    (hs : ∀ e, s e * s e = 1) :
    (gaussV (E := E') 1).map (fun z e => s e * z (f e)) = gaussV (E := E) 1 := by
  have h1 : ProbabilityTheory.iIndepFun (fun (e : E') (z : E' → ℝ) => z e) (gaussV (E := E') 1) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ (x : ℝ) => x) fun _ => aemeasurable_id
  have h2 : ProbabilityTheory.iIndepFun (fun (e : E) (z : E' → ℝ) => s e * z (f e)) (gaussV (E := E') 1) :=
    (h1.precomp hf).comp (fun e (x : ℝ) => s e * x) fun e => measurable_const.mul measurable_id
  have hm : ∀ e, AEMeasurable (fun z : E' → ℝ => s e * z (f e)) (gaussV (E := E') 1) := fun e => by
    have h0 : Measurable fun z : E' → ℝ => z (f e) := measurable_pi_apply (f e)
    exact (measurable_const.mul h0).aemeasurable
  have h3 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hm).1 h2
  refine h3.trans ?_
  congr 1
  funext e
  have e1 : (gaussV (E := E') 1).map (fun z : E' → ℝ => z (f e)) = ProbabilityTheory.gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : E' => ProbabilityTheory.gaussianReal 0 1) (f e)).map_eq
  have e2 : (gaussV (E := E') 1).map (fun z : E' → ℝ => s e * z (f e)) =
      ((gaussV (E := E') 1).map fun z : E' → ℝ => z (f e)).map fun x => s e * x :=
    (Measure.map_map (measurable_const.mul measurable_id) (measurable_pi_apply _)).symm
  refine e2.trans ?_
  rw [e1, ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp [pow_two, hs e]

/-- A standard Gaussian vector indexed by a sum type is a pair of independent ones. -/
lemma gauss_sum (E E' : Type*) [Fintype E] [Fintype E'] :
    (gaussV (E := E ⊕ E') 1).map (fun z => (fun e => z (Sum.inl e), fun e => z (Sum.inr e))) =
      (gaussV (E := E) 1).prod (gaussV (E := E') 1) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : E ⊕ E' => ProbabilityTheory.gaussianReal 0 1)).map_eq

lemma expMom_wLaw : ExpMom (wLaw n p k T) where
  prob l := by unfold wLaw; infer_instance
  exp l c := by
    have h1 := (expMom_mkL n p k).exp l |c|
    have h2 := (expMom_gauss (E := T)).exp 0 |c|
    refine (h1.mul_prod h2).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hz : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    calc c * ‖z‖ ≤ |c| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)
      _ ≤ |c| * (‖z.1‖ + ‖z.2‖) := mul_le_mul_of_nonneg_left hz (abs_nonneg c)
      _ = _ := by ring

section Phi

variable (ek : Fin k ⊕ ι ≃ Fin k') (ep : Fin p ⊕ T ≃ Fin p') (grp : T → ι)

/-- The coordinate of the lifted noise that carries a given mark. -/
def selNz : Noise n p k ⊕ T → Noise n p' k'
  | Sum.inl (Sum.inl (i, j)) => Sum.inl (i, ep (Sum.inl j))
  | Sum.inl (Sum.inr (Sum.inl (j, a))) => Sum.inr (Sum.inl (ep (Sum.inl j), ek (Sum.inl a)))
  | Sum.inl (Sum.inr (Sum.inr (i, a))) => Sum.inr (Sum.inr (i, ek (Sum.inl a)))
  | Sum.inr τ => Sum.inr (Sum.inl (ep (Sum.inr τ), ek (Sum.inr (grp τ))))

lemma selN_inj : Function.Injective (selNz (n := n) ek ep grp) := by
  rintro ((⟨i, j⟩ | ⟨j, a⟩ | ⟨i, a⟩) | τ) ((⟨i', j'⟩ | ⟨j', a'⟩ | ⟨i', a'⟩) | τ') h <;> simp_all [selNz]

/-- The change of variables maps the law of the lifted noise to the law of the marks. -/
lemma mkφ_map {σ : ι → ℝ} (hσ : ∀ m, σ m * σ m = 1) (l : ℕ) :
    (mkL n p' k' l).map (mkφ (p := p) (k := k) ek ep grp σ) = wLaw n p k T l := by
  set s : Noise n p k ⊕ T → ℝ := Sum.elim (fun _ => 1) fun τ => -σ (grp τ) with hsd
  have hs : ∀ e, s e * s e = 1 := by
    rintro (e | τ)
    · simp [hsd]
    · simp [hsd, hσ]
  have h1 := gauss_sel (selN_inj (n := n) ek ep grp) hs
  have h2 := gauss_sum (Noise n p k) T
  rw [← h1, Measure.map_map] at h2
  · rw [wLaw, ← h2]
    congr 1
    funext z
    refine Prod.ext (funext fun q => ?_) (funext fun τ => rfl)
    rcases q with ⟨i, j⟩ | ⟨j, a⟩ | ⟨i, a⟩ <;> simp [mkφ, hsd, selNz]
  · exact (measurable_pi_iff.2 fun _ => measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  · exact measurable_pi_iff.2 fun e => (measurable_pi_apply _).const_mul _

end Phi

/-! ### The truncated perturbed exponent -/

section Hwn

variable (grp : T → ι) (w : T → Mat p k → ℝ)

open Classical in
/-- The perturbed exponent on the outer set, `0` elsewhere. -/
def Sys.Hwn (S : Sys n p k) (SR : Set (Mat p k)) (s : State k) (e : ℕ → ι → ℝ) (ω : Branch (WMark n p k T) r)
    (R : Mat p k) : ℝ := if R ∈ SR then S.Hw grp w s e ω R else 0

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma measurable_Hw (hΦ : Measurable (Function.uncurry S.Φ)) (hwm : ∀ τ, Measurable (w τ)) (s : State k) (e : ℕ → ι → ℝ) :
    Measurable (Function.uncurry (S.Hw (r := r) grp w s e)) := by
  have h1 : Measurable fun x : Branch (WMark n p k T) r × Mat p k =>
      ((fun l => (x.1 l).1 : Branch (Noise n p k → ℝ) r), x.2) :=
    (measurable_pi_iff.2 fun l => measurable_fst.comp ((measurable_pi_apply l).comp measurable_fst)).prodMk measurable_snd
  have h2 : Measurable fun x : Branch (WMark n p k T) r × Mat p k =>
      ∑ l : Fin (r + 1), ∑ τ, e l (grp τ) * w τ x.2 * (x.1 l).2 τ :=
    Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun τ _ =>
      (((hwm τ).comp measurable_snd).const_mul _).mul
        ((measurable_pi_apply τ).comp (measurable_snd.comp ((measurable_pi_apply l).comp measurable_fst)))
  exact ((measurable_H hΦ s).comp h1).add (h2.const_mul _)

/-- The truncated perturbed exponent is admissible. -/
lemma Sys.Good.HwnOK (h : S.Good QL QR SR) (hw : ∀ τ, Continuous (w τ)) (hwm : ∀ τ, Measurable (w τ)) {s : State k}
    (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) (e : ℕ → ι → ℝ) :
    ∃ K C, HOK (r := r) (S.Hwn grp w SR s e) K C := by
  obtain ⟨K, hK, hL⟩ := h.H_lip (r := r) hs
  obtain ⟨C, hC⟩ := h.land.bdd0
  have hwb : ∀ τ, ∃ D, 0 ≤ D ∧ ∀ R ∈ SR, |w τ R| ≤ D := fun τ => by
    obtain ⟨D, hD⟩ := (h.outer.cpt.image (hw τ)).isBounded.exists_norm_le
    exact ⟨max D 0, le_max_right _ _, fun R hR => (hD _ ⟨R, hR, rfl⟩).trans (le_max_left _ _)⟩
  choose D hD0 hD using hwb
  set c := |S.lam * √(n : ℝ)|
  set K' := ∑ l : Fin (r + 1), ∑ τ, |e l (grp τ)| * D τ
  have hK' : 0 ≤ K' := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun τ _ => mul_nonneg (abs_nonneg _) (hD0 τ)
  refine ⟨K + c * K', |S.lam * C|, ⟨by positivity, ?_, fun R => ?_, fun R => ?_⟩⟩
  · have hm : MeasurableSet {x : Branch (WMark n p k T) r × Mat p k | x.2 ∈ SR} :=
      h.outer.cpt.isClosed.measurableSet.preimage measurable_snd
    exact Measurable.ite hm (measurable_Hw grp w h.land.meas hwm s e) measurable_const
  · by_cases hR : R ∈ SR
    · intro ω ω'
      simp only [Sys.Hwn, hR, ite_true, Sys.Hw]
      set dd := ∑ i, ‖ω i - ω' i‖
      have hdd : 0 ≤ dd := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have a1 := hL R hR (fun l => (ω l).1) fun l => (ω' l).1
      have a2 : ∑ i, ‖(ω i).1 - (ω' i).1‖ ≤ dd := Finset.sum_le_sum fun i _ => norm_fst_le (ω i - ω' i)
      have a3 := mul_le_mul_of_nonneg_left a2 hK
      have a4 : |∑ l : Fin (r + 1), ∑ τ, e l (grp τ) * w τ R * (ω l).2 τ -
          ∑ l : Fin (r + 1), ∑ τ, e l (grp τ) * w τ R * (ω' l).2 τ| ≤ K' * dd := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
        rw [← mul_sub, abs_mul, abs_mul]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hD τ R hR) (abs_nonneg _)) ?_ (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (hD0 τ))
        exact ((norm_le_pi_norm ((ω l).2 - (ω' l).2) τ).trans (norm_snd_le (ω l - ω' l))).trans
          (Finset.single_le_sum (f := fun i => ‖ω i - ω' i‖) (fun _ _ => norm_nonneg _) (mem_univ l))
      have a5 : S.lam * √(n : ℝ) * (∑ l : Fin (r + 1), ∑ τ, e l (grp τ) * w τ R * (ω l).2 τ -
          ∑ l : Fin (r + 1), ∑ τ, e l (grp τ) * w τ R * (ω' l).2 τ) ≤ c * (K' * dd) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left a4 (abs_nonneg _)
      nlinarith
    · intro ω ω'
      simp only [Sys.Hwn, hR, ite_false, zero_add]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · by_cases hR : R ∈ SR
    · have e0 : S.Hw (r := r) grp w s e 0 R = -S.lam * S.Φ R 0 := by
        have : S.H s (fun l : Fin (r + 1) => ((0 : Branch (WMark n p k T) r) l).1) R = -S.lam * S.Φ R 0 := H_zero s R
        simp only [Sys.Hw, this]
        simp
      simp only [Sys.Hwn, hR, ite_true, e0]
      rw [abs_mul, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hC R hR).trans (le_abs_self _)) (abs_nonneg _)
    · simp only [Sys.Hwn, hR, ite_false, abs_zero]; exact abs_nonneg _

lemma Sys.Good.Hwn_ae (h : S.Good QL QR SR) (s : State k) (e : ℕ → ι → ℝ) :
    ∀ᵐ R ∂S.π₀, ∀ ω : Branch (WMark n p k T) r, S.Hw grp w s e ω R = S.Hwn grp w SR s e ω R :=
  h.outer.ae_mem.mono fun R hR ω => by simp only [Sys.Hwn, hR, ite_true]

end Hwn

/-! ### The two systems -/

section Two

variable (ek : Fin k ⊕ ι ≃ Fin k') (ep : Fin p ⊕ T ≃ Fin p') (grp : T → ι) (w : T → Mat p k → ℝ)
  {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (hp' : 0 < p')
  (hw : ∀ τ, Continuous (w τ)) (hwm : ∀ τ, Measurable (w τ)) (hK : ∀ R ∈ SR, ∀ m, Kw grp w m R R = 1)
  {s : State k} (hs : IsState r s) {d : ℕ → ι → ℝ} (h0 : ∀ m, 0 ≤ d 0 m) (hd : ∀ l < r, ∀ m, d l m ≤ d (l + 1) m)
  {σ : ι → ℝ} (hσ : ∀ m, σ m * σ m = 1)
include h hp' hw hwm hK hs h0 hd hσ

lemma liftSys_Hn (ω : Branch (Noise n p' k' → ℝ) r) (R : Mat p k) :
    (liftSys ek ep grp w S).Hn (upR ek ep grp w '' SR) (liftSt ek s d) ω (upR ek ep grp w R) =
      S.Hwn grp w SR s (fun l m => σ m * √(incD d l m)) (mapB (mkφ ek ep grp σ) ω) R := by
  have hinj : upR ek ep grp w R ∈ upR ek ep grp w '' SR ↔ R ∈ SR := by
    refine ⟨?_, fun hR => ⟨R, hR, rfl⟩⟩
    rintro ⟨R', hR', e⟩
    have := congrArg (dnR ek ep) e
    rw [dnR_upR ek ep grp w h.hp hp', dnR_upR ek ep grp w h.hp hp'] at this
    exact this ▸ hR'
  by_cases hR : R ∈ SR
  · simp only [Sys.Hn, Sys.Hwn, hinj.2 hR, hR, ite_true]
    exact liftSys_H ek ep grp w S h.hn h.hp hp' hs h0 hd hσ ω R
  · have hR' : upR ek ep grp w R ∉ upR ek ep grp w '' SR := fun h => hR (hinj.1 h)
    simp only [Sys.Hn, Sys.Hwn, hR', hR, ite_false]

/-- The free energies agree. -/
theorem casc_lift : casc (r := r) (wLaw n p k T) (lfE S.π₀ (S.Hw grp w s fun l m => σ m * √(incD d l m))) =
    (liftSys ek ep grp w S).CC r (liftSt ek s d) := by
  have := h.prob
  have h' := liftSys_good ek ep grp w h hp' hw hwm hK
  have hs' := liftSt_isState (r := r) ek hs h0 hd
  obtain ⟨K, C, hOK⟩ := h.HwnOK (r := r) grp w hw hwm hs.1 fun l m => σ m * √(incD d l m)
  obtain ⟨K', C', hOK'⟩ := h'.HnOK (r := r) hs'.1
  have hφ := measurable_mkφ (n := n) (p := p) (k := k) ek ep grp σ
  rw [Sys.CC, lfE_congr (h.Hwn_ae grp w s _), lfE_congr (h'.Hn_ae _)]
  show _ = casc _ (lfE (S.π₀.map (upR ek ep grp w)) _)
  rw [lfE_outer hOK'.meas (measurable_upR ek ep grp w hwm)]
  have e : (fun ω : Branch (Noise n p' k' → ℝ) r => fun R =>
      (liftSys ek ep grp w S).Hn (upR ek ep grp w '' SR) (liftSt ek s d) ω (upR ek ep grp w R)) =
      fun ω => S.Hwn grp w SR s (fun l m => σ m * √(incD d l m)) (mapB (mkφ ek ep grp σ) ω) :=
    funext fun ω => funext fun R => liftSys_Hn ek ep grp w h hp' hw hwm hK hs h0 hd hσ ω R
  rw [e]
  exact (casc_map expMom_wLaw hφ (mkφ_map ek ep grp hσ) hOK.hK (hOK.lfE_lip h.outer.nz)).symm

/-- The two-replica averages agree. -/
theorem lev_lift {l : ℕ} (hl : l ≤ r) {C C' : ℝ} {F : Branch (WMark n p k T) r × Mat p k → Branch (WMark n p k T) r × Mat p k → ℝ}
    (hF : PB C F) {F' : Rep n p' k' r → Rep n p' k' r → ℝ} (hF' : PB C' F')
    (hFF : ∀ (ω ω' : Branch (Noise n p' k' → ℝ) r), ∀ R ∈ SR, ∀ R' ∈ SR, F' (ω, upR ek ep grp w R) (ω', upR ek ep grp w R') =
      F (mapB (mkφ ek ep grp σ) ω, R) (mapB (mkφ ek ep grp σ) ω', R')) :
    Cascade.lev (r := r) (wLaw n p k T) S.π₀ (S.Hw grp w s fun l m => σ m * √(incD d l m)) l F =
      (liftSys ek ep grp w S).lev r (liftSt ek s d) l F' := by
  have := h.prob
  have h' := liftSys_good ek ep grp w h hp' hw hwm hK
  have hs' := liftSt_isState (r := r) ek hs h0 hd
  obtain ⟨K, C, hOK⟩ := h.HwnOK (r := r) grp w hw hwm hs.1 fun l m => σ m * √(incD d l m)
  obtain ⟨K', C', hOK'⟩ := h'.HnOK (r := r) hs'.1
  have hφ := measurable_mkφ (n := n) (p := p) (k := k) ek ep grp σ
  have a1 := lev_congr (P := wLaw n p k T) (h.Hwn_ae (r := r) grp w s fun l m => σ m * √(incD d l m)) h.outer.ae_mem
    (F := F) (F' := F) (fun _ _ _ _ => rfl) l
  have a2 := lev_map (expMom_mkL n p' k') expMom_wLaw hφ (mkφ_map ek ep grp hσ) hOK h.outer.nz hl hF
  have a3 := h'.lev_n (r := r) (liftSt ek s d) l (F := F') (F' := F') fun _ _ _ _ => rfl
  have a4 := lev_outer hOK'.meas (measurable_upR ek ep grp w hwm) (expMom_mkL n p' k') h.outer.nz hOK' hl hF'
  have e : (fun ω : Branch (Noise n p' k' → ℝ) r => fun R =>
      (liftSys ek ep grp w S).Hn (upR ek ep grp w '' SR) (liftSt ek s d) ω (upR ek ep grp w R)) =
      fun ω => S.Hwn grp w SR s (fun l m => σ m * √(incD d l m)) (mapB (mkφ ek ep grp σ) ω) :=
    funext fun ω => funext fun R => liftSys_Hn ek ep grp w h hp' hw hwm hK hs h0 hd hσ ω R
  rw [e] at a4
  have a5 := lev_congr (P := mkL n p' k') (π₀ := S.π₀)
    (H := fun ω => S.Hwn (r := r) grp w SR s (fun l m => σ m * √(incD d l m)) (mapB (mkφ ek ep grp σ) ω))
    (H' := fun ω => S.Hwn (r := r) grp w SR s (fun l m => σ m * √(incD d l m)) (mapB (mkφ ek ep grp σ) ω))
    (Eventually.of_forall fun _ _ => rfl) h.outer.ae_mem
    (F := fun x y => F' (x.1, upR ek ep grp w x.2) (y.1, upR ek ep grp w y.2))
    (F' := fun x y => F (mapR (mkφ ek ep grp σ) x) (mapR (mkφ ek ep grp σ) y))
    (fun x y hx hy => hFF x.1 y.1 x.2 hx y.2 hy) l
  exact a1.trans (a2.symm.trans (a5.symm.trans (a4.symm.trans a3.symm)))

end Two

end GaussianComparison.Cascade
