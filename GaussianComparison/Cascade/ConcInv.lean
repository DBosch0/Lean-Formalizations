/-
Paper V, `app:conc`, proof of `thm:conc_k`: the two structural facts used to apply `conc_abs`.

* `AI_mean_inv`: a symmetry `(θ, g)` of the marks and of the outer variable that acts orthogonally on the observables
  carries the conditional mean of `𝒜` given `τ` to that given `g τ`.
* `HtA_comb_le`: for the observables `Σ_b u_b s_{(i,b)}` the matrix `H_l` is a contraction of the full one, so
  `Ẽ‖H_l^u‖_F² ≤ |u|⁴ Ẽ‖H_l‖_F²`.
-/
import GaussianComparison.Cascade.ConcAbs
import GaussianComparison.Cascade.MarkMap

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

section Inv

variable {N S κ : Type*} [Fintype N] [MeasurableSpace S] [Fintype κ] [DecidableEq κ] {r : ℕ}
  {P : ℕ → Measure (N → ℝ)} {H : Branch (N → ℝ) r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {σ : κ → S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hσm : ∀ i, Measurable (σ i)) (hσB : ∀ s, ∑ i, σ i s ^ 2 ≤ B)
  {θ : (N → ℝ) → (N → ℝ)} (hθ : Measurable θ) (hθP : ∀ l, (P l).map θ = P l) {g : S → S} (hg : Measurable g)
  (hgπ : π₀.map g = π₀) (hHg : ∀ ω s, H (mapB θ ω) (g s) = H ω s)

include h hθ hg hgπ hHg in
lemma lfE_inv : lfE π₀ (fun ω => H (mapB θ ω)) = lfE π₀ H := by
  have hm : Measurable (Function.uncurry fun ω => H (mapB (r := r) θ ω)) :=
    h.meas.comp (((measurable_mapB hθ).comp measurable_fst).prodMk measurable_snd)
  have := lfE_outer (r := r) hm hg (π₀ := π₀)
  rw [hgπ] at this
  rw [this]
  congr 1; funext ω s; exact hHg ω s

include h hP hπ₀ hθ hθP hg hgπ hHg in
lemma Xrec_inv {m : ℕ} (hm : m ≤ r) (ω : Branch (N → ℝ) r) :
    Xrec P (lfE π₀ H) m (mapB θ ω) = Xrec P (lfE π₀ H) m ω := by
  have := xrec_map (P := P) hP hθ hθP h.hK (h.lfE_lip (π₀ := π₀) hπ₀) m hm ω
  have e : (fun ω : Branch (N → ℝ) r => lfE π₀ H fun i => θ (ω i)) = lfE π₀ H := lfE_inv h hθ hg hgπ hHg
  rw [e] at this
  exact this.symm

include h hP hπ₀ hθ hθP hg hgπ hHg in
lemma condB_inv {l : ℕ} (hl : l ≤ r) {C : ℝ} {f : Branch (N → ℝ) r × S → ℝ} (hf : OB C f) (ω : Branch (N → ℝ) r) :
    condB P π₀ H l f (mapB θ ω) = condB P π₀ H l (fun x => f (mapB θ x.1, g x.2)) ω := by
  have hm : Measurable (Function.uncurry fun ω => H (mapB (r := r) θ ω)) :=
    h.meas.comp (((measurable_mapB hθ).comp measurable_fst).prodMk measurable_snd)
  have hf' : Measurable fun x : Branch (N → ℝ) r × S => f (mapR θ x) :=
    hf.1.comp (((measurable_mapB hθ).comp measurable_fst).prodMk measurable_snd)
  have h1 := condB_map (P := P) hP hP hθ hθP h hπ₀ hl hf ω
  have h2 := condB_outer (P := P) hm hg (π₀ := π₀) hf' l
  rw [hgπ] at h2
  rw [← h1, h2]
  have e : (fun (ω : Branch (N → ℝ) r) (s : S) => H (mapB θ ω) (g s)) = H := funext fun ω => funext fun s => hHg ω s
  rw [e]; rfl

variable {O : κ → κ → ℝ} (hO : ∀ i j, ∑ a, O a i * O a j = if i = j then 1 else 0) {SS : Set S}
  (hSS : ∀ᵐ s ∂π₀, s ∈ SS) (hσO : ∀ s ∈ SS, ∀ i, σ i (g s) = ∑ j, O i j * σ j s)

include hO in
lemma orth_sum_sq (x : κ → ℝ) : ∑ i, (∑ j, O i j * x j) ^ 2 = ∑ i, x i ^ 2 := by
  have e : ∀ i, (∑ j, O i j * x j) ^ 2 = ∑ j, ∑ j', (x j * x j') * (O i j * O i j') := fun i => by
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hO]
  simp [pow_two]

include h hP hπ₀ hB hσm hσB hθ hθP hg hgπ hHg hSS hσO in
lemma Mv_inv {l : ℕ} (hl : l ≤ r) (i : κ) (ω : Branch (N → ℝ) r) :
    Mv P π₀ H (svS σ) l i (mapB θ ω) = ∑ j, O i j * Mv P π₀ H (svS σ) l j ω := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  have h1 : Mv P π₀ H (svS σ) l i (mapB θ ω) = condB P π₀ H l (fun x => svS σ i (mapB θ x.1, g x.2)) ω :=
    condB_inv h hP hπ₀ hθ hθP hg hgπ hHg hl (sv_OB h hP hπ₀ hB hsm hsB i) ω
  have h2 : condB P π₀ H l (fun x : Branch (N → ℝ) r × S => svS σ i (mapB θ x.1, g x.2)) =
      condB P π₀ H l (fun x => ∑ j, O i j * svS σ j x) :=
    condB_congr (P := P) (Eventually.of_forall fun _ _ => rfl) (hSS.mono fun s hs _ => hσO s hs i) l
  rw [h1, h2]
  exact condB_fw h hP hπ₀ hB hsm hsB l (fun j => O i j) ω

include h hP hπ₀ hB hσm hσB hθ hθP hg hgπ hHg hSS hσO hO in
lemma Lf_inv (d : ℝ) {l : ℕ} (hl : l ≤ r) {s : S} (hs : s ∈ SS) (ω : Branch (N → ℝ) r) :
    Lf P π₀ H (svS σ) d l (mapB θ ω, g s) = Lf P π₀ H (svS σ) d l (ω, s) := by
  have e : ∀ i, svS σ i (mapB θ ω, g s) - Mv P π₀ H (svS σ) l i (mapB θ ω) =
      ∑ j, O i j * (svS σ j (ω, s) - Mv P π₀ H (svS σ) l j ω) := fun i => by
    rw [Mv_inv h hP hπ₀ hB hσm hσB hθ hθP hg hgπ hHg hSS hσO hl i ω]
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact congrArg (· - _) (hσO s hs i)
  have e2 := orth_sum_sq hO fun j => svS σ j (ω, s) - Mv P π₀ H (svS σ) l j ω
  have e3 : ∑ i, (svS σ i (mapB θ ω, g s) - Mv P π₀ H (svS σ) l i (mapB θ ω)) ^ 2 =
      ∑ i, (svS σ i (ω, s) - Mv P π₀ H (svS σ) l i ω) ^ 2 :=
    (Finset.sum_congr rfl fun i _ => by rw [e i]).trans e2
  exact congrArg (fun x => d - x) e3

include h hP hπ₀ hθ hθP hg hgπ hHg in
lemma pot_inv (τ : S) (ω : Branch (N → ℝ) r) : pot P π₀ H (g τ) (mapB θ ω) = pot P π₀ H τ ω := by
  simp only [pot, hHg]
  congr 2
  exact Finset.sum_congr rfl fun l _ => Xrec_inv h hP hπ₀ hθ hθP hg hgπ hHg (Nat.sub_le _ _) ω

include h hP hπ₀ hB hσm hσB hθ hθP hg hgπ hHg hSS hσO hO in
/-- The conditional mean of `𝒜` given `τ` is invariant under the symmetry. -/
theorem AI_mean_inv (d : ℝ) {I : Finset ℕ} (hI : I ⊆ range (r + 1)) {τ : S} (hτ : τ ∈ SS) :
    ∫ ω, AI P π₀ H σ d I (ω, g τ) ∂(brLaw P r).tilted (pot P π₀ H (g τ)) =
      ∫ ω, AI P π₀ H σ d I (ω, τ) ∂(brLaw P r).tilted (pot P π₀ H τ) := by
  have hbr := brLaw_mapB (r := r) hP hP hθ hθP
  have hpm : ∀ s, Measurable (pot P π₀ H s) := fun s => (pot_meas h hP hπ₀).comp measurable_prodMk_right
  have hAm : ∀ s, Measurable fun ω => AI P π₀ H σ d I (ω, s) := fun s =>
    ((Finset.measurable_sum _ fun l hl => (Lf_OB h hP hπ₀ hB hσm hσB d
      (by have := Finset.mem_range.1 (hI hl); omega)).1).const_mul (dl r)).comp measurable_prodMk_right
  have hch : ∀ {F : Branch (N → ℝ) r → ℝ}, Measurable F → ∫ ω, F ω ∂brLaw P r = ∫ ω, F (mapB θ ω) ∂brLaw P r :=
    fun {F} hF => by
      conv_lhs => rw [← hbr]
      exact integral_map (measurable_mapB hθ).aemeasurable hF.aestronglyMeasurable
  have hZ : ∫ ω, exp (pot P π₀ H (g τ) ω) ∂brLaw P r = ∫ ω, exp (pot P π₀ H τ ω) ∂brLaw P r := by
    rw [hch (hpm _).exp]
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [pot_inv h hP hπ₀ hθ hθP hg hgπ hHg τ ω])
  simp only [integral_tilted, smul_eq_mul]
  rw [hZ, hch (F := fun ω => exp (pot P π₀ H (g τ) ω) / (∫ ω, exp (pot P π₀ H τ ω) ∂brLaw P r) *
    AI P π₀ H σ d I (ω, g τ)) (((hpm _).exp.div_const _).mul (hAm _))]
  have hAI : ∀ ω, AI P π₀ H σ d I (mapB θ ω, g τ) = AI P π₀ H σ d I (ω, τ) := fun ω =>
    congrArg (fun x => dl r * x) (Finset.sum_congr rfl fun l hl =>
      Lf_inv h hP hπ₀ hB hσm hσB hθ hθP hg hgπ hHg hO hSS hσO d
        (by have := Finset.mem_range.1 (hI hl); omega) hτ ω)
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [pot_inv h hP hπ₀ hθ hθP hg hgπ hHg τ ω, hAI]

end Inv

section Comb

variable {M S κ β : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] {r : ℕ}
  {P : ℕ → Measure M} {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {sv : κ × β → Branch M r × S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ B) (u : β → ℝ)

/-- `Σ_b u_b s_{(i,b)}`. -/
def cmb (sv : κ × β → Branch M r × S → ℝ) (u : β → ℝ) (i : κ) (x : Branch M r × S) : ℝ := ∑ b, u b * sv (i, b) x

include h hP hπ₀ hB hsm hsB

lemma Mv_cmb (l : ℕ) (i : κ) (ω : Branch M r) :
    Mv P π₀ H (cmb sv u) l i ω = ∑ b, u b * Mv P π₀ H sv l (i, b) ω :=
  condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) univ u (g := fun b => sv (i, b))
    (fun b _ => (sv_OB h hP hπ₀ hB hsm hsB (i, b)).nice h) l ω

lemma Qv_cmb (l : ℕ) (i j : κ) (ω : Branch M r) :
    Qv P π₀ H (cmb sv u) l i j ω = ∑ b, ∑ c, u b * u c * Qv P π₀ H sv l (i, b) (j, c) ω := by
  have e : (fun x => cmb sv u i x * cmb sv u j x) = fun x => ∑ p ∈ (univ : Finset β) ×ˢ (univ : Finset β),
      (u p.1 * u p.2) * (sv (i, p.1) x * sv (j, p.2) x) := by
    funext x
    rw [Finset.sum_product, cmb, cmb, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  rw [Qv, e, condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) ((univ : Finset β) ×ˢ (univ : Finset β)) (fun p => u p.1 * u p.2)
    (g := fun p x => sv (i, p.1) x * sv (j, p.2) x) (fun p _ => (svv_OB h hP hπ₀ hB hsm hsB (i, p.1) (j, p.2)).nice h) l ω,
    Finset.sum_product]
  rfl

lemma MMv_cmb (a : ℕ) {m : ℕ} (hm : m ≤ r) (i j : κ) (ω : Branch M r) :
    MMv P π₀ H (cmb sv u) a m i j ω = ∑ b, ∑ c, u b * u c * MMv P π₀ H sv a m (i, b) (j, c) ω := by
  have hM := fun α => Mv_OB h hP hπ₀ hB hsm hsB hm α (P := P)
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have e : (fun η => Mv P π₀ H (cmb sv u) m i η * Mv P π₀ H (cmb sv u) m j η) = fun η =>
      ∑ p ∈ (univ : Finset β) ×ˢ (univ : Finset β),
        (u p.1 * u p.2) * (Mv P π₀ H sv m (i, p.1) η * Mv P π₀ H sv m (j, p.2) η) := by
    funext η
    rw [Finset.sum_product, Mv_cmb h hP hπ₀ hB hsm hsB, Mv_cmb h hP hπ₀ hB hsm hsB, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  rw [MMv, e, dcond_sum h.hK hP hL _ (fun p _ => (EGf.of_OB ((hM _).mul (hM _))).const_mul _), Finset.sum_product]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => dcond_const_mul h.hK hP hL _ _ _ _

lemma Hm_cmb (l : ℕ) (i j : κ) (ω : Branch M r) :
    Hm P π₀ H (cmb sv u) l ω i j = ∑ b, ∑ c, u b * u c * Hm P π₀ H sv l ω (i, b) (j, c) := by
  have e1 : ∑ m ∈ Ioc l r, MMv P π₀ H (cmb sv u) l m i j ω =
      ∑ b, ∑ c, u b * u c * ∑ m ∈ Ioc l r, MMv P π₀ H sv l m (i, b) (j, c) ω := by
    rw [Finset.sum_congr rfl fun m hm => MMv_cmb h hP hπ₀ hB hsm hsB u l (Finset.mem_Ioc.1 hm).2 i j ω, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
  simp only [Hm]
  rw [e1, Qv_cmb h hP hπ₀ hB hsm hsB, Mv_cmb h hP hπ₀ hB hsm hsB, Mv_cmb h hP hπ₀ hB hsm hsB, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [mul_sub, Finset.mul_sum]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun m _ => by ring
  · ring

lemma Hm_cmb_sq (l : ℕ) (ω : Branch M r) :
    ∑ i, ∑ j, Hm P π₀ H (cmb sv u) l ω i j ^ 2 ≤ (∑ b, u b ^ 2) ^ 2 * ∑ α, ∑ γ, Hm P π₀ H sv l ω α γ ^ 2 := by
  have h1 : ∀ i j, Hm P π₀ H (cmb sv u) l ω i j ^ 2 ≤
      (∑ b, u b ^ 2) ^ 2 * ∑ b, ∑ c, Hm P π₀ H sv l ω (i, b) (j, c) ^ 2 := fun i j => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (β × β)) (fun p => u p.1 * u p.2)
      fun p => Hm P π₀ H sv l ω (i, p.1) (j, p.2)
    simp only [Fintype.sum_prod_type] at hcs
    rw [Hm_cmb h hP hπ₀ hB hsm hsB]
    refine hcs.trans (le_of_eq ?_)
    congr 1
    rw [pow_two (∑ b, u b ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans (le_of_eq ?_)
  simp only [← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- `Ẽ‖H_l^u‖_F² ≤ |u|⁴ Ẽ‖H_l‖_F²`. -/
theorem HtA_comb_le {l : ℕ} (hl : l ≤ r) {B' : ℝ} (hB' : 0 ≤ B') (hcB : ∀ x, ∑ i, cmb sv u i x ^ 2 ≤ B') :
    tlt P (lfE π₀ H) (fun ω => ∑ i, ∑ j, Hm P π₀ H (cmb sv u) l ω i j ^ 2) ≤
      (∑ b, u b ^ 2) ^ 2 * tlt P (lfE π₀ H) (fun ω => ∑ α, ∑ γ, Hm P π₀ H sv l ω α γ ^ 2) := by
  have hcm : ∀ i, Measurable (cmb sv u i) := fun i => Finset.measurable_sum _ fun b _ => (hsm _).const_mul _
  obtain ⟨C, hC⟩ := frob_OB h hP hπ₀ hB' hcm hcB fun α β => Hm_OB h hP hπ₀ hB' hcm hcB hl α β (P := P)
  obtain ⟨D, hD⟩ := frob_OB h hP hπ₀ hB hsm hsB fun α β => Hm_OB h hP hπ₀ hB hsm hsB hl α β (P := P)
  exact (h.tlt_mono hP hπ₀ hC (hD.const_mul _) fun ω => Hm_cmb_sq h hP hπ₀ hB hsm hsB u l ω).trans
    (le_of_eq (tlt_const_mul _ _ _))

end Comb

end GaussianComparison.Cascade
