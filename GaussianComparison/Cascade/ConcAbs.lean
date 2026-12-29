/-
Paper V, `app:conc`, proof of `thm:conc_k` in the abstract form: Step 2 averaged over the outer variable (`avg_var`),
the identity `Ẽ q_l = 4 Ẽ tr(H_l C_l)` (`tlt_ql`), and the block bound for one direction (`conc_abs`).
-/
import GaussianComparison.Cascade.BLvar
import GaussianComparison.Cascade.ConcBlocks

open Finset Real MeasureTheory Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

section Abs

variable {N S κ : Type*} [Fintype N] [MeasurableSpace S] [Fintype κ] [DecidableEq κ] {r : ℕ}
  {P : ℕ → Measure (N → ℝ)} {H : Branch (N → ℝ) r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {σ : κ → S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hσm : ∀ i, Measurable (σ i)) (hσB : ∀ s, ∑ i, σ i s ^ 2 ≤ B)

/-- `Ẽ f` for a function of one replica. -/
def TT (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (f : Branch (N → ℝ) r × S → ℝ) : ℝ :=
  tlt P (lfE π₀ H) (av π₀ H f)

section Basic

include h hP hπ₀

lemma pot_bd : ∃ A c : ℝ, ∀ (τ : S) (ω : Branch (N → ℝ) r), |pot P π₀ H τ ω| ≤ A + c * ∑ i, ‖ω i‖ := by
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  have hW := lgW_lip h.hK hP hL (Finset.Subset.refl (Icc 1 r))
  refine ⟨C₀ + |lgW P (lfE π₀ H) (Icc 1 r) 0| + |lfE π₀ H 0|, K + KW r K + K, fun τ ω => ?_⟩
  have e : pot P π₀ H τ ω = H ω τ + lgW P (lfE π₀ H) (Icc 1 r) ω - lfE π₀ H ω := by
    have := pot_eq (P := P) (lfE π₀ H) ω
    simp only [pot]; linarith
  rw [e]
  have a1 := h.abs_le ω τ
  have a2 := hW.abs_le ω
  have a3 := hL.abs_le ω
  have a4 := abs_sub (H ω τ + lgW P (lfE π₀ H) (Icc 1 r) ω) (lfE π₀ H ω)
  have a5 := abs_add_le (H ω τ) (lgW P (lfE π₀ H) (Icc 1 r) ω)
  linarith

lemma pot_meas : Measurable (Function.uncurry fun (ω : Branch (N → ℝ) r) (τ : S) => pot P π₀ H τ ω) := by
  have hL := h.lfE_lip (π₀ := π₀) hπ₀
  refine h.meas.sub ((Finset.measurable_sum _ fun l hl => ?_).const_mul _)
  exact ((hL.xrec h.hK hP (r - l) (Nat.sub_le _ _)).continuous.measurable).comp measurable_fst

lemma pot_int {C : ℝ} {f : Branch (N → ℝ) r × S → ℝ} (hf : OB C f) :
    Integrable (fun x : Branch (N → ℝ) r × S => exp (pot P π₀ H x.2 x.1) * f x) ((brLaw P r).prod π₀) := by
  have := brLaw_prob (r := r) hP
  obtain ⟨A, c, hb⟩ := pot_bd h hP hπ₀
  have hi : Integrable (fun x : Branch (N → ℝ) r × S => (exp A * exp (c * ∑ i, ‖x.1 i‖)) * C) ((brLaw P r).prod π₀) :=
    ((integrable_exp_sum hP c).const_mul (exp A)).mul_prod (integrable_const C)
  refine hi.mono' (((pot_meas h hP hπ₀).exp).mul hf.1).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), ← exp_add]
  exact mul_le_mul (exp_le_exp.2 ((le_abs_self _).trans (hb _ _))) (hf.2 _) (abs_nonneg _) (exp_pos _).le

/-- `Ẽ f = ∫ π(dτ) ∫ dγ(ω) e^{pot(ω,τ)} f(ω, τ)`. -/
lemma TT_eq {C : ℝ} {f : Branch (N → ℝ) r × S → ℝ} (hf : OB C f) :
    TT P π₀ H f = ∫ τ, (∫ ω, exp (pot P π₀ H τ ω) * f (ω, τ) ∂brLaw P r) ∂π₀ := by
  have := brLaw_prob (r := r) hP
  rw [← integral_prod_symm (f := fun x : Branch (N → ℝ) r × S => exp (pot P π₀ H x.2 x.1) * f x) (pot_int h hP hπ₀ hf),
    integral_prod _ (pot_int h hP hπ₀ hf), TT, tlt_exp]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [h.av_eq hπ₀, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  have e : pot P π₀ H s ω = lgW P (lfE π₀ H) (Icc 1 r) ω + (H ω s - lfE π₀ H ω) := by
    have := pot_eq (P := P) (lfE π₀ H) ω
    simp only [pot]; linarith
  rw [e, exp_add]; ring

lemma pot_exp_int (τ : S) : Integrable (fun ω => exp (pot P π₀ H τ ω)) (brLaw P r) := by
  obtain ⟨A, c, hb⟩ := pot_bd h hP hπ₀
  refine ((integrable_exp_sum hP c).const_mul (exp A)).mono'
    ((pot_meas h hP hπ₀).comp measurable_prodMk_right).exp.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  exact exp_le_exp.2 ((le_abs_self _).trans (hb _ _))

lemma pot_tilt (τ : S) (f : Branch (N → ℝ) r → ℝ) :
    ∫ ω, exp (pot P π₀ H τ ω) * f ω ∂brLaw P r =
      (∫ ω, exp (pot P π₀ H τ ω) ∂brLaw P r) * ∫ ω, f ω ∂(brLaw P r).tilted (pot P π₀ H τ) := by
  have := brLaw_prob (r := r) hP
  have hZ := integral_exp_pos (pot_exp_int h hP hπ₀ τ)
  rw [integral_tilted, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]; field_simp

variable {C D : ℝ} {f g : Branch (N → ℝ) r × S → ℝ}

lemma TT_add (hf : OB C f) (hg : OB D g) : TT P π₀ H (fun x => f x + g x) = TT P π₀ H f + TT P π₀ H g := by
  rw [TT, TT, TT, ← h.tlt_add hP hπ₀ (hf.av h hπ₀) (hg.av h hπ₀)]
  congr 1; funext ω
  have := tilted_prob hπ₀ (h.int (π₀ := π₀)) ω
  exact integral_add (OB.integrable (C := C) ⟨hf.1.comp measurable_prodMk_left, fun s => hf.2 _⟩ _)
    (OB.integrable (C := D) ⟨hg.1.comp measurable_prodMk_left, fun s => hg.2 _⟩ _)

lemma TT_const_mul (c : ℝ) (f : Branch (N → ℝ) r × S → ℝ) : TT P π₀ H (fun x => c * f x) = c * TT P π₀ H f := by
  rw [TT, TT, ← tlt_const_mul]
  congr 1; funext ω; exact integral_const_mul _ _

lemma TT_const (c : ℝ) : TT P π₀ H (fun _ => c) = c := by
  have : av π₀ H (fun _ : Branch (N → ℝ) r × S => c) = fun _ => c := funext fun ω => by
    have := tilted_prob hπ₀ (h.int (π₀ := π₀)) ω
    simp [av]
  rw [TT, this, h.tlt_const hP hπ₀]

lemma TT_mono (hf : OB C f) (hg : OB D g) (hle : ∀ x, f x ≤ g x) : TT P π₀ H f ≤ TT P π₀ H g := by
  refine h.tlt_mono hP hπ₀ (hf.av h hπ₀) (hg.av h hπ₀) fun ω => ?_
  have := tilted_prob hπ₀ (h.int (π₀ := π₀)) ω
  exact integral_mono (OB.integrable (C := C) ⟨hf.1.comp measurable_prodMk_left, fun s => hf.2 _⟩ _)
    (OB.integrable (C := D) ⟨hg.1.comp measurable_prodMk_left, fun s => hg.2 _⟩ _) fun s => hle _

lemma TT_sum {ι : Type*} (I : Finset ι) {f : ι → Branch (N → ℝ) r × S → ℝ} {C : ι → ℝ} (hf : ∀ i ∈ I, OB (C i) (f i)) :
    TT P π₀ H (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, TT P π₀ H (f i) := by
  simp only [TT]
  rw [← h.tlt_sum hP hπ₀ I fun i hi => (hf i hi).av h hπ₀]
  congr 1; funext ω
  have := tilted_prob hπ₀ (h.int (π₀ := π₀)) ω
  exact integral_finsetSum _ fun i hi =>
    OB.integrable (C := C i) ⟨(hf i hi).1.comp measurable_prodMk_left, fun s => (hf i hi).2 _⟩ _

lemma TT_condB {l : ℕ} (hl : l ≤ r) (hf : OB C f) : TT P π₀ H f = tlt P (lfE π₀ H) (condB P π₀ H l f) := by
  have ha := hf.av h hπ₀
  have := tilt_tower h.hK hP (h.lfE_lip hπ₀) (ψ := fun _ => 1) ha.1 measurable_const ha.2 (D := 1) (fun _ => by simp)
    hl (fun _ _ _ => rfl)
  simp only [one_mul] at this
  exact this.symm

end Basic

/-- A factor depending on the marks up to depth `l` is frozen by the conditioning. -/
lemma condB_upTo {l : ℕ} {G : Branch (N → ℝ) r → Branch (N → ℝ) r × S → ℝ}
    (hG : ∀ ω₁ ω₂ : Branch (N → ℝ) r, (∀ i : Fin (r + 1), (i : ℕ) ≤ l → ω₁ i = ω₂ i) → G ω₁ = G ω₂) (ω : Branch (N → ℝ) r) :
    condB P π₀ H l (fun x => G x.1 x) ω = condB P π₀ H l (G ω) ω := by
  unfold condB
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  dsimp only
  rw [hG (spl ω ω' l) ω fun i hi => spl_le ω ω' hi]

variable (inn : N → Prop) [DecidablePred inn]

include h hP hπ₀ hB hσm hσB in
/-- **Step 2 averaged over `τ`** (`eq:BL`): if the conditional mean of `𝒜` does not depend on `τ`, then
`Var(𝒜) ≤ Ẽ 𝒬`. -/
theorem avg_var (hPg : P = fun _ => gaussV (E := N) 1)
    (hcvx : ∀ s, ConvexOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s + 1 / 2 * Nq inn r ω)
    (hccv : ∀ s, ConcaveOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s) (d : ℝ) {I : Finset ℕ} (hI : I ⊆ range (r + 1))
    {ā : ℝ} (hinv : ∀ᵐ τ ∂π₀, ∫ ω, AI P π₀ H σ d I (ω, τ) ∂(brLaw P r).tilted (pot P π₀ H τ) = ā) :
    TT P π₀ H (fun x => AI P π₀ H σ d I x ^ 2) - TT P π₀ H (AI P π₀ H σ d I) ^ 2 ≤ TT P π₀ H (QI P π₀ H σ I) := by
  have hpr := brLaw_prob (r := r) hP
  have oA : OB (|dl r| * ∑ l ∈ I, (|d| + 4 * B)) (AI P π₀ H σ d I) :=
    (OB.sum I fun l hl => Lf_OB h hP hπ₀ hB hσm hσB d (by have := Finset.mem_range.1 (hI hl); omega)).const_mul (dl r)
  have oQ : OB (|dl r| * ∑ l ∈ I, (16 * B * B)) (QI P π₀ H σ I) :=
    (OB.sum I fun l hl => ql_OB h hP hπ₀ hB hσm hσB (by have := Finset.mem_range.1 (hI hl); omega)).const_mul (dl r)
  obtain ⟨C2, oA2⟩ : ∃ C2, OB C2 fun x => AI P π₀ H σ d I x ^ 2 := ⟨_, by simpa only [pow_two] using oA.mul oA⟩
  set Z : S → ℝ := fun τ => ∫ ω, exp (pot P π₀ H τ ω) ∂brLaw P r
  have hZ0 : ∀ τ, 0 < Z τ := fun τ => integral_exp_pos (pot_exp_int h hP hπ₀ τ)
  have iZ : Integrable Z π₀ := by
    have := (pot_int h hP hπ₀ (OB.const (1 : ℝ))).integral_prod_right
    simpa only [mul_one] using this
  have hZ1 : ∫ τ, Z τ ∂π₀ = 1 := by
    have := TT_eq h hP hπ₀ (OB.const (1 : ℝ))
    rw [TT_const h hP hπ₀] at this
    simp only [mul_one] at this
    exact this.symm
  have hA1 : TT P π₀ H (AI P π₀ H σ d I) = ā := by
    rw [TT_eq h hP hπ₀ oA]
    have : ∫ τ, (∫ ω, exp (pot P π₀ H τ ω) * AI P π₀ H σ d I (ω, τ) ∂brLaw P r) ∂π₀ = ∫ τ, Z τ * ā ∂π₀ := by
      refine integral_congr_ae ?_
      filter_upwards [hinv] with τ hτ
      rw [pot_tilt h hP hπ₀ τ (fun ω => AI P π₀ H σ d I (ω, τ)), hτ]
    rw [this, integral_mul_const, hZ1, one_mul]
  rw [hA1, TT_eq h hP hπ₀ oA2, TT_eq h hP hπ₀ oQ]
  have i2 := (pot_int h hP hπ₀ oA2).integral_prod_right
  have iQ := (pot_int h hP hπ₀ oQ).integral_prod_right
  have e1 : ā ^ 2 = ∫ τ, Z τ * ā ^ 2 ∂π₀ := by rw [integral_mul_const, hZ1, one_mul]
  rw [e1, ← integral_sub i2 (iZ.mul_const _)]
  refine integral_mono_ae (i2.sub (iZ.mul_const _)) iQ ?_
  filter_upwards [hinv] with τ hτ
  have hv := var_given inn h hπ₀ hB hσm hσB hPg hP hcvx hccv d hI τ
  rw [hτ] at hv
  rw [pot_tilt h hP hπ₀ τ (fun ω => AI P π₀ H σ d I (ω, τ) ^ 2), pot_tilt h hP hπ₀ τ (fun ω => QI P π₀ H σ I (ω, τ)),
    ← mul_sub]
  exact mul_le_mul_of_nonneg_left hv (hZ0 τ).le

include h hP hπ₀ hB in
/-- `Ẽ[(s_α − M_α)(s_β − M_β) | 𝒢_l] = C_l(α, β)`. -/
lemma condB_cov {sv : κ → Branch (N → ℝ) r × S → ℝ} (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ B)
    {l : ℕ} (hl : l ≤ r) (α β : κ) (ω : Branch (N → ℝ) r) :
    condB P π₀ H l (fun x => (sv α x - Mv P π₀ H sv l α ω) * (sv β x - Mv P π₀ H sv l β ω)) ω =
      Cm P π₀ H sv l ω α β := by
  have := h.brM_prob hP hπ₀ hl ω
  have o := fun i => sv_OB h hP hπ₀ hB hsm hsB i
  have i1 := (o α).integrable (brM P π₀ H l ω)
  have i2 := (o β).integrable (brM P π₀ H l ω)
  have i12 := ((o α).mul (o β)).integrable (brM P π₀ H l ω)
  have m1 : Mv P π₀ H sv l α ω = ∫ x, sv α x ∂brM P π₀ H l ω := h.condB_eq_int hP hπ₀ l ω (o α)
  have m2 : Mv P π₀ H sv l β ω = ∫ x, sv β x ∂brM P π₀ H l ω := h.condB_eq_int hP hπ₀ l ω (o β)
  have q : Qv P π₀ H sv l α β ω = ∫ x, sv α x * sv β x ∂brM P π₀ H l ω := h.condB_eq_int hP hπ₀ l ω ((o α).mul (o β))
  simp only [Cm]
  generalize Mv P π₀ H sv l α ω = a at *
  generalize Mv P π₀ H sv l β ω = b at *
  have oD : ∀ (i : κ) (c : ℝ), OB (√B + |c|) fun x : Branch (N → ℝ) r × S => sv i x - c := fun i c =>
    ⟨(hsm i).sub_const _, fun x => (abs_sub _ _).trans (add_le_add ((o i).2 x) le_rfl)⟩
  rw [h.condB_eq_int hP hπ₀ l ω ((oD α a).mul (oD β b)), q]
  have ex : ∀ x : Branch (N → ℝ) r × S, (sv α x - a) * (sv β x - b) = sv α x * sv β x - b * sv α x - a * sv β x + a * b :=
    fun x => by ring
  have j1 : Integrable (fun x => sv α x * sv β x - b * sv α x) (brM P π₀ H l ω) := i12.sub (i1.const_mul b)
  have j2 : Integrable (fun x => sv α x * sv β x - b * sv α x - a * sv β x) (brM P π₀ H l ω) := j1.sub (i2.const_mul a)
  simp only [ex]
  rw [integral_add j2 (integrable_const _), integral_sub j1 (i2.const_mul a), integral_sub i12 (i1.const_mul b),
    integral_const_mul, integral_const_mul, ← m1, ← m2]
  simp only [integral_const, probReal_univ, one_smul]
  ring

include h hP hπ₀ hB hσm hσB in
/-- `Ẽ[(2(s − M_l))ᵀ X (2(s − M_l)) | 𝒢_l] = 4 tr(X C_l)` for a fixed matrix `X`. -/
lemma condB_quad {l : ℕ} (hl : l ≤ r) (X : κ → κ → ℝ) (ω : Branch (N → ℝ) r) :
    condB P π₀ H l (fun x => qf X fun i => 2 * (svS σ i x - Mv P π₀ H (svS σ) l i ω)) ω =
      4 * ∑ α, ∑ β, X α β * Cm P π₀ H (svS σ) l ω α β := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  have hc := fun p : κ × κ => condB_cov h hP hπ₀ hB hsm hsB hl p.1 p.2 ω
  generalize hmg : (fun i => Mv P π₀ H (svS σ) l i ω) = m at *
  have hmi : ∀ i, Mv P π₀ H (svS σ) l i ω = m i := fun i => by rw [← hmg]
  simp only [hmi] at hc ⊢
  have e1 : (fun x : Branch (N → ℝ) r × S => qf X fun i => 2 * (svS σ i x - m i)) = fun x =>
      ∑ p ∈ (univ : Finset (κ × κ)), (4 * X p.1 p.2) * ((svS σ p.1 x - m p.1) * (svS σ p.2 x - m p.2)) := by
    funext x
    simp only [qf, ← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have oD : ∀ i, OB (√B + |m i|) fun x : Branch (N → ℝ) r × S => svS σ i x - m i := fun i =>
    ⟨(hsm i).sub_const _, fun x => (abs_sub _ _).trans (add_le_add ((sv_OB h hP hπ₀ hB hsm hsB i).2 x) le_rfl)⟩
  have hCD : ∀ i, √B + |m i| ≤ ∑ i, (√B + |m i|) := fun i =>
    Finset.single_le_sum (f := fun i => √B + |m i|) (fun _ _ => by positivity) (mem_univ i)
  have oDD := fun p : κ × κ => ((oD p.1).mono' (hCD _)).mul ((oD p.2).mono' (hCD _))
  rw [e1, condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) univ (fun p : κ × κ => 4 * X p.1 p.2)
    (g := fun p x => (svS σ p.1 x - m p.1) * (svS σ p.2 x - m p.2)) (fun p _ => (oDD p).nice h) l ω]
  simp only [hc]
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring

include h hP hπ₀ hB hσm hσB in
/-- `Ẽ q_l = 4 Ẽ tr(H_l C_l)`. -/
theorem tlt_ql {l : ℕ} (hl : l ≤ r) : TT P π₀ H (ql P π₀ H σ l) =
    4 * tlt P (lfE π₀ H) (fun ω => ∑ α, ∑ β, Hm P π₀ H (svS σ) l ω α β * Cm P π₀ H (svS σ) l ω α β) := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  rw [TT_condB h hP hπ₀ hl (ql_OB h hP hπ₀ hB hσm hσB hl), ← tlt_const_mul]
  congr 1; funext ω
  have hM : ∀ i, ∀ ω₁ ω₂ : Branch (N → ℝ) r, (∀ j : Fin (r + 1), (j : ℕ) ≤ l → ω₁ j = ω₂ j) →
      Mv P π₀ H (svS σ) l i ω₁ = Mv P π₀ H (svS σ) l i ω₂ := fun i => Mv_upTo h hP hπ₀ hB hsm hsB l i
  have hcB : ∀ (g : Branch (N → ℝ) r × S → ℝ) (ω₁ ω₂ : Branch (N → ℝ) r),
      (∀ j : Fin (r + 1), (j : ℕ) ≤ l → ω₁ j = ω₂ j) → condB P π₀ H l g ω₁ = condB P π₀ H l g ω₂ := fun g ω₁ ω₂ e => by
    rw [condB_eq, condB_eq]; exact dcond_upTo _ l ω₁ ω₂ e
  have hHm : ∀ ω₁ ω₂ : Branch (N → ℝ) r, (∀ j : Fin (r + 1), (j : ℕ) ≤ l → ω₁ j = ω₂ j) →
      Hm P π₀ H (svS σ) l ω₁ = Hm P π₀ H (svS σ) l ω₂ := fun ω₁ ω₂ e => by
    funext α β
    simp only [Hm, Qv, MMv]
    rw [hcB _ ω₁ ω₂ e, hM α ω₁ ω₂ e, hM β ω₁ ω₂ e, Finset.sum_congr rfl fun i _ =>
      dcond_upTo (P := P) (L := lfE π₀ H) _ l ω₁ ω₂ e]
  refine Eq.trans ?_ (condB_quad h hP hπ₀ hB hσm hσB hl (Hm P π₀ H (svS σ) l ω) ω)
  refine (condB_upTo (G := fun ω₁ x => qf (Hm P π₀ H (svS σ) l ω₁) fun i =>
    2 * (svS σ i x - Mv P π₀ H (svS σ) l i ω₁)) (fun ω₁ ω₂ e => ?_) ω)
  funext x
  have e2 : (fun i => 2 * (svS σ i x - Mv P π₀ H (svS σ) l i ω₁)) =
      fun i => 2 * (svS σ i x - Mv P π₀ H (svS σ) l i ω₂) := funext fun i => by rw [hM i ω₁ ω₂ e]
  simp only [e2, hHm ω₁ ω₂ e]

/-! ### The quantities of the block argument -/

/-- `c_l = Ẽ L_l`. -/
def cL (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (d : ℝ) (l : ℕ) : ℝ :=
  TT P π₀ H (Lf P π₀ H (svS σ) d l)

/-- `Cov(L_l, L_{l'})`. -/
def KL (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (d : ℝ) (l l' : ℕ) : ℝ :=
  TT P π₀ H fun x => (Lf P π₀ H (svS σ) d l x - cL P π₀ H σ d l) * (Lf P π₀ H (svS σ) d l' x - cL P π₀ H σ d l')

/-- `g_l = Ẽ|M_l|²`. -/
def gM (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (l : ℕ) : ℝ :=
  tlt P (lfE π₀ H) (fun ω => ∑ α, Mv P π₀ H (svS σ) l α ω ^ 2)

/-- `Ẽ‖C_l‖_F²`. -/
def CtA (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (l : ℕ) : ℝ :=
  tlt P (lfE π₀ H) (fun ω => ∑ α, ∑ β, Cm P π₀ H (svS σ) l ω α β ^ 2)

/-- `Ẽ‖H_l‖_F²`. -/
def HtA (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (l : ℕ) : ℝ :=
  tlt P (lfE π₀ H) (fun ω => ∑ α, ∑ β, Hm P π₀ H (svS σ) l ω α β ^ 2)

/-- `Ẽ tr(H_l C_l)`. -/
def HCA (P : ℕ → Measure (N → ℝ)) (π₀ : Measure S) (H : Branch (N → ℝ) r → S → ℝ) (σ : κ → S → ℝ) (l : ℕ) : ℝ :=
  tlt P (lfE π₀ H) (fun ω => ∑ α, ∑ β, Hm P π₀ H (svS σ) l ω α β * Cm P π₀ H (svS σ) l ω α β)

lemma tlt_nonneg_of (L : Branch (N → ℝ) r → ℝ) {φ : Branch (N → ℝ) r → ℝ} (h0 : ∀ ω, 0 ≤ φ ω) : 0 ≤ tlt P L φ := by
  rw [tlt_exp]; exact integral_nonneg fun ω => mul_nonneg (exp_pos _).le (h0 ω)

section Blocks

include h hP hπ₀ hB hσm hσB

lemma Lfc_OB (d : ℝ) {l : ℕ} (hl : l ≤ r) (c : ℝ) :
    OB (|d| + 4 * B + |c|) fun x => Lf P π₀ H (svS σ) d l x - c :=
  ⟨(Lf_OB h hP hπ₀ hB hσm hσB d hl).1.sub_const _, fun x =>
    (abs_sub _ _).trans (add_le_add ((Lf_OB h hP hπ₀ hB hσm hσB d hl).2 x) le_rfl)⟩

lemma KL_exp (d : ℝ) {l l' : ℕ} (hl : l ≤ r) (hl' : l' ≤ r) : KL P π₀ H σ d l l' =
    TT P π₀ H (fun x => Lf P π₀ H (svS σ) d l x * Lf P π₀ H (svS σ) d l' x) - cL P π₀ H σ d l * cL P π₀ H σ d l' := by
  have o1 := Lf_OB h hP hπ₀ hB hσm hσB d hl
  have o2 := Lf_OB h hP hπ₀ hB hσm hσB d hl'
  have hc : TT P π₀ H (Lf P π₀ H (svS σ) d l) = cL P π₀ H σ d l := rfl
  have hc' : TT P π₀ H (Lf P π₀ H (svS σ) d l') = cL P π₀ H σ d l' := rfl
  unfold KL
  generalize cL P π₀ H σ d l = c at *
  generalize cL P π₀ H σ d l' = c' at *
  have e : (fun x => (Lf P π₀ H (svS σ) d l x - c) * (Lf P π₀ H (svS σ) d l' x - c')) = fun x =>
      (Lf P π₀ H (svS σ) d l x * Lf P π₀ H (svS σ) d l' x + ((-c') * Lf P π₀ H (svS σ) d l x +
        (-c) * Lf P π₀ H (svS σ) d l' x)) + c * c' := funext fun x => by ring
  rw [e, TT_add h hP hπ₀ ((o1.mul o2).add ((o1.const_mul _).add (o2.const_mul _))) (OB.const _),
    TT_add h hP hπ₀ (o1.mul o2) ((o1.const_mul _).add (o2.const_mul _)),
    TT_add h hP hπ₀ (o1.const_mul _) (o2.const_mul _), TT_const_mul h hP hπ₀, TT_const_mul h hP hπ₀,
    TT_const h hP hπ₀, hc, hc']
  ring

omit h hP hπ₀ hB hσm hσB in
lemma KL_symm (d : ℝ) (l l' : ℕ) : KL P π₀ H σ d l l' = KL P π₀ H σ d l' l := by
  exact congrArg (TT P π₀ H) (funext fun x => mul_comm _ _)

lemma gM_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) : gM P π₀ H σ a ≤ gM P π₀ H σ b := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  have h1 : ∀ α, tlt P (lfE π₀ H) (fun ω => Mv P π₀ H (svS σ) a α ω ^ 2) ≤
      tlt P (lfE π₀ H) (fun ω => Mv P π₀ H (svS σ) b α ω ^ 2) := fun α => by
    have := tlt_Mdiff h hP hπ₀ hB hsm hsB hab hb α (P := P)
    have h0 := tlt_nonneg_of (P := P) (lfE π₀ H)
      (φ := fun ω => (Mv P π₀ H (svS σ) b α ω - Mv P π₀ H (svS σ) a α ω) ^ 2) fun ω => sq_nonneg _
    linarith
  have o1 : ∀ l ≤ r, ∀ α, OB (√B * √B) fun ω => Mv P π₀ H (svS σ) l α ω ^ 2 := fun l hl α => by
    have := (Mv_OB h hP hπ₀ hB hsm hsB hl α (P := P)).mul (Mv_OB h hP hπ₀ hB hsm hsB hl α (P := P))
    simpa [pow_two] using this
  unfold gM
  rw [h.tlt_sum hP hπ₀ univ fun α _ => o1 a (hab.trans hb) α, h.tlt_sum hP hπ₀ univ fun α _ => o1 b hb α]
  exact Finset.sum_le_sum fun α _ => h1 α

lemma gM_le {l : ℕ} (hl : l ≤ r) : gM P π₀ H σ l ≤ B := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  have o : OB (∑ _α : κ, √B * √B) fun ω => ∑ α, Mv P π₀ H (svS σ) l α ω ^ 2 := OB.sum _ fun α _ => by
    have := (Mv_OB h hP hπ₀ hB hsm hsB hl α (P := P)).mul (Mv_OB h hP hπ₀ hB hsm hsB hl α (P := P))
    simpa [pow_two] using this
  have := h.tlt_mono hP hπ₀ o (OB.const B) (ψ := fun _ => B) fun ω => sum_Mv_sq_le h hP hπ₀ hB hsm hsB hl ω
  rwa [h.tlt_const hP hπ₀] at this

/-- Step 1 with the constant `c_l`. -/
lemma lev_le {l : ℕ} (hl : l ≤ r) {d : ℝ} (hσd : ∀ s, ∑ i, σ i s ^ 2 = d) :
    lev P π₀ H l (fun x y => (∑ i, svS σ i x * svS σ i y - cL P π₀ H σ d l) ^ 2) ≤ CtA P π₀ H σ l + KL P π₀ H σ d l l := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  refine (step1 h hP hπ₀ hB hsm hsB hl (fun x => hσd x.2) (cL P π₀ H σ d l)).trans (add_le_add le_rfl (le_of_eq ?_))
  have oS := (Lfc_OB h hP hπ₀ hB hσm hσB d hl (cL P π₀ H σ d l)).mul (Lfc_OB h hP hπ₀ hB hσm hσB d hl (cL P π₀ H σ d l))
  rw [KL, TT_condB h hP hπ₀ hl oS]
  refine congrArg (tlt P (lfE π₀ H)) (funext fun ω => ?_)
  refine ((condB_upTo (G := fun ω₁ x => (d - ∑ α, (svS σ α x - Mv P π₀ H (svS σ) l α ω₁) ^ 2 - cL P π₀ H σ d l) ^ 2)
    (fun ω₁ ω₂ e => by
      funext x
      rw [Finset.sum_congr rfl fun α _ => by rw [Mv_upTo h hP hπ₀ hB hsm hsB l α ω₁ ω₂ e]]) ω).symm).trans ?_
  refine congrArg (fun f => condB P π₀ H l f ω) (funext fun x => ?_)
  exact pow_two _

lemma CtA_le {l : ℕ} (hl : l ≤ r) : CtA P π₀ H σ l ≤ B ^ 2 := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  obtain ⟨C, hC⟩ := frob_OB h hP hπ₀ hB hsm hsB fun α β => Cm_OB h hP hπ₀ hB hsm hsB hl α β (P := P)
  have := h.tlt_mono hP hπ₀ hC (OB.const (B ^ 2)) (ψ := fun _ => B ^ 2) fun ω =>
    (Real.sqrt_le_left hB).1 (frob_Cm_le h hP hπ₀ hB hsm hsB hl ω)
  rwa [h.tlt_const hP hπ₀] at this

lemma CtA_HtA {l j : ℕ} (hl : l ≤ r) (hζ : 1 ≤ (j : ℝ) * zt r (l + 1)) : CtA P π₀ H σ l ≤ (j : ℝ) ^ 2 * HtA P π₀ H σ l := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  obtain ⟨C, hC⟩ := frob_OB h hP hπ₀ hB hsm hsB fun α β => Cm_OB h hP hπ₀ hB hsm hsB hl α β (P := P)
  obtain ⟨D, hD⟩ := frob_OB h hP hπ₀ hB hsm hsB fun α β => Hm_OB h hP hπ₀ hB hsm hsB hl α β (P := P)
  have hpt : ∀ ω, ∑ α, ∑ β, Cm P π₀ H (svS σ) l ω α β ^ 2 ≤ (j : ℝ) ^ 2 * ∑ α, ∑ β, Hm P π₀ H (svS σ) l ω α β ^ 2 := fun ω => by
    have h1 := zt_frob_Cm_le h hP hπ₀ hB hsm hsB hl ω (P := P)
    have s0 : 0 ≤ ∑ α, ∑ β, Cm P π₀ H (svS σ) l ω α β ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have s1 : 0 ≤ ∑ α, ∑ β, Hm P π₀ H (svS σ) l ω α β ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : √(∑ α, ∑ β, Cm P π₀ H (svS σ) l ω α β ^ 2) ≤ j * √(∑ α, ∑ β, Hm P π₀ H (svS σ) l ω α β ^ 2) := by
      have a1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) j)
      have a2 := mul_le_mul_of_nonneg_right hζ (Real.sqrt_nonneg (∑ α, ∑ β, Cm P π₀ H (svS σ) l ω α β ^ 2))
      rw [one_mul] at a2; linarith
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt s0, mul_pow, Real.sq_sqrt s1] at h3
  exact (h.tlt_mono hP hπ₀ hC (hD.const_mul ((j : ℝ) ^ 2)) hpt).trans (le_of_eq (tlt_const_mul _ _ _))

lemma HCA_HtA {l j : ℕ} (hl : l ≤ r) (hζ : 1 ≤ (j : ℝ) * zt r (l + 1)) : HCA P π₀ H σ l ≤ (j : ℝ) * HtA P π₀ H σ l := by
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  choose C1 h1 using fun α β => Hm_OB h hP hπ₀ hB hsm hsB hl α β (P := P)
  choose C2 h2 using fun α β => Cm_OB h hP hπ₀ hB hsm hsB hl α β (P := P)
  have hC := OB.sum univ fun α _ => OB.sum univ fun β _ => (h1 α β).mul (h2 α β)
  obtain ⟨D, hD⟩ := frob_OB h hP hπ₀ hB hsm hsB fun α β => Hm_OB h hP hπ₀ hB hsm hsB hl α β (P := P)
  have hpt : ∀ ω, ∑ α, ∑ β, Hm P π₀ H (svS σ) l ω α β * Cm P π₀ H (svS σ) l ω α β ≤
      (j : ℝ) * ∑ α, ∑ β, Hm P π₀ H (svS σ) l ω α β ^ 2 := fun ω => by
    have h1 := frobQ_nonneg (fun α β => j * Hm P π₀ H (svS σ) l ω α β - Cm P π₀ H (svS σ) l ω α β) (Hm P π₀ H (svS σ) l ω)
      (fun w => by
        have e : (qf (fun α β => j * Hm P π₀ H (svS σ) l ω α β - Cm P π₀ H (svS σ) l ω α β) w) =
            j * qf (Hm P π₀ H (svS σ) l ω) w - qf (Cm P π₀ H (svS σ) l ω) w := by
          simp only [qf, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
        obtain ⟨b1, b2, b3, b4⟩ := Hm_bounds h hP hπ₀ hB hsm hsB hl w ω (P := P)
        have h1 := mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α := ℝ) j)
        have h2 := mul_le_mul_of_nonneg_right hζ b3
        rw [one_mul] at h2; rw [e]; linarith)
      (Hm_symm' h hP hπ₀ hB hsm hsB l ω)
      (fun w => by
        obtain ⟨b1, -, b3, -⟩ := Hm_bounds h hP hπ₀ hB hsm hsB hl w ω (P := P)
        exact (mul_nonneg (zt_nonneg _ _) b3).trans b1)
    have e : ∑ α, ∑ β, (j * Hm P π₀ H (svS σ) l ω α β - Cm P π₀ H (svS σ) l ω α β) * Hm P π₀ H (svS σ) l ω α β =
        j * ∑ α, ∑ β, Hm P π₀ H (svS σ) l ω α β ^ 2 -
          ∑ α, ∑ β, Hm P π₀ H (svS σ) l ω α β * Cm P π₀ H (svS σ) l ω α β := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [e] at h1; linarith
  exact (h.tlt_mono hP hπ₀ hC (hD.const_mul (j : ℝ)) hpt).trans (le_of_eq (tlt_const_mul _ _ _))

omit hB hσB in
lemma KL_diag {l : ℕ} (hl : l ≤ r) (hB : 0 ≤ B) (hσd : ∀ s, ∑ i, σ i s ^ 2 = B) : KL P π₀ H σ B l l ≤ 4 * B ^ 2 := by
  have hσB : ∀ s, ∑ i, σ i s ^ 2 ≤ B := fun s => (hσd s).le
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  have o := Lf_OB h hP hπ₀ hB hσm hσB B hl
  have h1 : KL P π₀ H σ B l l ≤ TT P π₀ H fun x => (Lf P π₀ H (svS σ) B l x + B) * (Lf P π₀ H (svS σ) B l x + B) := by
    have e : (fun x => (Lf P π₀ H (svS σ) B l x + B) * (Lf P π₀ H (svS σ) B l x + B)) = fun x =>
        (Lf P π₀ H (svS σ) B l x * Lf P π₀ H (svS σ) B l x + (2 * B) * Lf P π₀ H (svS σ) B l x) + B * B :=
      funext fun x => by ring
    have hc : TT P π₀ H (Lf P π₀ H (svS σ) B l) = cL P π₀ H σ B l := rfl
    rw [KL_exp h hP hπ₀ hB hσm hσB B hl hl, e, TT_add h hP hπ₀ ((o.mul o).add (o.const_mul _)) (OB.const _),
      TT_add h hP hπ₀ (o.mul o) (o.const_mul _), TT_const_mul h hP hπ₀, TT_const h hP hπ₀, hc]
    nlinarith [sq_nonneg (cL P π₀ H σ B l + B)]
  have oB' : OB (|B| + 4 * B + |B|) fun x => Lf P π₀ H (svS σ) B l x + B := o.add (OB.const B)
  have h2 := TT_mono h hP hπ₀ (oB'.mul oB') (OB.const (4 * B ^ 2)) (g := fun _ => 4 * B ^ 2) fun x => by
    obtain ⟨-, b1, b2⟩ := Lf_bounds h hP hπ₀ hsm hsB (fun x => hσd x.2)
      (fun a ha ω => sum_Mv_sq_le h hP hπ₀ hB hsm hsB ha ω) hl hl x
    nlinarith
  rw [TT_const h hP hπ₀] at h2
  exact h1.trans h2

omit hB hσB in
lemma KL_diff {l l' : ℕ} (hll : l ≤ l') (hl' : l' ≤ r) (hB : 0 ≤ B) (hσd : ∀ s, ∑ i, σ i s ^ 2 = B) :
    KL P π₀ H σ B l l + KL P π₀ H σ B l' l' - 2 * KL P π₀ H σ B l l' ≤ 16 * B * (gM P π₀ H σ l' - gM P π₀ H σ l) := by
  have hσB : ∀ s, ∑ i, σ i s ^ 2 ≤ B := fun s => (hσd s).le
  have hl := hll.trans hl'
  have hsm := svS_meas (r := r) h hP hπ₀ hB hσm hσB
  have hsB : ∀ x : Branch (N → ℝ) r × S, ∑ α, svS σ α x ^ 2 ≤ B := fun x => hσB x.2
  have o1 := Lf_OB h hP hπ₀ hB hσm hσB B hl
  have o2 := Lf_OB h hP hπ₀ hB hσm hσB B hl'
  have h1 : TT P π₀ H (fun x => (Lf P π₀ H (svS σ) B l x - Lf P π₀ H (svS σ) B l' x) ^ 2) ≤
      16 * B * (gM P π₀ H σ l' - gM P π₀ H σ l) := Ldiff h hP hπ₀ hB hsm hsB (fun x => hσd x.2) rfl hll hl' (P := P)
  have e : (fun x => (Lf P π₀ H (svS σ) B l x - Lf P π₀ H (svS σ) B l' x) ^ 2) = fun x =>
      (Lf P π₀ H (svS σ) B l x * Lf P π₀ H (svS σ) B l x + Lf P π₀ H (svS σ) B l' x * Lf P π₀ H (svS σ) B l' x) +
        (-2) * (Lf P π₀ H (svS σ) B l x * Lf P π₀ H (svS σ) B l' x) := funext fun x => by ring
  rw [e, TT_add h hP hπ₀ ((o1.mul o1).add (o2.mul o2)) ((o1.mul o2).const_mul _), TT_add h hP hπ₀ (o1.mul o1) (o2.mul o2),
    TT_const_mul h hP hπ₀] at h1
  rw [KL_exp h hP hπ₀ hB hσm hσB B hl hl, KL_exp h hP hπ₀ hB hσm hσB B hl' hl', KL_exp h hP hπ₀ hB hσm hσB B hl hl']
  nlinarith [sq_nonneg (cL P π₀ H σ B l - cL P π₀ H σ B l')]

/-- Step 2 as a bound on the sum of the covariances. -/
lemma KL_sum (hPg : P = fun _ => gaussV (E := N) 1)
    (hcvx : ∀ s, ConvexOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s + 1 / 2 * Nq inn r ω)
    (hccv : ∀ s, ConcaveOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s) (d : ℝ) {I : Finset ℕ} (hI : I ⊆ range (r + 1))
    {ā : ℝ} (hinv : ∀ᵐ τ ∂π₀, ∫ ω, AI P π₀ H σ d I (ω, τ) ∂(brLaw P r).tilted (pot P π₀ H τ) = ā) :
    ∑ l ∈ I, ∑ l' ∈ I, KL P π₀ H σ d l l' ≤ 4 * ((r + 1 : ℕ) : ℝ) * ∑ l ∈ I, HCA P π₀ H σ l := by
  have hv := avg_var h hP hπ₀ hB hσm hσB inn hPg hcvx hccv d hI hinv
  have hIr : ∀ l ∈ I, l ≤ r := fun l hl => by have := Finset.mem_range.1 (hI hl); omega
  have oL : ∀ l ∈ I, OB (|d| + 4 * B) (Lf P π₀ H (svS σ) d l) := fun l hl => Lf_OB h hP hπ₀ hB hσm hσB d (hIr l hl)
  have e1 : TT P π₀ H (AI P π₀ H σ d I) = dl r * ∑ l ∈ I, cL P π₀ H σ d l :=
    (TT_const_mul h hP hπ₀ _ _).trans (congrArg _ (TT_sum h hP hπ₀ I oL))
  have e2 : TT P π₀ H (fun x => AI P π₀ H σ d I x ^ 2) = dl r ^ 2 * ∑ l ∈ I, ∑ l' ∈ I,
      TT P π₀ H (fun x => Lf P π₀ H (svS σ) d l x * Lf P π₀ H (svS σ) d l' x) := by
    have e : (fun x => AI P π₀ H σ d I x ^ 2) = fun x => dl r ^ 2 * ∑ l ∈ I, ∑ l' ∈ I,
        Lf P π₀ H (svS σ) d l x * Lf P π₀ H (svS σ) d l' x := funext fun x => by
      simp only [AI]; rw [mul_pow, pow_two (∑ l ∈ I, _), Finset.sum_mul_sum]
    rw [e, TT_const_mul h hP hπ₀, TT_sum h hP hπ₀ I fun l hl => OB.sum I fun l' hl' => (oL l hl).mul (oL l' hl')]
    congr 1
    exact Finset.sum_congr rfl fun l hl => TT_sum h hP hπ₀ I fun l' hl' => (oL l hl).mul (oL l' hl')
  have e3 : TT P π₀ H (QI P π₀ H σ I) = dl r * ∑ l ∈ I, 4 * HCA P π₀ H σ l := by
    refine (TT_const_mul h hP hπ₀ _ _).trans (congrArg _ ?_)
    rw [TT_sum h hP hπ₀ I fun l hl => ql_OB h hP hπ₀ hB hσm hσB (hIr l hl)]
    exact Finset.sum_congr rfl fun l hl => tlt_ql h hP hπ₀ hB hσm hσB (hIr l hl)
  have e4 : ∑ l ∈ I, ∑ l' ∈ I, KL P π₀ H σ d l l' = ∑ l ∈ I, ∑ l' ∈ I,
      TT P π₀ H (fun x => Lf P π₀ H (svS σ) d l x * Lf P π₀ H (svS σ) d l' x) - (∑ l ∈ I, cL P π₀ H σ d l) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l' hl' => KL_exp h hP hπ₀ hB hσm hσB d (hIr l hl) (hIr l' hl')
  rw [e1, e2, e3, mul_pow, ← mul_sub, ← e4, ← Finset.mul_sum] at hv
  have hd := dl_pos r
  have hdN : dl r * ((r + 1 : ℕ) : ℝ) = 1 := by unfold dl; push_cast; exact inv_mul_cancel₀ (by positivity)
  have h5 : dl r * ∑ l ∈ I, ∑ l' ∈ I, KL P π₀ H σ d l l' ≤ 4 * ∑ l ∈ I, HCA P π₀ H σ l := by
    refine le_of_mul_le_mul_left ?_ hd
    calc _ = dl r ^ 2 * ∑ l ∈ I, ∑ l' ∈ I, KL P π₀ H σ d l l' := by ring
      _ ≤ _ := hv
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (r + 1))
  calc ∑ l ∈ I, ∑ l' ∈ I, KL P π₀ H σ d l l' = (dl r * ((r + 1 : ℕ) : ℝ)) * ∑ l ∈ I, ∑ l' ∈ I, KL P π₀ H σ d l l' := by
        rw [hdN, one_mul]
    _ = ((r + 1 : ℕ) : ℝ) * (dl r * ∑ l ∈ I, ∑ l' ∈ I, KL P π₀ H σ d l l') := by ring
    _ ≤ _ := h6
    _ = _ := by ring

omit hB hσB in
/-- **Steps 1–3 for one direction** (`eq:Wv`): on the sphere `Σ_i s_i² = d`, for `1 ≤ j`, `2j ≤ r + 1`,
`δ Σ_l E⟨(q − c_l)²⟩_l ≤ 26 d²/j + 9 j² δ Σ_l Ẽ‖H_l‖_F²`. -/
theorem conc_abs (hB : 0 ≤ B) (hσd : ∀ s, ∑ i, σ i s ^ 2 = B) (hPg : P = fun _ => gaussV (E := N) 1)
    (hcvx : ∀ s, ConvexOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s + 1 / 2 * Nq inn r ω)
    (hccv : ∀ s, ConcaveOn ℝ Set.univ fun ω : Branch (N → ℝ) r => H ω s)
    (hinv : ∀ I ⊆ range (r + 1), ∃ ā : ℝ, ∀ᵐ τ ∂π₀,
      ∫ ω, AI P π₀ H σ B I (ω, τ) ∂(brLaw P r).tilted (pot P π₀ H τ) = ā) {j : ℕ} (hj : 1 ≤ j) (hjN : 2 * j ≤ r + 1) :
      dl r * ∑ l ∈ range (r + 1), lev P π₀ H l (fun x y => (∑ i, svS σ i x * svS σ i y - cL P π₀ H σ B l) ^ 2) ≤
        26 * B ^ 2 / j + 9 * j ^ 2 * (dl r * ∑ l ∈ range (r + 1), HtA P π₀ H σ l) := by
  have hσB : ∀ s, ∑ i, σ i s ^ 2 ≤ B := fun s => (hσd s).le
  have hdr : dl r = ((r + 1 : ℕ) : ℝ)⁻¹ := by unfold dl; push_cast; rfl
  have hζ : ∀ l, r + 1 ≤ l * j → 1 ≤ (j : ℝ) * zt r (l + 1) := fun l hl => by
    have h1 : ((r : ℝ) + 1) ≤ l * j := by exact_mod_cast hl
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    simp only [zt, dl]; push_cast
    rw [show (j : ℝ) * (((l : ℝ) + 1) * ((r : ℝ) + 1)⁻¹) = (j * (l + 1)) / (r + 1) by rw [div_eq_mul_inv]; ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  have key := ConcBlocks.block_bound (N := r + 1) hj hjN hB
    (fun l => lev P π₀ H l (fun x y => (∑ i, svS σ i x * svS σ i y - cL P π₀ H σ B l) ^ 2))
    (CtA P π₀ H σ) (HtA P π₀ H σ) (HCA P π₀ H σ) (KL P π₀ H σ B) (fun l => gM P π₀ H σ (min l r))
    (fun a b hab => gM_mono h hP hπ₀ hB hσm hσB (min_le_min_right r hab) (min_le_right _ _))
    (fun l => tlt_nonneg_of _ fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun l => gM_le h hP hπ₀ hB hσm hσB (min_le_right _ _))
    (fun l hl => lev_le h hP hπ₀ hB hσm hσB (by omega) hσd)
    (fun l hl => CtA_le h hP hπ₀ hB hσm hσB (by omega))
    (fun l hl hlj => CtA_HtA h hP hπ₀ hB hσm hσB (by omega) (hζ l hlj))
    (fun l hl hlj => HCA_HtA h hP hπ₀ hB hσm hσB (by omega) (hζ l hlj))
    (fun l => tlt_nonneg_of _ fun ω => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun l hl => KL_diag h hP hπ₀ hσm (by omega) hB hσd)
    (fun l hl l' hl' => by
      have main : ∀ l ≤ r, ∀ l' ≤ r, l ≤ l' → KL P π₀ H σ B l l + KL P π₀ H σ B l' l' - 2 * KL P π₀ H σ B l l' ≤
          16 * B * |gM P π₀ H σ (min l r) - gM P π₀ H σ (min l' r)| := fun l hl l' hl' hll => by
        rw [min_eq_left hl, min_eq_left hl', abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (gM_mono h hP hπ₀ hB hσm hσB hll hl'))]
        exact KL_diff h hP hπ₀ hσm hll hl' hB hσd
      rcases le_total l l' with hll | hll
      · exact main l (by omega) l' (by omega) hll
      · have := main l' (by omega) l (by omega) hll
        rw [KL_symm B l l', abs_sub_comm]; linarith)
    (fun I hI => by
      obtain ⟨ā, hā⟩ := hinv I hI
      exact KL_sum h hP hπ₀ hB hσm hσB inn hPg hcvx hccv B hI hā)
  rw [← hdr] at key
  exact key

end Blocks

end Abs

end GaussianComparison.Cascade
