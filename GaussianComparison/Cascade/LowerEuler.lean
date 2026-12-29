/-
Paper V, `thm:lowerall_k`, Steps 1, 3 and 4: the lower bound at finite size, for smooth landscapes.

At a node `𝗌_j` of an Euler scheme let `x_j` be a maximiser of `Ψ_{𝗌_j}`, and let the next increment be `(A_j, B)/N`, where
`A_j` is the first block of the mean of `Γ_L` in the lifted system at `(𝗌_j, x_j)`. The mean value theorem in the lifted
system at the *fixed* point `x_j` and `Ψ_{𝗌_{j+1}}(x_{j+1}) ≥ Ψ_{𝗌_{j+1}}(x_j)` give the increment of the maxima; the
remainder is controlled by `Rem_blk` and `contact_W`. The result is `lower_good`.

-/
import GaussianComparison.Cascade.LowerW
import GaussianComparison.Cascade.Euler

open Finset Real MeasureTheory Matrix Filter Topology Uniformity
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-! ### The mean value theorem for monotone tuples -/

/-- `mvt'` for tuples whose increments are only positive semi-definite. -/
theorem Sys.Good.mvt_mono {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} (h : S.Good QL QR SR) (hr : 1 ≤ r)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    {a₀ a₁ b₀ b₁ : ℕ → KM k} (ha₀ : MonoT r a₀) (ha₁ : MonoT r a₁) (hb₀ : MonoT r b₀) (hb₁ : MonoT r b₁)
    (hlast : b₁ r - b₀ r = (t₁ - t₀) • QR) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, IsState r ((t₀ + θ * (t₁ - t₀), a₀ + θ • (a₁ - a₀), b₀ + θ • (b₁ - b₀)) : State k) ∧
      S.CC r (t₁, a₁, b₁) - S.CC r (t₀, a₀, b₀) =
        S.dval r QR (t₀ + θ * (t₁ - t₀), a₀ + θ • (a₁ - a₀), b₀ + θ • (b₁ - b₀)) (t₁ - t₀) (a₁ - a₀) (b₁ - b₀) := by
  have hd : ∀ N (a a' : ℕ → KM k), rg (ep N) a - rg (ep N) a' = a - a' := fun N a a' => by unfold rg; abel
  have key : ∀ N, _ := fun N => h.mvt' ht₀ ht₁ (rg_PDT ha₀ (ep_pos N)) (rg_PDT ha₁ (ep_pos N)) (rg_PDT hb₀ (ep_pos N))
    (rg_PDT hb₁ (ep_pos N)) (by rw [← hlast]; exact congrFun (hd N b₁ b₀) r)
  simp only [hd] at key
  choose θ hθ hst heq using key
  obtain ⟨θ₀, hθ₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hθ
  have hseg : ∀ (a d : ℕ → KM k), Tendsto (fun N => rg (ep (φ N)) a + θ (φ N) • d) atTop (𝓝 (a + θ₀ • d)) := fun a d =>
    ((rg_tendsto a).comp hφ.tendsto_atTop).add (hlim.smul_const d)
  have hs : Tendsto (fun N => ((t₀ + θ (φ N) * (t₁ - t₀), rg (ep (φ N)) a₀ + θ (φ N) • (a₁ - a₀),
      rg (ep (φ N)) b₀ + θ (φ N) • (b₁ - b₀)) : State k)) atTop
      (𝓝 (t₀ + θ₀ * (t₁ - t₀), a₀ + θ₀ • (a₁ - a₀), b₀ + θ₀ • (b₁ - b₀))) :=
    ((hlim.mul_const _).const_add _).prodMk_nhds ((hseg _ _).prodMk_nhds (hseg _ _))
  have hmono : ∀ {a a' : ℕ → KM k}, MonoT r a → MonoT r a' → MonoT r (a + θ₀ • (a' - a)) := fun {a a'} ha ha' => by
    have e : a + θ₀ • (a' - a) = (1 - θ₀) • a + θ₀ • a' := by rw [smul_sub, sub_smul, one_smul]; abel
    rw [e]; exact (ha.smul (sub_nonneg.2 hθ₀.2)).add (ha'.smul hθ₀.1)
  have h₀ : IsState r ((t₀ + θ₀ * (t₁ - t₀), a₀ + θ₀ • (a₁ - a₀), b₀ + θ₀ • (b₁ - b₀)) : State k) := by
    refine ⟨⟨?_, ?_⟩, hmono ha₀ ha₁, hmono hb₀ hb₁⟩
    · have := mul_nonneg hθ₀.1 ht₁.1; have := mul_nonneg (sub_nonneg.2 hθ₀.2) ht₀.1; show 0 ≤ t₀ + θ₀ * (t₁ - t₀); linarith
    · have := mul_le_mul_of_nonneg_left ht₁.2 hθ₀.1; have := mul_le_mul_of_nonneg_left ht₀.2 (sub_nonneg.2 hθ₀.2)
      show t₀ + θ₀ * (t₁ - t₀) ≤ 1; linarith
  refine ⟨θ₀, hθ₀, h₀, ?_⟩
  have h1 := h.dval_tendsto hr hs (Eventually.of_forall fun N => hst (φ N)) h₀ (t₁ - t₀) (a₁ - a₀) (b₁ - b₀)
  have h2 := ((h.casc_rg ht₁ ha₁ hb₁).comp hφ.tendsto_atTop).sub ((h.casc_rg ht₀ ha₀ hb₀).comp hφ.tendsto_atTop)
  exact tendsto_nhds_unique (h2.congr fun N => heq (φ N)) h1

/-! ### Uniform continuity with a parameter -/

lemma unif_cont_param {β : Type*} [UniformSpace β] {f : State k × β → ℝ} {C : Set (State k)} {C' : Set β} (hC : IsCompact C)
    (hC' : IsCompact C') (hf : ContinuousOn f (C ×ˢ C')) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ x ∈ C, ∀ y ∈ C, SClose δ x y → ∀ u ∈ C', |f (x, u) - f (y, u)| < κ := by
  have hu := (hC.prod hC').uniformContinuousOn_of_continuous hf
  have h1 := hu (Metric.dist_mem_uniformity hκ)
  rw [Filter.mem_map, mem_inf_principal] at h1
  obtain ⟨U, hU, V, hV, hsub⟩ := entourageProd_subset h1
  obtain ⟨δ, hδ, hD⟩ := state_unif hU
  refine ⟨δ, hδ, fun x hx y hy hxy u hu' => ?_⟩
  have h2 : ((x, u), (y, u)) ∈ entourageProd U V := ⟨hD x y hxy, refl_mem_uniformity hV⟩
  have h3 := hsub h2 ⟨⟨hx, hu'⟩, ⟨hy, hu'⟩⟩
  rwa [← Real.dist_eq]

/-! ### The remainder in the lifted system -/

section Step

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}
  (h : S.Good QL QR SR) (κ : PertK k ι) (hκ : ∀ m, 0 < dvQ QR (κ.v m))

/-- `A ⊕ 0` and `B ⊕ 1`. -/
def A0 (ι : Type) [Fintype ι] [DecidableEq ι] (A : ℕ → KM k) : ℕ → KM (kL k ι) := fun l => bl ekL (A l) fun _ => 0
def B1 (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ → KM k) : ℕ → KM (kL k ι) := fun l => bl ekL (B l) fun _ => 1

/-- `δ Σ_l |𝖱_l|` in the lifted system, for the velocities `A ⊕ 0`, `B ⊕ 1`. -/
def RL (S : Sys n p k) (r : ℕ) (QR : KM k) (κ : PertK k ι) (B : ℕ → KM k) (q : State k × ((ι → ℝ) × (ℕ → KM k))) : ℝ :=
  dl r * ∑ l ∈ range (r + 1), |(SL S QR κ).Rem r (stUx n S.lam r κ q.1 q.2.1) (A0 ι q.2.2) (B1 ι B) l|

lemma continuous_stUx (n : ℕ) (lam : ℝ) (r : ℕ) (κ : PertK k ι) :
    Continuous fun q : State k × ((ι → ℝ) × (ℕ → KM k)) => stUx n lam r κ q.1 q.2.1 := by
  unfold stUx liftSt
  refine (continuous_fst.comp continuous_fst).prodMk ((?_ : Continuous _).prodMk (?_ : Continuous _))
  · refine continuous_pi fun l => (continuous_bl ekL).comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_apply l).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
    · refine continuous_pi fun m => ?_
      exact ((continuous_apply m).comp (continuous_fst.comp continuous_snd)).mul continuous_const
  · refine continuous_pi fun l => (continuous_bl ekL).comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_apply l).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    · exact continuous_pi fun m => continuous_fst.comp continuous_fst

lemma continuousOn_frobL {k' : ℕ} {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → KM k'} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => frob (f x) (g x)) s := by
  unfold Static.frob
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  have hc : ∀ i j, Continuous fun M : KM k' => M i j := fun i j => (continuous_apply j).comp (continuous_apply i)
  exact ((hc i j).comp_continuousOn hf).mul ((hc i j).comp_continuousOn hg)

include h hκ

set_option maxHeartbeats 1600000 in
lemma RL_cont (hr : 1 ≤ r) (B : ℕ → KM k) {C : Set (State k)} (hC : ∀ s ∈ C, IsState r s) {C' : Set ((ι → ℝ) × (ℕ → KM k))}
    (hC' : ∀ q ∈ C', ∀ m, 0 ≤ q.1 m) : ContinuousOn (RL S r QR κ B) (C ×ˢ C') := by
  have h' := SL_good h κ hκ
  haveI := h'.prob
  set st := fun q : State k × ((ι → ℝ) × (ℕ → KM k)) => stUx n S.lam r κ q.1 q.2.1
  have hst : ContinuousOn st (C ×ˢ C') := (continuous_stUx n S.lam r κ).continuousOn
  have hm : Set.MapsTo st (C ×ˢ C') {s | IsState r s} := fun q hq => stU_state κ (hC _ hq.1) (hC' _ hq.2)
  have hA : ∀ l, Continuous fun q : State k × ((ι → ℝ) × (ℕ → KM k)) => A0 ι q.2.2 l := fun l =>
    (continuous_bl (ekL (k := k) (ι := ι))).comp (f := fun q : State k × ((ι → ℝ) × (ℕ → KM k)) => (q.2.2 l, fun _ : ι => (0 : ℝ))) (((continuous_apply l).comp (continuous_snd.comp continuous_snd)).prodMk continuous_const)
  have red : (∀ l ∈ range (r + 1), ContinuousOn (fun q : State k × ((ι → ℝ) × (ℕ → KM k)) =>
      (SL S QR κ).Rem r (st q) (A0 ι q.2.2) (B1 ι B) l) (C ×ˢ C')) → ContinuousOn (RL S r QR κ B) (C ×ˢ C') := fun H => by
    have h1 : ContinuousOn (fun q : State k × ((ι → ℝ) × (ℕ → KM k)) => ∑ l ∈ range (r + 1),
        |(SL S QR κ).Rem r (st q) (A0 ι q.2.2) (B1 ι B) l|) (C ×ˢ C') := continuousOn_finsetSum _ fun l hl => (H l hl).abs
    exact continuousOn_const.mul h1
  refine red fun l hl => ?_
  have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
  have e : Set.EqOn (fun q : State k × ((ι → ℝ) × (ℕ → KM k)) => (SL S QR κ).Rem r (st q) (A0 ι q.2.2) (B1 ι B) l)
      (fun q => (SL S QR κ).LR r (st q) l - frob ((SL S QR κ).ell r (st q) l) (B1 ι B l) -
        frob (A0 ι q.2.2 l) ((SL S QR κ).rho r (st q) l) + frob (A0 ι q.2.2 l) (B1 ι B l)) (C ×ˢ C') := fun q hq =>
    h'.Rem_expand (hm hq).1 _ _ hlr
  refine ContinuousOn.congr ?_ e
  have h1 : ContinuousOn (fun s => (SL S QR κ).LR r s l) {s | IsState r s} := fun s hs =>
    h'.LR_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx) hs hlr
  have h2 := lem_cascade_iv h' hr hlr
  exact (((h1.comp hst hm).sub (continuousOn_frobL (h2.2.comp hst hm) continuousOn_const)).sub
    (continuousOn_frobL (hA l).continuousOn (h2.1.comp hst hm))).add (continuousOn_frobL (hA l).continuousOn continuousOn_const)

/-- **One step.** Along a segment with velocity `(1, A, B)`, at a fixed point `u` of the perturbation parameters. -/
lemma euler_step (hr : 1 ≤ r) {A B : ℕ → KM k} (hBr : B r = QR) (hA : MonoT r A) (hB : MonoT r B) {s : State k}
    (hs : IsState r s) {c : ℝ} (hc : 0 ≤ c) (hc1 : s.1 + c ≤ 1) {u : ι → ℝ} (hu : ∀ m, 0 ≤ u m) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, IsState r ((s.1 + θ * c, s.2.1 + (θ * c) • A, s.2.2 + (θ * c) • B) : State k) ∧
      c * (Bfun S.lam r QR A B - S.lam / 2 * RL S r QR κ B ((s.1 + θ * c, s.2.1 + (θ * c) • A, s.2.2 + (θ * c) • B), u, A)) ≤
        (S.lam * n)⁻¹ * ((SL S QR κ).CC r (stUx n S.lam r κ (s.1 + c, s.2.1 + c • A, s.2.2 + c • B) u) -
          (SL S QR κ).CC r (stUx n S.lam r κ s u)) := by
  have h' := SL_good h κ hκ
  haveI := h'.prob
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hlam := h.hlam
  have hd := dl_pos r
  have hs1 : IsState r ((s.1 + c, s.2.1 + c • A, s.2.2 + c • B) : State k) :=
    ⟨⟨add_nonneg hs.1.1 hc, hc1⟩, hs.2.1.add (hA.smul hc), hs.2.2.add (hB.smul hc)⟩
  have st0 := stU_state (r := r) (n := n) (lam := S.lam) κ hs hu
  have st1 := stU_state (r := r) (n := n) (lam := S.lam) κ hs1 hu
  set L := SL S QR κ
  have da : (stUx n S.lam r κ (s.1 + c, s.2.1 + c • A, s.2.2 + c • B) u).2.1 - (stUx n S.lam r κ s u).2.1 = c • A0 ι A := by
    funext l
    show bl ekL (s.2.1 l + c • A l) (dU n S.lam r κ u l) - bl ekL (s.2.1 l) (dU n S.lam r κ u l) = c • bl ekL (A l) _
    rw [bl_sub, bl_smul, add_sub_cancel_left]; simp
  have db : (stUx n S.lam r κ (s.1 + c, s.2.1 + c • A, s.2.2 + c • B) u).2.2 - (stUx n S.lam r κ s u).2.2 = c • B1 ι B := by
    funext l
    show bl ekL (s.2.2 l + c • B l) (fun _ => s.1 + c) - bl ekL (s.2.2 l) (fun _ => s.1) = c • bl ekL (B l) _
    rw [bl_sub, bl_smul, add_sub_cancel_left]; simp
  have dt : (stUx n S.lam r κ (s.1 + c, s.2.1 + c • A, s.2.2 + c • B) u).1 - (stUx n S.lam r κ s u).1 = c := by
    show s.1 + c - s.1 = c; ring
  obtain ⟨θ, hθ, hmid, heq⟩ := h'.mvt_mono hr st0.1 st1.1 st0.2.1 st1.2.1 st0.2.2 st1.2.2 (by
    rw [dt]
    have := congrFun db r
    simp only [Pi.sub_apply, Pi.smul_apply] at this
    rw [this]; simp only [B1, hBr]; rfl)
  rw [da, db, dt] at hmid heq
  have emid : ((stUx n S.lam r κ s u).1 + θ * c, (stUx n S.lam r κ s u).2.1 + θ • (c • A0 ι A),
      (stUx n S.lam r κ s u).2.2 + θ • (c • B1 ι B)) =
      stUx n S.lam r κ (s.1 + θ * c, s.2.1 + (θ * c) • A, s.2.2 + (θ * c) • B) u := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext l
      show bl ekL (s.2.1 l) (dU n S.lam r κ u l) + θ • (c • bl ekL (A l) fun _ => 0) = bl ekL (s.2.1 l + (θ * c) • A l) _
      rw [smul_smul, bl_smul, eq_comm, ← sub_eq_iff_eq_add', bl_sub, add_sub_cancel_left]; simp
    · funext l
      show bl ekL (s.2.2 l) (fun _ => s.1) + θ • (c • bl ekL (B l) fun _ => 1) = bl ekL (s.2.2 l + (θ * c) • B l) _
      rw [smul_smul, bl_smul, eq_comm, ← sub_eq_iff_eq_add', bl_sub, add_sub_cancel_left]; simp
  have hθc : 0 ≤ θ * c := mul_nonneg hθ.1 hc
  have hms : IsState r ((s.1 + θ * c, s.2.1 + (θ * c) • A, s.2.2 + (θ * c) • B) : State k) :=
    ⟨⟨add_nonneg hs.1.1 hθc, by have := mul_le_of_le_one_left hc hθ.2; show s.1 + θ * c ≤ 1; linarith⟩,
      hs.2.1.add (hA.smul hθc), hs.2.2.add (hB.smul hθc)⟩
  refine ⟨θ, hθ, hms, ?_⟩
  rw [emid] at hmid heq
  set sm : State k := (s.1 + θ * c, s.2.1 + (θ * c) • A, s.2.2 + (θ * c) • B)
  set st := stUx n S.lam r κ sm u
  have heq' : L.CC r (stUx n S.lam r κ (s.1 + c, s.2.1 + c • A, s.2.2 + c • B) u) - L.CC r (stUx n S.lam r κ s u) =
      L.dval r (QRL ι QR) st c (c • A0 ι A) (c • B1 ι B) := heq
  rw [heq']
  have e2 : ∀ l ∈ range (r + 1), L.Rem r st (A0 ι A) (B1 ι B) l = frob (A l) (B l) -
      (frob (A0 ι A l) (L.rho r st l) + frob (B1 ι B l) (L.ell r st l) - L.LR r st l) := fun l hl => by
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
    rw [h'.Rem_expand hmid.1 _ _ hlr, Sys.LR, frob_comm (L.ell r _ l)]
    have : frob (A0 ι A l) (B1 ι B l) = frob (A l) (B l) := by simp [A0, B1, frob_bl]
    rw [this]; ring
  have e3 : frob (A0 ι A r) (QRL ι QR) = frob (A r) QR := by simp [A0, QRL, frob_bl]
  have e4 : (S.lam * n)⁻¹ * L.dval r (QRL ι QR) st c (c • A0 ι A) (c • B1 ι B) =
      c * (Bfun S.lam r QR A B + S.lam / 2 * (dl r * ∑ l ∈ range (r + 1), L.Rem r st (A0 ι A) (B1 ι B) l)) := by
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, Sys.dval_eq, Bfun]
    have e5 : ∀ l ∈ range (r + 1), frob ((c • A0 ι A) l) (L.rho r st l) + frob ((c • B1 ι B) l) (L.ell r st l) -
        c * L.LR r st l = c * (frob (A0 ι A l) (L.rho r st l) + frob (B1 ι B l) (L.ell r st l) - L.LR r st l) := fun l _ => by
      simp only [Pi.smul_apply, frob_smul_left]; ring
    rw [Finset.sum_congr rfl e5, ← Finset.mul_sum]
    simp only [Pi.smul_apply, frob_smul_left, e3]
    show (S.lam * n)⁻¹ * (S.lam ^ 2 * n / 2 * _) = _
    field_simp
    ring
  rw [e4]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h5 : -(RL S r QR κ B (sm, u, A)) ≤ dl r * ∑ l ∈ range (r + 1), L.Rem r st (A0 ι A) (B1 ι B) l := by
    have := abs_le.1 (Finset.abs_sum_le_sum_abs (fun l => L.Rem r st (A0 ι A) (B1 ι B) l) (range (r + 1)))
    show -(dl r * ∑ l ∈ range (r + 1), |L.Rem r st (A0 ι A) (B1 ι B) l|) ≤ _
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left this.1 hd.le
  have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ S.lam / 2 by positivity)
  linarith

/-- The velocity: the first block of the mean of `Γ_L`. -/
lemma blk_ell_KA (hr : 1 ≤ r) {s : State k} (hs : IsState r s) {u : ι → ℝ} (hu : ∀ m, 0 ≤ u m) :
    (fun l => blk ((SL S QR κ).ell r (stUx n S.lam r κ s u) l)) ∈ KA r QL ∧
      ∀ l ≤ r, bl ekL (blk ((SL S QR κ).ell r (stUx n S.lam r κ s u) l)) (fun _ => 0) =
        (SL S QR κ).ell r (stUx n S.lam r κ s u) l := by
  have h' := SL_good h κ hκ
  have hst := stU_state (r := r) (n := n) (lam := S.lam) κ hs hu
  have hK := (lem_cascade_iii h' hr hst).2.2
  set E := (SL S QR κ).ell r (stUx n S.lam r κ s u)
  have hsub : ∀ {M : KM (kL k ι)}, M.PosSemidef → (blk M).PosSemidef := fun hM => hM.submatrix _
  refine ⟨⟨⟨hsub hK.1.zero, fun l hl => hsub (hK.1.step l hl)⟩, ?_⟩, fun l hl => ?_⟩
  · have := hsub hK.2
    rwa [blk_sub, show QLL ι QL = bl ekL QL fun _ => 0 from rfl, blk_bl] at this
  · have := h'.prob
    obtain ⟨A₁, C₁, hH⟩ := h'.HnOK (r := r) hst.1
    have hz : ∀ m j, E l (ekL (Sum.inr m)) j = 0 ∧ E l j (ekL (Sum.inr m)) = 0 := fun m j => by
      constructor
      · rw [show E l (ekL (Sum.inr m)) j = _ from h'.ell_n _ l _ _]
        simp only [(GLn_inr h κ hκ _ _ _).1]
        exact hH.lev_const (expMom_mkL n (pL' p κ) (kL k ι)) h'.outer.nz hl 0
      · rw [show E l j (ekL (Sum.inr m)) = _ from h'.ell_n _ l _ _]
        simp only [(GLn_inr h κ hκ _ _ _).2]
        exact hH.lev_const (expMom_mkL n (pL' p κ) (kL k ι)) h'.outer.nz hl 0
    ext i j
    obtain ⟨i, rfl⟩ := (ekL (k := k) (ι := ι)).surjective i
    obtain ⟨j, rfl⟩ := (ekL (k := k) (ι := ι)).surjective j
    rcases i with a | a <;> rcases j with b | b
    · rw [bl_inl]; rfl
    · rw [bl_inl_inr, (hz b _).2]
    · rw [bl_inr_inl, (hz a _).1]
    · rw [bl_inr, (hz a _).1]; simp

end Step

/-! ### The lower bound at finite size -/

section Main

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}
  (h : S.Good QL QR SR) (κ : PertK k ι) (hκ : ∀ m, 0 < dvQ QR (κ.v m))

/-- `Pn` in terms of the lifted free energy, increments. -/
lemma dl_sum_sqrt_le (r : ℕ) {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) :
    dl r * ∑ l ∈ range (r + 1), √(f l) ≤ √(dl r * ∑ l ∈ range (r + 1), f l) := by
  have hd := dl_pos r
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := sq_sum_le_card_mul_sum_sq (s := range (r + 1)) (f := fun l => √(f l))
  simp only [Real.sq_sqrt (hf _), Finset.card_range] at h1
  have h2 : dl r * ((r + 1 : ℕ) : ℝ) = 1 := by unfold dl; push_cast; field_simp
  calc (dl r * ∑ l ∈ range (r + 1), √(f l)) ^ 2 = dl r ^ 2 * (∑ l ∈ range (r + 1), √(f l)) ^ 2 := by ring
    _ ≤ dl r ^ 2 * (((r + 1 : ℕ) : ℝ) * ∑ l ∈ range (r + 1), f l) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = dl r * (dl r * ((r + 1 : ℕ) : ℝ)) * ∑ l ∈ range (r + 1), f l := by ring
    _ = _ := by rw [h2, mul_one]

include h hκ

/-- At a node the remainder is at most `tr Q_L √ω`. -/
lemma RL_node (hr : 1 ≤ r) {s : State k} (hs : IsState r s) {u : ι → ℝ} (hu : ∀ m, 0 ≤ u m) {A B : ℕ → KM k}
    (hA : ∀ l ≤ r, A l = blk ((SL S QR κ).ell r (stUx n S.lam r κ s u) l)) {ω : ℝ}
    (hω : dl r * ∑ l ∈ range (r + 1), Wb S r QR κ (stUx n S.lam r κ s u) l ≤ ω) :
    RL S r QR κ B (s, u, A) ≤ trace QL * √ω := by
  have hst := stU_state (r := r) (n := n) (lam := S.lam) κ hs hu
  have hd := dl_pos r
  have hW : ∀ l, 0 ≤ Wb S r QR κ (stUx n S.lam r κ s u) l := fun l =>
    (SL S QR κ).lev_nonneg _ l fun x y => frob_self_nonneg _
  have h1 : ∀ l ∈ range (r + 1), |(SL S QR κ).Rem r (stUx n S.lam r κ s u) (A0 ι A) (B1 ι B) l| ≤
      trace QL * √(Wb S r QR κ (stUx n S.lam r κ s u) l) := fun l hl => by
    have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
    refine Rem_blk h κ hκ hr hst hlr ?_
    rw [A0, hA l hlr]; exact (blk_ell_KA h κ hκ hr hs hu).2 l hlr
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) hd.le).trans ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((dl_sum_sqrt_le r hW).trans (Real.sqrt_le_sqrt hω)) h.trQL

/-- **The telescoping argument.** If at every state of `𝔖_ε` the maximum of `Ψ_𝗌` is attained, and at every maximiser
`x ∈ [½,2]^ι` and the block overlap has mean square at most `ω`, then `𝔽_n ≥ 𝒮_{n,r} − λε tr Q_R − (λ/2) tr Q_L √ω − 3|ι|n^{−1/8}/λ`. -/
theorem lower_core (hr : 1 ≤ r) {ε ω : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hmax : ∀ s : State k, SEps r QL QR ε s → (∃ x, IsMaxOn (S.Psn r QR κ s) Set.univ x) ∧
      ∀ x, IsMaxOn (S.Psn r QR κ s) Set.univ x → (∀ m, x m ∈ Set.Icc (1 / 2 : ℝ) 2) ∧
        dl r * ∑ l ∈ range (r + 1), Wb S r QR κ (stUx n S.lam r κ s fun m => x m ^ 2) l ≤ ω) :
    S.Snr r QL QR - (S.lam * ε * trace QR + S.lam / 2 * (trace QL * √ω) + 3 * Fintype.card ι * (n : ℝ) ^ (-(1 / 8) : ℝ) / S.lam) ≤
      S.FF := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hlam := h.hlam
  obtain ⟨CP, hCP⟩ := h.P_bdd (r := r)
  rw [sub_le_iff_le_add]
  refine csSup_le (Set.Nonempty.image _ (⟨fun _ => QR, ⟨h.hQR, fun l _ => by simpa using Matrix.PosSemidef.zero⟩, rfl⟩ :
    (KB r QR).Nonempty)) ?_
  rintro _ ⟨B', hB', rfl⟩
  set B := trunc r B' with hBdef
  have hBm : MonoT r B := monoT_trunc hB'.1
  have hBr : B r = QR := by rw [hBdef, trunc_le le_rfl]; exact hB'.2
  have hBe : ∀ l i j, |B l i j| ≤ trace QR := KB_entry hB'
  refine le_of_forall_pos_le_add fun ρ hρ => ?_
  -- the maximisers and the velocity
  set xs : State k → ι → ℝ := fun s => if hs : ∃ x, IsMaxOn (S.Psn r QR κ s) Set.univ x then hs.choose else 1
  have hxs : ∀ s, SEps r QL QR ε s → IsMaxOn (S.Psn r QR κ s) Set.univ (xs s) := fun s hs => by
    have := (hmax s hs).1; simp only [xs, this, dite_true]; exact this.choose_spec
  set VA : State k → ℕ → KM k := fun s => trunc r fun l => blk ((SL S QR κ).ell r (stUx n S.lam r κ s fun m => xs s m ^ 2) l)
  set VB : State k → ℕ → KM k := fun _ => B
  have hsq : ∀ s m, 0 ≤ xs s m ^ 2 := fun s m => sq_nonneg _
  have hVAK : ∀ s, IsState r s → (fun l => blk ((SL S QR κ).ell r (stUx n S.lam r κ s fun m => xs s m ^ 2) l)) ∈ KA r QL :=
    fun s hs => (blk_ell_KA h κ hκ hr hs (hsq s)).1
  have hVA : VelOK r VA (trace QL) := ⟨fun s hs => monoT_trunc (hVAK s hs).1, fun s hs => KA_entry (hVAK s hs)⟩
  have hVB : VelOK r VB (trace QR) := ⟨fun s _ => hBm, fun s _ => hBe⟩
  have hVAr : ∀ s, IsState r s → (QL - VA s r).PosSemidef := fun s hs => by
    simp only [VA, trunc_le le_rfl]; exact (hVAK s hs).2
  -- uniform continuity
  set M := 2 + 3 * trace QL + 3 * trace QR
  set C' : Set ((ι → ℝ) × (ℕ → KM k)) := (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 4) ×ˢ
    (Set.univ.pi fun _ : ℕ => Set.univ.pi fun _ : Fin k => Set.univ.pi fun _ : Fin k => Set.Icc (-trace QL) (trace QL))
  have hC' : IsCompact C' := (isCompact_univ_pi fun _ => isCompact_Icc).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hRL : ContinuousOn (RL S r QR κ B) (boxS (k := k) r M ×ˢ C') :=
    RL_cont h κ hκ hr B (C := boxS r M) (fun s hs => hs.1) fun q hq m => (hq.1 m (Set.mem_univ m)).1
  obtain ⟨δ, hδ, hunif⟩ := unif_cont_param (isCompact_boxS (k := k) (r := r) M) hC' hRL (κ := 2 / S.lam * ρ) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + trace QL + trace QR) / δ)
  have hTL := h.trQL
  have hTR := h.trQR
  have hN' : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hN'
  have hNi : (N : ℝ)⁻¹ * (1 + trace QL + trace QR) ≤ δ := by
    rw [div_lt_iff₀ hδ] at hN; rw [inv_mul_le_iff₀ hN']; exact hN.le
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN0)
  have he := eps0_mono (k := k) (r := r) hε
  set st := eSt VA VB (eps0 r ε) N
  -- the nodes
  have hnode : ∀ j ≤ N, SEps r QL QR ε (st j) ∧ st j ∈ boxS r (2 + 2 * trace QL + 2 * trace QR) := fun j hj => by
    have ht : ((j : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hN']; exact_mod_cast hj⟩
    have hf : ⌊(j : ℝ) / N * N⌋₊ = j := by rw [div_mul_cancel₀ _ hN'.ne', Nat.floor_natCast]
    have h1 := ePath_SEps hN0 hε h.hQL hVA hVB hVAr (fun _ _ => hBr) ht
    have h2 := (euler_close hN0 hε hVA hVB hTL hTR ht).2.2
    have h3 := ePath_eq VA VB (eps0 r ε) N hN0 ht.1 ht.2
    rw [hf] at h2 h3
    rw [sub_self, zero_smul, add_zero, zero_smul, add_zero] at h3
    have e : ePath VA VB (eps0 r ε) N ((j : ℝ) / N) = st j := Prod.ext rfl (Prod.ext h3.1 h3.2)
    rw [e] at h1; exact ⟨h1, h2⟩
  have hsucc : ∀ j, st (j + 1) = ((st j).1 + (N : ℝ)⁻¹, (st j).2.1 + (N : ℝ)⁻¹ • VA (st j), (st j).2.2 + (N : ℝ)⁻¹ • B) :=
    fun j => Prod.ext (by show ((j + 1 : ℕ) : ℝ) / N = (j : ℝ) / N + (N : ℝ)⁻¹; push_cast; field_simp) rfl
  -- one step
  set Ψ : ℕ → ℝ := fun j => S.Psn r QR κ (st j) (xs (st j))
  have hstep : ∀ j ∈ range N, (N : ℝ)⁻¹ * (S.lam * (Bfun S.lam r QR (VA (st j)) B - S.lam / 2 * (trace QL * √ω) - ρ)) ≤
      Ψ (j + 1) - Ψ j := fun j hj => by
    have hjN := Finset.mem_range.1 hj
    obtain ⟨hE, hbox⟩ := hnode j hjN.le
    obtain ⟨hE1, -⟩ := hnode (j + 1) hjN
    have hs := hbox.1
    have hs1 := hE1.state hε.1.le
    obtain ⟨hx1, hx2⟩ := (hmax _ hE).2 _ (hxs _ hE)
    have hm : S.Psn r QR κ (st (j + 1)) (xs (st j)) ≤ Ψ (j + 1) := hxs _ hE1 (Set.mem_univ _)
    obtain ⟨θ, hθ, hms, hdv⟩ := euler_step h κ hκ hr hBr (hVA.mono _ hs) hBm hs (c := (N : ℝ)⁻¹) (inv_nonneg.2 hN'.le)
      (by have := hs1.1.2; rw [hsucc] at this; exact this) (hsq (st j))
    rw [← hsucc] at hdv
    set sm : State k := ((st j).1 + θ * (N : ℝ)⁻¹, (st j).2.1 + (θ * (N : ℝ)⁻¹) • VA (st j), (st j).2.2 + (θ * (N : ℝ)⁻¹) • B)
    have hθN : 0 ≤ θ * (N : ℝ)⁻¹ := mul_nonneg hθ.1 (inv_nonneg.2 hN'.le)
    have hθN1 : θ * (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := mul_le_of_le_one_left (inv_nonneg.2 hN'.le) hθ.2
    have hVe := hVA.bd _ hs
    have ha : ∀ {T : ℝ} {V : KM k} (hV : ∀ i j, |V i j| ≤ T) (i j : Fin k), |θ * (N : ℝ)⁻¹ * V i j| ≤ (N : ℝ)⁻¹ * T :=
      fun {T V} hV i j => by
        rw [abs_mul, abs_of_nonneg hθN]; exact mul_le_mul hθN1 (hV i j) (abs_nonneg _) (inv_nonneg.2 hN'.le)
    have hTa : ∀ {T : ℝ}, 0 ≤ T → (N : ℝ)⁻¹ * T ≤ T := fun hT => mul_le_of_le_one_left hT hN1
    have hNi0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hN'.le
    have hclose : SClose δ sm (st j) := by
      have p1 := mul_nonneg hNi0 hTL; have p2 := mul_nonneg hNi0 hTR
      have p3 : (N : ℝ)⁻¹ * (1 + trace QL + trace QR) = (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * trace QL + (N : ℝ)⁻¹ * trace QR := by ring
      refine ⟨?_, fun l i j' => ?_, fun l i j' => ?_⟩
      · show |(st j).1 + θ * (N : ℝ)⁻¹ - (st j).1| ≤ δ
        rw [add_sub_cancel_left, abs_of_nonneg hθN]; linarith
      · show |(st j).2.1 l i j' + θ * (N : ℝ)⁻¹ * VA (st j) l i j' - (st j).2.1 l i j'| ≤ δ
        rw [add_sub_cancel_left]; have := ha (hVe l) i j'; linarith
      · show |(st j).2.2 l i j' + θ * (N : ℝ)⁻¹ * B l i j' - (st j).2.2 l i j'| ≤ δ
        rw [add_sub_cancel_left]; have := ha (hBe l) i j'; linarith
    have hboxM : st j ∈ boxS r M := ⟨hs, fun l i j' => (hbox.2.1 l i j').trans (by simp only [M]; linarith),
      fun l i j' => (hbox.2.2 l i j').trans (by simp only [M]; linarith)⟩
    have hsmM : sm ∈ boxS r M := by
      refine ⟨hms, fun l i j' => ?_, fun l i j' => ?_⟩
      · show |(st j).2.1 l i j' + θ * (N : ℝ)⁻¹ * VA (st j) l i j'| ≤ M
        have := abs_add_le ((st j).2.1 l i j') (θ * (N : ℝ)⁻¹ * VA (st j) l i j')
        have := ha (hVe l) i j'; have := hbox.2.1 l i j'; have := hTa hTL; simp only [M]; linarith
      · show |(st j).2.2 l i j' + θ * (N : ℝ)⁻¹ * B l i j'| ≤ M
        have := abs_add_le ((st j).2.2 l i j') (θ * (N : ℝ)⁻¹ * B l i j')
        have := ha (hBe l) i j'; have := hbox.2.2 l i j'; have := hTa hTR; simp only [M]; linarith
    have hu : ((fun m => xs (st j) m ^ 2), VA (st j)) ∈ C' := by
      refine ⟨fun m _ => ⟨sq_nonneg _, ?_⟩, fun l _ i _ j' _ => abs_le.1 (hVe l i j')⟩
      have := hx1 m; show xs (st j) m ^ 2 ≤ 4; nlinarith [this.1, this.2]
    have h1 := hunif sm hsmM (st j) hboxM hclose _ hu
    have h2 := RL_node h κ hκ hr hs (hsq (st j)) (A := VA (st j)) (B := B) (fun l hl => trunc_le hl) hx2
    have h3 : S.lam / 2 * RL S r QR κ B (sm, (fun m => xs (st j) m ^ 2), VA (st j)) ≤ S.lam / 2 * (trace QL * √ω) + ρ := by
      have h4 := (abs_lt.1 h1).2
      have h5 : S.lam / 2 * (2 / S.lam * ρ) = ρ := by field_simp
      rw [← h5, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : S.Psn r QR κ (st (j + 1)) (xs (st j)) - Ψ j =
        S.lam * ((S.lam * n)⁻¹ * ((SL S QR κ).CC r (stUx n S.lam r κ (st (j + 1)) fun m => xs (st j) m ^ 2) -
          (SL S QR κ).CC r (stUx n S.lam r κ (st j) fun m => xs (st j) m ^ 2))) := by
      simp only [Ψ, Sys.Psn, Pn_lift h κ hκ hs1, Pn_lift h κ hκ hs]
      field_simp; ring
    have h7 := mul_le_mul_of_nonneg_left hdv hlam.le
    rw [← h6] at h7
    refine le_trans ?_ (sub_le_sub_right hm _)
    refine le_trans ?_ h7
    rw [mul_left_comm S.lam]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hlam.le) hNi0
  -- sum over the steps
  set Ā := ∑ j ∈ range N, (N : ℝ)⁻¹ • VA (st j)
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hBf : Bfun S.lam r QR Ā B = (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR (VA (st j)) B := Bfun_sum_left _ _ _ _
  have hsum' : S.lam * (Bfun S.lam r QR Ā B - S.lam / 2 * (trace QL * √ω) - ρ) ≤ Ψ N - Ψ 0 := by
    refine le_trans (le_of_eq ?_) hsum
    rw [hBf]; field_simp
  -- the end points
  have hst : ∀ i ∈ range N, IsState r (st i) := fun i hi => (hnode i (Finset.mem_range.1 hi).le).2.1
  have hĀ : Ā ∈ KA r QL := by
    refine ⟨monoT_sum _ fun j hj => (hVA.mono _ (hst j hj)).smul (inv_nonneg.2 hN'.le), ?_⟩
    simp only [Ā, Finset.sum_apply, Pi.smul_apply]
    exact psd_sub_comb (range N) h.hQL (fun _ _ => inv_nonneg.2 hN'.le)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN'.ne']) fun i hi => hVAr _ (hst i hi)
  have e0 : st 0 = (0, eps0 r ε, 0) := by simp [st, eSt, eNode]
  have eN : st N = (1, eps0 r ε + Ā, B) := by
    simp only [st, eSt, eNode_eq]
    refine Prod.ext (div_self hN'.ne') (Prod.ext rfl ?_)
    show ∑ i ∈ range N, (N : ℝ)⁻¹ • B = B
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN'.ne', one_smul]
  have h0s := (hnode 0 (Nat.zero_le _)).2.1
  have hNs := (hnode N le_rfl).2.1
  have hq : (n : ℝ) ^ (-(1 / 4) : ℝ) ≤ (n : ℝ) ^ (-(1 / 8) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.hn) (by norm_num)
  have hq0 : 0 ≤ (n : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  have hq1 : 0 ≤ (n : ℝ) ^ (-(1 / 8) : ℝ) := by positivity
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have u1 : Ψ N ≤ -S.lam * S.T r (eps0 r ε + Ā) B + 2 * Fintype.card ι * (n : ℝ) ^ (-(1 / 8) : ℝ) := by
    have h1 := (Pn_cost h κ hκ hr hNs (xs (st N))).2
    rw [Pn_zero h hr κ hNs] at h1
    have h2 : ∑ m, xs (st N) m ^ 2 ≤ 4 * Fintype.card ι := by
      have h3 := ((hmax _ (hnode N le_rfl).1).2 _ (hxs _ (hnode N le_rfl).1)).1
      calc ∑ m, xs (st N) m ^ 2 ≤ ∑ _m : ι, (4 : ℝ) := Finset.sum_le_sum fun m _ => by nlinarith [(h3 m).1, (h3 m).2]
        _ = _ := by rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_comm]
    have h4 : 0 ≤ 1 / 2 * (n : ℝ) ^ (-(1 / 8) : ℝ) * ∑ m, (xs (st N) m - 1) ^ 2 := by
      have := Finset.sum_nonneg (s := univ) fun (m : ι) _ => sq_nonneg (xs (st N) m - 1); positivity
    have h5 : 1 / 2 * (n : ℝ) ^ (-(1 / 4) : ℝ) * ∑ m, xs (st N) m ^ 2 ≤ 1 / 2 * (n : ℝ) ^ (-(1 / 8) : ℝ) * (4 * Fintype.card ι) :=
      mul_le_mul (by linarith) h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h6 : S.F r (st N) = S.T r (eps0 r ε + Ā) B := by rw [eN]; rfl
    rw [h6] at h1
    have h7 : Ψ N = S.Pn r QR κ (st N) (xs (st N)) - 1 / 2 * (n : ℝ) ^ (-(1 / 8) : ℝ) * ∑ m, (xs (st N) m - 1) ^ 2 := rfl
    rw [h7]; linarith
  have u0 : -S.lam * S.F r (0, eps0 r ε, 0) - 1 / 2 * Fintype.card ι * (n : ℝ) ^ (-(1 / 8) : ℝ) ≤ Ψ 0 := by
    have h1 : S.Psn r QR κ (st 0) 0 ≤ Ψ 0 := hxs _ (hnode 0 (Nat.zero_le _)).1 (Set.mem_univ _)
    refine le_trans (le_of_eq ?_) h1
    rw [Sys.Psn, Pn_zero h hr κ h0s, e0]
    simp only [Pi.zero_apply, zero_sub, neg_one_sq, one_pow, neg_sq, Finset.sum_const, card_univ, nsmul_eq_mul]
    ring
  have b1 := (lem_sumrule_b h hr hĀ.1 hBm he).1.1
  have b2 := (lem_sumrule_b h hr hĀ.1 hBm he).2.2
  have b3 := frob_eps0 (r := r) hε h.hQR
  rw [add_comm Ā] at b2
  have hP : S.P r QR Ā B' = S.T r Ā B + Bfun S.lam r QR Ā B := by
    rw [S.P_congr QR (fun _ _ => rfl) (fun l hl => (trunc_le hl).symm : ∀ l ≤ r, B' l = B l)]; rfl
  have hbdd : BddBelow ((fun A => S.P r QR A B') '' KA r QL) :=
    ⟨-CP, by rintro _ ⟨A', hA', rfl⟩; exact neg_le_of_abs_le (hCP A' hA' B' hB')⟩
  refine (csInf_le hbdd ⟨Ā, hĀ, rfl⟩).trans ?_
  show S.P r QR Ā B' ≤ _
  rw [hP]
  -- divide by `λ`
  set c8 := (n : ℝ) ^ (-(1 / 8) : ℝ)
  have k1 : S.lam * (Bfun S.lam r QR Ā B - S.lam / 2 * (trace QL * √ω) - ρ + S.T r (eps0 r ε + Ā) B - S.F r (0, eps0 r ε, 0)) ≤
      3 * Fintype.card ι * c8 := by nlinarith [mul_nonneg hcard hq1]
  have k2 : Bfun S.lam r QR Ā B - S.lam / 2 * (trace QL * √ω) - ρ + S.T r (eps0 r ε + Ā) B - S.F r (0, eps0 r ε, 0) ≤
      3 * Fintype.card ι * c8 / S.lam := by rw [le_div_iff₀ hlam]; linarith
  have k3 : S.lam / 2 * frob (eps0 (k := k) r ε r) QR ≤ S.lam * ε * trace QR := by
    have := mul_le_mul_of_nonneg_left b3 (show 0 ≤ S.lam / 2 by positivity); linarith
  linarith

end Main

/-- **`thm:lowerall_k` at finite size, for smooth landscapes**: for every `ε`, `η` there are `n₀` and a number of kernels
`m₀`, depending only on `(r, k, λ, ε, η)` and on bounds for the aspect ratio and the traces of `Q_L`, `Q_R`. -/
theorem lower_good (hr : 1 ≤ r) (k : ℕ) (tL tR : ℝ) {lam ab ε η : ℝ} (hlam : 0 < lam)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hη : 0 < η) : ∃ n0 m0 : ℕ,
    ∀ (QL QR : KM k), trace QL ≤ tL → trace QR ≤ tR → ∀ {n p : ℕ} {S : Sys n p k} {SR : Set (Mat p k)}, S.Good QL QR SR → S.lam = lam →
      (n : ℝ) / p ≤ ab → (p : ℝ) / n ≤ ab → n0 ≤ n →
      S.Snr r QL QR - (lam * ε * trace QR + lam / 2 * (trace QL * √(36 * k ^ 2 * trace QR ^ 2 * (dl r / 4 + η) + thetaP n p r QR lam ε)) +
        3 * m0 * (n : ℝ) ^ (-(1 / 8) : ℝ) / lam) ≤ S.FF := by
  obtain ⟨T, n0, key⟩ := contact_W (r := r) hr k tL tR (ab := ab) hlam hε hη
  refine ⟨n0, k * k * T.card, fun QL QR hL hR {n p S SR} h hSl h1 h2 hn => ?_⟩
  have h3 := lower_core h (Kfam QR T) (fun m => m.1.2) hr hε (fun s hs => key QL QR hL hR h hSl h1 h2 hn s hs)
  rw [hSl] at h3
  have hc : (Fintype.card (Kix QR T) : ℝ) ≤ (k * k * T.card : ℕ) := by exact_mod_cast card_Kix_le QR T
  have h4 : 3 * (Fintype.card (Kix QR T) : ℝ) * (n : ℝ) ^ (-(1 / 8) : ℝ) / lam ≤
      3 * ((k * k * T.card : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 8) : ℝ) / lam :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hlam.le
  linarith

end GaussianComparison.Cascade
