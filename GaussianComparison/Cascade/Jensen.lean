import GaussianComparison.Cascade.MixedSelector
import GaussianComparison.Cascade.BrouwerC

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Cascade
variable {n p k r : ℕ} {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)} {ε om : ℝ}

def liftedT (S : Sys n p k) (r : ℕ) (QL : KM k) (E : Lev r k) :=
  convexHull ℝ ((fun a : Lev r k => (a,S.T r (embL a) (embL E))) '' KAf r QL)

def JensenBound (S : Sys n p k) (r : ℕ) (QL QR : KM k) (J : ℝ) : Prop :=
  ∀ E ∈ KBf r QR, ∀ z ∈ liftedT S r QL E, S.T r (embL z.1) (embL E) ≤ z.2 + J

private lemma chooseMix (h : S.Good QL QR SR) {η : ℝ} (hη : 0 < η) :
    ∃ (g : Lev r k × Lev r k → Lev r k) (v : Lev r k × Lev r k → ℝ),
      ContinuousOn g (KBf r QR ×ˢ KBf r QR) ∧ ∀ y ∈ KBf r QR ×ˢ KBf r QR,
      g y ∈ KAf r QL ∧ (g y,v y) ∈ liftedT S r QL y.2 ∧
      ∀ a ∈ KAf r QL, v y + Bfun S.lam r QR (embL (g y)) (embL y.1) ≤
        S.T r (embL a) (embL y.2) + Bfun S.lam r QR (embL a) (embL y.1) + η := by
  have ht : ContinuousOn (fun z : Lev r k × (Lev r k × Lev r k) => S.T r (embL z.1) (embL z.2.2))
      (KAf r QL ×ˢ (KBf r QR ×ˢ KBf r QR)) :=
    ContinuousOn.comp (g := fun x : Lev r k × Lev r k => S.T r (embL x.1) (embL x.2))
      (f := fun z : Lev r k × (Lev r k × Lev r k) => (z.1,z.2.2)) (T_contOn h)
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn fun z hz => ⟨hz.1,hz.2.2⟩
  obtain ⟨f,hf,hsel⟩ := mixed_selector (isCompact_KAf (r := r) h.hQL)
    ⟨_,resL_KAf (zero_KA h.hQL)⟩ ((isCompact_KBf h.hQR).prod (isCompact_KBf h.hQR))
    (fun a y => S.T r (embL a) (embL y.2)) (obj S r QR 0)
    ht (obj_contOn h 0) hη
  refine ⟨fun y => (f y).1,fun y => (f y).2,hf.fst,fun y hy => ?_⟩
  let L := fun z : Lev r k × ℝ => z.2 + Bfun S.lam r QR (embL z.1) (embL y.1)
  let U := {z : Lev r k × ℝ | z.1 ∈ KAf r QL ∧ z ∈ liftedT S r QL y.2 ∧
    ∀ a ∈ KAf r QL, L z ≤ obj S r QR 0 a y + η}
  have hc : Convex ℝ U := by
    rintro z ⟨hz,hz',hz''⟩ w ⟨hw,hw',hw''⟩ a b ha hb hab
    refine ⟨convex_KAf QL hz hw ha hb hab,
      convex_convexHull ℝ _ hz' hw' ha hb hab, fun A hA => ?_⟩
    have e : L (a • z + b • w) = a * L z + b * L w := by
      simp only [L,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_add,map_smul]
      unfold Bfun
      simp only [Pi.add_apply, Pi.smul_apply, frob_add_left, frob_smul_left,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [e]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hz'' A hA) ha)
      (mul_le_mul_of_nonneg_left (hw'' A hA) hb)).trans ?_
    rw [← add_mul,hab,one_mul]
  have hm : f y ∈ U := by
    refine convexHull_min ?_ hc (hsel y hy)
    rintro _ ⟨a,⟨ha,hmin⟩,rfl⟩
    exact ⟨ha,subset_convexHull ℝ _ ⟨a,ha,rfl⟩,fun b hb => by
      simpa [obj,L] using hmin b hb⟩
  exact ⟨hm.1,hm.2.1,fun a ha => by simpa [obj,L] using hm.2.2 a ha⟩

namespace Mixture

private def vel (S : Sys n p k) (r : ℕ) (QR : KM k) (g : Lev r k × Lev r k → Lev r k)
    (E : Lev r k) : State k → ℕ → KM k :=
  fun s => embL (g (resL (Brho S r QR s), E))

variable {g : Lev r k × Lev r k → Lev r k}

private lemma VAE_KA (h : S.Good QL QR SR) (hr : 1 ≤ r) (hg : ∀ y ∈ KBf r QR ×ˢ KBf r QR, g y ∈ KAf r QL) {E : Lev r k} (hE : E ∈ KBf r QR) {s : State k}
    (hs : IsState r s) : vel S r QR g E s ∈ KA r QL :=
  hg _ ⟨resL_Brho h hr hs, hE⟩

private lemma VAE_ok (h : S.Good QL QR SR) (hr : 1 ≤ r) (hg : ∀ y ∈ KBf r QR ×ˢ KBf r QR, g y ∈ KAf r QL) {E : Lev r k} (hE : E ∈ KBf r QR) :
    VelOK r (vel S r QR g E) (trace QL) :=
  ⟨fun s hs => (VAE_KA h hr hg hE hs).1, fun s hs l i j => by
    have := KA_entry (VAE_KA h hr hg hE hs) l i j
    rwa [show trunc r (vel S r QR g E s) = vel S r QR g E s from trunc_embL _] at this⟩

private lemma node_contOn (h : S.Good QL QR SR) (hr : 1 ≤ r)
    (hg : ∀ y ∈ KBf r QR ×ˢ KBf r QR, g y ∈ KAf r QL) (hc : ContinuousOn g (KBf r QR ×ˢ KBf r QR))
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) : ∀ j ≤ N,
    ContinuousOn (fun E => eNode (vel S r QR g E) (fun s => Brho S r QR s) (eps0 r ε) N j) (KBf r QR) := by
  intro j
  induction j with
  | zero => intro _; exact continuousOn_const
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    have hst : ∀ E ∈ KBf r QR, IsState r (eSt (vel S r QR g E) (fun s => Brho S r QR s) (eps0 r ε) N j) :=
      fun E hE => eSt_state hN (VAE_ok h hr hg hE) (Brho_ok h hr) (eps0_mono hε) (by omega)
    have hstc : ContinuousOn (fun E => eSt (vel S r QR g E) (fun s => Brho S r QR s) (eps0 r ε) N j)
        (KBf r QR) := continuousOn_const.prodMk ihj
    have hB : ContinuousOn (fun E => Brho S r QR (eSt (vel S r QR g E) (fun s => Brho S r QR s) (eps0 r ε) N j))
        (KBf r QR) := (Brho_contOn h hr).comp hstc hst
    have hA : ContinuousOn (fun E => vel S r QR g E
        (eSt (vel S r QR g E) (fun s => Brho S r QR s) (eps0 r ε) N j)) (KBf r QR) :=
      continuous_embL.comp_continuousOn (ContinuousOn.comp (g := g)
        (f := fun E => (resL (r := r) (Brho S r QR (eSt (vel S r QR g E) (fun s => Brho S r QR s) (eps0 r ε) N j)), E))
        hc (((continuous_resL (r := r)).comp_continuousOn hB).prodMk continuousOn_id)
        fun E hE => ⟨resL_Brho h hr (hst E hE), hE⟩)
    have hfin := (ihj.fst.add (hA.const_smul ((N : ℝ)⁻¹))).prodMk (ihj.snd.add (hB.const_smul ((N : ℝ)⁻¹)))
    exact hfin

/-- The map `B_end ↦ B̄`, on the levels `0, …, r`. -/
private def PhiMix (S : Sys n p k) (r : ℕ) (QR : KM k) (g : Lev r k × Lev r k → Lev r k) (ε : ℝ) (N : ℕ) (E : Lev r k) : Lev r k :=
  resL (∑ j ∈ range N, (N : ℝ)⁻¹ • eVB (vel S r QR g E) (fun s => Brho S r QR s) (eps0 r ε) N j)

private lemma PhiE_contOn (h : S.Good QL QR SR) (hr : 1 ≤ r)
    (hg : ∀ y ∈ KBf r QR ×ˢ KBf r QR, g y ∈ KAf r QL) (hc : ContinuousOn g (KBf r QR ×ˢ KBf r QR))
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) : ContinuousOn (PhiMix S r QR g ε N) (KBf r QR) := by
  have hB : ∀ j ∈ range N, ContinuousOn (fun E => (N : ℝ)⁻¹ •
      Brho S r QR (eSt (vel S r QR g E) (fun s => Brho S r QR s) (eps0 r ε) N j)) (KBf r QR) := fun j hj => by
    have ihj := node_contOn h hr hg hc hε hN j (Finset.mem_range.1 hj).le
    exact ((Brho_contOn h hr).comp (continuousOn_const.prodMk ihj) fun E hE =>
      eSt_state hN (VAE_ok h hr hg hE) (Brho_ok h hr) (eps0_mono hε) (Finset.mem_range.1 hj).le).const_smul
        ((N : ℝ)⁻¹)
  exact continuous_resL.comp_continuousOn (continuousOn_finsetSum _ hB)

private lemma PhiE_maps (h : S.Good QL QR SR) (hr : 1 ≤ r) (hg : ∀ y ∈ KBf r QR ×ˢ KBf r QR, g y ∈ KAf r QL) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) :
    Set.MapsTo (PhiMix S r QR g ε N) (KBf r QR) (KBf r QR) := fun E hE =>
  resL_KBf (Bbar_KB h hr hε hN (VAE_ok h hr hg hE))

end Mixture

open Mixture in
set_option maxHeartbeats 1500000 in
theorem upper_brouwer_jensen (h : S.Good QL QR SR) (hr : 1 ≤ r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hW : ∀ s : State k, SEps r QL QR ε s → S.Wbr r s ≤ om)
    {J : ℝ} (hC : JensenBound S r QL QR J) :
    S.FF ≤ S.Snr r QL QR + errB n p r QL QR S.lam ε om + J := by
  obtain ⟨C, hCb⟩ := h.P_bdd (r := r)
  have hQL := h.hQL
  have hbdd : BddAbove ((fun B => sInf ((fun A => S.P r QR A B) '' KA r QL)) '' KB r QR) :=
    ⟨C, by
      rintro _ ⟨B, hB, rfl⟩
      exact (csInf_le (s := (fun A => S.P r QR A B) '' KA r QL) ⟨-C, by rintro _ ⟨A, hA, rfl⟩; exact neg_le_of_abs_le (hCb A hA B hB)⟩
        ⟨0, zero_KA hQL, rfl⟩).trans (le_of_abs_le (hCb 0 (zero_KA hQL) B hB))⟩
  have key : ∀ η > 0, ∀ κ > 0, S.FF ≤ S.Snr r QL QR + errB n p r QL QR S.lam ε om + J + (η + κ) := by
    intro η hη κ hκ
    obtain ⟨N, hN, hfol⟩ := follow_R_gen h hr hε hW hκ
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨g,v,hgc,hv⟩ := chooseMix (r := r) h hη
    have hg : ∀ y ∈ KBf r QR ×ˢ KBf r QR, g y ∈ KAf r QL := fun y hy => (hv y hy).1
    obtain ⟨E, hE, hfix⟩ := GaussianComparison.Brouwer.brouwer_convex (isCompact_KBf h.hQR) (convex_KBf QR)
      ⟨_, resL_KBf (KB_const (r := r) h.hQR)⟩ (Mixture.PhiE_contOn h hr hg hgc hε hN) (Mixture.PhiE_maps h hr hg hε hN)
    set VA := Mixture.vel S r QR g E with hVAdef
    set VB : State k → ℕ → KM k := fun s => Brho S r QR s with hVBdef
    have hVA := Mixture.VAE_ok h hr hg hE
    have core := hfol VA hVA (fun s hs => (Mixture.VAE_KA h hr hg hE hs).2)
    set Bb := ∑ j ∈ range N, (N : ℝ)⁻¹ • eVB VA VB (eps0 r ε) N j with hBbdef
    set Ab := ∑ j ∈ range N, (N : ℝ)⁻¹ • eVA VA VB (eps0 r ε) N j with hAbdef
    have hBb : Bb ∈ KB r QR := Bbar_KB h hr hε hN hVA
    have hEB : embL E = trunc r Bb := by
      rw [← embL_res]
      exact congrArg embL hfix.symm
    have hTE : ∀ A, S.T r A Bb = S.T r A (embL E) := fun A => by
      rw [hEB]; exact S.F_congr (r := r) (fun l _ => rfl) (fun l hl => (trunc_le hl).symm)
    have hst : ∀ j ∈ range N, IsState r (eSt VA VB (eps0 r ε) N j) := fun j hj =>
      eSt_state hN hVA (Brho_ok h hr) (eps0_mono hε) (Finset.mem_range.1 hj).le
    let Y := fun j => (resL (r := r) (Brho S r QR (eSt VA VB (eps0 r ε) N j)), E)
    have hy : ∀ j ∈ range N, Y j ∈ KBf r QR ×ˢ KBf r QR :=
      fun j hj => ⟨resL_Brho h hr (hst j hj),hE⟩
    have hJ : S.T r Ab (embL E) ≤ (N : ℝ)⁻¹ * ∑ j ∈ range N, v (Y j) + J := by
      have hh := (convex_convexHull ℝ ((fun a : Lev r k => (a,S.T r (embL a) (embL E))) '' KAf r QL)).sum_mem
        (t := range N) (w := fun _ => (N : ℝ)⁻¹) (z := fun j => (g (Y j),v (Y j)))
        (fun _ _ => inv_nonneg.2 hN'.le)
        (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_inv_cancel₀ hN'.ne'])
        (fun j hj => (hv _ (hy j hj)).2.1)
      have ht := hC E hE _ hh
      simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,map_sum,map_smul,smul_eq_mul] at ht
      rw [Finset.mul_sum]
      exact ht
    have hstep : ∀ A' ∈ KA r QL, ∀ j ∈ range N,
        v (Y j) + Bfun S.lam r QR (eVA VA VB (eps0 r ε) N j) (eVB VA VB (eps0 r ε) N j) ≤
        S.T r A' (embL E) + Bfun S.lam r QR A' (eVB VA VB (eps0 r ε) N j) + η := by
      intro A' hA' j hj
      have hmin := (hv _ (hy j hj)).2.2 _ (resL_KAf hA')
      change v (Y j) + Bfun S.lam r QR (embL (g (Y j))) (embL (resL (r := r)
        (Brho S r QR (eSt VA VB (eps0 r ε) N j)))) ≤ S.T r (embL (resL (r := r) A')) (embL E) +
        Bfun S.lam r QR (embL (resL (r := r) A')) (embL (resL (r := r) (Brho S r QR
          (eSt VA VB (eps0 r ε) N j)))) + η at hmin
      simp only [embL_res] at hmin
      have hT' : S.T r (trunc r A') (embL E) = S.T r A' (embL E) :=
        S.F_congr (r := r) (fun l hl => trunc_le hl) (fun _ _ => rfl)
      have hB1 := Bfun_congr (r := r) S.lam QR
        (A := embL (g (Y j)))
        (A' := embL (g (Y j)))
        (B := trunc r (Brho S r QR (eSt VA VB (eps0 r ε) N j))) (B' := Brho S r QR (eSt VA VB (eps0 r ε) N j))
        (fun _ _ => rfl) (fun l hl => trunc_le hl)
      have hB2 := Bfun_congr (r := r) S.lam QR (A := trunc r A') (A' := A')
        (B := trunc r (Brho S r QR (eSt VA VB (eps0 r ε) N j))) (B' := Brho S r QR (eSt VA VB (eps0 r ε) N j))
        (fun l hl => trunc_le hl) (fun l hl => trunc_le hl)
      rw [hB1,hB2,hT'] at hmin
      exact hmin
    have hfinal : ∀ A' ∈ KA r QL, S.FF - J - (η + κ) - errB n p r QL QR S.lam ε om ≤ S.P r QR A' Bb := by
      intro A' hA'
      have hsum := Finset.sum_le_sum fun j hj => hstep A' hA' j hj
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
      have hBs := Bfun_sum_right (r := r) hN S.lam QR A' (fun j => eVB VA VB (eps0 r ε) N j)
      have hcore := (abs_le.1 core).2
      rw [hTE] at hcore
      have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN'.le)
      have h2 : (N : ℝ)⁻¹ * ((N : ℝ) * S.T r A' (embL E) + ∑ j ∈ range N, Bfun S.lam r QR A'
          (eVB VA VB (eps0 r ε) N j) + (N : ℝ) * (η)) = S.T r A' (embL E) +
          (N : ℝ)⁻¹ * ∑ j ∈ range N, Bfun S.lam r QR A' (eVB VA VB (eps0 r ε) N j) + η := by
        field_simp
      rw [h2, mul_add] at h1
      unfold Sys.P
      rw [hTE A', hBs]
      linarith
    have hle : S.FF - J - (η + κ) - errB n p r QL QR S.lam ε om ≤ sInf ((fun A => S.P r QR A Bb) '' KA r QL) :=
      le_csInf ⟨_, ⟨0, zero_KA hQL, rfl⟩⟩ (by rintro _ ⟨A', hA', rfl⟩; exact hfinal A' hA')
    have := le_csSup hbdd ⟨Bb, hBb, rfl⟩
    unfold Sys.Snr
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  linarith [key _ (half_pos hδ) _ (half_pos hδ)]

end GaussianComparison.Cascade

namespace GaussianComparison.Cascade
variable {n p k r : ℕ} {S : Sys n p k} {QL QR : KM k}

theorem jensen_of_approx {ζ : ℝ} (h : ∀ E ∈ KBf r QR, ∃ f : Lev r k → ℝ,
    ConvexOn ℝ (KAf r QL) f ∧ ∀ a ∈ KAf r QL, |S.T r (embL a) (embL E) - f a| ≤ ζ) :
    JensenBound S r QL QR (2*ζ) := by
  intro E hE z hz
  obtain ⟨f,hc,hf⟩ := h E hE
  let U := {x : Lev r k × ℝ | x.1 ∈ KAf r QL ∧ f x.1 ≤ x.2 + ζ}
  have hu : Convex ℝ U := by
    rintro x ⟨hx,hfx⟩ y ⟨hy,hfy⟩ a b ha hb hab
    refine ⟨hc.1 hx hy ha hb hab, (hc.2 hx hy ha hb hab).trans ?_⟩
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hfx ha,mul_le_mul_of_nonneg_left hfy hb,
      congrArg (fun t => t * ζ) hab]
  have hmem : z ∈ U := by
    refine convexHull_min ?_ hu hz
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨ha,?_⟩
    change f a ≤ S.T r (embL a) (embL E) + ζ
    linarith [(abs_le.mp (hf a ha)).1]
  linarith only [hmem.2,(abs_le.mp (hf z.1 hmem.1)).2]
end GaussianComparison.Cascade
