/- Paper II. A fixed separated net allows even a discontinuous selected landscape.
The finite-size constant from Paper V is independent of the modulus on that net. -/
import GaussianComparison.Cascade.NoSyncCor

open Finset Real MeasureTheory Matrix Filter Topology Module
open GaussianComparison.Gauss
open scoped MatrixOrder
noncomputable section
namespace GaussianComparison.Static

private lemma packing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : Set E} {R s : ℝ} (hs : 0 < s) (hR0 : 0 ≤ R)
    (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ C : Finset E, ↑C ⊆ S ∧ (∀ c ∈ C, ∀ d ∈ C, c ≠ d → s ≤ dist c d) ∧ ∀ x ∈ S, ∃ c ∈ C, dist x c ≤ s := by
  classical
  set μ : Measure E := Measure.addHaar
  let Sep : Finset E → Prop := fun C => ↑C ⊆ S ∧ ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → s ≤ dist c c'
  have hbd : ∀ C, Sep C → (C.card : ℝ) ≤ (1 + 2 * R / s) ^ finrank ℝ E := fun C hC => by
    have h := card_sep_le μ (r := s / 2) (R := R) (by linarith) hR0 (fun c hc => hS c (hC.1 hc))
      (fun c hc c' hc' hne => by linarith [hC.2 c hc c' hc' hne])
    have hp : 0 < (s / 2) ^ finrank ℝ E := by positivity
    have : (1 + 2 * R / s) ^ finrank ℝ E = (R + s / 2) ^ finrank ℝ E / (s / 2) ^ finrank ℝ E := by
      rw [← div_pow]; congr 1; field_simp; ring
    rw [this, le_div_iff₀ hp]; exact h
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ C, Sep C → C.card ≤ M :=
    ⟨⌈(1 + 2 * R / s) ^ finrank ℝ E⌉₊, fun C hC => by exact_mod_cast (hbd C hC).trans (Nat.le_ceil _)⟩
  let P : ℕ → Prop := fun m => ∃ C, Sep C ∧ C.card = m
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨C, hC, hCm⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le M) hP0
  refine ⟨C, hC.1, hC.2, fun x hx => ?_⟩
  by_contra! hfar
  have hxC : x ∉ C := fun hxC => by have := hfar x hxC; simp at this; linarith
  have hsep : Sep (insert x C) := by
    refine ⟨by rw [Finset.coe_insert]; exact Set.insert_subset hx hC.1, ?_⟩
    intro c hc c' hc' hne
    rcases Finset.mem_insert.1 hc with h1 | h1 <;> rcases Finset.mem_insert.1 hc' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]; exact (hfar c' h2).le
    · rw [h2, dist_comm]; exact (hfar c h1).le
    · exact hC.2 c h1 c' h2 hne
  have hle : (insert x C).card ≤ Nat.findGreatest P M :=
    Nat.le_findGreatest (hM _ hsep) ⟨_, hsep, rfl⟩
  rw [Finset.card_insert_of_notMem hxC, ← hCm] at hle
  omega


private lemma separatedNet {k n : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hn : 0 < n) {S : Set (Mat n k)} (hS : ∀ L ∈ S, OnShell (n : ℝ) Q L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (Mat n k), ↑N ⊆ S ∧
      (∀ L ∈ N, ∀ M ∈ N, L ≠ M → δ ≤ √(frob (L - M) (L - M)) / √(n : ℝ)) ∧
      ∀ L ∈ S, ∃ M ∈ N, √(frob (L - M) (L - M)) / √(n : ℝ) ≤ δ := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  obtain ⟨C, hCS, hCc, hCov⟩ := packing (E := EuclideanSpace ℝ (Fin n × Fin k)) (S := vecE '' S)
    (R := √(n : ℝ) * √(Matrix.trace Q)) (s := δ * √(n : ℝ)) (by nlinarith [hδ]) (by positivity)
    (by
      rintro _ ⟨L, hL, rfl⟩
      rw [← Real.sqrt_sq (norm_nonneg (vecE L)), norm_vecE_sq, show (∑ i, ∑ j, L i j * L i j) = n * trace Q from Cascade.frob_of_shell (hS L hL)]
      by_cases hQ : 0 ≤ Matrix.trace Q
      · rw [Real.sqrt_mul hn'.le]
      · push Not at hQ
        rw [Real.sqrt_eq_zero'.2 (by nlinarith), Real.sqrt_eq_zero'.2 hQ.le]; simp)
  refine ⟨C.image unvecE, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨L', hL', rfl⟩ := hCS hc
    exact hL'
  · intro L hL M hM hne
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hM
    obtain ⟨L, _, rfl⟩ := hCS hc
    obtain ⟨M, _, rfl⟩ := hCS hd
    have h := hCc _ hc _ hd (fun e => hne (congrArg unvecE e))
    rw [dist_vecE] at h
    exact (le_div_iff₀ hsn).2 h
  · intro L hL
    obtain ⟨c, hc, hd⟩ := hCov (vecE L) ⟨L, hL, rfl⟩
    obtain ⟨L', hL', rfl⟩ := hCS hc
    refine ⟨L', Finset.mem_image.2 ⟨vecE L', hc, rfl⟩, ?_⟩
    rw [dist_vecE] at hd
    rw [div_le_iff₀ hsn]; exact hd

set_option maxHeartbeats 800000 in
/-- Shell comparison at a fixed mesh, allowing a nonzero right limit of the oscillation bound. -/
theorem mgordon_net_bound {k : ℕ} (hk : 0 < k) {α : ℝ} {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    {n p : ℕ → ℕ} {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hS : ShellSeq k α QL QR Ah Bh n p SL SR) :
    ∃ C > 0, ∀ (ϖ : ℝ → ℝ), Monotone ϖ → (∀ x, 0 ≤ ϖ x) →
      ∀ f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ, (∀ j, ModCont ϖ (SL j) (SR j) (f j)) →
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ j in atTop,
        -(2 * (C * δ + ϖ δ)) - ε ≤
          (EVc Ah Bh (SL j) (SR j) (f j) 1 - EVc Ah Bh (SL j) (SR j) (f j) 0) / n j := by
  have hα := hS.hα
  set Cm : ℝ := √((32 * gm 1 + 1) * (2 + 1 / α)) * (√(trace QR) + √(trace QL)) +
    √((1 / α + 1) * k + 1) * √(frob Ah Ah) + √(k + 1) * √(frob Bh Bh)
  set C : ℝ := max Cm 1
  have hC1 : 1 ≤ C := le_max_right _ _
  refine ⟨C, by linarith, ?_⟩
  intro ϖ hϖm hϖ0 f hf δ hδ ε hε
  have hδ0 : 0 < δ := hδ.1
  have hp_tend : Tendsto p atTop atTop := by
    have h1 : ∀ᶠ j in atTop, (n j : ℝ) / p j ≤ 2 * α :=
      ((tendsto_order.1 hS.hnp).2 (2 * α) (by linarith)).mono fun j hj => hj.le
    have h2 : Tendsto (fun j => (n j : ℝ) / (2 * α)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hS.hn).atTop_div_const (by linarith)
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' atTop (h1.mono fun j hj => ?_) h2)
    have hp0 : (0 : ℝ) < p j := by exact_mod_cast (hS.hpos j).2
    rw [div_le_iff₀ hp0] at hj
    rw [div_le_iff₀ (by linarith)]
    linarith
  set ab := max (2 * α) (1 / α + 1)
  obtain ⟨D, hD, hcomp⟩ := Cascade.cor_gordon_nosync hk ab QL QR
  have ht : Tendsto (fun j => (p j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp_tend
  have ht1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp ht
  have ht2 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).tendsto_div_nhds_zero.comp ht
  have hi : Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 (1 / α)) := by
    simpa [inv_div, one_div] using hS.hnp.inv₀ hα.ne'
  filter_upwards [hp_tend.eventually (eventually_ge_atTop 2),
    ht1.eventually (gt_mem_nhds (show (0 : ℝ) < δ / D by positivity)),
    ht2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / D by positivity)),
    hS.hnp.eventually (gt_mem_nhds (show α < 2 * α by linarith)),
    hi.eventually (gt_mem_nhds (show 1 / α < 1 / α + 1 by linarith))] with j hp2 hsmall hlog hnp hpn
  have hn := (hS.hpos j).1
  have hp := (hS.hpos j).2
  have hnr : (0 : ℝ) < n j := Nat.cast_pos.2 hn
  obtain ⟨L, hL, hsL, hcL⟩ := separatedNet hn (hS.shL j) hδ0
  obtain ⟨R, hR, hsR, hcR⟩ := separatedNet hp (hS.shR j) hδ0
  have hl : (↑L : Set (Mat (n j) k)).Nonempty := by
    obtain ⟨x,hx,_⟩ := hcL _ (hS.neL j).some_mem
    exact ⟨x,hx⟩
  have hr : (↑R : Set (Mat (p j) k)).Nonempty := by
    obtain ⟨x,hx,_⟩ := hcR _ (hS.neR j).some_mem
    exact ⟨x,hx⟩
  let w := fun x => if x < δ then 0 else ϖ x
  have hw : Modulus w := by
    refine ⟨fun x y h => ?_, fun x => ?_, ?_⟩
    · unfold w
      split_ifs with h1 h2
      · exact le_rfl
      · exact hϖ0 _
      · linarith
      · exact hϖm h
    · unfold w
      split <;> first | exact le_rfl | exact hϖ0 _
    · exact tendsto_const_nhds.congr' ((gt_mem_nhds hδ0 : ∀ᶠ x in 𝓝 0, x < δ).filter_mono
        nhdsWithin_le_nhds |>.mono fun x hx => (ite_eq_left hx).symm)
  have hf' : ModCont w ↑L ↑R (f j) := by
    intro x hx y hy u hu v hv
    unfold w
    split
    next hd =>
      unfold dLR at hd
      have ex : x = y := by
        by_contra he
        linarith [hsL x hx y hy he, show 0 ≤ √(frob (u-v) (u-v)) / √(p j : ℝ) by positivity]
      have eu : u = v := by
        by_contra he
        linarith [hsR u hu v hv he, show 0 ≤ √(frob (x-y) (x-y)) / √(n j : ℝ) by positivity]
      simp [ex, eu]
    exact hf j x (hL hx) y (hL hy) u (hR hu) v (hR hv)
  have haux := hcomp _ _ ↑L ↑R w (f j)
    ⟨hn,hp,hS.hQL.posSemidef,hS.hQR.posSemidef,L.finite_toSet.isCompact,R.finite_toSet.isCompact,
      hl,hr,fun x hx => hS.shL j x (hL hx),fun x hx => hS.shR j x (hR hx),hw,hf'⟩
    (le_trans (le_of_lt hnp) (le_max_left _ _)) (le_trans (le_of_lt hpn) (le_max_right _ _)) hp2 Ah Bh hS.hAh hS.hBh
  change (p j : ℝ) ^ (-(1 / 12) : ℝ) < δ / D at hsmall
  change log (p j) / (p j : ℝ) ^ (1 / 12 : ℝ) < ε / D at hlog
  have hw0 : w (D * (p j : ℝ) ^ (-(1 / 12) : ℝ)) = 0 := ite_eq_left (by rw [mul_comm]; exact (lt_div_iff₀ hD).1 hsmall)
  have heq : EV1 ↑L ↑R (f j) = EVc Ah Bh ↑L ↑R (f j) 1 := by
    unfold EV1 EVc
    congr 1; ext ω; congr 1; ext x u; simp [Hc]
  rw [hw0, add_zero, heq, rpow_neg (by positivity), inv_mul_eq_div, le_div_iff₀ hnr] at haux
  have hlog' := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hD).1 hlog).le hnr.le
  have hnet (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := EVc_net_le (Ah := Ah) (Bh := Bh) hn hp (hS.shL j) (hS.shR j) (hS.neL j) (hS.neR j)
    (f_bdd_net hϖm (hf j) hL hR hcL hcR) hϖm (hf j) hL hR hl hr hcL hcR hδ0.le ht
  have hn1 : 1 ≤ (n j : ℝ) := by exact_mod_cast hn
  have hEn := En_le (k := k) hα hn1 ((div_le_iff₀ hnr).1 (le_of_lt hpn))
    (X := √(trace QR) + √(trace QL)) (Y := √(frob Ah Ah)) (Z := √(frob Bh Bh))
    (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcost := mul_le_mul_of_nonneg_left (hEn.trans (mul_le_mul_of_nonneg_left
    (show Cm ≤ C from le_max_left _ _) hnr.le)) hδ0.le
  rw [le_div_iff₀ hnr]
  linarith only [hcost, haux, hlog', (abs_le.mp (hnet (t := 0) ⟨le_rfl, zero_le_one⟩)).2,
    (abs_le.mp (hnet (t := 1) ⟨zero_le_one, le_rfl⟩)).1]


/-- Paper II, off-shell comparison without synchronization. -/
theorem thm_offshell_aniso {k : ℕ} {α : ℝ} (hα : 0 < α)
    {KL KR : Set (Matrix (Fin k) (Fin k) ℝ)} (hKL : IsCompact KL) (hKR : IsCompact KR)
    (hKLpd : ∀ Q ∈ KL, Q.PosDef) (hKRpd : ∀ Q ∈ KR, Q.PosDef) :
    ∃ C > 0, ∀ {n p : ℕ → ℕ} (hpos : ∀ j, 0 < n j ∧ 0 < p j) (hn : Tendsto n atTop atTop)
    (hnp : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α))
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hcL : ∀ j, IsCompact (X := Matrix (Fin (n j)) (Fin k) ℝ) (SL j))
    (hcR : ∀ j, IsCompact (X := Matrix (Fin (p j)) (Fin k) ℝ) (SR j))
    (hL0 : ∀ j, (SL j).Nonempty) (hR0 : ∀ j, (SR j).Nonempty)
    (hGL : ∀ j, ∀ L ∈ SL j, cg (n j : ℝ) L L ∈ KL) (hGR : ∀ j, ∀ R ∈ SR j, cg (p j : ℝ) R R ∈ KR)
    {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ) {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (hf : ∀ j, ModContA ϖ A (SL j) (SR j) (f j)),
    ∀ δ > 0, ∀ ε > 0, ∀ᶠ j in atTop, ∀ Q ∈ KL, (sliceL (SL j) Q δ).Nonempty →
      -(C * (δ + ϖ (C * δ))) - ε ≤ (EV1 (SL j) (SR j) (f j) - EVaux (SL j) (SR j) (f j) Q δ) / n j := by
  exact offshell_aniso_of_estimate (@mgordon_net_bound) hα hKL hKR hKLpd hKRpd

/-- Paper II, off-shell comparison without synchronization. -/
theorem thm_offshell {k : ℕ} {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ}
    (hpos : ∀ j, 0 < n j ∧ 0 < p j) (hn : Tendsto n atTop atTop)
    (hnp : Tendsto (fun j => (n j : ℝ) / p j) atTop (𝓝 α))
    {KL KR : Set (Matrix (Fin k) (Fin k) ℝ)} (hKL : IsCompact KL) (hKR : IsCompact KR)
    (hKLpd : ∀ Q ∈ KL, Q.PosDef) (hKRpd : ∀ Q ∈ KR, Q.PosDef)
    {SL : ∀ j, Set (Mat (n j) k)} {SR : ∀ j, Set (Mat (p j) k)}
    (hcL : ∀ j, IsCompact (X := Matrix (Fin (n j)) (Fin k) ℝ) (SL j))
    (hcR : ∀ j, IsCompact (X := Matrix (Fin (p j)) (Fin k) ℝ) (SR j))
    (hL0 : ∀ j, (SL j).Nonempty) (hR0 : ∀ j, (SR j).Nonempty)
    (hGL : ∀ j, ∀ L ∈ SL j, cg (n j : ℝ) L L ∈ KL) (hGR : ∀ j, ∀ R ∈ SR j, cg (p j : ℝ) R R ∈ KR)
    {ϖ : ℝ → ℝ} (hϖ : Modulus ϖ) {f : ∀ j, Mat (n j) k → Mat (p j) k → ℝ}
    (hf : ∀ j, ModCont ϖ (SL j) (SR j) (f j)) :
    ∃ C > 0, ∀ δ > 0, ∀ ε > 0, ∀ᶠ j in atTop, ∀ Q ∈ KL, (sliceL (SL j) Q δ).Nonempty →
      -(C * (δ + ϖ (C * δ))) - ε ≤ (EV1 (SL j) (SR j) (f j) - EVaux (SL j) (SR j) (f j) Q δ) / n j := by
  exact offshell_of_estimate (@mgordon_net_bound) hα hpos hn hnp hKL hKR hKLpd hKRpd hcL hcR hL0 hR0 hGL hGR hϖ hf

end GaussianComparison.Static
