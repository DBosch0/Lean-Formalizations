import GaussianComparison.Limit.ResidualCount
import GaussianComparison.Limit.ResidualTp

/-! The planted upper bound for independent uniform codewords. -/
noncomputable section
open Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open GaussianComparison.Static
namespace GaussianComparison.Limit
namespace Planted
variable {α γ a δ : ℝ} {n p M : ℕ → ℕ}

private lemma shift {α : ℝ} {n p : ℕ → ℕ} (h : Sizes α n p) (J : ℕ) :
    Sizes α (fun j => n (j+J)) (fun j => p (j+J)) :=
  ⟨fun _ => h.pos _, h.tend.comp (tendsto_add_atTop_nat J), h.ratio.comp (tendsto_add_atTop_nat J)⟩

private lemma unshift {v : ℕ → ℝ} {x : ℝ} {J : ℕ} (h : LimsupLe (fun j => v (j+J)) x) :
    LimsupLe v x := by
  intro ε he
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h ε he)
  refine eventually_atTop.mpr ⟨K+J,fun j hj => ?_⟩
  simpa [Nat.sub_add_cancel (show J ≤ j by omega)] using hK (j-J) (by omega)

private lemma optimum (hα : 1 < α) (hγ : 0 < γ) :
    ∃ a ∈ Set.Ico (0:ℝ) 1, 0 < γ - Ccos (√a) ∧
      1 - α ^ (-(1 / 2 : ℝ)) ≤ sgam α (γ - Ccos (√a)) ∧
      wm α * a + (1-a) * sgam α (γ - Ccos (√a)) = sq α γ := by
  obtain ⟨hs,hq,-⟩ := sq_spec hα hγ
  obtain ⟨-,he,hb,-⟩ := thm_twophase hα hs
  let y := max (sq α γ) (1 - α ^ (-(1 / 2 : ℝ)))
  let a := 1 - cs α (sq α γ)
  have hy : y ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨((wm_pos hα).trans hs.1).trans_le (le_max_left _ _),
      max_lt hs.2 (sub_lt_self _ (Real.rpow_pos_of_pos (by linarith) _))⟩
  have ha : a * wm α + (1-a) * y = sq α γ := by simpa [a,y] using hb
  have hsy : sq α γ ≤ y := le_max_left _ _
  have hw : wm α < y := hs.1.trans_le hsy
  have ha0 : 0 ≤ a := by nlinarith
  have ha1 : a < 1 := by nlinarith [hs.1]
  have hi : Irate α y = γ - Ccos (√a) := by
    change Iq α (sq α γ) = Ccos (√a) + Irate α y at he
    linarith
  have hα0 : 0 < α := by linarith
  have hg : 0 < γ - Ccos (√a) := by
    rw [← hi, Irate]
    exact mul_pos (by positivity) (sub_pos.mpr (Real.log_lt_sub_one_of_pos hy.1 hy.2.ne))
  obtain ⟨hz,heq,-⟩ := sgam_props hα0 hg
  have hyz := (Irate_strictAntiOn hα0).injOn (Set.Ioo_subset_Ioc_self hy)
    (Set.Ioo_subset_Ioc_self hz) (hi.trans heq.symm)
  exact ⟨a,⟨ha0,ha1⟩,hg,hyz ▸ (le_max_right _ _ : 1 - α ^ (-(1 / 2 : ℝ)) ≤ y),by rw [← hyz,mul_comm (wm α),ha]⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 600000 in
theorem band_bound (hα : 1 < α) (hs : Sizes α n p)
    (hs' : Sizes α (fun j => n j + 1) (fun j => p j + 1)) (hi : Function.Injective p)
    (hM : ∀ j, 0 < M j) (hm : Tendsto (fun j => log (M j) / ((p j+1:ℕ):ℝ)) atTop (𝓝 γ))
    (ha : a ∈ Set.Ico (0:ℝ) 1) (hd : 0 < δ) (hd1 : a+2*δ < 1)
    (hg : 0 < γ - Ccos (√a)) (hw : 1 - α ^ (-(1 / 2 : ℝ)) ≤ sgam α (γ - Ccos (√a)))
    (code : ∀ j, Ω → Fin (M j) → Mat (p j+1) 1) (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j+1) (M j)) :
    ∀ᵐ w ∂P, LimsupLe (fun j => (∫ ω, V1hat α (code j w) ω ∂gam (n j+1) (p j+1) 1) /
      ((n j+1:ℕ):ℝ)) (√(wm α * (a+2*δ) + (1-a) * sgam α (γ - Ccos (√a)))) := by
  have hd' : a+δ+δ < 1 := by linarith
  have hsh : ∀ᵐ w ∂P, ∀ j i, code j w i ∈ shell (p j+1) one1 := by
    apply ae_all_iff.mpr
    intro j
    have h : ∀ᵐ c ∂P.map (code j), ∀ i, c i ∈ shell (p j+1) one1 := by rw [hcode]; exact ae_code_shell' (Nat.succ_pos _)
    exact ae_of_ae_map (hmeas j) h
  filter_upwards [hsh, count_rate hs.tend hi hM hm ha.1 ha.2 hd hg P code hmeas hcode,
    residual_tp (m := a+δ) (δ := δ) hα hg hs hi hw P code hmeas hcode] with w hsw hcount ht
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hcount.1
  let c := fun j => code (j+J) w
  have hr : FixedCodes α (γ - Ccos (√a)) (fun j => n (j+J)) (fun j => p (j+J))
      (fun j => (edgeShell (c j) (a+δ) δ).card) (fun j => residCode (c j) (a+δ) δ) := by
    refine ⟨hα,hg,shift hs J,fun j => hJ _ (by omega), ?_, hcount.2.comp (tendsto_add_atTop_nat J)⟩
    intro j i
    let u := (edgeShell (c j) (a+δ) δ).equivFin.symm i
    have hu : c j u ∈ gate (p (j+J)+1) (a+δ) δ := (Finset.mem_filter.mp u.property).2
    have he := dir_shell (show 1 < p (j+J)+1 by have := (hs.pos (j+J)).2; omega)
      hd' ((mem_shell_one1_iff (c j u)).mp (hsw (j+J) u)) hu
    exact (mem_shell_one1_iff (residCode (c j) (a+δ) δ i)).mpr he
  have ht' : TpLimsupNonpos (n := fun j => n (j+J)) (fun j => residCode (c j) (a+δ) δ)
      ((1-sgam α (γ-Ccos (√a)))^2) := fun ε he => (tendsto_add_atTop_nat J).eventually (ht ε he)
  have hh := prop_plantedub c (shift hs' J) hα (fun j => hsw (j+J)) (m := a+δ) (by
    constructor <;> linarith [ha.1]) hd hg hr ht'
  rw [show a+δ+δ = a+2*δ by ring, show 1-(a+δ)+δ = 1-a by ring] at hh
  exact unshift (J:=J) hh


private lemma optimize (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hs' : Sizes α (fun j => n j + 1) (fun j => p j + 1)) (hi : Function.Injective p)
    (hM : ∀ j, 0 < M j) (hm : Tendsto (fun j => log (M j) / ((p j+1:ℕ):ℝ)) atTop (𝓝 γ))
    (code : ∀ j, Ω → Fin (M j) → Mat (p j+1) 1) (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j+1) (M j)) :
    ∀ᵐ w ∂P, LimsupLe (fun j => (∫ ω, V1hat α (code j w) ω ∂gam (n j+1) (p j+1) 1) /
      ((n j+1:ℕ):ℝ)) (√(sq α γ)) := by
  obtain ⟨a,ha,hg,hw,he⟩ := optimum hα hγ
  let d := fun k : ℕ => 1 / ((k:ℝ)+1)
  let b := fun k => √(wm α * (a+2*d k) + (1-a) * sgam α (γ - Ccos (√a)))
  have ht : Tendsto (fun k => a+2*d k) atTop (𝓝 a) := by
    simpa [d] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2 |>.const_add a
  have hb : Tendsto b atTop (𝓝 (√(sq α γ))) := by
    rw [← he]
    exact ((ht.const_mul (wm α)).add_const _).sqrt
  have hall : ∀ᵐ w ∂P, ∀ k, a+2*d k < 1 →
      LimsupLe (fun j => (∫ ω, V1hat α (code j w) ω ∂gam (n j+1) (p j+1) 1) / ((n j+1:ℕ):ℝ)) (b k) := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases h : a+2*d k < 1
    · exact (band_bound hα hs hs' hi hM hm ha (by unfold d; positivity) h hg hw code hmeas hcode).mono
        fun _ hh _ => hh
    · exact ae_of_all _ fun _ he' => (h he').elim
  filter_upwards [hall] with w h ε hε
  obtain ⟨k,hk,hb'⟩ := ((ht.eventually (gt_mem_nhds ha.2)).and
    (hb.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))).exists
  filter_upwards [h k hk _ (half_pos hε)] with j hj
  exact hj.trans (by linarith)

private lemma large (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) (hi : Function.Injective p)
    (ht : ∀ j, 2 ≤ n j ∧ 2 ≤ p j)
    (hM : ∀ j, 0 < M j) (hm : Tendsto (fun j => log (M j) / p j) atTop (𝓝 γ))
    (code : ∀ j, Ω → Fin (M j) → Mat (p j) 1) (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j) (M j)) :
    ∀ᵐ w ∂P, LimsupLe (fun j => (∫ ω, V1hat α (code j w) ω ∂gam (n j) (p j) 1) / n j) (√(sq α γ)) := by
  obtain ⟨n,rfl⟩ : ∃ t : ℕ → ℕ, n = fun j => t j + 1 :=
    ⟨fun j => n j - 1, funext fun j => (Nat.sub_add_cancel (hs.pos j).1).symm⟩
  obtain ⟨p,rfl⟩ : ∃ t : ℕ → ℕ, p = fun j => t j + 1 :=
    ⟨fun j => p j - 1, funext fun j => (Nat.sub_add_cancel (hs.pos j).2).symm⟩
  have hp : Tendsto p atTop atTop := by
    simpa [Function.comp_def] using (tendsto_sub_atTop_nat 1).comp hs.tend
  have hpos : ∀ j, 0 < n j ∧ 0 < p j := by
    intro j
    have := ht j
    dsimp at this
    omega
  have hs0 : Sizes α n p := by
    refine ⟨hpos,hp,?_⟩
    have hh := (hs.ratio.mul (succ_ratio hp)).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (show Tendsto (fun j => (p j:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop.comp hp))
    rw [mul_one,sub_zero] at hh
    refine hh.congr' (Eventually.of_forall fun j => ?_)
    have := (hpos j).2
    push_cast
    field_simp
    ring
  exact optimize hα hγ hs0 hs (fun i j h => hi (congrArg Nat.succ h)) hM hm code hmeas hcode

/-- Almost sure upper bound for the expectation over the residual Gaussian matrix.
Different dimensions need not be independent. -/
theorem random_upper (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) (hi : Function.Injective p)
    (hM : ∀ j, 0 < M j) (hm : Tendsto (fun j => log (M j) / p j) atTop (𝓝 γ))
    (code : ∀ j, Ω → Fin (M j) → Mat (p j) 1) (hmeas : ∀ j, AEMeasurable (code j) P)
    (hcode : ∀ j, P.map (code j) = codeMeas (p j) (M j)) :
    ∀ᵐ w ∂P, LimsupLe (fun j => (∫ ω, V1hat α (code j w) ω ∂gam (n j) (p j) 1) / n j) (√(sq α γ)) := by
  have hn := tendsto_n_atTop (by linarith : 0 < α) hs
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((hn.eventually_ge_atTop 2).and (hs.tend.eventually_ge_atTop 2))
  have hbig : ∀ j, 2 ≤ n (j+J) ∧ 2 ≤ p (j+J) := fun j =>
    ⟨by exact_mod_cast (hJ (j+J) (by omega)).1, (hJ (j+J) (by omega)).2⟩
  have h := large (M := fun j => M (j+J)) hα hγ (shift hs J) (fun i j h => Nat.add_right_cancel (hi h))
    hbig (fun _ => hM _) (hm.comp (tendsto_add_atTop_nat J)) (fun j => code (j+J))
    (fun _ => hmeas _) (fun _ => hcode _)
  exact h.mono fun w hw => unshift (J:=J) hw

end Planted
end GaussianComparison.Limit
