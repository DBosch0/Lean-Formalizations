import GaussianComparison.Limit.AdaptiveOverlap
import GaussianComparison.Limit.AdaptivePrimitive

/-! Existence of the self-consistent one-level path for the pure code. -/
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit
open HierCode
namespace Adaptive
variable {n p a M : ℕ} [NeZero a] [NeZero M]

private def profile (A0 A1 : ℝ) (x : Path) (t : ℝ) : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun l => (1-t) * two A0 A1 l,
   two (x 1 - x (Set.projIcc 0 1 zero_le_one t)) (1-t),
   two (A0 * x (Set.projIcc 0 1 zero_le_one t)) (A1 * t))

private theorem profile_eq {x : Path} {B : ℝ → ℝ} (hb : Continuous B)
    (hx : ∀ t : unitInterval, x t = ∫ s in (0:ℝ)..(t:ℝ), B s)
    (A0 A1 t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    adP A0 A1 B t = profile A0 A1 x t := by
  have h1 : x 1 = ∫ s in (0:ℝ)..1, B s := hx 1
  have ht' : x (Set.projIcc 0 1 zero_le_one t) = ∫ s in (0:ℝ)..t, B s := by
    rw [Set.projIcc_of_mem _ ht]; exact hx ⟨t,ht⟩
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hb.intervalIntegrable 0 t (μ := volume)) (hb.intervalIntegrable t 1)
  unfold adP adProf profile
  refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun l => ?_) (funext fun l => ?_))
  · simp [intervalIntegral.integral_const]
  · by_cases h : l = 0
    · simp [two,h,ht',h1,← h2]
    · simp [two,h,intervalIntegral.integral_const]
  · by_cases h : l = 0
    · simp [two,h,ht',intervalIntegral.integral_const_mul]
    · simp [two,h,intervalIntegral.integral_const,mul_comm]

/-- At finite size one measurable choice works simultaneously at all times on
every shell code. Outside the shell the response is clipped to the unit interval. -/
theorem exists_path (NL : Fin a → Mat n 1) (A0 A1 : ℝ) {κ β lam : ℝ}
    (hk : 0 < κ) (hb : 0 < β) (hl : 0 < lam) :
    ∃ B : (Fin M → Mat p 1) → ℝ → ℝ,
      (∀ c, Continuous (B c) ∧ ∀ t, B c t ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ t, Measurable fun c => B c t) ∧
      ∀ c, (∀ i, sqn (c i) = p) → ∀ t ∈ Set.Icc (0:ℝ) 1,
        B c t = hierPair (r := 1) NL c (fun _ _ => 0) (two 0 κ) β lam
          (adProf (fun _ => two A0 A1) (fun s => two (B c s) 1)) t
          (fun l x y => if l = 0 then frob (c x.2) (c y.2) / p else 0) / (κ / lam) := by
  let Ω := (Fin M → Mat p 1) × Path × ℝ
  let R (z : Ω) := hT NL z.1 (two 0 κ) β lam (profile A0 A1 z.2.1 z.2.2) z.2.2 0
    (fun x y => frob (z.1 x.2) (z.1 y.2) / p)
  have hc : Continuous R := by
    refine continuous_root NL continuous_fst (continuous_snd.comp continuous_snd) ?_ hk hb hl
    have he : Continuous fun z : Ω => z.2.1 (Set.projIcc 0 1 zero_le_one z.2.2) :=
      continuous_eval.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp (continuous_snd.comp continuous_snd)))
    unfold profile two
    refine Continuous.prodMk (continuous_pi fun l => ?_) (Continuous.prodMk (continuous_pi fun l => ?_) (continuous_pi fun l => ?_))
    all_goals split_ifs <;> fun_prop
  let G (z : Ω) := max 0 (min 1 (R z))
  have hg : Continuous G := continuous_const.max (continuous_const.min hc)
  have hG (z : Ω) : G z ∈ Set.Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨x,hx,he⟩ := primitive G hg (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hG z).1]; exact (hG z).2)
  let B (c : Fin M → Mat p 1) (t : ℝ) := G (c,x c,t)
  have hB (c) : Continuous (B c) := hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine ⟨B,fun c => ⟨hB c,fun t => hG _⟩,fun t => hg.measurable.comp
    (measurable_id.prodMk (hx.prodMk measurable_const)),?_⟩
  intro c hs t ht
  rw [hierPair_zero NL c t hk hb hl,show adProf _ _ = adP A0 A1 (B c) from rfl,
    profile_eq (hB c) (he c) A0 A1 t ht]
  have hr := root_range NL c hk hb hl hs (profile A0 A1 (x c) t) t
  change max 0 (min 1 (R (c,x c,t))) = R (c,x c,t)
  exact (congrArg (max (0:ℝ)) (min_eq_right hr.2)).trans (max_eq_right hr.1)
end Adaptive

/-- The selected path exists before any covariance bound is assumed. -/
theorem cor_hierad_exists {α γ κ A0 A1 lam : ℝ} {n p a : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p)
    (hκ : kstar α γ ≤ κ) (hA : 0 ≤ A0 ∧ A0 ≤ A1) (hlam : κ < lam) (β δ : ℕ → ℝ)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 - κ / lam) (hδ : Tendsto δ atTop (𝓝 d)) (hβ : Tendsto (fun j => log (3 / δ j) / β j) atTop (𝓝 0))
    (hβpos : ∀ j, 0 < β j)
    (NL : ∀ j, Fin (a j) → Mat (n j) 1) [∀ j, NeZero (a j)]
    (hNL : ∀ j, 0 < δ j ∧ (a j : ℝ) ≤ (3 / δ j) ^ n j ∧ IsNet (n j) (shell (n j) one1) (NL j) (δ j)) :
    ∃ B0 : ∀ j, (Fin (Mcode γ (p j)) → Mat (p j) 1) → ℝ → ℝ,
    (∀ j code, Continuous (B0 j code) ∧ ∀ t, B0 j code t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j t, Measurable fun code => B0 j code t) ∧
    (∀ j, ∀ᵐ code ∂codeMeas (p j) (Mcode γ (p j)), ∀ t, t ∈ Set.Icc (0 : ℝ) 1 → B0 j code t =
      hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) lam
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob (code x.2) (code y.2) / p j else 0) / (κ / lam)) ∧
    ∀ c : ℝ, LimsupLe (fun j => ∫ code, (∫ t in (0 : ℝ)..1,
      (hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) lam
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob ((NL j) x.1) ((NL j) y.1) / n j * (frob (code x.2) (code y.2) / p j)
          else 0) / (κ / lam) -
       hierPair (r := 1) (NL j) code (fun _ _ => 0) (two 0 κ) (β j) lam
        (adProf (fun _ => two A0 A1) (fun s => two (B0 j code s) 1)) t
        (fun l x y => if l = 0 then frob ((NL j) x.1) ((NL j) y.1) / n j else 0) / (κ / lam) * B0 j code t))
      ∂codeMeas (p j) (Mcode γ (p j))) c →
    LimsupLe (fun j => (∫ x, PureCode.v1 γ n p j x ∂PureCode.μ γ n p j) / n j)
      (sSup {v | ∃ B0' ∈ Set.Icc (0 : ℝ) 1, v = Pclosed α γ A0 (A1 - A0) B0' κ} + κ * c / 2 +
        (1 + A1) * (lam - κ) + 2 * d) := by
  have hk : 0 < κ := lt_of_lt_of_le (hier_opt hα hγ).2.2.2.1 hκ
  have : ∀ j, NeZero (Mcode γ (p j)) := fun j => ⟨(Mcode_pos γ (p j)).ne'⟩
  choose B hB hm hs' using fun j => Adaptive.exists_path (M := Mcode γ (p j))
    (NL j) A0 A1 hk (hβpos j) (hk.trans hlam)
  have he (j : ℕ) := (ae_code_shell (M := Mcode γ (p j)) (hs.pos j).2).mono
    (fun c hc => hs' j c hc)
  exact ⟨B,hB,hm,he,fun _ hcov => cor_hierad hα hγ hs hκ hA hlam β δ hd0 hd1 hδ hβ
    hβpos NL hNL B hB hm he hcov⟩
end GaussianComparison.Limit
