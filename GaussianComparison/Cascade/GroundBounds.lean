import GaussianComparison.Cascade.LowerAll
import GaussianComparison.Cascade.HighTA
open Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

noncomputable section
namespace GaussianComparison.Cascade
variable {n p k : ℕ} {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

/-- The soft minimum dominates the ground state even when the outer law has no atoms. -/
theorem ground_le_FF (h : S.Good QL QR SR) :
    (∫ ω, groundV SR S.Φ ω ∂gam n p k) / n ≤ S.FF := by
  let s : State k := (0,0,0)
  let H := S.H (r := 0) s
  have he (ω : Branch (Noise n p k → ℝ) 0) (R : Mat p k) :
      H ω R = -S.lam * S.Φ R (Xc (ω 0) * R) := by
    have hz : ∀ l, msq ((0 : ℕ → KM k) l - prevM 0 l) = 0 := fun l => by
      have : (0 : ℕ → KM k) l - prevM 0 l = 0 := by unfold prevM; split_ifs <;> simp
      rw [this]; exact CFC.sqrt_zero
    have h1 : hF (0 : ℕ → KM k) ω = 0 := Finset.sum_eq_zero fun l _ => by rw [hz, Matrix.mul_zero]
    have h2 : gF (0 : ℕ → KM k) ω = 0 := Finset.sum_eq_zero fun l _ => by rw [hz, Matrix.mul_zero]
    simp only [H,s,Sys.H,Yst,h1,h2]; simp
  have hl := h.hlam
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have := h.prob
  let G (ω : Branch (Noise n p k → ℝ) 0) := -S.lam * groundV SR S.Φ (ω 0)
  have sup (ω) : IsLUB (H ω '' SR) (G ω) := by
    let f := fun R => S.Φ R (Xc (ω 0) * R)
    obtain ⟨C,hC⟩ := h.H_bdd s ω
    have hb : BddBelow (f '' SR) := by
      refine ⟨-C/S.lam, ?_⟩
      rintro _ ⟨R,hR,rfl⟩
      have h' : H ω R ≤ C := (abs_le.mp (hC R hR)).2
      rw [he] at h'
      rw [div_le_iff₀ hl]; unfold f; linarith
    have hi := isGLB_csInf (h.outer.ne.image f) hb
    constructor
    · rintro _ ⟨R,hR,rfl⟩
      rw [he]; exact mul_le_mul_of_nonpos_left (hi.1 (Set.mem_image_of_mem f hR)) (by linarith)
    · intro b htop
      have hb' : -b / S.lam ≤ sInf (f '' SR) := by
        apply hi.2
        rintro _ ⟨R,hR,rfl⟩
        have h' := htop (Set.mem_image_of_mem (H ω) hR)
        rw [he] at h'
        rw [div_le_iff₀ hl]; unfold f; linarith
      rw [div_le_iff₀ hl] at hb'
      change -S.lam * sInf (f '' SR) ≤ b
      linarith
  obtain ⟨K,_,hk⟩ := h.H_lip (r := 0) (s := s) ⟨le_rfl,zero_le_one⟩
  have hg : LipB K G := by
    intro x y
    apply (sup x).2
    rintro _ ⟨R,hR,rfl⟩
    exact (hk R hR x y).trans (add_le_add_left ((sup y).1 (Set.mem_image_of_mem (H y) hR)) _)
  obtain ⟨_,_,hf⟩ := h.lfE_lip (r := 0) (s := s) ⟨le_rfl,zero_le_one⟩
  have hP := expMom_mkL n p k
  have hp := hP.prob
  have hle : (∫ ω, lfE S.π₀ H ω ∂brLaw (mkL n p k) 0) ≤ ∫ ω, G ω ∂brLaw (mkL n p k) 0 := by
    refine integral_mono (hf.integrable hP) (hg.integrable hP) fun ω => ?_
    have hi := h.H_int s ω
    have hpos : 0 < ∫ R, exp (H ω R) ∂S.π₀ :=
      integral_exp_pos hi
    refine (log_le_log hpos (show (∫ R, exp (H ω R) ∂S.π₀) ≤ exp (G ω) from ?_)).trans_eq (log_exp _)
    simpa using integral_mono_ae hi (integrable_const (exp (G ω))) (h.outer.ae_mem.mono fun R hR =>
      exp_le_exp.mpr ((sup ω).1 (Set.mem_image_of_mem (H ω) hR)))
  have hev : MeasurePreserving (Function.eval (0 : Fin 1)) (brLaw (mkL n p k) 0) (gam n p k) :=
    measurePreserving_eval (fun l : Fin 1 => mkL n p k l) 0
  have hc : Continuous fun z : Noise n p k → ℝ => log (∫ R, exp (-S.lam * S.Φ R (Xc z * R)) ∂S.π₀) := by
    refine (hf.continuous.comp (continuous_pi fun _ : Fin 1 => continuous_id (X := Noise n p k → ℝ))).congr fun z => ?_
    change lfE S.π₀ H (fun _ => z) = _
    simp only [lfE, he]
  have hc' : Continuous (groundV SR S.Φ) := by
    refine ((hg.continuous.comp (continuous_pi fun _ : Fin 1 => continuous_id (X := Noise n p k → ℝ))).div_const (-S.lam)).congr fun z => ?_
    exact mul_div_cancel_left₀ _ (neg_ne_zero.mpr hl.ne')
  unfold Sys.FF
  rw [← hev.map_eq, integral_map hev.measurable.aemeasurable hc'.aestronglyMeasurable,
    integral_map hev.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [G,lfE,he,integral_const_mul] at hle
  simp only [neg_mul] at hle
  simp only [Function.eval]
  field_simp
  linarith

/-- Ground-state upper bound after the high-temperature formula. -/
theorem highT_ground {n p : ℕ → ℕ} {C lam : ℝ} {r : ℕ}
    {π₀ : ∀ j, Measure (Mat (p j) k)} {Φ : ∀ j, Mat (n j) k → ℝ}
    {R : ∀ j, Set (Mat (p j) k)}
    (hg : ∀ j, (Sys.mk lam (π₀ j) fun _ => Φ j).Good QL QR (R j))
    (ht : HighTConcl C r QL QR lam π₀ Φ) :
    LimsupLe (fun j => (∫ ω, groundV (R j) (fun _ => Φ j) ω ∂gam (n j) (p j) k) / n j -
      (Sys.mk lam (π₀ j) fun _ => Φ j).Snr r QL QR)
      (C * lam * trace QL * trace QR * ((r : ℝ)+1)^(-(1/6) : ℝ)) := by
  intro ε hε
  filter_upwards [ht ε hε] with j hj
  exact (sub_le_sub (ground_le_FF (hg j)) le_rfl).trans ((le_abs_self _).trans hj)

/-- Finite outer sets after the all-temperature lower bound. Point masses need only be at least exp(-cn). -/
theorem lowerall_ground (k : ℕ) : ∃ C > 0, ∀ {α lam c : ℝ} {QL QR : KM k} {n p : ℕ → ℕ}
    {SR : ∀ j, Set (Mat (p j) k)} {π₀ : ∀ j, Measure (Mat (p j) k)} {Φ : ∀ j, Mat (p j) k → Mat (n j) k → ℝ},
    0 < α → Sizes α n p → 0 < lam → QL.PosSemidef → QR.PosSemidef → (∀ j, Outer QR (SR j) (π₀ j)) →
    (∀ j, FinOuter (SR j) (π₀ j) (Φ j) c) → (∀ j, RoughLand QL (SR j) (Φ j)) → ∀ r ≥ 1,
      LiminfGe (fun j => (∫ ω, groundV (SR j) (Φ j) ω ∂gam (n j) (p j) k) / n j -
        (Sys.mk lam (π₀ j) (Φ j)).Snr r QL QR)
        (-(C * lam * trace QL * trace QR * ((r : ℝ)+1)^(-(1/6) : ℝ)) - c / lam) := by
  obtain ⟨C,hC,h⟩ := thm_lowerall_k k
  refine ⟨C,hC,?_⟩
  intro α lam c QL QR n p SR π₀ Φ hα hs hl hL hR ho hf hr r hr' ε hε
  filter_upwards [h hα hs hl hL hR ho (fun j => (hf j).prob) hr r hr' ε hε] with j hj
  linarith only [hj,((lem_exchange (hf j)).1 lam hl).2]

end GaussianComparison.Cascade
