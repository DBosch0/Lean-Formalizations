import GaussianComparison.Attention.Explore

/-! Two-sided exploration. Adaptation is triangular on each side. In contrast
to the one-sided exploration, no orthogonality to past noises is required. -/
open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open GaussianComparison.Limit GaussianComparison.Attention.Explore
noncomputable section
namespace GaussianComparison.AMP

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def mat (B : ι × κ → ℝ) : Matrix ι κ ℝ := Matrix.of fun i j => B (i,j)
def bil (B : ι × κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) := x ⬝ᵥ (mat B *ᵥ y)

omit [DecidableEq ι] [DecidableEq κ] in
private lemma bilR (w x : ι → ℝ) (h y : κ → ℝ) (B : ι × κ → ℝ) :
    bil (Rr w h B) x y = bil B x y + (x ⬝ᵥ w) * (h ⬝ᵥ y - bil B w y) := by
  have e : mat (Rr w h B) = mat B + vecMulVec w (h - w ᵥ* mat B) := by
    ext i j; rfl
  unfold bil
  rw [e, add_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
    sub_dotProduct, ← dotProduct_mulVec ]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
private lemma bilC (x g : ι → ℝ) (u y : κ → ℝ) (B : ι × κ → ℝ) :
    bil (Cr u g B) x y = bil B x y + (u ⬝ᵥ y) * (x ⬝ᵥ g - bil B x u) := by
  have e : mat (Cr u g B) = mat B + vecMulVec (g - mat B *ᵥ u) u := by
    ext i j; simp only [mat, Cr, Matrix.add_apply, of_apply, vecMulVec_apply, Pi.sub_apply,
      mulVec, dotProduct]; congr 1; simp_rw [mul_comm (u _)]
  unfold bil
  rw [e, add_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_sub]
  exact congrArg (_ + ·) (mul_comm _ _)

structure Causal (J : ℕ) (w : Fin J → (Fin J → ι → ℝ) → ι → ℝ) (u : Fin J → (Fin J → κ → ℝ) → κ → ℝ) : Prop where
  w1 : ∀ j g, w j g ⬝ᵥ w j g = 1 ∨ w j g = 0
  u1 : ∀ j h, u j h ⬝ᵥ u j h = 1 ∨ u j h = 0
  wo : ∀ i j g, i ≠ j → w i g ⬝ᵥ w j g = 0
  uo : ∀ i j h, i ≠ j → u i h ⬝ᵥ u j h = 0
  wa : ∀ j g g', (∀ i < j, g i = g' i) → w j g = w j g'
  ua : ∀ j h h', (∀ i ≤ j, h i = h' i) → u j h = u j h'


def Explored {J : ℕ} (B : ι × κ → ℝ) (w g : Fin J → ι → ℝ) (u h : Fin J → κ → ℝ) (j : Fin J) :=
  (∀ y, (∀ i < j, u i ⬝ᵥ y = 0) → bil B (w j) y = (w j ⬝ᵥ w j) * (h j ⬝ᵥ y)) ∧
  (∀ x, (∀ i ≤ j, x ⬝ᵥ w i = 0) → bil B x (u j) = (u j ⬝ᵥ u j) * (x ⬝ᵥ g j))

attribute [local irreducible] Rr Cr in
set_option maxHeartbeats 1600000 in
/-- **Exploration.** With a parameter `θ`. -/
theorem exploreBoth (J : ℕ) : ∀ (Θ : Type) [MeasurableSpace Θ] (w : Θ → Fin J → (Fin J → ι → ℝ) → ι → ℝ)
    (u : Θ → Fin J → (Fin J → κ → ℝ) → κ → ℝ), (∀ j, Measurable fun q : Θ × (Fin J → ι → ℝ) => w q.1 j q.2) →
    (∀ j, Measurable fun q : Θ × (Fin J → κ → ℝ) => u q.1 j q.2) → (∀ θ, Causal J (w θ) (u θ)) →
    ∃ Φ : Θ → Aux ι κ J → (ι × κ → ℝ), Measurable (Function.uncurry Φ) ∧
      (∀ θ, MeasurePreserving (Φ θ) (auxLaw ι κ J) (gaussV (E := ι × κ) 1)) ∧
      ∀ θ (a : Aux ι κ J) (j : Fin J),
        Explored (Φ θ a) (fun i => w θ i a.2.1) a.2.1 (fun i => u θ i a.1) a.1 j := by
  induction J with
  | zero => exact fun Θ _ w u _ _ _ => ⟨fun _ q => q.2.2, by fun_prop, fun _ => measurePreserving_snd.comp measurePreserving_snd,
      fun _ _ j => j.elim0⟩
  | succ J ih =>
    intro Θ _ w u hmw hmu hA
    set w0 : Θ → ι → ℝ := fun θ => w θ 0 0 with hw0
    have hw0' : ∀ θ g, w θ 0 g = w0 θ := fun θ g => (hA θ).wa 0 g 0 fun i hi => absurd hi (Fin.not_lt_zero i)
    set u0 : Θ → (κ → ℝ) → κ → ℝ := fun θ h0 => u θ 0 (Fin.cons h0 0) with hu0
    have hu0' : ∀ θ h, u θ 0 h = u0 θ (h 0) := fun θ h => (hA θ).ua 0 h _ fun i hi => by
      rw [Fin.le_zero_iff.1 hi, Fin.cons_zero]
    have hmc : ∀ {E : Type} [Fintype E], Measurable fun q : (E → ℝ) × (Fin J → E → ℝ) => (Fin.cons q.1 q.2 : Fin (J + 1) → E → ℝ) := fun {E} _ =>
      measurable_pi_iff.2 fun i => by
        refine Fin.cases ?_ (fun l => ?_) i
        · simp only [Fin.cons_zero]; exact measurable_fst
        · simp only [Fin.cons_succ]; exact (measurable_pi_apply l).comp measurable_snd
    have hsub : ∀ (θ : Θ) (h0 : κ → ℝ) (g0 : ι → ℝ), Causal J (fun j g' => w θ j.succ (Fin.cons g0 g')) (fun j h' => u θ j.succ (Fin.cons h0 h')) := fun θ h0 g0 =>
      { w1 := fun j g => (hA θ).w1 _ _
        u1 := fun j g => (hA θ).u1 _ _
        wo := fun i j g h => (hA θ).wo _ _ _ fun he => h (Fin.succ_injective _ he)
        uo := fun i j g h => (hA θ).uo _ _ _ fun he => h (Fin.succ_injective _ he)
        wa := fun j g g' hg => (hA θ).wa _ _ _ fun i => by
          refine Fin.cases (fun _ => rfl) (fun l hl => ?_) i
          simp only [Fin.cons_succ]; exact hg l (Fin.succ_lt_succ_iff.1 hl)
        ua := fun j g g' hg => (hA θ).ua _ _ _ fun i => by
          refine Fin.cases (fun _ => rfl) (fun l hl => ?_) i
          simp only [Fin.cons_succ]; exact hg l (Fin.succ_le_succ_iff.1 hl) }
    obtain ⟨Ψ, hΨm, hΨp, hΨ⟩ := ih (Θ × (κ → ℝ) × (ι → ℝ)) (fun θ' j g' => w θ'.1 j.succ (Fin.cons θ'.2.2 g'))
      (fun θ' j h' => u θ'.1 j.succ (Fin.cons θ'.2.1 h'))
      (fun j => (hmw j.succ).comp ((measurable_fst.comp measurable_fst).prodMk
        (hmc.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))))
      (fun j => (hmu j.succ).comp ((measurable_fst.comp measurable_fst).prodMk
        (hmc.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))))
      (fun θ' => hsub _ _ _)
    have hmw0 : Measurable w0 := (hmw 0).comp (measurable_id.prodMk measurable_const)
    have hmu0 : Measurable fun q : Θ × (κ → ℝ) => u0 q.1 q.2 :=
      (hmu 0).comp (measurable_fst.prodMk (hmc.comp (measurable_snd.prodMk measurable_const)))
    have hw01 : ∀ θ, w0 θ ⬝ᵥ w0 θ = 1 ∨ w0 θ = 0 := fun θ => (hA θ).w1 _ _
    have hu01 : ∀ θ h, u0 θ h ⬝ᵥ u0 θ h = 1 ∨ u0 θ h = 0 := fun θ h => (hA θ).u1 _ _
    have hΨm' : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J => Ψ (q.1, q.2.1, q.2.2.1) q.2.2.2 :=
      hΨm.comp ((measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hu0m : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J => u0 q.1 q.2.1 :=
      hmu0.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hg0m : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J => q.2.2.1 := by fun_prop
    have hh0m : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J => q.2.1 := by fun_prop
    have hCm : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J => Cr (u0 q.1 q.2.1) q.2.2.1 (Ψ (q.1, q.2.1, q.2.2.1) q.2.2.2) :=
      Measurable.comp (g := fun q : (κ → ℝ) × (ι → ℝ) × (ι × κ → ℝ) => Cr q.1 q.2.1 q.2.2) measurable_Cr (hu0m.prodMk (hg0m.prodMk hΨm'))
    have hRm : Measurable fun q : Θ × (κ → ℝ) × (ι → ℝ) × Aux ι κ J =>
        Rr (w0 q.1) q.2.1 (Cr (u0 q.1 q.2.1) q.2.2.1 (Ψ (q.1, q.2.1, q.2.2.1) q.2.2.2)) :=
      Measurable.comp (g := fun q : (ι → ℝ) × (κ → ℝ) × (ι × κ → ℝ) => Rr q.1 q.2.1 q.2.2) measurable_Rr
        ((hmw0.comp measurable_fst).prodMk (hh0m.prodMk hCm))
    have hsp : Measurable fun q : Θ × Aux ι κ (J + 1) => (q.1, q.2.1 0, q.2.2.1 0, ((Fin.tail q.2.1, Fin.tail q.2.2.1, q.2.2.2) : Aux ι κ J)) :=
      measurable_fst.prodMk ((mp_split (ι := ι) (κ := κ) J).measurable.comp measurable_snd)
    have hΦm := hRm.comp hsp
    refine ⟨fun θ a => Rr (w0 θ) (a.1 0) (Cr (u0 θ (a.1 0)) (a.2.1 0) (Ψ (θ, a.1 0, a.2.1 0) (Fin.tail a.1, Fin.tail a.2.1, a.2.2))),
      hΦm, fun θ => ?_, ?_⟩
    · have s1 : ∀ h0 : κ → ℝ, MeasurePreserving (fun q : (ι → ℝ) × Aux ι κ J => Cr (u0 θ h0) q.1 (Ψ (θ, h0, q.1) q.2))
          ((gaussV (E := ι) 1).prod (auxLaw ι κ J)) (gaussV (E := ι × κ) 1) := fun h0 =>
        (mp_Cr (hu01 θ h0)).comp ((MeasurePreserving.id (gaussV (E := ι) 1)).skew_product
          (g := fun g0 a => Ψ (θ, h0, g0) a)
          (hΨm'.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (ae_of_all _ fun g0 => (hΨp (θ, h0, g0)).map_eq))
      have s2 := (mp_Rr (κ := κ) (hw01 θ)).comp ((MeasurePreserving.id (gaussV (E := κ) 1)).skew_product
        (g := fun h0 (q : (ι → ℝ) × Aux ι κ J) => Cr (u0 θ h0) q.1 (Ψ (θ, h0, q.1) q.2))
        (hCm.comp (measurable_const.prodMk measurable_id)) (ae_of_all _ fun h0 => (s1 h0).map_eq))
      exact s2.comp (mp_split J)
    · rintro θ ⟨h,g,B⟩ j
      simp only
      let M := Ψ (θ,h 0,g 0) (Fin.tail h,Fin.tail g,B)
      have recM : ∀ l : Fin J, Explored M (fun i => w θ i.succ g) (Fin.tail g)
          (fun i => u θ i.succ h) (Fin.tail h) l := by
        intro l
        have hrec := hΨ (θ,h 0,g 0) (Fin.tail h,Fin.tail g,B) l
        simp only [Fin.cons_self_tail] at hrec
        exact hrec
      refine Fin.cases ?_ (fun l => ?_) j
      · constructor
        · intro y _
          dsimp only
          rw [hw0', bilR]
          rcases hw01 θ with e|e
          · rw [e]; ring
          · simp [e,bil]
        · intro x hx
          dsimp only at hx ⊢
          rw [hu0', bilR, ← hw0' θ g, hx 0 le_rfl, zero_mul, add_zero, bilC]
          rcases hu01 θ (h 0) with e|e
          · rw [e]; ring
          · simp [e,bil]
      · constructor
        · intro y hy
          rw [bilR, ← hw0' θ g, (hA θ).wo _ _ _ l.succ_ne_zero, zero_mul, add_zero, bilC,
            ← hu0' θ h, hy 0 (Fin.succ_pos l), zero_mul, add_zero]
          exact (recM l).1 y fun i hi => hy i.succ (Fin.succ_lt_succ_iff.mpr hi)
        · intro x hx
          rw [bilR, ← hw0' θ g, hx 0 (Fin.zero_le _), zero_mul, add_zero, bilC, ← hu0' θ h,
            (hA θ).uo _ _ _ l.succ_ne_zero.symm, zero_mul, add_zero]
          exact (recM l).2 x fun i hi => hx i.succ (Fin.succ_le_succ_iff.mpr hi)

end GaussianComparison.AMP
