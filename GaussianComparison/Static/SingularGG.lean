import GaussianComparison.Static.Panchenko
import GaussianComparison.Cascade.Positivity
open MeasureTheory Finset Matrix
noncomputable section
namespace GaussianComparison.Static
variable {Ω : Type} [MeasurableSpace Ω]
structure ScalarGG0 (P : Measure Ω) {r : ℕ} (Λ : Fin r → ℕ → ℕ → Ω → ℝ) : Prop where
  meas : ∀ j i i', Measurable (Λ j i i')
  symm : ∀ j i i' ω, Λ j i i' ω = Λ j i' i ω
  exch : ∀ a b : ℕ, P.map (fun ω j i i' => Λ j (Equiv.swap a b i) (Equiv.swap a b i') ω) =
    P.map (fun ω j i i' => Λ j i i' ω)
  psd : ∀ j (M : ℕ) ω, (Matrix.of fun i i' : Fin M => Λ j i i' ω).PosSemidef
  diag : ∀ j, ∃ c, 0 ≤ c ∧ ∀ i ω, Λ j i i ω = c
  gg : ∀ s, 2 ≤ s → ∀ Φ : (Fin r → Fin s → Fin s → ℝ) → ℝ, Measurable Φ → (∃ C, ∀ w, |Φ w| ≤ C) →
    ∀ φ : (Fin r → ℝ) → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      ∫ ω, Φ (resArrs Λ s ω) * φ (fun j => Λ j 0 s ω) ∂P =
        1 / s * (∫ ω, Φ (resArrs Λ s ω) ∂P) * (∫ ω, φ (fun j => Λ j 0 1 ω) ∂P) +
          1 / s * ∑ ℓ ∈ Ico 1 s, ∫ ω, Φ (resArrs Λ s ω) * φ (fun j => Λ j 0 ℓ ω) ∂P


theorem sync_nonnegative {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ}
    {Λ : Fin r → ℕ → ℕ → Ω → ℝ} (h : ScalarGG0 P Λ) :
    (∀ j (i l : ℕ), i ≠ l → ∀ᵐ ω ∂P, 0 ≤ Λ j i l ω) ∧
    ∃ Lf : Fin r → ℝ → ℝ, (∀ j, Monotone (Lf j) ∧ LipschitzWith 1 (Lf j)) ∧
      ∀ j (i l : ℕ), i ≠ l → ∀ᵐ ω ∂P, Λ j i l ω = Lf j (∑ a, Λ a i l ω) := by
  let T := fun j i l ω => Λ j i l ω + if i = l then (1:ℝ) else 0
  have hoff (i : ℕ) (hi : 0 < i) (j ω) : T j 0 i ω = Λ j 0 i ω := by simp [T,hi.ne]
  have ht : ScalarGG P T := by
    refine ⟨fun j i l => (h.meas j i l).add measurable_const,
      fun j i l ω => by simp only [T,h.symm j i l ω,eq_comm (a := i)],?_,?_,?_,?_⟩
    · intro a b
      let F := fun R : Fin r → ℕ → ℕ → ℝ => fun j i l => R j i l + if i = l then (1:ℝ) else 0
      have hm : Measurable F := by unfold F; fun_prop
      have e := congrArg (fun ν => Measure.map F ν) (h.exch a b)
      try dsimp only at e
      rw [Measure.map_map hm (by (repeat' (apply measurable_pi_iff.mpr; intro)) <;>
                                    exact h.meas _ _ _),
        Measure.map_map hm (by (repeat' (apply measurable_pi_iff.mpr; intro)) <;>
                                    exact h.meas _ _ _)] at e
      simpa only [F,Function.comp_def,Equiv.apply_eq_iff_eq,T] using e
    · intro j n ω
      convert (h.psd j n ω).add (Matrix.PosSemidef.one (n := Fin n) (R := ℝ)) using 1
      ext i l
      simp [T,Fin.val_inj,Matrix.one_apply]
    · intro j
      obtain ⟨c,hc,he⟩ := h.diag j
      exact ⟨c+1,by linarith,fun i ω => by simp [T,he]⟩
    · intro s hs Φ hΦ bΦ φ hφ bφ
      have er : resArrs T s = resArrs Λ s := by
        funext ω j i l
        by_cases e : i = l <;> simp [resArrs,T,e,Fin.val_inj]
      rw [er]
      simp_rw [hoff s (by omega),hoff 1 one_pos]
      rw [h.gg s hs Φ hΦ bΦ φ hφ bφ]
      congr 2
      refine sum_congr rfl fun i hi => ?_
      simp_rw [hoff i (mem_Ico.mp hi).1]
  obtain ⟨L,hL,hE⟩ := syncFact P _ T ht
  exact ⟨fun j i l hil => by simpa [T,hil] using Cascade.syncPos.1 P _ T ht j i l hil,
    L,hL,fun j i l hil => by simpa [T,hil] using hE j i l hil⟩

theorem panchenko_psd {P : Measure Ω} [IsProbabilityMeasure P] {k : Type} [Fintype k] [DecidableEq k]
    {Q : Matrix k k ℝ} {R : ℕ → ℕ → Ω → Matrix k k ℝ} (hq : Q.PosSemidef)
    (h : OverlapArray P Q R) (hg : GGMat P R) (i l : ℕ) (hil : i ≠ l) :
    ∀ᵐ ω ∂P, (R i l ω)ᵀ = R i l ω := by
  let T := fun i l ω => R i l ω + if i = l then (1 : Matrix k k ℝ) else 0
  have ht : OverlapArray P (Q+1) T := by
    refine ⟨fun i l a b => (h.meas i l a b).add measurable_const,
      fun i ω => by simp [T,h.diag],?_,?_,?_⟩
    · intro i l ω
      unfold T; rw [h.transp i l ω,transpose_add]; by_cases e : i = l; · simp [e]
      · simp [e,Ne.symm e]
    · intro n ω
      convert (h.psd n ω).add (Matrix.PosSemidef.one (n := Fin n × k) (R := ℝ)) using 1
      ext ⟨a,b⟩ ⟨c,d⟩
      by_cases e : a = c <;> simp [T,Fin.val_inj,Matrix.one_apply,e]
    · intro a b
      let F := fun U : ℕ → ℕ → k → k → ℝ => fun i l c d => U i l c d +
        (if i = l then (1 : Matrix k k ℝ) else 0) c d
      have hm : Measurable F := by unfold F; fun_prop
      have e := congrArg (fun ν => Measure.map F ν) (h.exch a b)
      try dsimp only at e
      rw [Measure.map_map hm (by (repeat' (apply measurable_pi_iff.mpr; intro)) <;>
                                    exact h.meas _ _ _ _),
        Measure.map_map hm (by (repeat' (apply measurable_pi_iff.mpr; intro)) <;>
                                    exact h.meas _ _ _ _)] at e
      simpa only [F,Function.comp_def,Equiv.apply_eq_iff_eq,T,Matrix.add_apply] using e
  have hgg : GGMat P T := by
    intro s hs Φ hΦ bΦ q r lam hl φ hφ bφ
    let F := fun U : Fin s → Fin s → k → k → ℝ => fun i l c d => U i l c d +
      (if i = l then (1 : Matrix k k ℝ) else 0) c d
    have hm : Measurable F := by unfold F; fun_prop
    obtain ⟨C,hC⟩ := bΦ
    have he := hg s hs (Φ ∘ F) (hΦ.comp hm) ⟨C,fun w => hC _⟩ q r lam hl φ hφ bφ
    have er (ω) : Φ (resMat T s ω) = (Φ ∘ F) (resMat R s ω) := by
      congr 1; funext i l c d; simp [T,resMat,F,Function.comp_def,Fin.val_inj]
    have hoff (i : ℕ) (hi : 0 < i) (j ω) : LamArr q (lam j) T 0 i ω = LamArr q (lam j) R 0 i ω := by
      simp [LamArr,T,hi.ne]
    simp_rw [er,hoff s (by omega),hoff 1 one_pos]
    rw [he]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    simp_rw [hoff i (mem_Ico.mp hi).1]
  simpa [T,hil] using thm_panchenko (show (Q+1).PosDef from by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hq.isHermitian.add PosDef.one.isHermitian,fun v hv => ?_⟩
    rw [add_mulVec,dotProduct_add]
    exact add_pos_of_nonneg_of_pos (hq.dotProduct_mulVec_nonneg v) ((posDef_iff_dotProduct_mulVec.mp PosDef.one).2 hv)) ht hgg i l hil
end GaussianComparison.Static
