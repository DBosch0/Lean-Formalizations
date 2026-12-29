/-
Paper V, `app:cavity`: the system with one more column (from the reference system with a fresh column to the symmetric system).

Everything here is proved.
-/
import GaussianComparison.Cascade.CavOld

open Finset Real MeasureTheory Matrix ProbabilityTheory Filter
open GaussianComparison.Static GaussianComparison.Limit GaussianComparison.Cascade.GGIbp
open scoped MatrixOrder Matrix.Norms.Elementwise Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace GaussianComparison.Cascade.Cav

/-! ### Averages in two systems with close exponents -/

section Gen

variable {r : ℕ} {I S : Type} [Fintype I] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] {π₀ : Measure S} [IsProbabilityMeasure π₀]
  (hr : 1 ≤ r)
include hr

/-- The hypotheses of the comparison hold for linear fields. -/
lemma casc_OK (h h₁ : S → ℝ) (φ φ₁ : S → ℕ → I → ℝ) : TwoOK (treeLaw (Pg I)) (fun x => treeMeas r x.1 π₀) (fun x c => Hl h φ (br x.2 c.1) c.2)
      (fun x c => Hl h₁ φ₁ (br x.2 c.1) c.2) := by
  have eD : ∀ (x : TX I) (c : Leaf r × S), Hl h₁ φ₁ (br x.2 c.1) c.2 - Hl h φ (br x.2 c.1) c.2 =
      (h₁ - h) c.2 + YL (φ₁ - φ) x c := fun x c => by
    simp only [Hl, YL, bEv_toF, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  obtain ⟨g1, g2⟩ := Hl_good (r := r) (π₀ := π₀) hr h φ
  obtain ⟨g1', g2'⟩ := Hl_good (r := r) (π₀ := π₀) hr h₁ φ₁
  obtain ⟨a1, a2, -⟩ := mD_int (r := r) (π₀ := π₀) hr h φ (h₁ - h) (φ₁ - φ)
  obtain ⟨b1, b2, -⟩ := mD_int (r := r) (π₀ := π₀) hr h₁ φ₁ (h₁ - h) (φ₁ - φ)
  exact
    { fin := g2.mono fun x hx => ⟨hx.2.2, fun h0 => by
        have := hx.2.1; rw [h0, integral_zero_measure] at this; exact lt_irrefl _ this⟩
      int0 := g2.mono fun x hx => hx.1
      int1 := g2'.mono fun x hx => hx.1
      log0 := g1
      log1 := g1'
      dD0 := by simp only [eD]; exact a1
      dD1 := by simp only [eD]; exact b1
      iD0 := by simp only [eD]; exact a2
      iD1 := by simp only [eD]; exact b2 }

/-- The mean of the difference of the exponents. -/
lemma mD_dif (h h₁ : S → ℝ) (φ φ₁ : S → ℕ → I → ℝ) (h₂ : S → ℝ) (φ₂ : S → ℕ → I → ℝ) (x : TX I) :
    ∫ c, (Hl h₁ φ₁ (br x.2 c.1) c.2 - Hl h φ (br x.2 c.1) c.2) ∂(treeMeas r x.1 π₀).tilted (fun c => Hl h₂ φ₂ (br x.2 c.1) c.2) =
      mD (r := r) π₀ h₂ φ₂ (h₁ - h) (φ₁ - φ) x := by
  have eD : ∀ (c : Leaf r × S), Hl h₁ φ₁ (br x.2 c.1) c.2 - Hl h φ (br x.2 c.1) c.2 =
      (h₁ - h) c.2 + YL (φ₁ - φ) x c := fun c => by
    simp only [Hl, YL, bEv_toF, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  simp only [eD]; rfl

/-- **Averages of two replicas in two systems with close exponents.** -/
theorem avg_move (h h₁ : S → ℝ) (φ φ₁ : S → ℕ → I → ℝ) {δ v : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ s, |h₁ s - h s| ≤ δ) (hv0 : 0 ≤ v)
    (hv : ∀ c c' : Leaf r × S, |cvl r φ (φ₁ - φ) c c'| ≤ v) (hv₁ : ∀ c c' : Leaf r × S, |cvl r φ₁ (φ₁ - φ) c c'| ≤ v)
    {F : Leaf r × S → Leaf r × S → ℝ} (hF : ∀ c c', |F c c'| ≤ 1) {t : ℝ} (ht : 0 < t) :
    |∫ x, av2 (GS (r := r) π₀ h₁ φ₁ x) F ∂treeLaw (Pg I) - ∫ x, av2 (GS (r := r) π₀ h φ x) F ∂treeLaw (Pg I)| ≤ t + 2 * (δ + 2 * v) / t := by
  have m0 : ∀ (h : S → ℝ) (φ : S → ℕ → I → ℝ), AEStronglyMeasurable (fun x : TX I => ∫ c, ∫ c', F c c' ∂(treeMeas r x.1 π₀).tilted (fun c => Hl h φ (br x.2 c.1) c.2)
      ∂(treeMeas r x.1 π₀).tilted (fun c => Hl h φ (br x.2 c.1) c.2)) (treeLaw (Pg I)) := fun h φ => by
    have := meas_av2 (F := fun _ => F) (meas_GS (r := r) (π₀ := π₀) h φ) fun _ _ => measurable_const
    exact this.aestronglyMeasurable
  have mF : ∀ _ : TX I, Measurable (Function.uncurry F) := fun _ => measurable_of_countable _
  have key := two_avg (casc_OK (r := r) (π₀ := π₀) hr h h₁ φ φ₁) (F := fun _ => F) mF (fun _ => hF) (m0 h φ) (m0 h₁ φ₁) ht
  simp only [mD_dif hr h h₁ φ φ₁] at key
  have a := (abs_le.1 (mD_abs (r := r) (π₀ := π₀) hr h φ (d := h₁ - h) hδ0 hδ hv0 hv)).1
  have b := (abs_le.1 (mD_abs (r := r) (π₀ := π₀) hr h₁ φ₁ (d := h₁ - h) hδ0 hδ hv0 hv₁)).2
  refine key.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ ht.le))
  generalize ∫ x, mD (r := r) π₀ h₁ φ₁ (h₁ - h) (φ₁ - φ) x ∂treeLaw (Pg I) = X at b ⊢
  generalize ∫ x, mD (r := r) π₀ h φ (h₁ - h) (φ₁ - φ) x ∂treeLaw (Pg I) = Y at a ⊢
  linarith

end Gen

/-! ### The coordinates of the larger system -/

section Coord

/-- The old columns, and the new one. -/
def fO1 {A : Type} (p : ℕ) (q : A × ℕ) : A × ℕ := (q.1, if q.2 < p then q.2 else q.2 + 1)

/-- The indices of the marks. -/
def ιC (k p : ℕ) {t : ℕ} (T : Fin t → DIdx) : CI k p T ⊕ Fin k → CI k (p + 1) T
  | .inl (.inl q) => .inl (q.1.castSucc, q.2)
  | .inl (.inr τ) => .inr ⟨τ.1, fun j => (τ.2 j).map Fin.castSucc⟩
  | .inr a => .inl (Fin.last p, a)

lemma ιC_inj {k p t : ℕ} {T : Fin t → DIdx} : Function.Injective (ιC k p T) := by
  rintro ((⟨j, a⟩ | ⟨e, i⟩) | a) ((⟨j', a'⟩ | ⟨e', i'⟩) | a') h
  · simp only [ιC, Sum.inl.injEq, Prod.mk.injEq, Fin.castSucc_inj] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  · simp [ιC] at h
  · simp only [ιC, Sum.inl.injEq, Prod.mk.injEq] at h; exact absurd h.1 (Fin.castSucc_lt_last j).ne
  · simp [ιC] at h
  · simp only [ιC, Sum.inr.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h' := eq_of_heq h
    have : i = i' := funext fun j => Option.map_injective (Fin.castSucc_injective p) (congrFun h' j)
    rw [this]
  · simp [ιC] at h
  · simp only [ιC, Sum.inl.injEq, Prod.mk.injEq] at h; exact absurd h.1.symm (Fin.castSucc_lt_last j').ne
  · simp [ιC] at h
  · simp only [ιC, Sum.inl.injEq, Prod.mk.injEq, true_and] at h; rw [h]

variable {k m t : ℕ} {T : Fin t → DIdx} {p : ℕ}

lemma mp_comm4 {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B)
    (c : Measure C) (d : Measure D) [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (fun q : (A × B) × (C × D) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (measurePreserving_prodAssoc b c d).symm
  have h3 := (Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)
  have h4 := measurePreserving_prodAssoc c b d
  have h5 := (MeasurePreserving.id a).prod (h4.comp (h3.comp h2))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm.comp h5).comp h1

/-- The disorder of the reference system and the fresh randomness, from the disorder of the larger system. -/
def ΦB (k p : ℕ) {t : ℕ} (T : Fin t → DIdx) (x : OX k (p + 1) T) : OX k p T × YY Unit (List ℕ × Fin k) :=
  (((x.1.1, fun q => x.1.2 (fO1 p q)), (x.2.1, fun u i => x.2.2 u (ιC k p T (.inl i)))),
    (fun q => x.1.2 (q.1, p), fun q => x.2.2 q.1 (ιC k p T (.inr q.2))))

lemma arr_mp (p : ℕ) : MeasurePreserving (fun g : ℕ × ℕ → ℝ => ((fun q => g (fO1 p q)), fun q : ℕ × Unit => g (q.1, p))) (gInf (ℕ × ℕ))
    ((gInf (ℕ × ℕ)).prod (gInf (ℕ × Unit))) := by
  refine gInf_split (f := fO1 p) (f' := fun q : ℕ × Unit => (q.1, p)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [fO1, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by split_ifs at h <;> omega
    rw [this]
  · rintro ⟨i, _⟩ ⟨i', _⟩ h
    simp only [Prod.mk.injEq] at h; simp [h.1]
  · rintro ⟨i, j⟩ ⟨i', _⟩ h
    simp only [fO1, Prod.mk.injEq] at h
    have := h.2; split_ifs at this <;> omega

lemma mk_mp : MeasurePreserving (fun x : TX (CI k (p + 1) T) => ((x.1, fun u i => x.2 u (ιC k p T (.inl i))), fun q : List ℕ × Fin k => x.2 q.1 (ιC k p T (.inr q.2))))
    (treeLaw (Pg (CI k (p + 1) T))) ((treeLaw (Pg (CI k p T))).prod (gInf (List ℕ × Fin k))) := by
  have := expLaw_prob
  have h1 : MeasurePreserving (fun ξ : List ℕ × CI k (p + 1) T → ℝ => ((fun q : List ℕ × CI k p T => ξ (q.1, ιC k p T (.inl q.2))), fun q : List ℕ × Fin k => ξ (q.1, ιC k p T (.inr q.2))))
      (gInf _) ((gInf _).prod (gInf _)) := by
    refine gInf_split (f := fun q : List ℕ × CI k p T => (q.1, ιC k p T (.inl q.2))) (f' := fun q : List ℕ × Fin k => (q.1, ιC k p T (.inr q.2))) ?_ ?_ ?_
    · rintro ⟨u, i⟩ ⟨u', i'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h3 : i = i' := Sum.inl_injective (ιC_inj h2); simp only at h1; rw [h1, h3]
    · rintro ⟨u, i⟩ ⟨u', i'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h3 : i = i' := Sum.inr_injective (ιC_inj h2); simp only at h1; rw [h1, h3]
    · rintro ⟨u, i⟩ ⟨u', i'⟩ h
      exact absurd (ιC_inj (Prod.mk.inj h).2) (by simp)
  have h2 := (MeasurePreserving.id expLaw).prod h1
  have h3 := (treeG (I := CI k p T)).prod (MeasurePreserving.id (gInf (List ℕ × Fin k)))
  have h4 := h3.comp ((measurePreserving_prodAssoc expLaw (gInf (List ℕ × CI k p T)) (gInf (List ℕ × Fin k))).symm.comp h2)
  refine ⟨by fun_prop, ?_⟩
  rw [← (treeG (I := CI k (p + 1) T)).map_eq, Measure.map_map (by fun_prop) (treeG (I := CI k (p + 1) T)).measurable]
  exact h4.map_eq

lemma ΦB_mp (B : CavB k m) : MeasurePreserving (ΦB k p T) ((B.Q p).prod (treeLaw (Pg (CI k (p + 1) T)))) ((PO B T p).prod (QY Unit (List ℕ × Fin k))) := by
  have h1 := ((MeasurePreserving.id (poissonMeasure (B.α * p).toNNReal)).prod (arr_mp p)).prod (mk_mp (k := k) (p := p) (T := T))
  have h2 := (measurePreserving_prodAssoc (poissonMeasure (B.α * p).toNNReal) (gInf (ℕ × ℕ)) (gInf (ℕ × Unit))).symm.prod
    (MeasurePreserving.id ((treeLaw (Pg (CI k p T))).prod (gInf (List ℕ × Fin k))))
  have h3 : MeasurePreserving (fun q : ((ℕ × (ℕ × ℕ → ℝ)) × (ℕ × Unit → ℝ)) × (TX (CI k p T) × (List ℕ × Fin k → ℝ)) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      (((B.Q p).prod (gInf (ℕ × Unit))).prod ((treeLaw (Pg (CI k p T))).prod (gInf (List ℕ × Fin k)))) ((PO B T p).prod (QY Unit (List ℕ × Fin k))) := by
    exact mp_comm4 (B.Q p) (gInf (ℕ × Unit)) (treeLaw (Pg (CI k p T))) (gInf (List ℕ × Fin k))
  exact h3.comp (h2.comp h1)

end Coord

/-! ### The exponent of the larger system -/

section Expo

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-- The features of the old columns, on the larger system. -/
def featE (B : CavB k m) (d : Dir k) (c' : Fin (p + 1) → Fin m) : Option (Fin (p + 1)) → ℝ
  | none => B.feat d (Fin.init c' : Fin p → Fin m) none
  | some i => (Fin.snoc (fun j : Fin p => B.feat d (Fin.init c' : Fin p → Fin m) (some j)) 0 : Fin (p + 1) → ℝ) i

/-- The coefficients of the larger system with the old tensor fields. -/
def wfh (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (c' : Fin (p + 1) → Fin m) (l : ℕ) : CI k (p + 1) T → ℝ
  | .inl q => -B.lam * √B.α * √(B.c * inc r l) * B.V (c' q.1) q.2
  | .inr τ => CavB.tp p * z (.inr τ.1) * √(Jinc r (T τ.1.2).b0 l) * ∏ j, featE B τ.1.1 c' (τ.2 j)

lemma featE_map (d : Dir k) (c : Fin p → Fin m) (x : Fin m) (o : Option (Fin p)) :
    featE B d (Fin.snoc c x : Fin (p + 1) → Fin m) (o.map Fin.castSucc) = B.feat d c o := by
  cases o with
  | none => simp [featE]
  | some i => simp [featE]

lemma sum_wfh (c : Fin p → Fin m) (x : Fin m) (l : ℕ) (g : CI k (p + 1) T → ℝ) :
    ∑ i, g i * wfh B r T z (Fin.snoc c x : Fin (p + 1) → Fin m) l i =
      ∑ i, g (ιC k p T (.inl i)) * B.wf r T z c l i + ∑ a, g (ιC k p T (.inr a)) * (-B.lam * √B.α * √(B.c * inc r l) * B.V x a) := by
  refine Eq.trans ?_ (Fintype.sum_sum_type (fun i => g (ιC k p T i) * Sum.elim (B.wf r T z c l) (fun a => -B.lam * √B.α * √(B.c * inc r l) * B.V x a) i))
  symm
  refine Fintype.sum_of_injective (ιC k p T) ιC_inj _ _ ?_ ?_
  · intro i' hi
    rcases i' with ⟨j, a⟩ | ⟨e, i⟩
    · exfalso
      refine Fin.lastCases (motive := fun j => (Sum.inl (j, a) : CI k (p + 1) T) ∉ Set.range (ιC k p T) → False) ?_ ?_ j hi
      · exact fun h => h ⟨.inr a, rfl⟩
      · exact fun j h => h ⟨.inl (.inl (j, a)), rfl⟩
    · have : ∃ j, i j = some (Fin.last p) := by
        by_contra hne
        push Not at hne
        have h2 : ∀ j, ∃ o : Option (Fin p), o.map Fin.castSucc = i j := fun j => by
          rcases h : i j with _ | q
          · exact ⟨none, rfl⟩
          · refine Fin.lastCases (motive := fun q => i j = some q → ∃ o : Option (Fin p), o.map Fin.castSucc = some q) ?_ ?_ q h
            · exact fun h => absurd h (hne j)
            · exact fun q _ => ⟨some q, rfl⟩
        choose o ho using h2
        refine hi ⟨.inl (.inr ⟨e, o⟩), ?_⟩
        simp only [ιC]; congr 2; exact funext ho
      obtain ⟨j, hj⟩ := this
      have h0 : ∏ j, featE B e.1 (Fin.snoc c x : Fin (p + 1) → Fin m) (i j) = 0 := Finset.prod_eq_zero (mem_univ j) (by rw [hj]; simp [featE])
      simp only [wfh, h0, mul_zero]
  · rintro ((⟨j, a⟩ | ⟨e, i⟩) | a)
    · simp [ιC, wfh, CavB.wf]
    · simp only [Sum.elim_inl, ιC, wfh, CavB.wf, featE_map]
    · simp [ιC, wfh]

lemma y_snoc (g : ℕ × ℕ → ℝ) (c : Fin p → Fin m) (x : Fin m) (i : ℕ) :
    B.y s g (Fin.snoc c x : Fin (p + 1) → Fin m) i = B.y s (fun q => g (fO1 p q)) c i + dl' (DN B s (c, x)) (rw' (fun q : ℕ × Unit => g (q.1, p)) i) := by
  funext a
  unfold CavB.y dl' DN
  rw [Fin.sum_univ_castSucc]
  have e : ∑ j : Fin p, g (i, ((j.castSucc : Fin (p + 1)) : ℕ)) • B.V (c j) = ∑ j : Fin p, g (fO1 p (i, (j : ℕ))) • B.V (c j) :=
    Finset.sum_congr rfl fun j _ => by simp [fO1]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lc_single]
  rw [e]
  simp only [rw', Fin.val_last]; ring

/-- **The exponent of the larger system**: the reference exponent and the exponent of the new column. -/
lemma Hl_snoc (x : OX k (p + 1) T) (c : Cf r p m × Fin m) :
    Hl (hBx B r z s x.1) (wfh B r T z) (br x.2.2 c.1.1) (Fin.snoc c.1.2 c.2 : Fin (p + 1) → Fin m) =
      Hl (hBx B r z s (ΦB k p T x).1.1) (B.wf r T z) (br (ΦB k p T x).1.2.2 c.1.1) c.1.2 +
        We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) (ΦB k p T x) c := by
  obtain ⟨⟨γ, c⟩, x'⟩ := c
  have h1 : bEv (br x.2.2 γ) (fun l => toF (wfh B r T z (Fin.snoc c x' : Fin (p + 1) → Fin m) l)) =
      bEv (br (ΦB k p T x).1.2.2 γ) (fun l => toF (B.wf r T z c l)) + lc (ΦB k p T x).2.2 (χN B r p ((γ, c), x')) := by
    unfold χN
    rw [lc_lift, bEv_toF, bEv_toF, bEv_toF, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sum_wfh]; rfl
  have h2 : B.en s x.1 (Fin.snoc c x' : Fin (p + 1) → Fin m) = B.en s (ΦB k p T x).1.1 c + -B.lam * SE B.u (DN B s (c, x')) (fun i => B.y s (ΦB k p T x).1.1.2 c i) x.1.1 (ΦB k p T x).2.1 := by
    unfold CavB.en SE dR
    have e0 : (ΦB k p T x).1.1.1 = x.1.1 := rfl
    rw [← mul_add, e0, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [y_snoc]
    simp only [ΦB]; ring
  unfold Hl We hBx XN
  dsimp only
  rw [h1, h2]
  have : (ΦB k p T x).1.1.1 = x.1.1 := rfl
  rw [this]; ring

end Expo

/-! ### The Gibbs measure of the larger system -/

section Transfer

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-- The configurations of the larger system. -/
def snC (c : Cf r p m × Fin m) : Cf r (p + 1) m := (c.1.1, Fin.snoc c.1.2 c.2)

lemma snoc_mp (μ : Fin m → ℝ) [IsProbabilityMeasure (muM μ)] : MeasurePreserving (fun q : (Fin p → Fin m) × Fin m => (Fin.snoc q.1 q.2 : Fin (p + 1) → Fin m))
    ((muP p μ).prod (muM μ)) (muP (p + 1) μ) := by
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => muM μ) (Fin.last p)).symm
  have h2 := h1.comp (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin p => muM μ) (ν := muM μ))
  unfold muP
  convert h2 using 1
  funext q
  exact (Fin.insertNth_last (α := fun _ : Fin (p + 1) => Fin m) q.2 q.1).symm

lemma snC_mp (e : List ℕ → ℝ) [hB : Fact B.OK] : MeasurePreserving (snC (r := r) (p := p)) ((treeMeas r e (muP p B.μ)).prod (muM B.μ)) (treeMeas r e (muP (p + 1) B.μ)) := by
  have := muM_prob hB.out.hV
  have h1 := treeMeas_assoc (r := r) e (muP p B.μ) (muM B.μ)
  have h2 : MeasurePreserving (fun q : Leaf r × ((Fin p → Fin m) × Fin m) => ((q.1, Fin.snoc q.2.1 q.2.2) : Cf r (p + 1) m)) (treeMeas r e ((muP p B.μ).prod (muM B.μ))) (treeMeas r e (muP (p + 1) B.μ)) := by
    unfold treeMeas
    exact (MeasurePreserving.id _).prod (snoc_mp B.μ)
  exact h2.comp h1

variable [hB : Fact B.OK] (hr : 1 ≤ r)
include hr

/-- The good event for the reference system, on the larger probability space. -/
lemma good_ref : ∀ᵐ x ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))),
    (Integrable (fun c : Leaf r × (Fin p → Fin m) => exp (Hl (hBx B r z s (ΦB k p T x).1.1) (B.wf r T z) (br (ΦB k p T x).1.2.2 c.1) c.2)) (treeMeas r x.2.1 (muP p B.μ)) ∧
      0 < ∫ c : Leaf r × (Fin p → Fin m), exp (Hl (hBx B r z s (ΦB k p T x).1.1) (B.wf r T z) (br (ΦB k p T x).1.2.2 c.1) c.2) ∂treeMeas r x.2.1 (muP p B.μ)) ∧
    IsFiniteMeasure (treeMeas r x.2.1 (muP p B.μ)) := by
  have h1 := good_gen (Q₀ := B.Q p) (π₀ := muP p B.μ) hr (fun c => meas_hBx (B := B) (s := s) (z := z) hr c) (B.wf r T z)
  have h2 := (measurePreserving_fst.comp (ΦB_mp (k := k) (p := p) (T := T) B)).quasiMeasurePreserving.ae h1
  have h3 := expLaw_ae (r := r) (π₀ := muP p B.μ) hr
  have h4 : ∀ᵐ x ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))), IsProbabilityMeasure (treeMeas r x.2.1 (muP p B.μ)) := by
    have := expLaw_prob
    have : IsProbabilityMeasure (markLaw (Pg (CI k (p + 1) T))) := by unfold markLaw; infer_instance
    have m1 : MeasurePreserving (fun x : OX k (p + 1) T => x.2.1) ((B.Q p).prod (treeLaw (Pg (CI k (p + 1) T)))) expLaw :=
      measurePreserving_fst.comp measurePreserving_snd
    exact m1.quasiMeasurePreserving.ae (h3.mono fun e he => he.2)
  filter_upwards [h2, h4] with x h2 h4
  exact ⟨h2, inferInstance⟩

/-- **The new column adds to the logarithm of the partition function.** -/
lemma log_br : ∀ᵐ x ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))),
    log (XX (GX r (muP p B.μ) (muM B.μ) (hBx B r z s) (B.wf r T z) (ΦB k p T x).1)
      (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) (ΦB k p T x))) =
      logZT (muP (p + 1) B.μ) (Hl (r := r) (hBx B r z s x.1) (wfh B r T z)) x.2 - logZT (muP p B.μ) (Hl (r := r) (hBx B r z s (ΦB k p T x).1.1) (B.wf r T z)) (ΦB k p T x).1.2 := by
  have := muM_prob hB.out.hV
  have h1 := good_gen (Q₀ := B.Q p) (π₀ := muP (p + 1) B.μ) hr (fun c => meas_hBx (B := B) (s := s) (z := z) hr c) (wfh B r T z)
  filter_upwards [good_ref (T := T) (z := z) (s := s) (B := B) (p := p) hr, h1] with x ⟨⟨a1, a2⟩, a3⟩ ⟨b1, b2⟩
  have hm := snC_mp (r := r) (p := p) (B := B) x.2.1
  set A : Cf r p m × Fin m → ℝ := fun c => Hl (hBx B r z s (ΦB k p T x).1.1) (B.wf r T z) (br (ΦB k p T x).1.2.2 c.1.1) c.1.2
  set V : Cf r (p + 1) m → ℝ := fun c => Hl (hBx B r z s x.1) (wfh B r T z) (br x.2.2 c.1) c.2
  have e1 : GX r (muP p B.μ) (muM B.μ) (hBx B r z s) (B.wf r T z) (ΦB k p T x).1 = ((treeMeas r x.2.1 (muP p B.μ)).prod (muM B.μ)).tilted A :=
    tilted_prod_left (treeMeas r x.2.1 (muP p B.μ)) (muM B.μ) (measurable_of_countable _)
  have e2 : ∫ c, exp (V (snC c)) ∂(treeMeas r x.2.1 (muP p B.μ)).prod (muM B.μ) = ∫ c, exp (V c) ∂treeMeas r x.2.1 (muP (p + 1) B.μ) :=
    mp_int hm (g := fun c => exp (V c)) (measurable_of_countable _).aestronglyMeasurable
  have e3 : ∫ c, exp (A c) ∂(treeMeas r x.2.1 (muP p B.μ)).prod (muM B.μ) =
      ∫ c : Leaf r × (Fin p → Fin m), exp (Hl (hBx B r z s (ΦB k p T x).1.1) (B.wf r T z) (br (ΦB k p T x).1.2.2 c.1) c.2) ∂treeMeas r x.2.1 (muP p B.μ) :=
    mp_int (measurePreserving_fst (μ := treeMeas r x.2.1 (muP p B.μ)) (ν := muM B.μ)) (g := fun c : Leaf r × (Fin p → Fin m) => exp (Hl (hBx B r z s (ΦB k p T x).1.1) (B.wf r T z) (br (ΦB k p T x).1.2.2 c.1) c.2)) (measurable_of_countable _).aestronglyMeasurable
  rw [e1, log_tilt _ A (fun c => V (snC c)) _ (fun c => Hl_snoc x c) (by rw [e3]; exact a2) (by rw [e2]; exact b2), e2, e3]
  rfl

/-- **Averages in the larger system.** -/
lemma avg_br {F : Cf r (p + 1) m → Cf r (p + 1) m → ℝ} {M : ℝ} (hF : ∀ c c', |F c c'| ≤ M) : ∀ᵐ x ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))),
    RA (GX r (muP p B.μ) (muM B.μ) (hBx B r z s) (B.wf r T z) (ΦB k p T x).1)
      (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) (ΦB k p T x)) (fun c c' => F (snC c) (snC c')) =
      av2 (GS (r := r) (muP (p + 1) B.μ) (hBx B r z s x.1) (wfh B r T z) x.2) F := by
  have := muM_prob hB.out.hV
  have h1 := GSx_prob (Q₀ := B.Q p) (r := r) (π₀ := muP (p + 1) B.μ) (h₀ := hBx B r z s) (fun c => meas_hBx (B := B) (s := s) (z := z) hr c) (wfh B r T z) hr
  filter_upwards [good_ref (T := T) (z := z) (s := s) (B := B) (p := p) hr, h1] with x ⟨⟨a1, a2⟩, a3⟩ b1
  have h2 := RA_abs (treeMeas r x.2.1 (muP p B.μ)) (muM B.μ) (snC_mp (r := r) (p := p) (B := B) x.2.1)
    (V := fun c => Hl (hBx B r z s x.1) (wfh B r T z) (br x.2.2 c.1) c.2) (fun c => Hl_snoc x c) a1 hF
  refine h2.trans ?_
  exact pi_two_av (G := GS (r := r) (muP (p + 1) B.μ) (hBx B r z s x.1) (wfh B r T z) x.2) hF

end Transfer

/-! ### The change of the tensor fields -/

section Tensor

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ}

/-- The scalar products of the features: `X`, the none-coordinates and the last one. -/
lemma feat_cmp (hB : B.OK) (hp : 0 < p) (d : Dir k) (c c' : Fin (p + 1) → Fin m) :
    (|∑ o, featE B d c o * featE B d c' o| ≤ 1 ∧ |∑ o, featE B d c o * B.feat d c' o| ≤ 1 ∧ |∑ o, B.feat d c o * B.feat d c' o| ≤ 1 ∧ |∑ o, B.feat d c o * featE B d c' o| ≤ 1) ∧
    |∑ o, featE B d c o * B.feat d c' o - ∑ o, featE B d c o * featE B d c' o| ≤ 3 * ((p : ℝ) + 1)⁻¹ ∧
    |∑ o, B.feat d c o * B.feat d c' o - ∑ o, B.feat d c o * featE B d c' o| ≤ 3 * ((p : ℝ) + 1)⁻¹ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hN : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have sq1 : ∀ c : Fin (p + 1) → Fin m, ∑ o, featE B d c o ^ 2 = 1 := fun c => by
    rw [← feat_sq hB d hp (Fin.init c : Fin p → Fin m), Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_castSucc]
    simp [featE]
  have sq2 : ∀ c : Fin (p + 1) → Fin m, ∑ o, B.feat d c o ^ 2 = 1 := fun c => feat_sq hB d (Nat.succ_pos p) c
  have cs : ∀ f g : Option (Fin (p + 1)) → ℝ, ∑ o, f o ^ 2 = 1 → ∑ o, g o ^ 2 = 1 → |∑ o, f o * g o| ≤ 1 := fun f g hf hg => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ f g
    rw [hf, hg, one_mul] at h
    exact abs_le_one_iff_mul_self_le_one.2 (by rw [← pow_two]; exact h)
  refine ⟨⟨cs _ _ (sq1 _) (sq1 _), cs _ _ (sq1 _) (sq2 _), cs _ _ (sq2 _) (sq2 _), cs _ _ (sq2 _) (sq1 _)⟩, ?_⟩
  set ρ : ℝ := √p / √((p : ℝ) + 1)
  set η : ℝ := ((p : ℝ) + 1)⁻¹
  have hη : 0 < η := inv_pos.2 hN
  have hρ2 : ρ ^ 2 = 1 - η := by
    simp only [ρ, η]; rw [div_pow, Real.sq_sqrt hp'.le, Real.sq_sqrt hN.le]; field_simp; ring
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hρ3 : 1 - ρ ≤ η := by nlinarith
  have hCK := hB.CK0
  -- the coordinates
  have eS : ∀ (c : Fin (p + 1) → Fin m) (i : Fin p), B.feat d c (some i.castSucc) = ρ * featE B d c (some i.castSucc) := fun c i => by
    have : featE B d c (some i.castSucc) = (B.V (c i.castSucc) ⬝ᵥ dirV d) / √(p * B.CK) := by simp [featE, CavB.feat, Fin.init]
    rw [this]
    simp only [CavB.feat, ρ]
    push_cast
    rw [Real.sqrt_mul hp'.le, Real.sqrt_mul hN.le]
    have : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp').ne'
    field_simp
  have eL : ∀ c : Fin (p + 1) → Fin m, featE B d c (some (Fin.last p)) = 0 := fun c => by simp [featE]
  have eL2 : ∀ c : Fin (p + 1) → Fin m, |B.feat d c (some (Fin.last p))| ^ 2 ≤ η := fun c => by
    simp only [CavB.feat]
    rw [sq_abs, div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    have h := hB.CK2 (c (Fin.last p)) d
    push_cast
    simp only [η]
    have : ((p : ℝ) + 1)⁻¹ * (((p : ℝ) + 1) * B.CK) = B.CK := by field_simp
    rw [this]; nlinarith [sq_nonneg (B.V (c (Fin.last p)) ⬝ᵥ dirV d)]
  have eLL : |B.feat d c (some (Fin.last p)) * B.feat d c' (some (Fin.last p))| ≤ η := by
    rw [abs_mul]; nlinarith [eL2 c, eL2 c', sq_nonneg (|B.feat d c (some (Fin.last p))| - |B.feat d c' (some (Fin.last p))|)]
  -- the added coordinates
  have eN : ∀ c : Fin (p + 1) → Fin m, |B.feat d c none - featE B d c none| ≤ η ∧ |B.feat d c none| ≤ 1 ∧ |featE B d c none| ≤ 1 := fun c => by
    have h1 := feat_half hB d c
    have h2 := feat_half hB d (Fin.init c : Fin p → Fin m)
    have e2 : featE B d c none = √(1 - (∑ i : Fin p, (B.V ((Fin.init c : Fin p → Fin m) i) ⬝ᵥ dirV d) ^ 2) / (p * B.CK)) := rfl
    have e1 : B.feat d c none = √(1 - (∑ i, (B.V (c i) ⬝ᵥ dirV d) ^ 2) / (((p + 1 : ℕ) : ℝ) * B.CK)) := rfl
    rw [e1, e2]
    rw [Fin.sum_univ_castSucc] at h1 ⊢
    set S := ∑ i : Fin p, (B.V ((Fin.init c : Fin p → Fin m) i) ⬝ᵥ dirV d) ^ 2
    have eS' : ∑ i : Fin p, (B.V (c i.castSucc) ⬝ᵥ dirV d) ^ 2 = S := rfl
    rw [eS'] at h1 ⊢
    set v := (B.V (c (Fin.last p)) ⬝ᵥ dirV d) ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv : 0 ≤ v := sq_nonneg _
    have hv2 : 2 * v ≤ B.CK := hB.CK2 _ d
    set a := (S + v) / (((p + 1 : ℕ) : ℝ) * B.CK)
    set b := S / (p * B.CK)
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hab : a = b * (1 - η) + v / B.CK * η := by
      simp only [a, b, η]; push_cast; field_simp; ring
    have hvC : v / B.CK ≤ 1 / 2 := by rw [div_le_iff₀ hCK]; linarith
    have hvC0 : 0 ≤ v / B.CK := by positivity
    have hd : |a - b| ≤ η := by
      rw [hab, abs_le]; constructor <;> nlinarith
    have q1 : 1 / 2 ≤ √(1 - a) := Real.le_sqrt_of_sq_le (by linarith)
    have q2 : 1 / 2 ≤ √(1 - b) := Real.le_sqrt_of_sq_le (by linarith)
    have r1 := Real.sq_sqrt (show 0 ≤ 1 - a by linarith)
    have r2 := Real.sq_sqrt (show 0 ≤ 1 - b by linarith)
    refine ⟨?_, ?_, ?_⟩
    · have e : (√(1 - a) - √(1 - b)) * (√(1 - a) + √(1 - b)) = b - a := by nlinarith
      have e' : |√(1 - a) - √(1 - b)| * (√(1 - a) + √(1 - b)) = |a - b| := by
        rw [← abs_of_pos (show 0 < √(1 - a) + √(1 - b) by linarith), ← abs_mul, e, abs_sub_comm]
      nlinarith [abs_nonneg (√(1 - a) - √(1 - b))]
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (by linarith)
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (by linarith)
  -- the sum over the old columns
  set X := ∑ i : Fin p, featE B d c (some i.castSucc) * featE B d c' (some i.castSucc)
  have hX : |X| ≤ 1 := by
    have h0 : ∀ c : Fin (p + 1) → Fin m, ∑ i : Fin p, featE B d c (some i.castSucc) ^ 2 ≤ 1 := fun c => by
      have := sq1 c
      rw [Fintype.sum_option, Fin.sum_univ_castSucc, eL] at this
      nlinarith [sq_nonneg (featE B d c none)]
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i : Fin p => featE B d c (some i.castSucc)) fun i => featE B d c' (some i.castSucc)
    have h' : X ^ 2 ≤ 1 := h.trans (mul_le_one₀ (h0 c) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (h0 c'))
    exact abs_le_one_iff_mul_self_le_one.2 (by rw [← pow_two]; exact h')
  have s1 : ∑ o, featE B d c o * B.feat d c' o = featE B d c none * B.feat d c' none + ρ * X := by
    rw [Fintype.sum_option, Fin.sum_univ_castSucc, eL, zero_mul, add_zero, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [eS]; ring
  have s2 : ∑ o, featE B d c o * featE B d c' o = featE B d c none * featE B d c' none + X := by
    rw [Fintype.sum_option, Fin.sum_univ_castSucc, eL, zero_mul, add_zero]
  have s3 : ∑ o, B.feat d c o * B.feat d c' o = B.feat d c none * B.feat d c' none + (ρ ^ 2 * X + B.feat d c (some (Fin.last p)) * B.feat d c' (some (Fin.last p))) := by
    rw [Fintype.sum_option, Fin.sum_univ_castSucc, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun i _ => by rw [eS, eS]; ring
  have s4 : ∑ o, B.feat d c o * featE B d c' o = B.feat d c none * featE B d c' none + ρ * X := by
    rw [Fintype.sum_option, Fin.sum_univ_castSucc, eL, mul_zero, add_zero, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [eS]; ring
  obtain ⟨n1, n2, n3⟩ := eN c
  obtain ⟨n1', n2', n3'⟩ := eN c'
  have t1 : ∀ a : ℝ, |a| ≤ 1 → |a * (B.feat d c' none - featE B d c' none)| ≤ η := fun a ha => by
    rw [abs_mul]; exact (mul_le_mul ha n1' (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have t2 : |(ρ - 1) * X| ≤ η := by
    rw [abs_mul, abs_of_nonpos (by linarith : ρ - 1 ≤ 0)]
    exact (mul_le_mul (by linarith : -(ρ - 1) ≤ η) hX (abs_nonneg _) hη.le).trans (mul_one _).le
  have t3 : |ρ * ((ρ - 1) * X)| ≤ η := by
    rw [abs_mul, abs_of_nonneg hρ0]
    exact (mul_le_mul hρ1 t2 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  constructor
  · rw [s1, s2]
    have e : featE B d c none * B.feat d c' none + ρ * X - (featE B d c none * featE B d c' none + X) =
        featE B d c none * (B.feat d c' none - featE B d c' none) + (ρ - 1) * X := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := t1 _ n3; linarith
  · rw [s3, s4]
    have e : B.feat d c none * B.feat d c' none + (ρ ^ 2 * X + B.feat d c (some (Fin.last p)) * B.feat d c' (some (Fin.last p))) -
        (B.feat d c none * featE B d c' none + ρ * X) =
        B.feat d c none * (B.feat d c' none - featE B d c' none) + ρ * ((ρ - 1) * X) + B.feat d c (some (Fin.last p)) * B.feat d c' (some (Fin.last p)) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have := t1 _ n2; linarith

lemma pow_near {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (a : ℕ) : |x ^ a - y ^ a| ≤ a * |x - y| := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : x ^ (a + 1) - y ^ (a + 1) = x * (x ^ a - y ^ a) + (x - y) * y ^ a := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |x| * |x ^ a - y ^ a| ≤ 1 * (a * |x - y|) := mul_le_mul hx ih (abs_nonneg _) zero_le_one
    have h2 : |y ^ a| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (x - y))
    push_cast; linarith

/-- The constant of the change of the tensor fields. -/
def CTen (k : ℕ) {t : ℕ} (T : Fin t → DIdx) : ℝ := ∑ e : Dir k × Fin t, 9 * (1 + 3 * ((T e.2).a0 : ℝ))

lemma CTen_nonneg : 0 ≤ CTen k T := by unfold CTen; positivity

lemma tp_facts (hp : 0 < p) : 0 ≤ CavB.tp p ∧ CavB.tp p ≤ CavB.tp (p + 1) ∧ CavB.tp (p + 1) ^ 2 - CavB.tp p ^ 2 ≤ τp p ∧ CavB.tp (p + 1) ^ 2 * ((p : ℝ) + 1)⁻¹ = τp p := by
  obtain ⟨a1, a2, a3, -⟩ := pow34 hp
  refine ⟨by unfold CavB.tp; positivity, ?_, ?_, ?_⟩
  · unfold CavB.tp; exact Real.rpow_le_rpow (Nat.cast_nonneg p) (by push_cast; linarith) (by norm_num)
  · rw [tp_sq, tp_sq]; push_cast; exact a2
  · rw [tp_sq]; push_cast; rw [← div_eq_mul_inv]; exact a3

/-- The general form of the two covariances. -/
lemma cvl_ten {φ : (Fin (p + 1) → Fin m) → ℕ → CI k (p + 1) T → ℝ} (hz : Z3 z) (hp : 0 < p) {M : Dir k × Fin t → (Fin (p + 1) → Fin m) → (Fin (p + 1) → Fin m) → ℝ}
    (h : ∀ c c' l, ∑ i, φ c l i * (B.wf r T z c' l i - wfh B r T z c' l i) = ∑ e, z (.inr e) ^ 2 * (Jinc r (T e.2).b0 l * M e c c'))
    (hM : ∀ e c c', |M e c c'| ≤ (1 + 3 * ((T e.2).a0 : ℝ)) * τp p) (c c' : Cf r (p + 1) m) :
    |cvl r φ (fun c l i => B.wf r T z c l i - wfh B r T z c l i) c c'| ≤ CTen k T * τp p := by
  have e : cvl r φ (fun c l i => B.wf r T z c l i - wfh B r T z c l i) c c' = ∑ e, z (.inr e) ^ 2 * (Jhat c.1 c'.1 ^ (T e.2).b0 * M e c.2 c'.2) := by
    unfold cvl
    have h1 : ∀ l, (if l ≤ meet c.1 c'.1 then ∑ i, φ c.2 l i * (B.wf r T z c'.2 l i - wfh B r T z c'.2 l i) else 0) =
        ∑ e, z (.inr e) ^ 2 * ((if l ≤ meet c.1 c'.1 then Jinc r (T e.2).b0 l else 0) * M e c.2 c'.2) := fun l => by
      split_ifs
      · exact h c.2 c'.2 l
      · simp only [zero_mul, mul_zero, Finset.sum_const_zero]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Jhat_pow_eq, ← Finset.sum_range fun l => if l ≤ meet c.1 c'.1 then Jinc r (T e.2).b0 l else 0]
  rw [e, CTen, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have h2 : z (.inr e) ^ 2 ≤ 9 := by have := abs_le.1 (hz (.inr e)); nlinarith [this.1, this.2]
  have h3 := Jhat_mem01 c.1 c'.1
  have h4 : |Jhat c.1 c'.1 ^ (T e.2).b0| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [h3.1], h3.2⟩)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (z (.inr e)))]
  calc _ ≤ 9 * (1 * ((1 + 3 * ((T e.2).a0 : ℝ)) * τp p)) := mul_le_mul h2 (mul_le_mul h4 (hM e _ _) (abs_nonneg _) zero_le_one) (by positivity) (by norm_num)
    _ = _ := by ring

/-- `φ = ` the old tensor fields. -/
lemma cov_a (hB : B.OK) (c c' : Fin (p + 1) → Fin m) (l : ℕ) : ∑ i, wfh B r T z c l i * (B.wf r T z c' l i - wfh B r T z c' l i) =
    ∑ e, z (.inr e) ^ 2 * (Jinc r (T e.2).b0 l * (CavB.tp p * CavB.tp (p + 1) * (∑ o, featE B e.1 c o * B.feat e.1 c' o) ^ (T e.2).a0 -
      CavB.tp p ^ 2 * (∑ o, featE B e.1 c o * featE B e.1 c' o) ^ (T e.2).a0)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  have h0 : ∑ q : Fin (p + 1) × Fin k, wfh B r T z c l (.inl q) * (B.wf r T z c' l (.inl q) - wfh B r T z c' l (.inl q)) = 0 :=
    Finset.sum_eq_zero fun q _ => by simp [wfh, CavB.wf]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [CavB.wf, wfh]
  have h1 := Real.mul_self_sqrt (Jinc_nonneg r (T e.2).b0 l)
  rw [← tens_dot, ← tens_dot]
  calc _ = z (.inr e) ^ 2 * ((√(Jinc r (T e.2).b0 l) * √(Jinc r (T e.2).b0 l)) * (CavB.tp p * CavB.tp (p + 1) * ∑ i : Fin (T e.2).a0 → Option (Fin (p + 1)), (∏ j, featE B e.1 c (i j)) * ∏ j, B.feat e.1 c' (i j) -
        CavB.tp p ^ 2 * ∑ i : Fin (T e.2).a0 → Option (Fin (p + 1)), (∏ j, featE B e.1 c (i j)) * ∏ j, featE B e.1 c' (i j))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [h1]

/-- `φ = ` the new tensor fields. -/
lemma cov_b (hB : B.OK) (c c' : Fin (p + 1) → Fin m) (l : ℕ) : ∑ i, B.wf r T z c l i * (B.wf r T z c' l i - wfh B r T z c' l i) =
    ∑ e, z (.inr e) ^ 2 * (Jinc r (T e.2).b0 l * (CavB.tp (p + 1) ^ 2 * (∑ o, B.feat e.1 c o * B.feat e.1 c' o) ^ (T e.2).a0 -
      CavB.tp (p + 1) * CavB.tp p * (∑ o, B.feat e.1 c o * featE B e.1 c' o) ^ (T e.2).a0)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  have h0 : ∑ q : Fin (p + 1) × Fin k, B.wf r T z c l (.inl q) * (B.wf r T z c' l (.inl q) - wfh B r T z c' l (.inl q)) = 0 :=
    Finset.sum_eq_zero fun q _ => by simp [wfh, CavB.wf]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [CavB.wf, wfh]
  have h1 := Real.mul_self_sqrt (Jinc_nonneg r (T e.2).b0 l)
  rw [← tens_dot, ← tens_dot]
  calc _ = z (.inr e) ^ 2 * ((√(Jinc r (T e.2).b0 l) * √(Jinc r (T e.2).b0 l)) * (CavB.tp (p + 1) ^ 2 * ∑ i : Fin (T e.2).a0 → Option (Fin (p + 1)), (∏ j, B.feat e.1 c (i j)) * ∏ j, B.feat e.1 c' (i j) -
        CavB.tp (p + 1) * CavB.tp p * ∑ i : Fin (T e.2).a0 → Option (Fin (p + 1)), (∏ j, B.feat e.1 c (i j)) * ∏ j, featE B e.1 c' (i j))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [h1]

/-- **The tensor fields change by `O(p^{−1/4})`.** -/
lemma ten_move (hB : B.OK) (hz : Z3 z) (hp : 0 < p) (c c' : Cf r (p + 1) m) :
    |cvl r (wfh B r T z) (fun c l i => B.wf r T z c l i - wfh B r T z c l i) c c'| ≤ CTen k T * τp p ∧
    |cvl r (B.wf r T z) (fun c l i => B.wf r T z c l i - wfh B r T z c l i) c c'| ≤ CTen k T * τp p := by
  obtain ⟨t0, t1, t2, t3⟩ := tp_facts hp
  have hη : 0 < ((p : ℝ) + 1)⁻¹ := by positivity
  set η := ((p : ℝ) + 1)⁻¹
  set u := CavB.tp p
  set v := CavB.tp (p + 1)
  have hsq : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ t0 t1 2
  constructor
  · refine cvl_ten hz hp (cov_a hB) (fun e c c' => ?_) c c'
    obtain ⟨⟨k1, k2, k3, k4⟩, d1, d2⟩ := feat_cmp hB hp e.1 c c'
    set X := ∑ o, featE B e.1 c o * B.feat e.1 c' o
    set Y := ∑ o, featE B e.1 c o * featE B e.1 c' o
    set a := (T e.2).a0
    have h1 : u * v * X ^ a - u ^ 2 * Y ^ a = u * (v - u) * X ^ a + u ^ 2 * (X ^ a - Y ^ a) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (u * (v - u)), abs_mul (u ^ 2), abs_of_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)), abs_of_nonneg (sq_nonneg u)]
    have b1 : |X ^ a| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) k2
    have b2 : u * (v - u) * |X ^ a| ≤ u * (v - u) * 1 := mul_le_mul_of_nonneg_left b1 (mul_nonneg t0 (sub_nonneg.2 t1))
    have b3 : |X ^ a - Y ^ a| ≤ a * (3 * η) := (pow_near k2 k1 a).trans (mul_le_mul_of_nonneg_left d1 (Nat.cast_nonneg a))
    have b4 : u ^ 2 * |X ^ a - Y ^ a| ≤ v ^ 2 * (a * (3 * η)) := mul_le_mul hsq b3 (abs_nonneg _) (sq_nonneg v)
    have b5 : v ^ 2 * (a * (3 * η)) = 3 * a * τp p := by rw [← t3]; ring
    have b6 : u * (v - u) ≤ τp p := by nlinarith
    linarith
  · refine cvl_ten hz hp (cov_b hB) (fun e c c' => ?_) c c'
    obtain ⟨⟨k1, k2, k3, k4⟩, d1, d2⟩ := feat_cmp hB hp e.1 c c'
    set X := ∑ o, B.feat e.1 c o * B.feat e.1 c' o
    set Y := ∑ o, B.feat e.1 c o * featE B e.1 c' o
    set a := (T e.2).a0
    have h1 : v ^ 2 * X ^ a - v * u * Y ^ a = v * (v - u) * Y ^ a + v ^ 2 * (X ^ a - Y ^ a) := by ring
    rw [h1]
    have hv : 0 ≤ v := t0.trans t1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (v * (v - u)), abs_mul (v ^ 2), abs_of_nonneg (mul_nonneg hv (sub_nonneg.2 t1)), abs_of_nonneg (sq_nonneg v)]
    have b1 : |Y ^ a| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) k4
    have b2 : v * (v - u) * |Y ^ a| ≤ v * (v - u) * 1 := mul_le_mul_of_nonneg_left b1 (mul_nonneg hv (sub_nonneg.2 t1))
    have b3 : |X ^ a - Y ^ a| ≤ a * (3 * η) := (pow_near k3 k4 a).trans (mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg a))
    have b4 : v ^ 2 * |X ^ a - Y ^ a| ≤ v ^ 2 * (a * (3 * η)) := mul_le_mul_of_nonneg_left b3 (sq_nonneg v)
    have b5 : v ^ 2 * (a * (3 * η)) = 3 * a * τp p := by rw [← t3]; ring
    have b6 : v * (v - u) ≤ τp p := by nlinarith
    linarith

end Tensor

/-! ### The bridge -/

section Bridge

variable {k m t : ℕ} {B : CavB k m} {r : ℕ} {T : Fin t → DIdx} {z : ZPar k m t} {p : ℕ} {s : ℝ} [hB : Fact B.OK] (hr : 1 ≤ r)
include hr

/-- The free energy of the larger system with the old tensor fields, given the array. -/
def Fxh (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (x : ℕ × (ℕ × ℕ → ℝ)) : ℝ :=
  casc (r := r) (Pg (CI k (p + 1) T)) (lfE (muP (p + 1) B.μ) (Hl (hBx B r z s x) (wfh B r T z)))

lemma Fxh_near (hz : Z3 z) (hp : 0 < p) (x : ℕ × (ℕ × ℕ → ℝ)) : |Fx B r T z s (p + 1) x - Fxh B r T z s p x| ≤ 2 * (CTen k T * τp p) := by
  have h := casc_move (r := r) (π₀ := muP (p + 1) B.μ) hr (hBx B r z s x) (hBx B r z s x) (wfh B r T z) (B.wf r T z) (δ := 0) (v := CTen k T * τp p) le_rfl
    (fun c => by simp) (mul_nonneg CTen_nonneg (by unfold τp; positivity)) (fun c c' => (ten_move hB.out hz hp c c').1) (fun c c' => (ten_move hB.out hz hp c c').2)
  rw [zero_add] at h
  exact h

/-- The logarithm of the partition function of the reference system. -/
def lZ (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (q : OX k p T) : ℝ :=
  logZT (muP p B.μ) (Hl (r := r) (hBx B r z s q.1) (B.wf r T z)) q.2

lemma lZ_int (hz : Z3 z) (hp : 0 < p) (hs : SOK s p) : Integrable (lZ B r T z s p) (PO B T p) ∧ ∫ q, lZ B r T z s p q ∂PO B T p = Fe B r T z s p := by
  obtain ⟨Cd, -, hd⟩ := H_dev B hr T
  obtain ⟨d1, d2, -⟩ := hd hp hs hz
  have mZ : Measurable (lZ B r T z s p) := meas_logZT (r := r) (fun c => meas_hBx hr c) (B.wf r T z)
  have eq1 : ∀ q : OX k p T, logZT (muP p B.μ) (B.H r T z s q.1) q.2 = lZ B r T z s p q := fun q => by rw [H_eq]; rfl
  have d3 : Integrable (fun q : OX k p T => |lZ B r T z s p q - Fe B r T z s p|) (PO B T p) := by simpa only [eq1] using d2
  have iZ : Integrable (lZ B r T z s p) (PO B T p) := by
    refine (d3.add (integrable_const (|Fe B r T z s p|))).mono' mZ.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs]
    have := abs_add_le (lZ B r T z s p q - Fe B r T z s p) (Fe B r T z s p)
    simpa using this
  refine ⟨iZ, ?_⟩
  rw [integral_prod _ iZ]
  have h : ∀ x, ∫ y, lZ B r T z s p (x, y) ∂treeLaw (Pg (CI k p T)) = Fx B r T z s p x := fun x => Hl_casc (r := r) (π₀ := muP p B.μ) hr (hBx B r z s x) (B.wf r T z)
  simp only [h]; rfl

/-- The logarithm of the partition function of the larger system with the old tensor fields. -/
def lZh (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (q : OX k (p + 1) T) : ℝ :=
  logZT (muP (p + 1) B.μ) (Hl (r := r) (hBx B r z s q.1) (wfh B r T z)) q.2

lemma lZh_int (x : ℕ × (ℕ × ℕ → ℝ)) : ∫ y, lZh B r T z s p (x, y) ∂treeLaw (Pg (CI k (p + 1) T)) = Fxh B r T z s p x :=
  Hl_casc (r := r) (π₀ := muP (p + 1) B.μ) hr (hBx B r z s x) (wfh B r T z)

/-- The logarithm of the increment of the new column. -/
def lNew (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (q : OX k p T × YY Unit (List ℕ × Fin k)) : ℝ :=
  log (XX (GX r (muP p B.μ) (muM B.μ) (hBx B r z s) (B.wf r T z) q.1)
      (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) q))

lemma lNew_eq : ∀ᵐ x ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))), lNew B r T z s p (ΦB k p T x) = lZh B r T z s p x - lZ B r T z s p (ΦB k p T x).1 := log_br hr

/-- **The bridge, for the free energy.** -/
theorem bridge_log (hz : Z3 z) (hp : 0 < p) (hs : SOK s p) (hi : Integrable (lNew B r T z s p) ((PO B T p).prod (QY Unit (List ℕ × Fin k)))) :
    Integrable (Fx B r T z s (p + 1)) (B.Q p) ∧
    |∫ x, Fx B r T z s (p + 1) x ∂B.Q p - Fe B r T z s p - ∫ q, lNew B r T z s p q ∂(PO B T p).prod (QY Unit (List ℕ × Fin k))| ≤ 2 * (CTen k T * τp p) := by
  obtain ⟨iZ, eZ⟩ := lZ_int (T := T) (z := z) (s := s) (B := B) hr hz hp hs
  have hΦ := ΦB_mp (k := k) (p := p) (T := T) B
  have hΦ1 := measurePreserving_fst.comp hΦ
  have hbr := lNew_eq (T := T) (z := z) (s := s) (B := B) (p := p) hr
  have i1 : Integrable (fun x => lNew B r T z s p (ΦB k p T x)) ((B.Q p).prod (treeLaw (Pg (CI k (p + 1) T)))) := hΦ.integrable_comp_of_integrable hi
  have i2 : Integrable (fun x => lZ B r T z s p (ΦB k p T x).1) ((B.Q p).prod (treeLaw (Pg (CI k (p + 1) T)))) :=
    hΦ1.integrable_comp_of_integrable iZ
  have e2 : ∫ x, lZ B r T z s p (ΦB k p T x).1 ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))) = Fe B r T z s p :=
    (mp_int hΦ1 iZ.aestronglyMeasurable).trans eZ
  have i3 : Integrable (lZh B r T z s p) ((B.Q p).prod (treeLaw (Pg (CI k (p + 1) T)))) := by
    refine (i1.add i2).congr ?_
    filter_upwards [hbr] with x hx
    rw [Pi.add_apply, hx]; ring
  have e3 : ∫ x, lZh B r T z s p x ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))) = ∫ x, Fxh B r T z s p x ∂B.Q p := by
    rw [integral_prod _ i3]; simp only [lZh_int hr]
  have i4 : Integrable (Fxh B r T z s p) (B.Q p) := by
    have := i3.integral_prod_left; simpa only [lZh_int hr] using this
  have i5 : Integrable (Fx B r T z s (p + 1)) (B.Q p) := by
    refine (i4.abs.add (integrable_const (2 * (CTen k T * τp p)))).mono' (meas_Fx hr).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h1 := Fxh_near (T := T) (s := s) (B := B) hr hz hp x
    have h2 := abs_add_le (Fx B r T z s (p + 1) x - Fxh B r T z s p x) (Fxh B r T z s p x)
    rw [sub_add_cancel] at h2
    simp only [Real.norm_eq_abs, Pi.add_apply]; linarith
  refine ⟨i5, ?_⟩
  have e4 : ∫ q, lNew B r T z s p q ∂(PO B T p).prod (QY Unit (List ℕ × Fin k)) = ∫ x, Fxh B r T z s p x ∂B.Q p - Fe B r T z s p := by
    rw [← mp_int hΦ hi.aestronglyMeasurable, integral_congr_ae hbr, integral_sub i3 i2, e3, e2]
  rw [e4]
  have e5 : ∫ x, Fx B r T z s (p + 1) x ∂B.Q p - Fe B r T z s p - (∫ x, Fxh B r T z s p x ∂B.Q p - Fe B r T z s p) =
      ∫ x, (Fx B r T z s (p + 1) x - Fxh B r T z s p x) ∂B.Q p := by rw [integral_sub i5 i4]; ring
  rw [e5]
  exact abs_int_le fun x => Fxh_near (T := T) (s := s) (B := B) hr hz hp x

/-- The averages in the reference system with a new column. -/
def rNew (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (F : Cf r (p + 1) m → Cf r (p + 1) m → ℝ) (q : OX k p T × YY Unit (List ℕ × Fin k)) : ℝ :=
  RA (GX r (muP p B.μ) (muM B.μ) (hBx B r z s) (B.wf r T z) q.1)
      (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) q) (fun c c' => F (snC c) (snC c'))

lemma rNew_meas (F : Cf r (p + 1) m → Cf r (p + 1) m → ℝ) : AEStronglyMeasurable (rNew B r T z s p F) ((PO B T p).prod (QY Unit (List ℕ × Fin k))) := by
  have := muM_prob hB.out.hV
  have hne : Nonempty (Fin p → Fin m) := nonempty_of_isProbabilityMeasure (muP p B.μ)
  have hh : ∀ c : Fin p → Fin m, Measurable fun x => hBx B r z s x c := fun c => meas_hBx (B := B) (s := s) (z := z) hr c
  set c0 : Leaf r × (Fin p → Fin m) := (fun _ => 0, hne.some)
  set κ0 := κX (r := r) (muP p B.μ) (muM B.μ) hh (B.wf r T z) c0
  have mE : ∀ c, Measurable fun q : OX k p T × YY Unit (List ℕ × Fin k) => We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) q c := fun c => by
    have a1 := (meas_SE (J₁ := Unit) (D := DN B s) hB.out.hu (n := fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (y := fun ω c i => B.y s ω.2 c i) measurable_fst
      (fun c i => (measurable_y B s c i).comp measurable_snd) (c.1.2, c.2)).comp (f := fun q : OX k p T × YY Unit (List ℕ × Fin k) => (q.1.1, q.2.1)) (by fun_prop)
    have a3 : Measurable fun q : OX k p T × YY Unit (List ℕ × Fin k) => lc q.2.2 (χN B r p c) := (measurable_lc _).comp measurable_snd.snd
    exact ((a1.const_mul (-B.lam)).add_const _).add a3
  have m1 : Measurable fun q : OX k p T × YY Unit (List ℕ × Fin k) => RA (κ0 q.1)
      (We B.lam B.u (fun ω : ℕ × (ℕ × ℕ → ℝ) => ω.1) (fun ω c i => B.y s ω.2 c i) (DN B s) (fun _ => XN B r z) (χN B r p) q) (fun c c' => F (snC c) (snC c')) :=
    meas_RA' (G := fun q : OX k p T × YY Unit (List ℕ × Fin k) => κ0 q.1) (κ0.measurable.comp measurable_fst) mE fun _ _ => measurable_const
  refine m1.aestronglyMeasurable.congr ?_
  have h8 := GSx_prob (r := r) (π₀ := muP p B.μ) (Q₀ := B.Q p) hh (B.wf r T z) hr
  filter_upwards [(measurePreserving_fst (μ := PO B T p) (ν := QY Unit (List ℕ × Fin k))).quasiMeasurePreserving.ae h8] with q hq
  unfold rNew
  rw [κX_eq hh (B.wf r T z) c0 hq]

/-- The averages in the larger system, for given coefficients. -/
def aL (B : CavB k m) (r : ℕ) (T : Fin t → DIdx) (z : ZPar k m t) (s : ℝ) (p : ℕ) (φ : (Fin (p + 1) → Fin m) → ℕ → CI k (p + 1) T → ℝ)
    (F : Cf r (p + 1) m → Cf r (p + 1) m → ℝ) (x : OX k (p + 1) T) : ℝ := av2 (GS (r := r) (muP (p + 1) B.μ) (hBx B r z s x.1) φ x.2) F

lemma aL_int (φ : (Fin (p + 1) → Fin m) → ℕ → CI k (p + 1) T → ℝ) {F : Cf r (p + 1) m → Cf r (p + 1) m → ℝ} (hF : ∀ c c', |F c c'| ≤ 1) :
    Integrable (aL B r T z s p φ F) ((B.Q p).prod (treeLaw (Pg (CI k (p + 1) T)))) := by
  have hh' : ∀ c : Fin (p + 1) → Fin m, Measurable fun x => hBx B r z s x c := fun c => meas_hBx (B := B) (s := s) (z := z) hr c
  have m1 : Measurable (aL B r T z s p φ F) := meas_av2 (meas_GSx (r := r) (π₀ := muP (p + 1) B.μ) hh' φ) fun _ _ => measurable_const
  exact (integrable_const 1).mono' m1.aestronglyMeasurable (Eventually.of_forall fun x => av2_abs zero_le_one hF)

/-- **The bridge, for averages.** -/
theorem bridge_avg (hz : Z3 z) (hp : 0 < p) {F : Cf r (p + 1) m → Cf r (p + 1) m → ℝ} (hF : ∀ c c', |F c c'| ≤ 1) {t' : ℝ} (ht : 0 < t') :
    |∫ x, av2 (Gs B r T z s (p + 1) x) F ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))) -
      ∫ q, rNew B r T z s p F q ∂(PO B T p).prod (QY Unit (List ℕ × Fin k))| ≤ t' + 4 * (CTen k T * τp p) / t' := by
  have hΦ := ΦB_mp (k := k) (p := p) (T := T) B
  have e1 := aL_int (T := T) (z := z) (s := s) (B := B) hr (B.wf r T z) hF
  have e2 := aL_int (T := T) (z := z) (s := s) (B := B) hr (wfh B r T z) hF
  have hbr : ∀ᵐ x ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))), rNew B r T z s p F (ΦB k p T x) = aL B r T z s p (wfh B r T z) F x := avg_br hr hF
  rw [← mp_int hΦ (rNew_meas (T := T) (z := z) (s := s) (B := B) hr F), integral_congr_ae hbr]
  have e0 : ∫ x : OX k (p + 1) T, av2 (Gs B r T z s (p + 1) x) F ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))) =
      ∫ x : OX k (p + 1) T, aL B r T z s p (B.wf r T z) F x ∂(B.Q p).prod (treeLaw (Pg (CI k (p + 1) T))) := rfl
  rw [e0, integral_prod _ e1, integral_prod _ e2, ← integral_sub e1.integral_prod_left e2.integral_prod_left]
  refine abs_int_le fun x => ?_
  have h := avg_move (r := r) (π₀ := muP (p + 1) B.μ) hr (hBx B r z s x) (hBx B r z s x) (wfh B r T z) (B.wf r T z) (δ := 0) (v := CTen k T * τp p) le_rfl
    (fun c => by simp) (mul_nonneg CTen_nonneg (by unfold τp; positivity)) (fun c c' => (ten_move hB.out hz hp c c').1) (fun c c' => (ten_move hB.out hz hp c c').2) hF ht
  refine (le_of_eq ?_).trans (h.trans (le_of_eq (by ring)))
  rfl

end Bridge

end GaussianComparison.Cascade.Cav
