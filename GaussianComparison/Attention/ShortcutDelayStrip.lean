import GaussianComparison.Attention.ShortcutDelayTeacher
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory Finset
noncomputable section
variable {M D h A a b c r : ℝ} {z w : ℝ × ℝ}

def SquareBound (μ : Measure (ℝ × ℝ)) (D : ℝ) :=
  ∀ S : Set (ℝ × ℝ), ∀ r : ℝ, 0 ≤ r →
    (∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ r) → μ.real S ≤ D*r^2

def stripLabel (left : Bool) (r : ℝ) (z : ℝ × ℝ) :=
  (teacherBranch z,fieldPiece 1 1 (2*r) (if left then teacherDiag z.swap else teacherDiag z))

private theorem strip_gap {x y : ℝ} (ha : A ≤ |a|) (hab : |b| ≤ |a|) (hp : 0 < A)
    (hr : 0 < r) (hg : |a*x+b*y| ≤ 2*(A*r)) (hy : |y| ≤ r) : |x| ≤ 3*r := by
  apply le_of_mul_le_mul_left _ (hp.trans_le ha)
  have hh : |a*x| ≤ |a*x+b*y|+|b*y| := by simpa using abs_sub (a*x+b*y) (b*y)
  rw [abs_mul,abs_mul b] at hh
  linarith only [hh,hg,mul_le_mul hab hy (abs_nonneg _) (abs_nonneg _),
    mul_le_mul_of_nonneg_right ha hr.le]

theorem strip_diameter (hm : 1 ≤ M) (hp : 0 < A) (hr : 0 < r)
    (ha : A ≤ |a| ∨ A ≤ |b|)
    (hz : teacherBox M z) (hw : teacherBox M w)
    (hx : |c-a*teacherDiag z-b*teacherDiag z.swap| ≤ A*r)
    (hy : |c-a*teacherDiag w-b*teacherDiag w.swap| ≤ A*r)
    (he : stripLabel (decide (|b| ≤ |a|)) r z = stripLabel (decide (|b| ≤ |a|)) r w) :
    ‖z-w‖ ≤ recoveryCost M*(3*r) := by
  have hg : |a*(teacherDiag z-teacherDiag w)+b*(teacherDiag z.swap-teacherDiag w.swap)| ≤ 2*(A*r) := by
    have hh := (abs_sub (c-a*teacherDiag w-b*teacherDiag w.swap)
      (c-a*teacherDiag z-b*teacherDiag z.swap)).trans (add_le_add hy hx)
    convert hh using 2 <;> ring
  have hd (q : ℝ × ℝ) : |teacherDiag q| ≤ 1 := by
    rw [abs_of_nonneg (diag_range q).1]; exact (diag_range q).2
  have he' := congrArg Prod.snd he
  by_cases hi : |b| ≤ |a|
  · simp only [stripLabel,decide_eq_true hi,ite_true] at he'
    have hh : |teacherDiag z.swap-teacherDiag w.swap| ≤ r := by
      linarith [piece_mesh zero_le_one (by positivity) (hd _) (hd _) he']
    have hu : A ≤ |a| := ha.elim id (fun h => h.trans hi)
    exact teacherBox.recover hm hz hw (congrArg Prod.fst he)
      (strip_gap hu hi hp hr hg hh) (by linarith)
  · simp only [stripLabel,decide_eq_false hi] at he'
    have hh : |teacherDiag z-teacherDiag w| ≤ r := by
      linarith [piece_mesh zero_le_one (by positivity) (hd _) (hd _) he']
    have hu : A ≤ |b| := ha.elim (fun h => h.trans (le_of_not_ge hi)) id
    rw [add_comm] at hg
    exact teacherBox.recover hm hz hw (congrArg Prod.fst he)
      (by linarith) (strip_gap hu (le_of_not_ge hi) hp hr hg hh)


def stripCost (D M : ℝ) := 1+54*D*(recoveryCost M)^2

theorem SquareBound.strip {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hμ : SquareBound μ D) (hd : 0 ≤ D) (hm : 1 ≤ M) (hp : 0 < A) (hh : 0 < h)
    (ha : A ≤ |a| ∨ A ≤ |b|) (c : ℝ) :
    μ.real {z | teacherBox M z ∧ |c-a*teacherDiag z-b*teacherDiag z.swap| ≤ h}
      ≤ stripCost D M*(h/A) := by
  let r := h/A
  have hr : 0 < r := by unfold r; positivity
  have hi : 1 ≤ stripCost D M := le_add_of_nonneg_right (by positivity)
  by_cases hu : 1 < r
  · apply le_trans _ (one_le_mul_of_one_le_of_one_le hi hu.le)
    simp
  let I := Bool × Fin (pieceCount 1 1 (2*r))
  let L := stripLabel (decide (|b| ≤ |a|)) r
  let S := fun i : I => {z | teacherBox M z ∧ |c-a*teacherDiag z-b*teacherDiag z.swap| ≤ A*r ∧ L z = i}
  have he : A*r = h := by unfold r; field_simp
  have hM : 0 < M := by linarith
  have hv (i : I) : μ.real (S i) ≤ D*(recoveryCost M*(3*r))^2 := by
    apply hμ _ _ (by unfold recoveryCost; positivity)
    rintro z ⟨hz,hx,hz'⟩ w ⟨hw,hy,hw'⟩
    exact strip_diameter hm hp hr ha hz hw hx hy (hz'.trans hw'.symm)
  have hc : (Fintype.card I:ℝ)*r ≤ 6 := by
    unfold I pieceCount
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast
    have ht := (le_div_iff₀ (by positivity : 0 < 2*r)).mp
      (Nat.floor_le (by positivity : 0 ≤ 4*1*1/(2*r)))
    linarith
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le S).trans
    ((sum_le_sum (s := univ) (fun i _ => hv i)).trans ?_))
  · rintro z ⟨hz,hz'⟩
    exact Set.mem_iUnion.mpr ⟨L z,hz,by rwa [he],rfl⟩
  · rw [sum_const,card_univ,nsmul_eq_mul]
    change _ ≤ stripCost D M*r
    unfold stripCost
    linarith only [mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ D*recoveryCost M^2*r),hr]


def flatScores (x y h : ℝ) (z : ℝ × ℝ) :=
  ∀ g, |sumScoreD g 1 (teacherDiag z) (teacherDiag z.swap) y x| ≤ h

theorem SquareBound.flat {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hμ : SquareBound μ D) (hd : 0 ≤ D) (hm : 1 ≤ M) (hh : 0 < h)
    {x y B : ℝ} (hb : 1 ≤ B) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    μ.real {z | teacherBox M z ∧ flatScores x y h z}
      ≤ stripCost D M*(h/(exp (-4*B^2)/(40000*B^2))) := by
  have hp : 0 < B := by linarith
  obtain ⟨g,hg⟩ := coefficient_dichotomy hb hx hy
  let b := if g then -targetCoeff g (-x) y else targetCoeff g (-x) y
  have hi : |b| = |targetCoeff g (-x) y| := by unfold b; split <;> simp
  refine le_trans (measureReal_mono ?_) (hμ.strip hd hm (by positivity) hh
    (a := targetCoeff g x y) (b := b) (by rwa [hi]) (sumScoreD g 1 0 0 y x))
  rintro z ⟨hz,hz'⟩
  have he := hz' g
  rw [derivative_affine,one_mul] at he
  exact ⟨hz,he⟩

end
end GaussianComparison.Attention.Shortcut
