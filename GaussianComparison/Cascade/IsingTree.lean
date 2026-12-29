import GaussianComparison.Cascade.IsingGaussian
/-! Scalar conditional moments on the original finite cascade. -/
open MeasureTheory Real Finset Matrix
noncomputable section
namespace GaussianComparison.Cascade.Ising
variable {r i j : ℕ}

abbrev Tree (r : ℕ) := Branch Mark r
def leaf (r : ℕ) (q : Grid) (f : Field) : Tree r → ℝ :=
  lfE (muM mupm) (Hq Vpm f q)
def signAvg (r : ℕ) (q : Grid) (f : Field) : Tree r → ℝ :=
  av (muM mupm) (Hq Vpm f q) (fun w => Vpm w.2 0)
def meanAt (r : ℕ) (q : Grid) (f : Field) (j : ℕ) :=
  dcond (gK 1) (leaf r q f) j (signAvg r q f)
def sqAt (r : ℕ) (q : Grid) (f : Field) (i j : ℕ) :=
  dcond (gK 1) (leaf r q f) j (fun w => meanAt r q f i w ^ 2)
def part (r : ℕ) (q : Grid) (f : Field) (j : ℕ) :=
  Xrec (gK 1) (leaf r q f) (r-j)
def sd (q : Grid) (i : ℕ) := √2 * √(dq q i)
def center (f : Field) := (f 1 - f 0)/2
def offset (r : ℕ) (q : Grid) (f : Field) := (f 1 + f 0)/2 - q r 0 0
def state (q : Grid) (f : Field) (j : ℕ) (ω : Tree r) :=
  center f + ∑ l : Fin (r+1), if l.val ≤ j then sd q l * ω l 0 else 0

lemma state_step (q : Grid) (f : Field) (hj : j+1 ≤ r) (ω : Tree r) (z : Mark) :
    state q f (j+1) (Function.update ω ⟨j+1,by omega⟩ z) = state q f j ω + sd q (j+1) * z 0 := by
  let k : Fin (r+1) := ⟨j+1,by omega⟩
  have e : sd q (j+1) * z 0 = ∑ l : Fin (r+1), if k = l then sd q l * z 0 else 0 := by
    rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  rw [e,state,state,add_assoc,← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun l _ => ?_)
  by_cases a : k = l
  · subst l; simp [k]
  have h : l.val ≠ j+1 := fun e => a (Fin.ext e.symm)
  simp [Function.update_of_ne (show l ≠ (⟨j+1,by omega⟩ : Fin (r+1)) from Ne.symm a),a,show l.val ≤ j+1 ↔ l.val ≤ j by omega]

lemma state_root (q : Grid) (f : Field) (ω : Tree r) :
    state q f 0 ω = sd q 0 * ω 0 0 + center f := by
  rw [state,add_comm]
  congr 1
  rw [sum_eq_single (0 : Fin (r+1))]
  · simp
  · intro l _ hl
    exact ite_eq_right (fun h => hl (Fin.ext (Nat.eq_zero_of_le_zero h)))
  · simp

lemma state_end {q : Grid} (hq : MonoT r q) (f : Field) (ω : Tree r) :
    state q f r ω = center f + √2 * wq q ω 0 := by
  rw [state,wq_one hq,Finset.mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by
    rw [ite_eq_left (Nat.le_of_lt_succ i.isLt),sd,mul_assoc])

lemma leaf_values {q : Grid} (hq : MonoT r q) (f : Field) (ω : Tree r) :
    leaf r q f ω = log (cosh (state q f r ω)) + offset r q f ∧
    signAvg r q f ω = response (2*state q f r ω) := by
  let H := Hq (r := r) Vpm f q ω
  let x := state q f r ω
  let c := offset r q f
  have e0 : H 0 = -x+c := by
    unfold H x c; rw [state_end hq]; simp [Hq,Vpm,dotProduct,mulVec,center,offset]; ring
  have e1 : H 1 = x+c := by
    unfold H x c; rw [state_end hq]; simp [Hq,Vpm,dotProduct,mulVec,center,offset]; ring
  constructor
  · rw [leaf,lfE_muM (fun i => (finSet_pm.pos i).le),Fin.sum_univ_two]
    change log (1/2*exp (H 0)+1/2*exp (H 1)) = log (cosh x)+c
    rw [e0,e1,exp_add,exp_add,← log_exp c,← log_mul (cosh_pos x).ne' (exp_pos c).ne',cosh_eq,log_exp]
    congr 1; ring
  rw [signAvg,av_muM (fun i => (finSet_pm.pos i).le),Fin.sum_univ_two,Fin.sum_univ_two]
  change ((1/2)*exp (H 0)*(-1)+(1/2)*exp (H 1)*1)/((1/2)*exp (H 0)+(1/2)*exp (H 1)) = response (2*x)
  rw [show 2*x = H 1 - H 0 by rw [e0,e1];ring,response,exp_sub]
  field_simp; ring

lemma marks : ExpMom (gK 1) := expMom_gauss

lemma leaf_lip (r : ℕ) (q : Grid) (f : Field) : ∃ K : ℝ, 0 ≤ K ∧ LipB K (leaf r q f) :=
  ⟨_,mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg q q),lip_Hq finSet_pm unitV_pm q f⟩

lemma sign_ob (r : ℕ) {q : Grid} (hq : MonoT r q) (f : Field) : OB 1 (signAvg r q f) := by
  refine ⟨(nice_Hq finSet_pm unitV_pm q f (fun i => Vpm i 0)).meas,fun ω => ?_⟩
  rw [(leaf_values hq f ω).2,response,abs_div,abs_of_pos (by positivity : 0 < exp _ + 1)]
  exact (div_le_iff₀ (by positivity)).mpr (abs_le.mpr ⟨by linarith [exp_pos (2*state q f r ω)],by linarith⟩)

variable {q : Grid} (hq : MonoT r q) (f : Field)
include hq

lemma mean_ob (hj : j ≤ r) : OB 1 (meanAt r q f j) := by
  obtain ⟨_,hK,hL⟩ := leaf_lip r q f
  have h := sign_ob r hq f
  exact ⟨dcond_measurable hK marks hL h.1 j,dcond_bdd hK marks hL h.1 h.2 hj⟩

lemma square_ob (hi : i ≤ r) : OB 1 (fun w => meanAt r q f i w ^ 2) := by
  have h := mean_ob hq f hi
  simpa only [one_mul,pow_two] using h.mul h

lemma sq_ob (hi : i ≤ r) (hj : j ≤ r) : OB 1 (sqAt r q f i j) := by
  obtain ⟨_,hK,hL⟩ := leaf_lip r q f
  have h := square_ob hq f hi
  exact ⟨dcond_measurable hK marks hL h.1 j,dcond_bdd hK marks hL h.1 h.2 hj⟩

omit hq in
lemma cond_next {g : Tree r → ℝ} (hg : OB 1 g) (hj : j+1 ≤ r) (ω : Tree r) :
    dcond (gK 1) (leaf r q f) j g ω =
      ∫ z, dcond (gK 1) (leaf r q f) (j+1) g (Function.update ω ⟨j+1,by omega⟩ z)
        ∂normal.tilted (fun z => zt r (j+1) * part r q f (j+1) (Function.update ω ⟨j+1,by omega⟩ z)) := by
  obtain ⟨_,hK,hL⟩ := leaf_lip r q f
  have h : OB 1 (dcond (gK 1) (leaf r q f) (j+1) g) :=
    ⟨dcond_measurable hK marks hL hg.1 _,dcond_bdd hK marks hL hg.1 hg.2 hj⟩
  exact (dcond_dcond hK marks hL hg.1 hg.2 (Nat.le_succ j) hj ω).symm.trans
    (dcond_step hK marks hL (Nat.succ_pos j) hj h (dcond_upTo g _) ω)

omit hq in
lemma sq_same (hi : i ≤ r) (ω : Tree r) : sqAt r q f i i ω = meanAt r q f i ω ^ 2 := by
  obtain ⟨_,hK,hL⟩ := leaf_lip r q f
  have hu : UpTo i (fun w => meanAt r q f i w ^ 2) :=
    fun a b e => congrArg (· ^ 2) (dcond_upTo _ _ a b e)
  have := dcond_of_upTo_mul (P := gK 1) (L := leaf r q f) (φ := fun _ => 1) hu ω
  simpa only [sqAt,mul_one,dcond_one hK marks hL hi ω 1] using this

end GaussianComparison.Cascade.Ising
