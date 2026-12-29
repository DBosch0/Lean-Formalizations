import GaussianComparison.AMP.Stability

/-! A continuous realization of the finite AMP iteration. Each sweep computes
one more exact pair of coordinates, regardless of the initial future entries. -/
open Matrix Finset
noncomputable section
namespace GaussianComparison.AMP
variable {n p K : ℕ}

abbrev Input (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ × Vec p
abbrev Path (n p : ℕ) := (ℕ → Vec n) × (ℕ → Vec p)
def evalR (F : Rule) (u : ℕ → Vec p) (j : ℕ) : Vec p := fun r => F j (fun i => u i r)

variable (F G : Rule) (b c : ℕ → ℕ → ℝ)
def stepY (x : Input n p) (q : Path n p) (j : ℕ) : Vec n :=
  x.1 *ᵥ evalR F q.2 j - ∑ i ∈ Icc 1 j, b j i • evalR G q.1 (i-1)

def step (x : Input n p) (q : Path n p) : Path n p :=
  (stepY F G b x q, fun
   | 0 => x.2
   | j+1 => x.1ᵀ *ᵥ evalR G (stepY F G b x q) j - ∑ i ∈ range (j+1), c j i • evalR F q.2 i)

def run (x : Input n p) : ℕ → Path n p
  | 0 => (0, fun _ => x.2)
  | m+1 => step F G b c x (run x m)

private lemma cont_eval {Ω : Type} [TopologicalSpace Ω] (hf : ∀ i, ∃ l, LipschitzWith l (F i))
    {u : Ω → ℕ → Vec p} (hu : Continuous u) (j : ℕ) : Continuous fun x => evalR F (u x) j :=
  continuous_pi fun r => (hf j).choose_spec.continuous.comp
    (continuous_pi fun i => (continuous_apply r).comp ((continuous_apply i.val).comp hu))

lemma run_cont (hf : ∀ i, ∃ l, LipschitzWith l (F i)) (hg : ∀ i, ∃ l, LipschitzWith l (G i)) (m : ℕ) :
    Continuous fun x : Input n p => run F G b c x m := by
  induction m with
  | zero => exact continuous_const.prodMk (continuous_pi fun _ => continuous_snd)
  | succ m ih =>
    have hy : Continuous fun x : Input n p => stepY F G b x (run F G b c x m) := by
      refine continuous_pi fun j => (continuous_fst.matrix_mulVec (cont_eval _ hf ih.snd j)).sub ?_
      exact continuous_finsetSum _ fun i _ => (continuous_const (y := b j i)).smul (cont_eval _ hg ih.fst (i-1))
    refine hy.prodMk (continuous_pi fun j => ?_)
    cases j with
    | zero => exact continuous_snd
    | succ j =>
      refine (continuous_fst.matrix_transpose.matrix_mulVec (cont_eval _ hg hy j)).sub ?_
      exact continuous_finsetSum _ fun i _ => (continuous_const (y := c j i)).smul (cont_eval _ hf ih.snd i)

def agrees (m : ℕ) (q r : Path n p) :=
  (∀ i < m, q.1 i = r.1 i) ∧ (∀ i ≤ m, q.2 i = r.2 i)

private lemma eval_eq {u v : ℕ → Vec p} {j : ℕ} (h : ∀ i ≤ j, u i = v i) :
    evalR F u j = evalR F v j := by
  funext r
  exact congrArg (F j) (funext fun i => congrFun (h i (Nat.le_of_lt_succ i.isLt)) r)

private lemma step_agrees (x : Input n p) {m : ℕ} {q r : Path n p} (h : agrees m q r) :
    agrees (m+1) (step F G b c x q) (step F G b c x r) := by
  have hy : ∀ j < m+1, stepY F G b x q j = stepY F G b x r j := by
    intro j hj
    unfold stepY
    rw [eval_eq F (v := r.2) (fun i hi => h.2 i (by omega))]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    rw [eval_eq G (v := r.1) (fun k hk => h.1 k (by omega))]
  refine ⟨hy, ?_⟩
  rintro (_|j) hj
  · rfl
  simp only [step]
  rw [eval_eq G (v := stepY F G b x r) (fun i hi => hy i (by omega))]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [eval_eq F (v := r.2) (fun k hk => h.2 k (by omega))]

structure Solves (x : Input n p) (K : ℕ) (q : Path n p) : Prop where
  init : q.2 0 = x.2
  y : ∀ j < K, q.1 j = stepY F G b x q j
  u : ∀ j < K, q.2 (j+1) = x.1ᵀ *ᵥ evalR G q.1 j - ∑ i ∈ range (j+1), c j i • evalR F q.2 i

lemma run_solves (x : Input n p) : Solves F G b c x K (run F G b c x K) := by
  have h : agrees K (run F G b c x K) (step F G b c x (run F G b c x K)) := by
    induction K with
    | zero =>
      refine ⟨by intros; omega, fun i hi => ?_⟩
      rw [Nat.eq_zero_of_le_zero hi]; rfl
    | succ K ih => exact step_agrees F G b c x ih
  refine ⟨h.2 0 (Nat.zero_le _), h.1, fun j hj => ?_⟩
  rw [h.2 (j+1) hj]
  simp only [step]
  rw [eval_eq G (u := stepY F G b x (run F G b c x K)) (j := j) (v := (run F G b c x K).1) (fun i hi => (h.1 i (by omega)).symm)]

lemma run_unique {x : Input n p} {q : Path n p} (h : Solves F G b c x K q) :
    agrees K (run F G b c x K) q := by
  suffices hh : ∀ m ≤ K, agrees m (run F G b c x m) q from hh _ le_rfl
  intro m hm
  induction m with
  | zero =>
    refine ⟨by intros; omega, fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]; exact h.init.symm
  | succ m ih =>
    have e := step_agrees F G b c x (ih (by omega))
    refine ⟨fun i hi => (e.1 i hi).trans (h.y i (by omega)).symm, fun i hi => (e.2 i hi).trans ?_⟩
    cases i with
    | zero => exact h.init.symm
    | succ j =>
      rw [h.u j (by omega)]
      simp only [step]
      rw [eval_eq G (v := q.1) (fun i hi => (h.y i (by omega)).symm)]

end GaussianComparison.AMP
