import GaussianComparison.AMP.Iteration
import GaussianComparison.AMP.Coupling

/-! Translate between the paper's natural time indices and the two finite matrices. -/
open Matrix Finset MeasureTheory
noncomputable section
namespace GaussianComparison.AMP
variable {n p K d : ℕ} {F G : Rule} {b c : ℕ → ℕ → ℝ} {x : Input n p} {q : Path n p}

def takeV (d : ℕ) (u : ℕ → Vec p) (j : Fin d) : Vec p := u j

private lemma msg_take (s : ℝ) (u : ℕ → Vec p) (j : Fin K) (hj : j.val < d) :
    msgs s F (takeV d u) j = s • evalR F u j.val := by
  funext r
  have e : Cascade.rs j (fun i => takeV d u i r) = fun i => u i.val r := by
    funext i; simp [Cascade.rs, takeV, show i.val < d by omega]
  simp [msgs,evalR,e]

lemma Solves.normY (h : Solves F G b c x K q) (j : Fin K) (s : ℝ) :
    s • takeV K q.1 j = x.1 *ᵥ msgs s F (takeV (K+1) q.2) j - act (lag K b) (msgs s G (takeV K q.1)) j := by
  rw [takeV,h.y j j.isLt,stepY,smul_sub,msg_take s _ _ (by omega),mulVec_smul]
  congr 1
  simp only [act,lag,of_apply,ite_smul,zero_smul,← sum_filter,Finset.smul_sum]
  symm
  refine sum_bij (fun i _ => i.val+1) ?_ ?_ ?_ ?_
  · intro i hi; simp at hi; exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ k _ e; exact Fin.ext (Nat.succ.inj e)
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact ⟨⟨i-1, by omega⟩,mem_filter.mpr ⟨mem_univ _,show i-1 < j.val by omega⟩,by simp; omega⟩
  intro i _
  rw [msg_take _ _ _ i.isLt,Nat.add_sub_cancel,smul_comm]

lemma Solves.normU (h : Solves F G b c x K q) (j : Fin K) (s : ℝ) :
    s • takeV (K+1) q.2 j.succ = x.1ᵀ *ᵥ msgs s G (takeV K q.1) j - act (coeff K c) (msgs s F (takeV (K+1) q.2)) j := by
  rw [takeV,Fin.val_succ,h.u j j.isLt,smul_sub,msg_take s _ _ j.isLt,mulVec_smul]
  congr 1
  simp only [act,coeff,of_apply,ite_smul,zero_smul,← sum_filter,Finset.smul_sum]
  symm
  refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi; simp at hi; exact mem_range.mpr (by omega)
  · intro i _ k _ e; exact Fin.ext e
  · intro i hi
    have := mem_range.mp hi
    exact ⟨⟨i, by omega⟩,mem_filter.mpr ⟨mem_univ _,show i ≤ j.val by omega⟩,rfl⟩
  intro i _
  rw [msg_take _ _ _ (by omega),smul_comm]

def ideal (L : Vec d →L[ℝ] Vec d) (z : Fin p → Vec d) (i : Fin d) : Vec p :=
  fun r => L (z r) i

lemma msg_ideal (s : ℝ) (F : Rule) (L : Vec d →L[ℝ] Vec d) (z : Fin p → Vec d) :
    msgs (K := K) s F (ideal L z) = mv s F L z := by
  funext j r
  simp [msgs,ideal,mv,message,prefix_eq]

lemma act_ideal {C : Sq K} (T : Factor C) (s : ℝ) (h : Fin K → Vec n) (j : Fin K) :
    act T.L (s • h) j = s • ideal (histY T) (zY h) j := by
  funext r
  change (∑ i, T.L j i • (s • h) i) r = s * (T.L j ⬝ᵥ zY h r)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct,zY,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma act_initial {C : Sq K} (T : Factor C) (s : ℝ) (t : Vec p) (g : Fin K → Vec p) (j : Fin K) :
    act T.L (s • g) j = s • ideal (histU T) (zU t g) j.succ := by
  rw [act_ideal]
  funext r
  simp [ideal,histU_succ,zU,join]; exact Or.inl rfl

lemma same_rows {Ω A E : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure A} {ν : Measure (Input n p)}
    {X : Ω → Input n p} {Z : A → Input n p} (hx : MeasurePreserving X P ν) (hz : MeasurePreserving Z μ ν)
    {f : Ω → E} {g : Input n p → E} (hg : Measurable g) (hf : ∀ w, f w = g (X w)) :
    Measurable f ∧ Measurable (fun w => g (Z w)) ∧ P.map f = μ.map (fun w => g (Z w)) := by
  have e : f = g ∘ X := funext hf
  rw [e]
  refine ⟨hg.comp hx.measurable,hg.comp hz.measurable,?_⟩
  change _ = μ.map (g ∘ Z)
  rw [← Measure.map_map hg hx.measurable,← Measure.map_map hg hz.measurable,hx.map_eq,hz.map_eq]

end GaussianComparison.AMP
