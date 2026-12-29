import GaussianComparison.Attention.ShortcutDelayNet
import GaussianComparison.Attention.ShortcutDelayFieldLip
import GaussianComparison.Attention.ShortcutShiftGram
namespace GaussianComparison.Attention.Shortcut
open Real Finset
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : TrainingPairs E n} {u v w : E} {R : ℝ}

def sumField (w : E) (p : E × E) := sumRead (readPair w p)
def diffField (u w : E) (p : E × E) := diffRead (readPair w p) ⟪u,w⟫_ℝ

def FieldBox (u w : E) (p : E × E) (B : ℝ) :=
  |sumField w p| ≤ B ∧ |diffField u w p| ≤ B

theorem read_energy (u w : E) (p : E × E) :
    sumField w p ^ 2+diffField u w p ^ 2 = pairFieldsSq (gaussianExample 0 1 p) u w := by
  simp only [sumField,diffField,sumRead,diffRead,readPair,field,innerSL_apply_apply,
    real_inner_smul_left,pairFieldsSq,gaussianExample,inner_add_left,inner_sub_left,div_pow,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [real_inner_comm w p.1,real_inner_comm w p.2]
  ring

theorem fields_sub (u w q : E) (p : E × E) :
    sumField (w-q) p = sumField w p-sumField q p ∧
    diffField u (w-q) p = diffField u w p-diffField u q p := by
  simp only [sumField,diffField,sumRead,diffRead,readPair,field,innerSL_apply_apply,
    real_inner_smul_left,inner_sub_left,inner_sub_right]
  constructor <;> ring

theorem FieldBound.exceptional (hf : FieldBound X 1.14) (hu : ‖u‖ ≤ 1)
    (hr : 0 < R) (hw : ‖w‖ ≤ R) :
    ∃ I : Finset (Fin n), (I.card:ℝ) ≤ 0.001*n ∧
      ∀ i ∉ I, FieldBox u w (X i) (100*R) := by
  classical
  let I := univ.filter fun i => ¬ FieldBox u w (X i) (100*R)
  refine ⟨I,?_,fun i hi => by simpa [I] using hi⟩
  have hi (i) (h : i ∈ I) : (100*R)^2 ≤ pairFieldsSq (sampleDesign 0 1 X i) u w := by
    have hh := (mem_filter.mp h).2
    change _ ≤ pairFieldsSq (gaussianExample 0 1 (X i)) u w
    rw [← read_energy]
    rcases not_and_or.mp hh with hx|hy
    · have he := pow_le_pow_left₀ (by positivity) (le_of_not_ge hx) 2
      rw [sq_abs] at he
      exact he.trans (le_add_of_nonneg_right (sq_nonneg _))
    · have he := pow_le_pow_left₀ (by positivity) (le_of_not_ge hy) 2
      rw [sq_abs] at he
      exact he.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hj := (sum_le_sum hi).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun i _ _ => by unfold pairFieldsSq; positivity)).trans (hf.shift_stack hu 0 1 w))
  rw [sum_const,nsmul_eq_mul] at hj
  apply le_of_mul_le_mul_right _ (by positivity : 0 < R^2)
  linarith only [hj,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    (Nat.cast_nonneg (α := ℝ) n)]


def Responds (v u w : E) (B h : ℝ) (p : E × E) :=
  FieldBox u w p B ∧ ¬flatScores (sumField w p) (diffField u w p) h (readPair v p)

theorem many_complement {Ω : Type*} {Y : Fin n → Ω} {S T : Set Ω} {I : Finset (Fin n)}
    {a b : ℝ} (hS : ¬ManyIn S a Y) (hi : (I.card:ℝ) ≤ b*n)
    (h : ∀ i ∉ I, Y i ∉ S → Y i ∈ T) : ManyIn T (1-a-b) Y := by
  classical
  let J := univ.filter fun i => Y i ∈ S
  have hj : (J.card:ℝ) < a*n := lt_of_not_ge fun he =>
    hS ⟨J,he,fun _ hx => (mem_filter.mp hx).2⟩
  refine ⟨(I ∪ J)ᶜ,?_,?_⟩
  · have hc : (((I ∪ J)ᶜ.card:ℝ)+(I ∪ J).card) = n := by
      exact_mod_cast (card_compl_add_card (I ∪ J)).trans (Fintype.card_fin _)
    have hu : ((I ∪ J).card:ℝ) ≤ (I.card:ℝ)+J.card := by exact_mod_cast card_union_le I J
    linarith
  · intro i hi
    simp only [mem_compl,mem_union,J,mem_filter,mem_univ,true_and,not_or] at hi
    exact h i hi.1 hi.2

theorem NearResponsive.many {σ M B Z : ℝ}
    (h : NearResponsive v (fun a => ⟪u,a⟫_ℝ) σ M B Z X)
    (hf : FieldBound X 1.14) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ R) (hs : SeparatedDir v w σ)
    (hr : 1 ≤ R) (hb : 200*R ≤ B) (hz : 1000*B^2 ≤ Z)
    (ht : ¬ManyIn {p | ¬teacherBox M (readPair v p)} 0.01 X) :
    ManyIn {p | Responds v u w B (exp (-Z)) p} 0.238 X := by
  classical
  obtain ⟨q,hq,hm⟩ := h w (hw.trans (by linarith)) hs
  obtain ⟨I,hI,hi⟩ := hf.exceptional hu (by linarith : 0 < R) hw
  obtain ⟨J,hJ,hj⟩ := hf.exceptional hu (exp_pos _) hq
  let K := univ.filter fun i => ¬teacherBox M (readPair v (X i))
  have hK : (K.card:ℝ) < 0.01*n := lt_of_not_ge fun he =>
    ht ⟨K,he,fun _ hx => (mem_filter.mp hx).2⟩
  have hc : ((I ∪ J ∪ K).card:ℝ) ≤ 0.012*n := by
    have h₁ : ((I ∪ J).card:ℝ) ≤ (I.card:ℝ)+J.card := by exact_mod_cast card_union_le I J
    have h₂ : ((I ∪ J ∪ K).card:ℝ) ≤ ((I ∪ J).card:ℝ)+K.card := by
      exact_mod_cast card_union_le (I ∪ J) K
    linarith
  rw [show (0.238:ℝ) = 1-0.75-0.012 by norm_num]
  apply many_complement hm hc
  intro i hei hf'
  simp only [mem_union,K,mem_filter,mem_univ,true_and,not_or,not_not] at hei
  obtain ⟨hx,hy⟩ := hi i hei.1.1
  have hh := hj i hei.1.2
  unfold FieldBox at hh
  rw [(fields_sub u w q _).1,(fields_sub u w q _).2] at hh
  have he : exp (-2*Z) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg B])
  have hw' : |sumField w (X i)| ≤ B := by linarith
  have hy' : |diffField u w (X i)| ≤ B := by linarith
  refine ⟨⟨hw',hy'⟩,fun he' => hf' ?_⟩
  have h₁ : |sumField q (X i)| ≤ B := by
    linarith [hh.1,abs_sub_abs_le_abs_sub (sumField q (X i)) (sumField w (X i)),
      abs_sub_comm (sumField q (X i)) (sumField w (X i))]
  have h₂ : |diffField u q (X i)| ≤ B := by
    linarith [hh.2,abs_sub_abs_le_abs_sub (diffField u q (X i)) (diffField u w (X i)),
      abs_sub_comm (diffField u q (X i)) (diffField u w (X i))]
  exact ⟨h₁,h₂,hei.2,flat_transfer hz (by linarith) hw' hy' h₁ h₂ hh.1 hh.2 he'⟩

end
end GaussianComparison.Attention.Shortcut
