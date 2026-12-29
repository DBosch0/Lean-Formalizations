import GaussianComparison.Attention.ShortcutSimplexPair

/-! Paper VII. Exact restriction of the padded samples to the signal plane. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section

abbrev PairSlots (m p : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin p

def signedPlane (ρ δ g : ℝ) (z : Plane) : Plane :=
  let U := (1+δ)/2*pairedForce simplexT (g*z.1+simplexA*z.2)
  let V := (1-δ)/2*pairedForce simplexT (g*z.1-simplexA*z.2)
  (ρ*z.1+g*(U+V),ρ*z.2+simplexA*(U-V))

theorem signed_off (ρ δ : ℝ) (z : Plane) :
    signedPlane ρ δ 0 z = (ρ*z.1,ρ*z.2+simplexA*pairedForce simplexT (simplexA*z.2)) := by
  simp only [signedPlane,zero_mul,zero_add,zero_sub,force_odd,add_zero]
  congr 1
  ring

theorem signed_axis (ρ x : ℝ) :
    signedPlane ρ 0 1 (x,0) = (activeMap ρ 1 x,0) ∧
    signedPlane ρ 0 1 (0,x) = (0,activeMap ρ (simplexA^2) (simplexA*x)/simplexA) := by
  simp only [activeMap,signedPlane,mul_zero,one_mul,zero_add,zero_sub,force_odd,
    add_zero,sub_zero]
  unfold simplexA
  constructor <;> ext <;> ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {m p : ℕ} {Q : Fin m → E} {B D δ d n : ℝ}

def simplexDesign (p : ℕ) (v : E) (Q : Fin m → E) (B D d : ℝ) : PairSlots m p → Example E :=
  Sum.elim (Sum.elim (sideDesign v Q simplexA B d) (sideDesign v Q (-simplexA) D d))
    (fun _ => gaussianExample v d (0,0))

structure GramWeights (m p : ℕ) (B D d δ : ℝ) : Prop where
  count : 0 < m
  dimension : 0 < d
  plus : B^2 = (Fintype.card (PairSlots m p):ℝ)*d/(32*m)*(1+δ)-simplexA^2
  minus : D^2 = (Fintype.card (PairSlots m p):ℝ)*d/(32*m)*(1-δ)-simplexA^2

theorem CentredFrame.weighted_side (h : CentredFrame u v Q) (ha : Axes u v)
    (a g : ℝ) (z : Plane) (hs : a^2 = simplexA^2) (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (hw : B^2 = n*d/(32*m)*(1+δ)-simplexA^2) :
    (-(2:ℝ)*n⁻¹) • (∑ j, (sideDesign v Q a B d j).grad (g • u) (embedPair u v z)) =
      ((1+δ)/2*pairedForce simplexT (g*z.1+a*z.2)) • (g • u+a • v) := by
  rw [h.side ha a B d g z hs,smul_smul,hw,hs]
  congr 1
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp
  ring

theorem CentredFrame.update_plane (h : CentredFrame u v Q) (ha : Axes u v)
    (hw : GramWeights m p B D d δ) (l g : ℝ) (z : Plane) :
    update (simplexDesign p v Q B D d) l (g • u) (embedPair u v z) =
      embedPair u v (signedPlane (1-2*l) δ g z) := by
  have hn : 0 < (Fintype.card (PairSlots m p):ℝ) := by
    have := hw.count
    simp only [PairSlots,Fintype.card_sum,Fintype.card_fin]
    positivity
  have h₁ := h.weighted_side ha simplexA g z rfl hw.dimension hw.count hn hw.plus
  have h₂ := h.weighted_side (B := D) (δ := -δ) ha (-simplexA) g z (neg_sq _)
    hw.dimension hw.count hn (by rw [← sub_eq_add_neg]; exact hw.minus)
  simp only [update,empGrad,simplexDesign,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    padding_grad,Finset.sum_const_zero,add_zero]
  have combine (w y z : E) (s : ℝ) : w - (2:ℝ) • (l • w + s • (y+z)) =
      (1-2*l) • w + (-2*s) • y + (-2*s) • z := by module
  rw [combine,h₁,h₂]
  simp only [signedPlane,embedPair,neg_mul,sub_eq_add_neg]
  module


theorem CentredFrame.iter_plane (h : CentredFrame u v Q) (ha : Axes u v)
    (hw : GramWeights m p B D d δ) (l g : ℝ) (z : Plane) (k : ℕ) :
    (update (simplexDesign p v Q B D d) l (g • u))^[k] (embedPair u v z) =
      embedPair u v ((signedPlane (1-2*l) δ g)^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,h.update_plane ha hw,Function.iterate_succ_apply']

theorem off_iter (ρ δ : ℝ) (z : Plane) (k : ℕ) :
    (signedPlane ρ δ 0)^[k] z =
      (ρ^k*z.1, (activeMap ρ (simplexA^2))^[k] (simplexA*z.2)/simplexA) := by
  have hp : simplexA ≠ 0 := by norm_num [simplexA]
  induction k with
  | zero => simp [hp]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,signed_off,Function.iterate_succ_apply',activeMap,
      mul_div_cancel₀ _ hp,pow_succ']
    ext <;> simp only
    · ring
    · field_simp

theorem gram_weights_exist (p : ℕ) (hm : 0 < m) (hd : 18 ≤ d) (hδ : |δ| ≤ 1/2) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ GramWeights m p B D d δ := by
  let n := (Fintype.card (PairSlots m p):ℝ)
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn : 2*m ≤ n := by
    simp only [n,PairSlots,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) p]
  have ht : 18/16 ≤ n*d/(32*m) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hu (x : ℝ) (hx : 1/2 ≤ x) : 0 ≤ n*d/(32*m)*x-simplexA^2 := by
    unfold simplexA
    nlinarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp hδ
  exact ⟨_,_,sqrt_nonneg _,sqrt_nonneg _,hm,by linarith,
    sq_sqrt (hu (1+δ) (by linarith)),sq_sqrt (hu (1-δ) (by linarith))⟩

theorem GramWeights.cardinal (hw : GramWeights m p B D d δ) :
    (m:ℝ)*(4*(simplexA^2+B^2)/d+4*(simplexA^2+D^2)/d) /
      Fintype.card (PairSlots m p) = 1/4 := by
  have hm := hw.count
  have hd := hw.dimension
  have hn : 0 < (Fintype.card (PairSlots m p):ℝ) := by
    simp only [PairSlots,Fintype.card_sum,Fintype.card_fin]
    positivity
  rw [hw.plus,hw.minus]
  field_simp
  ring
end
end GaussianComparison.Attention.Shortcut
