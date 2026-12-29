import GaussianComparison.Attention.ShortcutSimplexFrame
import GaussianComparison.Attention.ShortcutAnalyticNull

/-! Paper VII. Transverse eigenvalue of the actual padded update at every planar point. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v w : E} {m p : ℕ} {Q : Fin m → E} {B D δ d n : ℝ}

theorem anti_line (v x g y w : E) (d : ℝ) (hx : ⟪v,x⟫_ℝ^2 = simplexA^2) :
    HasDerivAt (fun r : ℝ => (gaussianExample v d (antiTokens x)).grad g (y+r • w))
      ((-2*(4*‖x‖^2/d)*forceSlope simplexT ⟪x+g,y⟫_ℝ) •
        (⟪x+g,w⟫_ℝ • (x+g))) 0 := by
  simp only [anti_grad _ _ _ _ _ hx,inner_add_right,real_inner_smul_right]
  have hf := (((hasDerivAt_id' (0:ℝ)).mul_const ⟪x+g,w⟫_ℝ).const_add ⟪x+g,y⟫_ℝ)
  have he := (((force_deriv simplexT _).comp 0 hf).const_mul (-2*(4*‖x‖^2/d))).smul_const (x+g)
  simpa only [Function.comp_def,zero_mul,add_zero,one_mul,smul_smul,mul_assoc] using he

theorem SimplexFrame.transverse (h : SimplexFrame u v Q) (hu : ⟪u,w⟫_ℝ = 0)
    (hv : ⟪v,w⟫_ℝ = 0) (a B g : ℝ) :
    (∑ j, ⟪simplexToken v (Q j) a B+g • u,w⟫_ℝ • (simplexToken v (Q j) a B+g • u)) =
      (B^2*((m:ℝ)/(m-1:ℝ))) • w := by
  have he : ∑ j, ⟪Q j,w⟫_ℝ = 0 := by rw [← sum_inner,h.centred,inner_zero_left]
  simp only [simplexToken,inner_add_left,real_inner_smul_left,hv,hu,mul_zero,add_zero,
    zero_add,mul_smul,smul_add,Finset.sum_add_distrib,← Finset.smul_sum]
  simp only [← Finset.sum_smul,he,zero_smul,smul_comm _ B (Q _)]
  rw [← Finset.smul_sum,h.tight w hu hv]
  module

theorem SimplexFrame.side_line (h : SimplexFrame u v Q) (ha : Axes u v)
    (hu : ⟪u,w⟫_ℝ = 0) (hv : ⟪v,w⟫_ℝ = 0) (a g : ℝ) (z : Plane)
    (hs : a^2 = simplexA^2) (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (hw : B^2 = n*d/(32*m)*(1+δ)-simplexA^2) :
    HasDerivAt (fun r : ℝ => (-2*n⁻¹) • ∑ j, (sideDesign v Q a B d j).grad (g • u)
      (embedPair u v z+r • w))
      (((1+δ)/2*forceSlope simplexT (g*z.1+a*z.2)*(B^2/(m-1:ℝ))) • w) 0 := by
  let t := -2*(4*(a^2+B^2)/d)*forceSlope simplexT (g*z.1+a*z.2)
  let x := fun j => simplexToken v (Q j) a B + g • u
  have hf (j : Fin m) : HasDerivAt (fun r : ℝ => (sideDesign v Q a B d j).grad (g • u)
      (embedPair u v z+r • w)) (t • (⟪x j,w⟫_ℝ • x j)) 0 := by
    obtain ⟨hp,hq,hr⟩ := h.token ha j a B g z
    have hi := anti_line v (simplexToken v (Q j) a B) (g • u) (embedPair u v z) w d
      (by rw [hp,hs])
    rw [hq,hr] at hi
    exact hi
  have ht := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hf j)).const_smul (-2*n⁻¹)
  dsimp only [x] at ht
  rw [← Finset.smul_sum,h.transverse hu hv,smul_smul,smul_smul] at ht
  have he : -2*n⁻¹*t*(B^2*((m:ℝ)/(m-1:ℝ))) =
      (1+δ)/2*forceSlope simplexT (g*z.1+a*z.2)*(B^2/(m-1:ℝ)) := by
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    unfold t
    rw [show a^2+B^2 = n*d/(32*m)*(1+δ) by rw [hw,hs]; ring]
    field_simp
    ring
  rw [he] at ht
  exact ht


def transverseSlope (m : ℕ) (ρ δ g B D : ℝ) (z : Plane) :=
  ρ + (1+δ)/2*forceSlope simplexT (g*z.1+simplexA*z.2)*(B^2/(m-1:ℝ))
    + (1-δ)/2*forceSlope simplexT (g*z.1-simplexA*z.2)*(D^2/(m-1:ℝ))

theorem SimplexFrame.normal_deriv (h : SimplexFrame u v Q) (ha : Axes u v)
    (hw : GramWeights m p B D d δ) (l g : ℝ) (z : Plane)
    (hu : ⟪u,w⟫_ℝ = 0) (hv : ⟪v,w⟫_ℝ = 0) :
    fderiv ℝ (update (simplexDesign p v Q B D d) l (g • u)) (embedPair u v z) w =
      transverseSlope m (1-2*l) δ g B D z • w := by
  have hn : 0 < (Fintype.card (PairSlots m p):ℝ) := by
    have := hw.count
    simp only [PairSlots,Fintype.card_sum,Fintype.card_fin]
    positivity
  have h₁ := h.side_line ha hu hv simplexA g z rfl hw.dimension hw.count hn hw.plus
  have h₂ := h.side_line (B := D) (δ := -δ) ha hu hv (-simplexA) g z (neg_sq _)
    hw.dimension hw.count hn (by rw [← sub_eq_add_neg]; exact hw.minus)
  have hx : HasDerivAt (fun r : ℝ => embedPair u v z+r • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (embedPair u v z)
  have hf := (analytic_gate (simplexDesign p v Q B D d) l (g • u)).differentiable
    (by simp)
  have ht := (hf _).hasFDerivAt.comp_hasDerivAt 0 hx
  simp only [zero_smul,add_zero] at ht
  apply ht.unique
  have combine (w y z : E) (s : ℝ) : w - (2:ℝ) • (l • w + s • (y+z)) =
      (1-2*l) • w + (-2*s) • y + (-2*s) • z := by module
  simp only [Function.comp_def,update,empGrad,simplexDesign,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,padding_grad,Finset.sum_const_zero,add_zero,combine,
    transverseSlope,add_smul]
  simp only [neg_mul simplexA,← sub_eq_add_neg] at h₂
  exact ((hx.const_smul (1-2*l)).add h₁).add h₂

end
end GaussianComparison.Attention.Shortcut
