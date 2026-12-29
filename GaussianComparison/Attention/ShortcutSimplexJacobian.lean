import GaussianComparison.Attention.ShortcutSimplexMap
import GaussianComparison.Attention.ShortcutAnalyticNull
import GaussianComparison.Attention.ShortcutContraction

/-! Paper VII. The signal block of the derivative in simplex samples. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section

def slopeMean (δ g : ℝ) (z : Plane) :=
  (1+δ)/2*forceSlope simplexT (g*z.1+simplexA*z.2) +
  (1-δ)/2*forceSlope simplexT (g*z.1-simplexA*z.2)

def slopeMix (δ g : ℝ) (z : Plane) :=
  g*simplexA*((1+δ)/2*forceSlope simplexT (g*z.1+simplexA*z.2) -
    (1-δ)/2*forceSlope simplexT (g*z.1-simplexA*z.2))

def signalBlock (ρ δ g : ℝ) (z w : Plane) : Plane :=
  ((ρ+g^2*slopeMean δ g z)*w.1+slopeMix δ g z*w.2,
    slopeMix δ g z*w.1+(ρ+simplexA^2*slopeMean δ g z)*w.2)

theorem force_line (x y : ℝ) :
    HasDerivAt (fun t : ℝ => pairedForce simplexT (x+t*y)) (forceSlope simplexT x*y) 0 := by
  have hf := (force_deriv simplexT _).comp 0
    (((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x)
  simpa only [Function.comp_def,zero_mul,add_zero,one_mul] using hf

theorem signed_line (ρ δ g : ℝ) (z w : Plane) :
    HasDerivAt (fun r : ℝ => signedPlane ρ δ g (z+r • w)) (signalBlock ρ δ g z w) 0 := by
  have hp := (force_line (g*z.1+simplexA*z.2) (g*w.1+simplexA*w.2)).const_mul ((1+δ)/2)
  have hn := (force_line (g*z.1-simplexA*z.2) (g*w.1-simplexA*w.2)).const_mul ((1-δ)/2)
  have hl (x y : ℝ) := (((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x).const_mul ρ
  have hf := ((hl z.1 w.1).add ((hp.add hn).const_mul g)).prodMk
    ((hl z.2 w.2).add ((hp.sub hn).const_mul simplexA))
  convert hf using 1
  · funext r
    ext <;> simp only [signedPlane,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;> ring_nf
  · ext <;> simp only [signalBlock,slopeMean,slopeMix] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {m p : ℕ} {Q : Fin m → E} {B D δ d : ℝ}

theorem CentredFrame.signal_deriv (h : CentredFrame u v Q) (ha : Axes u v)
    (hw : GramWeights m p B D d δ) (l g : ℝ) (z w : Plane) :
    fderiv ℝ (update (simplexDesign p v Q B D d) l (g • u)) (embedPair u v z)
      (embedPair u v w) = embedPair u v (signalBlock (1-2*l) δ g z w) := by
  have lift {f : ℝ → Plane} {x : Plane} (hf : HasDerivAt f x 0) :
      HasDerivAt (fun r => embedPair u v (f r)) (embedPair u v x) 0 :=
    by
      have h₁ : HasDerivAt (fun r => (f r).1) x.1 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
      have h₂ : HasDerivAt (fun r => (f r).2) x.2 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
      exact (h₁.smul_const u).add (h₂.smul_const v)
  have hx : HasDerivAt (fun r : ℝ => z+r • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  have hf := (analytic_gate (simplexDesign p v Q B D d) l (g • u)).differentiable (by simp)
  have ht := (hf _).hasFDerivAt.comp_hasDerivAt 0 (lift hx)
  simp only [Function.comp_def,zero_smul,add_zero,h.update_plane ha hw] at ht
  exact ht.unique (lift (signed_line _ _ _ _ _))


theorem signed_smooth (ρ g : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ × Plane => signedPlane ρ t.1 g t.2) := by
  unfold signedPlane pairedForce logisticFactor
  simp only [Real.sigmoid_def]
  fun_prop (disch := intros; positivity)

set_option maxHeartbeats 600000 in
theorem signal_derivative (ρ δ g : ℝ) (z w : Plane) :
    fderiv ℝ (signedPlane ρ δ g) z w = signalBlock ρ δ g z w := by
  have hx : HasDerivAt (fun r : ℝ => z+r • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  have hs : ContDiff ℝ ⊤ (signedPlane ρ δ g) :=
    (signed_smooth ρ g).comp (f := fun x : Plane => (δ,x)) (by fun_prop)
  have ht := ((hs.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 hx
  simp only [zero_smul,add_zero] at ht
  exact ht.unique (signed_line _ _ _ _ _)

theorem signal_bound {ρ δ g q : ℝ} {z : Plane}
    (ha : |ρ+g^2*slopeMean δ g z| ≤ q)
    (hc : |ρ+simplexA^2*slopeMean δ g z| ≤ q) :
    ‖fderiv ℝ (signedPlane ρ δ g) z‖ ≤ q + |slopeMix δ g z| := by
  have hq := (abs_nonneg _).trans ha
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [signal_derivative,signalBlock,Prod.norm_def,max_le_iff]
  have h₁ : |w.1| ≤ ‖w‖ := norm_fst_le w
  have h₂ : |w.2| ≤ ‖w‖ := norm_snd_le w
  simp only [Real.norm_eq_abs,add_mul q]
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul ha h₁ (abs_nonneg _) hq)
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_comm]
    exact add_le_add (mul_le_mul hc h₂ (abs_nonneg _) hq)
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))


theorem mixed_bound {J : E →L[ℝ] E} (h : Axes u v) {A C b q : ℝ}
    (hu : J u = A • u + b • v) (hv : J v = b • u + C • v)
    (hr : ∀ w, ⟪u,w⟫_ℝ = 0 → ⟪v,w⟫_ℝ = 0 →
      ∃ t : ℝ, J w = t • w ∧ |t| ≤ q)
    (ha : |A| ≤ q) (hc : |C| ≤ q) :
    ‖J‖ ≤ q + 2*|b| := by
  let R := b • symOp u v
  have hvo : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,h.orth]
  have h₁ : (J-R) u = A • u := by simp [R,sym_apply,h.unitU,hvo,hu]
  have h₂ : (J-R) v = C • v := by simp [R,sym_apply,h.unitV,h.orth,hv]
  have hq := (abs_nonneg A).trans ha
  have hd : ‖J-R‖ ≤ q := by
    apply ContinuousLinearMap.opNorm_le_bound _ hq
    refine diagonal_bound h h₁ h₂ ?_ ha hc
    intro w hw hw'
    simpa [R,sym_apply,hw,hw'] using hr w hw hw'
  have he : ‖R‖ ≤ 2*|b| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    simp only [R,smul_apply,norm_smul,Real.norm_eq_abs,sym_apply]
    rw [mul_comm (2:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,h.unitU,h.unitV,mul_one,Real.norm_eq_abs]
    simpa [h.unitU,h.unitV,two_mul] using
      add_le_add (abs_real_inner_le_norm u w) (abs_real_inner_le_norm v w)
  exact (norm_le_norm_sub_add J R).trans (add_le_add hd he)

end
end GaussianComparison.Attention.Shortcut
