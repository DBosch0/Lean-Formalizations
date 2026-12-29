import GaussianComparison.Attention.ShortcutSimplexDerivative
import GaussianComparison.Attention.ShortcutSimplexJacobian

/-! Paper VII. Dimension-independent derivative tests around both axial roots. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section

variable {m p : ℕ} {B D δ d ρ η g r : ℝ} {z : Plane}

theorem GramWeights.small (hw : GramWeights m p B D d δ)
    (hm : (m:ℝ) = d-1) (hd : 18 ≤ d)
    (hn : (Fintype.card (PairSlots m p):ℝ) ≤ 4*d) (hδ : |δ| ≤ 1/2) :
    B^2/(m-1:ℝ) ∈ Icc (0:ℝ) 1 ∧ D^2/(m-1:ℝ) ∈ Icc (0:ℝ) 1 := by
  have ht : 0 < (m:ℝ)-1 := by linarith
  have hp := hw.dimension
  have hc : (Fintype.card (PairSlots m p):ℝ)*d/(32*m)*2 ≤ (m:ℝ)-1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < (32:ℝ)*m),hm]
    nlinarith
  have he (x y : ℝ) (hy : y ≤ 2)
      (hx : x^2 = (Fintype.card (PairSlots m p):ℝ)*d/(32*m)*y-simplexA^2) :
      x^2/(m-1:ℝ) ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ ht,one_mul,hx]
    exact (sub_le_self _ (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hy (by positivity)).trans hc)
  obtain ⟨hl,hu⟩ := abs_le.mp hδ
  exact ⟨he B (1+δ) (by linarith) hw.plus,he D (1-δ) (by linarith) hw.minus⟩

structure StablePair (ρ δ g : ℝ) (z : Plane) : Prop where
  decay : 0.99 ≤ ρ
  gate : g^2 ≤ 1
  balance : |δ| ≤ 1/2
  pos : forceSlope simplexT (g*z.1+simplexA*z.2) ∈ Icc (-0.5:ℝ) 0
  neg : forceSlope simplexT (g*z.1-simplexA*z.2) ∈ Icc (-0.5:ℝ) 0
  mix : ρ+2*|slopeMix δ g z| < (1+ρ)/2

theorem StablePair.average (h : StablePair ρ δ g z) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |ρ+(1+δ)/2*forceSlope simplexT (g*z.1+simplexA*z.2)*x+
      (1-δ)/2*forceSlope simplexT (g*z.1-simplexA*z.2)*y| ≤ ρ := by
  have bound {a b c : ℝ} (ha : 0 ≤ a) (hb : b ∈ Icc (-0.5:ℝ) 0)
      (hc : c ∈ Icc (0:ℝ) 1) : a*b*c ∈ Icc (-0.5*a) 0 := by
    rw [mul_assoc]
    have ht := mul_nonpos_of_nonpos_of_nonneg hb.2 hc.1
    have hl : -0.5 ≤ b*c := by nlinarith [hb.1,hb.2,hc.2]
    rw [mul_comm (-0.5) a]
    exact ⟨mul_le_mul_of_nonneg_left hl ha,mul_nonpos_of_nonneg_of_nonpos ha ht⟩
  obtain ⟨hl,hu⟩ := abs_le.mp h.balance
  obtain ⟨ha,hb⟩ := bound (by linarith : 0 ≤ (1+δ)/2) h.pos hx
  obtain ⟨hc,hd⟩ := bound (by linarith : 0 ≤ (1-δ)/2) h.neg hy
  rw [abs_le]
  constructor <;> linarith [h.decay]

theorem StablePair.single (h : StablePair ρ δ g z) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : |ρ+x*slopeMean δ g z| ≤ ρ := by
  unfold slopeMean
  convert h.average hx hx using 2
  ring

theorem StablePair.plane (h : StablePair ρ δ g z) :
    ‖fderiv ℝ (signedPlane ρ δ g) z‖ < (1+ρ)/2 := by
  refine lt_of_le_of_lt (signal_bound (h.single ⟨sq_nonneg _,h.gate⟩)
    (h.single (by norm_num [simplexA]))) ?_
  linarith [h.mix,abs_nonneg (slopeMix δ g z)]


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {Q : Fin m → E}

theorem StablePair.ambient {l : ℝ} (h : StablePair (1-2*l) δ g z)
    (hf : SimplexFrame u v Q) (ha : Axes u v) (hw : GramWeights m p B D d δ)
    (hm : (m:ℝ) = d-1) (hd : 18 ≤ d)
    (hn : (Fintype.card (PairSlots m p):ℝ) ≤ 4*d) :
    ‖fderiv ℝ (update (simplexDesign p v Q B D d) l (g • u)) (embedPair u v z)‖ <
      (1+(1-2*l))/2 := by
  have hu := hf.signal_deriv ha hw l g z (1,0)
  have hv := hf.signal_deriv ha hw l g z (0,1)
  simp only [embedPair,signalBlock,one_smul,zero_smul,zero_add,add_zero,mul_one,mul_zero] at hu hv
  refine lt_of_le_of_lt (mixed_bound ha hu hv ?_ (h.single ⟨sq_nonneg _,h.gate⟩)
    (h.single (by norm_num [simplexA]))) h.mix
  intro w hw₁ hw₂
  obtain ⟨hx,hy⟩ := hw.small hm hd hn h.balance
  exact ⟨_,hf.normal_deriv ha hw l g z hw₁ hw₂,h.average hx hy⟩

theorem force_slope_continuous (T : ℝ) : Continuous (forceSlope T) := by
  unfold forceSlope
  simp only [Real.sigmoid_def]
  fun_prop (disch := intros; positivity)

theorem ActiveRoot.near_stable (h : ActiveRoot ρ η r) (hg : g^2 ≤ 1)
    (hp : (g*z.1+simplexA*z.2)^2 = r^2) (hn : (g*z.1-simplexA*z.2)^2 = r^2) :
    ∀ᶠ t : ℝ × Plane in 𝓝 (0,z), StablePair ρ t.1 g t.2 := by
  have hi : forceSlope simplexT r ∈ Ioo (-0.5:ℝ) 0 :=
    ⟨by linarith [h.slope.1],h.slope.2⟩
  have h₁ : forceSlope simplexT (g*z.1+simplexA*z.2) = forceSlope simplexT r := by
    unfold forceSlope
    rw [hp]
  have h₂ : forceSlope simplexT (g*z.1-simplexA*z.2) = forceSlope simplexT r := by
    unfold forceSlope
    rw [hn]
  have he : slopeMix 0 g z = 0 := by simp [slopeMix,h₁,h₂]
  have hs := force_slope_continuous simplexT
  have hc : Continuous (fun t : ℝ × Plane => ρ+2*|slopeMix t.1 g t.2|) := by
    unfold slopeMix
    fun_prop
  have hm : ∀ᶠ t : ℝ × Plane in 𝓝 (0,z), ρ+2*|slopeMix t.1 g t.2| < (1+ρ)/2 :=
    hc.continuousAt.eventually_lt continuousAt_const (by
      change ρ+2*|slopeMix 0 g z| < (1+ρ)/2
      rw [he,abs_zero]
      linarith [h.strict])
  have hδ : ∀ᶠ t : ℝ × Plane in 𝓝 (0,z), |t.1| < 1/2 :=
    continuous_fst.abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have pos : Continuous (fun t : ℝ × Plane => forceSlope simplexT (g*t.2.1+simplexA*t.2.2)) :=
    hs.comp (by fun_prop)
  have neg : Continuous (fun t : ℝ × Plane => forceSlope simplexT (g*t.2.1-simplexA*t.2.2)) :=
    hs.comp (by fun_prop)
  filter_upwards [hm,hδ,pos.continuousAt.eventually (isOpen_Ioo.eventually_mem
    (h₁.symm ▸ hi : forceSlope simplexT (g*z.1+simplexA*z.2) ∈ Ioo (-0.5:ℝ) 0)),
    neg.continuousAt.eventually (isOpen_Ioo.eventually_mem
    (h₂.symm ▸ hi : forceSlope simplexT (g*z.1-simplexA*z.2) ∈ Ioo (-0.5:ℝ) 0))] with t ht hd hu hv
  exact ⟨h.decay,hg,hd.le,Ioo_subset_Icc_self hu,Ioo_subset_Icc_self hv,ht⟩

end
end GaussianComparison.Attention.Shortcut
