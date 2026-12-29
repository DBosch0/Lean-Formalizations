import GaussianComparison.Attention.ShortcutSimplexStability
import GaussianComparison.Attention.ShortcutContinuation

/-! Paper VII. Both signed branches persist, including uniform axial basin segments. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section

variable {ρ η g r x : ℝ} {φ : ℝ → Plane} {z : ℝ → Plane}

def signedFamily (ρ g δ : ℝ) := signedPlane ρ δ g

theorem signed_continuous (ρ g : ℝ) : Continuous (Function.uncurry (signedFamily ρ g)) :=
  (signed_smooth ρ g).continuous

structure SignedAxis (ρ η r g : ℝ) (φ : ℝ → Plane) : Prop where
  root : ActiveRoot ρ η r
  gate : g^2 ≤ 1
  cont : Continuous φ
  step : Function.Semiconj φ (activeMap ρ η) (signedPlane ρ 0 g)
  plus : (g*(φ r).1+simplexA*(φ r).2)^2 = r^2
  minus : (g*(φ r).1-simplexA*(φ r).2)^2 = r^2

theorem positional_axis (h : ActiveRoot ρ 1 r) :
    SignedAxis ρ 1 r 1 (fun t => (t,0)) := by
  refine ⟨h,by norm_num,by fun_prop,fun t => (signed_axis ρ t).1.symm,by simp,by simp⟩

theorem semantic_axis (h : ActiveRoot ρ (simplexA^2) r) (hg : g^2 ≤ 1) :
    SignedAxis ρ (simplexA^2) r g (fun t => (0,t/simplexA)) := by
  have hp : simplexA ≠ 0 := by norm_num [simplexA]
  refine ⟨h,hg,by fun_prop,?_,by simp [mul_div_cancel₀ _ hp],by simp [mul_div_cancel₀ _ hp]⟩
  intro t
  simp only [signedPlane,activeMap,mul_zero,zero_add,zero_sub,mul_div_cancel₀ _ hp,force_odd]
  unfold simplexA
  ext <;> ring

theorem SignedAxis.fixed (h : SignedAxis ρ η r g φ) : signedPlane ρ 0 g (φ r) = φ r := by
  rw [← h.step r,h.root.at_root]

theorem SignedAxis.capture (h : SignedAxis ρ η r g φ) (hx : x ∈ Ioc 0 r) :
    reaches (signedPlane ρ 0 g) (φ x) (φ r) := by
  have ht := h.cont.continuousAt.tendsto.comp (h.root.converges hx)
  simpa only [reaches,Function.comp_def,fun n => h.step.iterate_right n x] using ht

theorem SignedAxis.branch (h : SignedAxis ρ η r g φ) :
    ∃ z, Continues (signedFamily ρ g) 0 (φ r) ((1+ρ)/2) z := by
  apply continue_at (signed_continuous ρ g) h.fixed
    (by linarith [h.root.decay]) (by linarith [h.root.strict])
  filter_upwards [h.root.near_stable h.gate h.plus h.minus] with t ht
  have hs : ContDiff ℝ ⊤ (signedPlane ρ t.1 g) :=
    (signed_smooth ρ g).comp (f := fun x : Plane => (t.1,x)) (by fun_prop)
  exact ⟨hs.differentiable (by simp) _,ht.plane.le⟩

theorem SignedAxis.segment (h : SignedAxis ρ η r g φ)
    (hz : Continues (signedFamily ρ g) 0 (φ r) ((1+ρ)/2) z) {b : ℝ} (hb : 0 < b) :
    ∃ e > 0, ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ Icc b r, ∀ w, dist w (φ x) < e →
      reaches (signedPlane ρ δ g) w (z δ) := by
  have hi : ∀ y ∈ φ '' Icc b r, reaches (signedFamily ρ g 0) y (φ r) := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.capture ⟨hb.trans_le hx.1,hx.2⟩
  obtain ⟨e,he,ht⟩ := hz.compact_basin (signed_continuous ρ g)
    (isCompact_Icc.image h.cont) hi
  refine ⟨e,he,?_⟩
  filter_upwards [ht] with δ hd x hx
  exact hd (φ x) ⟨x,hx,rfl⟩


theorem signed_affine (ρ g δ : ℝ) (x : Plane) :
    signedFamily ρ g δ x - signedFamily ρ g 0 x =
      δ • (signedFamily ρ g 1 x - signedFamily ρ g 0 x) := by
  ext <;> simp only [signedFamily,signedPlane,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] <;> ring

theorem SignedAxis.displacement (h : SignedAxis ρ η r g φ)
    (hz : Continues (signedFamily ρ g) 0 (φ r) ((1+ρ)/2) z) :
    ∃ C > 0, ∀ᶠ δ in 𝓝 (0:ℝ), dist (z δ) (φ r) ≤ C*|δ| := by
  let L := 1-(1+ρ)/2
  have hp : 0 < L := by unfold L; linarith [h.root.strict]
  refine ⟨(dist (signedFamily ρ g 1 (φ r)) (φ r)+1)/L,by positivity,?_⟩
  filter_upwards [hz.drift] with δ hd
  have he := signed_affine ρ g δ (φ r)
  rw [show signedFamily ρ g 0 (φ r) = φ r from h.fixed] at he
  rw [dist_eq_norm (signedFamily _ _ _ _),he,norm_smul,Real.norm_eq_abs,← dist_eq_norm] at hd
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ L]
  exact hd.trans (by nlinarith [abs_nonneg δ])

theorem SignedAxis.stable (h : SignedAxis ρ η r g φ)
    (hz : Continues (signedFamily ρ g) 0 (φ r) ((1+ρ)/2) z) :
    ∀ᶠ δ in 𝓝 (0:ℝ), StablePair ρ δ g (z δ) ∧ signedPlane ρ δ g (z δ) = z δ := by
  have ht := (tendsto_id.prodMk_nhds hz.limit).eventually
    (h.root.near_stable h.gate h.plus h.minus)
  exact ht.and hz.fixed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {m p : ℕ} {Q : Fin m → E} {B D δ d l : ℝ}

theorem StablePair.attracts_update {w : Plane} (h : StablePair (1-2*l) δ g w)
    (hl : 0 < l) (he : signedPlane (1-2*l) δ g w = w)
    (hf : SimplexFrame u v Q) (ha : Axes u v) (hw : GramWeights m p B D d δ)
    (hm : (m:ℝ) = d-1) (hd : 18 ≤ d)
    (hn : (Fintype.card (PairSlots m p):ℝ) ≤ 4*d) :
    let F := update (simplexDesign p v Q B D d) l (g • u)
    F (embedPair u v w) = embedPair u v w ∧ attracts F (embedPair u v w) ∧
      ‖fderiv ℝ F (embedPair u v w)‖ < 1 := by
  have ht := hf.update_plane ha hw l g w
  rw [he] at ht
  have hb := h.ambient hf ha hw hm hd hn
  have hq : (1+(1-2*l))/2 < 1 := by linarith
  refine ⟨ht,?_,hb.trans hq⟩
  have hx := (analytic_gate (simplexDesign p v Q B D d) l (g • u)).differentiable (by simp)
  exact attracts_of_deriv ht (hx _).hasFDerivAt (norm_nonneg _) (hb.trans hq)
    (fun x => ContinuousLinearMap.le_opNorm _ x)

theorem CentredFrame.lift_reaches {x y : Plane} (hf : CentredFrame u v Q)
    (ha : Axes u v) (hw : GramWeights m p B D d δ)
    (hr : reaches (signedPlane (1-2*l) δ g) x y) :
    reaches (update (simplexDesign p v Q B D d) l (g • u)) (embedPair u v x)
      (embedPair u v y) := by
  have hc : Continuous (embedPair u v) := by unfold embedPair; fun_prop
  simp only [reaches,hf.iter_plane ha hw]
  exact hc.continuousAt.tendsto.comp hr

end
end GaussianComparison.Attention.Shortcut
