import GaussianComparison.Attention.ShortcutLocalColumn

namespace GaussianComparison.Attention.Shortcut
open Real ContinuousLinearMap Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {X : TrainingPairs E n} {v g w : E} {d r : ℝ}

def smallColumn (B t : ℝ) := t ≤ 0.0000000001 ∧ columnCost B*√t ≤ 0.0001

theorem smallColumn_eventually (B : ℝ) : ∀ᶠ t in nhds (0:ℝ), smallColumn B t := by
  have h : Continuous (fun t => columnCost B*√t) := by fun_prop
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 0.0000000001),
    (h.tendsto 0).eventually (gt_mem_nhds
      (show columnCost B*√0 < 0.0001 by simp; norm_num))] with t ha hb
  exact ⟨ha.le,hb.le⟩


theorem changed_symm (v : E) (d r : ℝ) (X : TrainingPairs E n) (g w u : E) :
    (changedStep v d r X g w u).toLinearMap.IsSymmetric := by
  unfold changedStep
  rw [← (update_deriv _ _ _).fderiv]
  exact update_symmetric _ _ _

theorem changed_norm {u x y : E} {B l L : ℝ} (hn : 0 < n)
    (hr : 0.994 ≤ 1-2*r) (h : FieldBound X 1.14)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2)
    (hb : RobustBulk v d r X) (ha : ‖g‖ ≤ 1) (hw : smallColumn B ‖w‖)
    (hm : MarginInputs (linearStep (sampleDesign v d X) r 0)
      (linearStep (sampleDesign v d X) r u) v u)
    (hx : SeparatedMode (linearStep (sampleDesign v d X) r 0) v 1.05375 1.070 1.0525 0.05 l x)
    (hy : SeparatedMode (linearStep (sampleDesign v d X) r u) u 1.1519 1.165 1.070 0.92 L y)
    (fx : FieldMoments (sampleDesign v d X) x B)
    (fy : FieldMoments (sampleDesign v d X) y B)
    (fu : FieldMoments (sampleDesign v d X) u B) :
    ‖changedStep v d r X g w 0‖ ≤ l + 440*(columnCost B*√‖w‖) ∧
    ‖changedStep v d r X g w u‖ ≤ L + 440*(columnCost B*√‖w‖) := by
  have hz : ‖(0:E)‖ ≤ 1 := by simp
  have ex := changed_column r hn hz ha h hg fx w
  have ey := changed_column r hn hm.unit.le ha h hg fy w
  have eu := changed_column r hn hm.unit.le ha h hg fu w
  rw [hx.leading.eigen] at ex
  rw [hy.leading.eigen] at ey
  have hp := (norm_nonneg _).trans ex
  have hx' := near_mode_upper (changed_symm _ _ _ _ _ _ _) hm.off.unit hx.leading.unit
    hx.overlap.le (fun z hz => (changed_upper h hn hg hb ha hw.1 z hz).trans
      (mul_le_mul_of_nonneg_right (by linarith [hx.lower]) (sq_nonneg _))) ex
  have hl (z : E) := changed_lower (v := v) (g := g) (w := w) h hn hr hg z
  have he (z : E) (hz : ⟪u,z⟫_ℝ = 0) : ⟪changedStep v d r X g w u z,z⟫_ℝ =
      ⟪changedStep v d r X g w 0 z,z⟫_ℝ := gate_bulk_same _ _ hz
  have hy' := near_mode_upper (changed_symm _ _ _ _ _ _ _) hm.unit hy.leading.unit
    (by linarith [hy.overlap]) (fun z hz => (he z hz).le.trans ((hx' z).trans
      (mul_le_mul_of_nonneg_right (by linarith [hy.lower,hx.upper,hw.2]) (sq_nonneg _)))) ey
  have hu := shifted_positive (changed_symm _ _ _ _ _ _ _) hm.unit hm.diag.1 hm.cross
    (eu.trans (by linarith [hw.2])) (fun z hz => by rw [he z hz]; linarith [hl z,sq_nonneg ‖z‖])
  constructor
  · exact symmetric_form_norm (changed_symm _ _ _ _ _ _ _) (by linarith [hx.lower]) hx'
      fun z => (mul_le_mul_of_nonneg_right (by linarith [hx.lower]) (sq_nonneg _)).trans (hl z)
  · exact symmetric_form_norm (changed_symm _ _ _ _ _ _ _) (by linarith [hy.lower]) hy'
      fun z => (mul_le_mul_of_nonneg_right (by linarith [hy.lower]) (sq_nonneg _)).trans (hu z)


open Module Filter Topology

def UniformFields (X : Fin n → Example E) (a b w : E) (r C ε : ℝ) :=
  ∃ l L x y, SeparatedMode (linearStep X r 0) b 1.05375 1.070 1.0525 0.05 l x ∧
    SeparatedMode (linearStep X r a) a 1.1519 1.165 1.070 0.92 L y ∧ L+0.005 < l^3 ∧
    0.05 < ⟪b,x⟫_ℝ ∧ 0.92 < ⟪a,y⟫_ℝ ∧ |⟪a,x⟫_ℝ| < ε ∧ |⟪b,y⟫_ℝ| < ε ∧
    GateFields X a b w (linearStep X r 0) l x C ∧ GateFields X a b w (linearStep X r a) L y C ∧
    ∀ z, smallColumn (pathConstant C) ‖z‖ →
      ‖localStep X r 0 z‖ ≤ l + 440*(columnCost (pathConstant C)*√‖z‖) ∧
      ‖localStep X r a z‖ ≤ L + 440*(columnCost (pathConstant C)*√‖z‖)

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {C α : ℝ}

theorem gaussian_uniform_fields {ε : ℝ} {u v w : ∀ d, F d} (hε : 0 < ε)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d)) (hc : 2 ≤ C)
    (hw : ∀ᶠ d in atTop, ‖w d‖ ≤ C) :
    ∀ᶠ x in trainingFilter F N, UniformFields (sampleDesign (v x.1) x.1 x.2) (u x.1)
      (v x.1) (w x.1) (0.01/((N x.1:ℝ)/x.1)) C ε := by
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have hp : 0 < α := by linarith
  have hn := positive_sample_limit hp hN
  filter_upwards [gaussian_path_fields hε hd ha hu hN hv hc hw,gaussian_margins ha hu hd hv hN hε,
    gaussian_field_bound hd ha hN,training_gram hd hp hN (by norm_num : (0:ℝ) < 0.001) (by norm_num),
    hi.eventually (hn.eventually (eventually_gt_atTop 0)),
    hi.eventually (hN.eventually (lt_mem_nhds (by linarith : 3.8 < α)))] with p hf hm ht hg hn' hb
  obtain ⟨l,L,x,y,hx,hy,h₁,h₂,h₃,h₄,h₅,fx,fy⟩ := hf
  refine ⟨l,L,x,y,hx,hy,h₁,h₂,h₃,h₄,h₅,fx,fy,?_⟩
  intro z hz
  have hh : 0.01/((N p.1:ℝ)/p.1) ≤ 0.003 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hr : 0.994 ≤ 1-2*(0.01/((N p.1:ℝ)/p.1)) := by linarith
  have hf' : FieldMoments (sampleDesign (v p.1) p.1 p.2) (u p.1) (pathConstant C) := by
    simpa [flight] using fx.2.1 0
  have H := fun {g : F p.1} (ha : ‖g‖ ≤ 1) =>
    changed_norm hn' hr ht hg hm.1 ha hz hm.2.1 hx hy fx.1 fy.1 hf'
  exact ⟨(H (g := 0) (by simp)).1,(H hm.2.1.unit.le).2⟩

end
end GaussianComparison.Attention.Shortcut
