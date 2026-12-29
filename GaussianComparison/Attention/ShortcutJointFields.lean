import GaussianComparison.Attention.ShortcutPowerFields

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def SeedFields (X : Fin n → Example E) (g : E) (r : ℝ) (w : E) (C : ℝ) :=
  ∀ L q e, Leading (linearStep X r g) L q e → q ≤ 0.999 →
    PowerFields X (linearStep X r g) L w C ∧
    (0.05 ≤ |⟪w,e⟫_ℝ| → FieldMoments X e (pathConstant C))

def JointFields (X : Fin n → Example E) (u v w : E) (r C : ℝ) :=
  ∀ g, g = 0 ∨ g = u → SeedFields X g r u C ∧ SeedFields X g r v C ∧
    SeedFields X g r w C ∧ SeedFields X g r (signColumn X) C

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {v u w : ∀ d, F d} {C α : ℝ}

theorem probable_query (v u : ∀ d, F d) (r : ℕ → ℝ)
    {f : ∀ d, TrainingPairs (F d) (N d) → F d} (hf : ∀ d, Continuous (f d))
    (hn : Tendsto N atTop atTop) :
    ∀ᶠ x in trainingFilter F N, ReadPrefix (powerQuery (v x.1) (u x.1) x.1 (r x.1) (f x.1)) x.2 := by
  have h := (tendsto_const_nhds (x := (2004:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hn))
  rw [trainingFilter,probable_event]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with d hd
  exact query_probability _ _ _ _ (hf d) hd

theorem gaussian_seed_fields (v : ∀ d, F d) (r : ℕ → ℝ)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hu : ∀ᶠ d in atTop, ‖u d‖ ≤ 1)
    (hc : 2 ≤ C) (hw : ∀ᶠ d in atTop, ‖w d‖ ≤ C) :
    ∀ᶠ x in trainingFilter F N,
      let X := sampleDesign (v x.1) x.1 x.2
      SeedFields X (u x.1) (r x.1) (w x.1) C ∧
      SeedFields X (u x.1) (r x.1) (signColumn X) C := by
  have hp : 0 < α := by linarith
  have hn := positive_sample_limit hp hN
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  filter_upwards [hi.eventually hu, hi.eventually hw,
    hi.eventually (hn.eventually (eventually_gt_atTop 0)),gaussian_field_bound hd ha hN,
    training_gram hd hp hN (by norm_num : (0:ℝ) < 0.001) (by norm_num),
    probable_query v u r (f := fun d _ => w d) (fun _ => continuous_const) hn,
    probable_query v u r (f := fun d X => signColumn (sampleDesign (v d) d X))
      (fun d => sign_design_cont _ _) hn] with x h1 h2 h3 h4 h5 h6 h7
  exact ⟨fun _ _ _ hm hq => query_power_fields _ _ _ _ (fixed_delete_seed hc h2 _) h1 h4 h5 h6 hm hq,
    fun _ _ _ hm hq => query_power_fields _ _ _ _ (signed_delete_seed _ _ hc h3 h4 h5)
      h1 h4 h5 h7 hm hq⟩


theorem gaussian_joint_fields (r : ℕ → ℝ)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d)) (hc : 2 ≤ C)
    (hw : ∀ᶠ d in atTop, ‖w d‖ ≤ C) :
    ∀ᶠ x in trainingFilter F N,
      JointFields (sampleDesign (v x.1) x.1 x.2) (u x.1) (v x.1) (w x.1) (r x.1) C := by
  have hu : ∀ᶠ d in atTop, ‖u d‖ ≤ C := hv.mono fun _ h => by rw [h.unitU]; linarith
  have ht : ∀ᶠ d in atTop, ‖v d‖ ≤ C := hv.mono fun _ h => by rw [h.unitV]; linarith
  have hz : ∀ᶠ d in atTop, ‖(0:F d)‖ ≤ 1 := Eventually.of_forall fun _ => by simp
  have hg := hv.mono (fun _ h => h.unitU.le)
  have h := fun {a z : ∀ d, F d} (h₁ : ∀ᶠ d in atTop, ‖a d‖ ≤ 1)
      (h₂ : ∀ᶠ d in atTop, ‖z d‖ ≤ C) => gaussian_seed_fields v r hd ha hN h₁ hc h₂
  filter_upwards [h hz hu,h hz ht,h hz hw,h hg hu,h hg ht,h hg hw] with x a b c e f j
  intro g he
  rcases he with rfl|rfl
  · exact ⟨a.1,b.1,c.1,c.2⟩
  · exact ⟨e.1,f.1,j.1,j.2⟩


def GateFields (X : Fin n → Example E) (u v w : E) (M : E →L[ℝ] E) (L : ℝ) (e : E) (C : ℝ) :=
  FieldMoments X e (pathConstant C) ∧ PowerFields X M L u C ∧ PowerFields X M L v C ∧
    PowerFields X M L w C ∧ PowerFields X M L (signColumn X) C

def PathFields (X : Fin n → Example E) (a b w : E) (r C ε : ℝ) :=
  ∃ l L x y, SeparatedMode (linearStep X r 0) b 1.05375 1.070 1.0525 0.05 l x ∧
    SeparatedMode (linearStep X r a) a 1.1519 1.165 1.070 0.92 L y ∧ L+0.005 < l^3 ∧
    0.05 < ⟪b,x⟫_ℝ ∧ 0.92 < ⟪a,y⟫_ℝ ∧ |⟪a,x⟫_ℝ| < ε ∧ |⟪b,y⟫_ℝ| < ε ∧
    GateFields X a b w (linearStep X r 0) l x C ∧ GateFields X a b w (linearStep X r a) L y C

theorem JointFields.paths {X : Fin n → Example E} {a b z : E} {r ε : ℝ}
    (h : JointFields X a b z r C)
    (hm : SpectralMargins (linearStep X r 0) (linearStep X r a) b a ε) :
    PathFields X a b z r C ε := by
  obtain ⟨_,l,L,x,y,hx,hy,hc,h1,h2,h3,h4⟩ := hm
  refine ⟨l,L,x,y,hx,hy,hc,h1,h2,h3,h4,?_,?_⟩
  · obtain ⟨hu,hv,hw,hb⟩ := h 0 (.inl rfl)
    have hl : 1.0525/l ≤ 0.999 :=
      (div_le_iff₀ (by linarith [hx.lower])).mpr (by linarith [hx.lower])
    exact ⟨(hv _ _ _ hx.leading hl).2 hx.overlap.le,(hu _ _ _ hx.leading hl).1,
      (hv _ _ _ hx.leading hl).1,(hw _ _ _ hx.leading hl).1,(hb _ _ _ hx.leading hl).1⟩
  · obtain ⟨hu,hv,hw,hb⟩ := h a (.inr rfl)
    have hl : 1.070/L ≤ 0.999 :=
      (div_le_iff₀ (by linarith [hy.lower])).mpr (by linarith [hy.lower])
    exact ⟨(hu _ _ _ hy.leading hl).2 (by linarith [hy.overlap]),(hu _ _ _ hy.leading hl).1,
      (hv _ _ _ hy.leading hl).1,(hw _ _ _ hy.leading hl).1,(hb _ _ _ hy.leading hl).1⟩

theorem gaussian_path_fields {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hv : ∀ᶠ d in atTop, Axes (u d) (v d)) (hc : 2 ≤ C)
    (hw : ∀ᶠ d in atTop, ‖w d‖ ≤ C) :
    ∀ᶠ x in trainingFilter F N, PathFields (sampleDesign (v x.1) x.1 x.2) (u x.1)
      (v x.1) (w x.1) (0.01/((N x.1:ℝ)/x.1)) C ε := by
  filter_upwards [gaussian_joint_fields (fun d => 0.01/((N d:ℝ)/d)) hd ha hN hv hc hw,
    gaussian_margins ha hu hd hv hN hε] with x hx hm
  exact hx.paths hm.2

end
end GaussianComparison.Attention.Shortcut
