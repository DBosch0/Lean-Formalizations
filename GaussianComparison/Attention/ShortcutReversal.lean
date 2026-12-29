import GaussianComparison.Attention.ShortcutHessian

/-! Paper VII. A positive-probability reversal of the local population order. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

def teacher (x y v : E) := (0.7:ℝ)*sigmoid (logit x (x-y) v) + 0.18

def training (v : E) (d : ℝ) (X : ι → E × E) (i : ι) :=
  tokenPair (X i).1 (X i).2 d (teacher (X i).1 (X i).2 v) (teacher (X i).2 (X i).1 v)

def response (v : E) (d ρ : ℝ) (g h w : E) (X : ι → E × E) : ℝ :=
  ⟪v,linearStep (training v d X) ρ g (linearStep (training v d X) ρ h w)⟫_ℝ

def swapWins (u v : E) (ρ : ℝ) (X : ι → Example E) : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] 0,
    |⟪v,update X ρ u (update X ρ 0 (ε • (u+v)))⟫_ℝ| <
    |⟪v,update X ρ 0 (update X ρ u (ε • (u+v)))⟫_ℝ|

theorem small_scale (X : ι → Example E) (ρ : ℝ) (g h w : E) :
    Tendsto (fun ε : ℝ => ε⁻¹ • update X ρ g (update X ρ h (ε • w))) (𝓝[>] 0)
      (𝓝 (linearStep X ρ g (linearStep X ρ h w))) := by
  have hw : HasDerivAt (fun ε : ℝ => ε • w) w 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const w
  have hd := composition_deriv X ρ g h
  have hd' : HasFDerivAt (fun z => update X ρ g (update X ρ h z))
      ((linearStep X ρ g).comp (linearStep X ρ h)) ((0:ℝ) • w) := by
    rwa [zero_smul]
  have ht := (hd'.comp_hasDerivAt (f := fun ε : ℝ => ε • w) 0 hw).tendsto_slope_zero
  exact (show Tendsto _ (𝓝[≠] (0:ℝ)) _ from by
    simpa [Function.comp_def] using ht).mono_left (nhdsGT_le_nhdsNE _)

theorem transfer_reversal (u v : E) (X : ι → Example E) (ρ : ℝ)
    (h : |⟪v,linearStep X ρ u (linearStep X ρ 0 (u+v))⟫_ℝ| <
         |⟪v,linearStep X ρ 0 (linearStep X ρ u (u+v))⟫_ℝ|) :
    swapWins u v ρ X := by
  have lim (g j : E) := ((tendsto_const_nhds (x := v)).inner (𝕜 := ℝ)
    (small_scale X ρ g j (u+v))).abs
  filter_upwards [(lim u 0).eventually_lt (lim 0 u) h, self_mem_nhdsWithin] with ε hp hε
  change 0 < ε at hε
  simp only [inner_smul_right,abs_mul,abs_inv,abs_of_pos hε] at hp
  exact lt_of_mul_lt_mul_left hp (inv_pos.mpr hε).le

theorem continuous_linearStep (v : E) (d ρ : ℝ) (g : E)
    {w : (ι → E × E) → E} (hw : Continuous w) :
    Continuous (fun X => linearStep (training v d X) ρ g (w X)) := by
  simp only [linearStep,empHess,sub_apply,add_apply,smul_apply,
    sum_apply,ContinuousLinearMap.id_apply,Example.hess,sym_apply,
    Example.p,Example.weighted,Example.total,training,tokenPair,teacher,logit]
  fun_prop (disch := exact continuous_sigmoid)

theorem continuous_response (v : E) (d ρ : ℝ) (g h w : E) :
    Continuous (response (ι := ι) v d ρ g h w) :=
  continuous_const.inner (continuous_linearStep v d ρ g
    (continuous_linearStep v d ρ h (w := fun _ => w) continuous_const))


variable [Nonempty ι]

def deviation := (0.7:ℝ)*sigmoid 2 + 0.18 - 1/2

theorem deviation_pos : 0 < deviation := by
  have h := sigmoid_strictMono (show (0:ℝ) < 2 by norm_num)
  rw [sigmoid_zero] at h
  unfold deviation
  linarith

theorem witness_step (v g w : E) (hv : ‖v‖ = 1) (d ρ : ℝ) :
    linearStep (training v d (fun _ : ι => (v,-v))) ρ g w =
    (1-2*ρ) • w + (4*(4/d)*deviation*⟪v+g,w⟫_ℝ) • (v+g) := by
  have ht : training v d (fun _ : ι => (v,-v)) =
      fun _ => (⟨v,-v,4/d,deviation,deviation⟩ : Example E) := by
    have hn : ‖v - -v‖^2 = 4 := by
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul,hv]
      norm_num
    rw [sub_neg_eq_add] at hn
    funext i
    norm_num [training,tokenPair,teacher,logit,hn,inner_add_left,inner_sub_left,
      inner_neg_left,real_inner_self_eq_norm_sq,hv,deviation]
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ht,linearStep,empHess,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hc]
  simp only [sub_apply,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    Example.hess,sym_apply,Example.p,Example.weighted,Example.total,two_smul,
    inner_add_left,inner_sub_left,inner_neg_left,real_inner_smul_left]
  module


theorem open_reversal (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u,v⟫_ℝ = 0) {d ρ : ℝ} (hd : 0 < d) (hr : ρ ≤ 1/2) :
    ∃ U : Set (ι → E × E), IsOpen U ∧ U.Nonempty ∧
      ∀ X ∈ U, swapWins u v ρ (training v d X) := by
  refine ⟨_, isOpen_lt (continuous_response (ι := ι) v d ρ u 0 (u+v)).abs
    (continuous_response v d ρ 0 u (u+v)).abs, ⟨fun _ => (v,-v), ?_⟩,
    fun X h => transfer_reversal u v _ _ h⟩
  have hvu : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,huv]
  let a := 1-2*ρ
  let b := 4*(4/d)*deviation
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 < b := by have := deviation_pos; unfold b; positivity
  have he : response v d ρ u 0 (u+v) (fun _ : ι => (v,-v)) = a^2+3*a*b+b^2 := by
    simp only [response,witness_step _ _ _ hv,inner_add_left,inner_add_right,
      inner_smul_right,inner_zero_left,inner_zero_right,real_inner_self_eq_norm_sq,
      huv,hvu,hu,hv,a,b]
    ring
  have hl : response v d ρ 0 u (u+v) (fun _ : ι => (v,-v)) = a^2+3*a*b+2*b^2 := by
    simp only [response,witness_step _ _ _ hv,inner_add_left,inner_add_right,
      inner_smul_right,inner_zero_left,inner_zero_right,real_inner_self_eq_norm_sq,
      huv,hvu,hu,hv,a,b]
    ring
  simp only [Set.mem_ofPred_eq,he,hl]
  rw [abs_of_pos (by positivity : 0 < a^2+3*a*b+b^2),
    abs_of_pos (by positivity : 0 < a^2+3*a*b+2*b^2)]
  nlinarith


open scoped NNReal
variable {D : ℕ}

def gaussianPairs (D : ℕ) (ι : Type*) [Fintype ι] :=
  let μ := Measure.pi (fun _ : Fin D => gaussianReal 0 (1/4))
  Measure.pi (fun _ : ι => μ.prod μ)

def asVectors (X : ι → (Fin D → ℝ) × (Fin D → ℝ)) (i : ι) :=
  ((EuclideanSpace.equiv (Fin D) ℝ).symm (X i).1,
   (EuclideanSpace.equiv (Fin D) ℝ).symm (X i).2)

theorem gaussian_reversal (u v : EuclideanSpace ℝ (Fin D))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u,v⟫_ℝ = 0)
    (hd : 0 < D) {ρ : ℝ} (hr : ρ ≤ 1/2) :
    0 < gaussianPairs D ι {X | swapWins u v ρ (training v D (asVectors X))} := by
  obtain ⟨U,ho,⟨Y,hy⟩,hs⟩ := open_reversal (ι := ι) u v hu hv huv
    (show (0:ℝ) < D by exact_mod_cast hd) hr
  have hc : Continuous (asVectors (D := D) (ι := ι)) := by
    unfold asVectors
    fun_prop
  have hn : (asVectors ⁻¹' U).Nonempty := by
    let e := EuclideanSpace.equiv (Fin D) ℝ
    refine ⟨fun i => (e (Y i).1,e (Y i).2), ?_⟩
    rw [Set.mem_preimage, show asVectors (fun i => (e (Y i).1,e (Y i).2)) = Y by
      funext i; simp [asVectors,e]]
    exact hy
  have : (gaussianReal 0 (1/4)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)).isOpenPosMeasure
  have : (gaussianPairs D ι).IsOpenPosMeasure := by
    simp only [gaussianPairs]
    have : (Measure.pi (fun _ : Fin D => gaussianReal 0 (1/4))).IsOpenPosMeasure := by
      exact @Measure.pi.isOpenPosMeasure _ _ _ _ _ _ _ (fun _ => this)
    exact @Measure.pi.isOpenPosMeasure _ _ _ _ _ _ _ (fun _ => by infer_instance)
  exact lt_of_lt_of_le ((ho.preimage hc).measure_pos (gaussianPairs D ι) hn)
    (measure_mono (fun X hx => hs _ hx))

end
end GaussianComparison.Attention.Shortcut
