import GaussianComparison.Attention.ShortcutIdent
import GaussianComparison.Limit.QRadial

/-! Paper VII, Appendix D. Transfer full column rank from a witness to Gaussian designs. -/
namespace GaussianComparison.Attention.Shortcut
open Filter MeasureTheory ProbabilityTheory Matrix Module
noncomputable section
variable {m : ℕ}

def flatLaw (m : ℕ) := Measure.pi (fun _ : Fin m => gaussianReal 0 (1/4))

theorem generic_slices (a : Fin m → ℝ) (P : (Fin m → ℝ) → Prop)
    (hm : MeasurableSet {x | P x}) (h : ∀ x, ∀ᵐ t : ℝ ∂volume, P (a+t • x)) :
    ∀ᵐ x ∂flatLaw m, P x := by
  have hh : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Fin m → ℝ ∂volume, P (a+t • x) :=
    (Measure.ae_ae_comm (p:=fun x t => P (a+t • x))
      (hm.preimage (show Measurable (fun z : (Fin m → ℝ) × ℝ => a+z.2 • z.1) by fun_prop))).mp
      (ae_of_all _ h)
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t,ht,ht'⟩ := (hn.and hh).exists
  have hs := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht)).ae ht'
  have hu := (quasiMeasurePreserving_add_left volume (-a)).ae hs
  rw [flatLaw,GaussianComparison.Limit.gaussPi_var_withDensity _ (by intro; norm_num)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hu] with x hx
  simpa [smul_smul,ht] using hx

theorem generic_det {n : ℕ} (M : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hc : Continuous M) (a : Fin m → ℝ) (ha : (M a).det ≠ 0)
    (h : ∀ x i j, ∃ b c : ℝ, ∀ t : ℝ, M (a+t • x) i j =
      M a i j + t*b + t^2*c) :
    ∀ᵐ x ∂flatLaw m, (M x).det ≠ 0 := by
  apply generic_slices a
  · exact (measurableSet_eq_fun hc.matrix_det.measurable measurable_const).compl
  intro x
  choose b c he using h x
  let A := Matrix.of fun i j => Polynomial.C (M a i j) +
    Polynomial.X * Polynomial.C (b i j) + Polynomial.X^2 * Polynomial.C (c i j)
  have hh (t : ℝ) : A.det.eval t = (M (a+t • x)).det := by
    change Polynomial.evalRingHom t A.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, he]
    simp [A, Polynomial.evalRingHom]
    ring
  have hp : A.det ≠ 0 := by
    intro hz
    have H := hh 0
    simp [hz] at H
    exact ha H.symm
  have hz := (Polynomial.finite_setOfPred_isRoot hp).countable.measure_zero volume
  filter_upwards [ae_iff.mpr (show volume {x | ¬ ¬ A.det.IsRoot x} = 0 by simpa using hz)] with t ht
  rw [← hh]
  exact ht


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem generic_injective (A : (Fin m → ℝ) → E →ₗ[ℝ] F)
    (hc : ∀ w, Continuous (fun x => A x w))
    (a : Fin m → ℝ) (ha : Function.Injective (A a))
    (h : ∀ x w, ∃ b c : F, ∀ t : ℝ, A (a+t • x) w = A a w + t • b + t^2 • c) :
    ∀ᵐ x ∂flatLaw m, Function.Injective (A x) := by
  obtain ⟨g,hg⟩ := (A a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  let B := finBasis ℝ E
  let M := fun x => LinearMap.toMatrix B B (g.comp (A x))
  let r := fun i => (B.coord i).comp g
  have he (x i j) : M x i j = r i (A x (B j)) := LinearMap.toMatrix_apply _ _ _ _ _
  have hm : Continuous M := by
    apply continuous_matrix
    intro i j
    simp_rw [he]
    exact (r i).continuous_of_finiteDimensional.comp (hc _)
  have hd : (M a).det ≠ 0 := by simp [M,hg]
  have ht : ∀ᵐ x ∂flatLaw m, (M x).det ≠ 0 := by
    apply generic_det M hm a hd
    intro x i j
    obtain ⟨b,c,hh⟩ := h x (B j)
    refine ⟨r i b,r i c,fun t => ?_⟩
    simp only [he,hh,map_add,map_smul,smul_eq_mul]
  filter_upwards [ht] with x hx
  rw [show M x = _ from rfl,LinearMap.det_toMatrix] at hx
  have hi := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)))
  exact fun _ _ heq => hi (congrArg g heq)


open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {ι : Type*} [Fintype ι]

theorem transverse_embedding (v : H) (hv : v ≠ 0) (l : F →ₗ[ℝ] ℝ)
    (z : F) (hz : l z ≠ 0) (hd : finrank ℝ H ≤ finrank ℝ F) :
    ∃ f : H →ₗ[ℝ] F, Function.Injective f ∧ l (f v) ≠ 0 := by
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hd
  by_cases h : l (f v) = 0
  · obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    let b := ((innerSL ℝ v).toLinearMap).comp g
    -- Choose a functional vanishing on z while nonzero at f v.
    let q := b - ((b z)/(l z)) • l
    have hq : q z = 0 := by simp [q,div_mul_cancel₀ _ hz]
    have hgv : g (f v) = v := LinearMap.congr_fun hg v
    have hqv : q (f v) ≠ 0 := by
      change b (f v) - b z/l z * l (f v) ≠ 0
      rw [h,mul_zero,sub_zero]
      change ⟪v,g (f v)⟫_ℝ ≠ 0
      rw [hgv,real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
    refine ⟨f + (q.comp f).smulRight z,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_),?_⟩
    · intro w hw
      change f w + q (f w) • z = 0 at hw
      have hh := congrArg q hw
      simp [hq] at hh
      apply hf
      simpa [hh] using hw
    · change l (f v + q (f v) • z) ≠ 0
      simpa [h] using mul_ne_zero hqv hz
  · exact ⟨f,hf,h⟩

omit [Fintype ι] in
theorem design_surjective (f : H →ₗ[ℝ] (ι → ℝ × ℝ)) :
    ∃ X : ι → H × H, design X = f := by
  let g := fun i => (LinearMap.proj i).comp f
  let r := fun (p : (ℝ × ℝ) →ₗ[ℝ] ℝ) i =>
    (InnerProductSpace.toDual ℝ H).symm ((p.comp (g i)).toContinuousLinearMap)
  refine ⟨fun i => (r (LinearMap.fst _ _ _) i,r (LinearMap.snd _ _ _) i),?_⟩
  apply LinearMap.ext
  intro w
  funext i
  have he (p : (ℝ × ℝ) →ₗ[ℝ] ℝ) : ⟪r p i,w⟫_ℝ = p (f w i) := by
    rw [← InnerProductSpace.toDual_apply_apply]
    unfold r
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  exact Prod.ext (he (LinearMap.fst _ _ _)) (he (LinearMap.snd _ _ _))


omit [FiniteDimensional ℝ H] [Fintype ι] in
theorem design_add_smul (A B : ι → H × H) (t : ℝ) (w : H) :
    design (A+t • B) w = design A w + t • design B w := by
  funext i
  apply Prod.ext <;> simp [design]

omit [FiniteDimensional ℝ H] [Fintype ι] in
theorem design_cont (w : H) : Continuous (fun A : ι → H × H => design A w) := by
  change Continuous (fun A : ι → H × H => fun i => (⟪(A i).1,w⟫_ℝ,⟪(A i).2,w⟫_ℝ))
  fun_prop

variable (S : (Fin m → ℝ) →ₗ[ℝ] (ι → H × H)) (hs : Function.Surjective S)
include hs

theorem ae_design_injective (hd : finrank ℝ H ≤ 2 * Fintype.card ι) :
    ∀ᵐ x ∂flatLaw m, Function.Injective (design (S x)) := by
  have he : finrank ℝ H ≤ finrank ℝ (ι → ℝ × ℝ) := by
    simpa [finrank_pi_fintype,finrank_prod,mul_comm] using hd
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp he
  obtain ⟨A,rfl⟩ := design_surjective f
  obtain ⟨a,rfl⟩ := hs A
  refine generic_injective (fun x => design (S x))
    (fun w => (design_cont w).comp S.continuous_of_finiteDimensional) a hf ?_
  exact fun x w => ⟨design (S x) w,0,fun t => by simp [design_add_smul]⟩

omit [FiniteDimensional ℝ H] in
theorem ae_separated (v : H) (hv : v ≠ 0) :
    ∀ᵐ x ∂flatLaw m, separated (S x) v := by
  apply ae_all_iff.mpr
  intro i
  obtain ⟨a,ha⟩ := hs (fun _ => (v,0))
  let L := fun x => ⟪(S x i).1,v⟫_ℝ - ⟪(S x i).2,v⟫_ℝ
  have hL : Continuous L := by
    have := S.continuous_of_finiteDimensional
    unfold L
    fun_prop
  have h0 : L a ≠ 0 := by
    simpa [L,ha,real_inner_self_eq_norm_sq] using (norm_ne_zero_iff.mpr hv)
  have h : ∀ᵐ x ∂flatLaw m, L x ≠ 0 := by
    refine generic_slices a _ (measurableSet_eq_fun hL.measurable measurable_const).compl ?_
    intro x
    have ht (t : ℝ) : L (a+t • x) = L a + t * L x := by
      simp [L,inner_add_left,real_inner_smul_left]
      ring
    by_cases hx : L x = 0
    · exact ae_of_all _ fun t => by simpa [ht,hx] using h0
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ -L a / L x by simp [ae_iff]] with t hne
    rw [ht]
    exact fun he => hne ((eq_div_iff hx).mpr (by linarith))
  exact h.mono (fun x hx => sub_ne_zero.mp hx)


theorem ae_square_count (v : H) (hv : v ≠ 0) (i : ι)
    (hd : finrank ℝ H = 2 * Fintype.card ι) :
    ∀ᵐ x ∂flatLaw m, Nat.card {w // representative (S x) v i w} = 2^(Fintype.card ι-1) := by
  filter_upwards [ae_separated S hs v hv,ae_design_injective S hs hd.le] with x h hi
  have he : finrank ℝ H = finrank ℝ (ι → ℝ × ℝ) := by
    simpa [finrank_pi_fintype,finrank_prod,mul_comm] using hd
  exact square_count _ _ _ h ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

end
end GaussianComparison.Attention.Shortcut
