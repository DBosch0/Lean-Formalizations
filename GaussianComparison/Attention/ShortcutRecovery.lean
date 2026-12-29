import GaussianComparison.Attention.ShortcutGeneric

/-! Paper VII. Typical exact recovery with a nondegenerate Gaussian design. -/
namespace GaussianComparison.Attention.Shortcut
open Filter MeasureTheory Module
open scoped InnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : Type*} {m : ℕ}

def augmented (X : ι → H × H) (v : H) (s : ι → Bool) :
    (H × ℝ) →ₗ[ℝ] (ι → ℝ × ℝ) :=
  (design X).comp (LinearMap.fst _ _ _) +
    (LinearMap.snd ℝ H ℝ).smulRight (signedFields s (design X v))

theorem augmented_apply (X : ι → H × H) (v : H) (s : ι → Bool) (p : H × ℝ) :
    augmented X v s p = design X p.1 + p.2 • signedFields s (design X v) := rfl

theorem signed_add (s : ι → Bool) (x y : ι → ℝ × ℝ) (t : ℝ) :
    signedFields s (x+t • y) = signedFields s x + t • signedFields s y := by
  funext i
  cases h : s i <;> simp [signedFields,h,add_comm]

variable [Fintype ι] [FiniteDimensional ℝ H]

theorem mixed_witness (v : H) (hv : v ≠ 0) (s : ι → Bool) (i j : ι) (hij : s i ≠ s j)
    (hd : finrank ℝ H < 2 * Fintype.card ι) :
    ∃ A : ι → H × H, Function.Injective (augmented A v s) := by
  let r := fun k : ι => (LinearMap.fst ℝ ℝ ℝ).comp
    (LinearMap.proj k : (ι → ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)
  let l := r i - r j
  have hk : finrank ℝ H ≤ finrank ℝ (LinearMap.ker l) := by
    have h1 := l.finrank_range_add_finrank_ker
    have h2 := l.range.finrank_le
    simp [finrank_pi_fintype,finrank_prod] at h1 h2
    omega
  let z : LinearMap.ker l := ⟨fun _ => (1,0),by
    change (1:ℝ)-1 = 0
    ring⟩
  obtain ⟨f,hf,hn⟩ := transverse_embedding v hv ((r i).comp (LinearMap.ker l).subtype)
    z (show (1:ℝ) ≠ 0 by norm_num) hk
  obtain ⟨A,hA⟩ := design_surjective ((LinearMap.ker l).subtype.comp f)
  have h0 (w : H) : l (design A w) = 0 := by rw [hA]; exact (f w).property
  have hne : (design A v i).1 ≠ 0 := by rw [hA]; exact hn
  have he : (design A v i).1 = (design A v j).1 := sub_eq_zero.mp (h0 v)
  have hl : l (signedFields s (design A v)) ≠ 0 := by
    change (signedFields s (design A v) i).1 - (signedFields s (design A v) j).1 ≠ 0
    cases hi : s i <;> cases hj : s j <;> simp [hi,hj,signedFields,← he] at hij ⊢ <;>
      intro hh <;> apply hne <;> linarith
  refine ⟨A,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  rintro ⟨w,t⟩ hw
  rw [augmented_apply] at hw
  have hh := congrArg l hw
  simp only [map_add,h0,map_smul,zero_add,smul_eq_mul,map_zero] at hh
  have ht := (mul_eq_zero.mp hh).resolve_right hl
  subst t
  simp only [zero_smul,add_zero,hA,LinearMap.comp_apply] at hw
  have hw' : w = 0 := hf (by rw [map_zero]; exact Subtype.ext hw)
  simp [hw']


variable (S : (Fin m → ℝ) →ₗ[ℝ] (ι → H × H)) (hs : Function.Surjective S)
include hs in
theorem ae_identifiable (v : H) (hv : v ≠ 0) (hd : finrank ℝ H < 2 * Fintype.card ι) :
    ∀ᵐ x ∂flatLaw m, ∀ w, fits (S x) v w → w = v ∨ w = -v := by
  have hm : ∀ᵐ x ∂flatLaw m, ∀ s : ι → Bool, (∃ i j, s i ≠ s j) →
      signedFields s (design (S x) v) ∉ Set.range (design (S x)) := by
    apply ae_all_iff.mpr
    intro s
    by_cases h : ∃ i j, s i ≠ s j
    · obtain ⟨i,j,hij⟩ := h
      obtain ⟨A,hA⟩ := mixed_witness v hv s i j hij hd
      obtain ⟨a,rfl⟩ := hs A
      have hc (p : H × ℝ) : Continuous (fun x => augmented (S x) v s p) := by
        have h1 := (design_cont p.1).comp S.continuous_of_finiteDimensional
        have h2 : Continuous (signedFields s) := by
          apply continuous_pi
          intro k
          cases hk : s k <;> simp [signedFields,hk] <;> constructor <;> fun_prop
        exact h1.add ((h2.comp ((design_cont v).comp S.continuous_of_finiteDimensional)).const_smul p.2)
      have H1 : ∀ᵐ x ∂flatLaw m, Function.Injective (augmented (S x) v s) := by
        apply generic_injective (fun x => augmented (S x) v s) hc a hA
        intro x p
        refine ⟨augmented (S x) v s p,0,fun t => ?_⟩
        simp only [map_add,map_smul,augmented_apply,design_add_smul,signed_add]
        module
      filter_upwards [H1] with x hx
      rintro _ ⟨w,hw⟩
      have he : (w,(0:ℝ)) = ((0:H),1) := hx (by simp [augmented_apply,hw])
      exact zero_ne_one (congrArg Prod.snd he)
    · exact ae_of_all _ fun _ hh => (h hh).elim
  filter_upwards [ae_separated S hs v hv,ae_design_injective S hs hd.le,hm] with x hx hi hm'
  exact identifiable _ _ hx hi hm'


def crossFields (a b : ι → ℝ × ℝ) :=
  fun i => (a i).2 * (b i).1 - (a i).1 * (b i).2

def testMap (X : ι → H × H) (v : H) : H →ₗ[ℝ] (ℝ × (ι → ℝ)) where
  toFun w := (⟪v,w⟫_ℝ, crossFields (design X v) (design X w))
  map_add' x y := by
    ext <;> simp [crossFields,inner_add_right]; ring
  map_smul' t x := by
    ext <;> simp [crossFields,inner_smul_right]; ring

omit [Fintype ι] [FiniteDimensional ℝ H] in
theorem test_apply (X : ι → H × H) (v w : H) :
    testMap X v w = (⟪v,w⟫_ℝ, constraint X (design X v) w) := rfl

theorem test_witness (v : H) (hv : v ≠ 0) (hd : finrank ℝ H ≤ Fintype.card ι + 1) :
    ∃ A : ι → H × H, Function.Injective (testMap A v) := by
  have hd' : finrank ℝ H ≤ finrank ℝ (ℝ × (ι → ℝ)) := by
    simpa [finrank_prod,add_comm] using hd
  obtain ⟨f,hf,hn⟩ := transverse_embedding v hv (LinearMap.fst ℝ ℝ (ι → ℝ))
    (1,0) (show (1:ℝ) ≠ 0 by norm_num) hd'
  change (f v).1 ≠ 0 at hn
  let g : H →ₗ[ℝ] (ι → ℝ × ℝ) := LinearMap.pi fun i =>
    ((LinearMap.fst _ _ _).comp f).prod ((LinearMap.proj i).comp ((LinearMap.snd _ _ _).comp f))
  obtain ⟨A,hA⟩ := design_surjective g
  refine ⟨A,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro w hw
  rw [test_apply] at hw
  have he : ⟪v,w⟫_ℝ = 0 := congrArg Prod.fst hw
  have hc : constraint A (design A v) w = 0 := congrArg Prod.snd hw
  have heq : (f v).1 • w = (f w).1 • v := by
    apply hf
    rw [map_smul,map_smul]
    apply Prod.ext
    · exact mul_comm _ _
    · funext i
      have h := congrFun hc i
      unfold constraint at h
      rw [hA] at h
      change (f v).2 i * (f w).1 - (f v).1 * (f w).2 i = 0 at h
      change (f v).1 * (f w).2 i = (f w).1 * (f v).2 i
      linarith
  have hi := congrArg (fun z => ⟪v,z⟫_ℝ) heq
  simp only [inner_smul_right,he,mul_zero,real_inner_self_eq_norm_sq] at hi
  have hz := (mul_eq_zero.mp hi.symm).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
  rw [hz,zero_smul] at heq
  exact (smul_eq_zero.mp heq).resolve_left hn


include hs in
theorem ae_estimation (v : H) (hv : v ≠ 0) (hd : finrank ℝ H ≤ Fintype.card ι + 1) :
    ∀ᵐ x ∂flatLaw m, constraint (S x) (observations (S x) v) v = 0 ∧
      ∀ w, w ≠ 0 → constraint (S x) (observations (S x) v) w = 0 →
      ∀ i, (design (S x) w i).1 - (design (S x) w i).2 ≠ 0 ∧
        (estimate (S x) (observations (S x) v) w i = v ∨
         estimate (S x) (observations (S x) v) w i = -v) := by
  obtain ⟨A,hA⟩ := test_witness (ι := ι) v hv hd
  obtain ⟨a,rfl⟩ := hs A
  have hi : ∀ᵐ x ∂flatLaw m, Function.Injective (testMap (S x) v) := by
    apply generic_injective (fun x => testMap (S x) v) _ a hA
    · intro x w
      refine ⟨(0,crossFields (design (S a) v) (design (S x) w) +
        crossFields (design (S x) v) (design (S a) w)),
        (0,crossFields (design (S x) v) (design (S x) w)),fun t => ?_⟩
      rw [map_add,map_smul]
      ext <;> simp [test_apply,constraint,crossFields,design_add_smul]
      ring
    · intro w
      have hc (z : H) : Continuous (fun x => design (S x) z) :=
        (design_cont z).comp S.continuous_of_finiteDimensional
      simp only [test_apply]
      apply continuous_const.prodMk
      apply continuous_pi
      intro i
      have := hc v
      have := hc w
      unfold constraint
      fun_prop
  filter_upwards [ae_separated S hs v hv,hi] with x hx hi'
  refine ⟨constraint_teacher _ _ hx,fun w hw hc => estimation _ _ hx ?_ w hw hc⟩
  intro z hz
  let t := ⟪v,z⟫_ℝ / ‖v‖^2
  refine ⟨t,hi' ?_⟩
  have hu := (constraint_iff _ _ _ hx).mp (constraint_teacher _ _ hx)
  rw [map_smul,test_apply,test_apply,hz,hu,real_inner_self_eq_norm_sq]
  apply Prod.ext
  · exact (div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))).symm
  · simp

variable {D : ℕ}

/-- A reshaping of independent coordinates, one block for each row. -/
def reshape (e : ι × Bool × Fin D ≃ Fin m) :
    (Fin m → ℝ) →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) where
  toFun x i := (WithLp.toLp 2 (fun j => x (e (i,false,j))),
    WithLp.toLp 2 (fun j => x (e (i,true,j))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem reshape_surjective (e : ι × Bool × Fin D ≃ Fin m) :
    Function.Surjective (reshape e) := by
  intro X
  let y := fun p : ι × Bool × Fin D =>
    if p.2.1 then (X p.1).2 p.2.2 else (X p.1).1 p.2.2
  refine ⟨y ∘ e.symm,?_⟩
  funext i
  ext j
  · change y (e.symm (e (i,false,j))) = _
    simp [y]
  · change y (e.symm (e (i,true,j))) = _
    simp [y]


private theorem ae_imp {P : Prop} {Q : (Fin m → ℝ) → Prop}
    (h : P → ∀ᵐ x ∂flatLaw m, Q x) : ∀ᵐ x ∂flatLaw m, P → Q x := by
  by_cases hp : P
  · exact (h hp).mono fun _ hq _ => hq
  exact ae_of_all _ fun _ he => (hp he).elim

/-- Theorem D.1, with all row and coordinate indices flattened in any order. -/
theorem typical_recovery (e : ι × Bool × Fin D ≃ Fin m) (i : ι)
    (v : EuclideanSpace ℝ (Fin D)) (hv : v ≠ 0) :
    ∀ᵐ x ∂flatLaw m, let X := reshape e x
      separated X v ∧
      (D < 2 * Fintype.card ι → ∀ w, fits X v w → w = v ∨ w = -v) ∧
      (2 * Fintype.card ι < D → ∃ w, w ≠ 0 ∧ w ≠ v ∧ w ≠ -v ∧ fits X v w) ∧
      (D = 2 * Fintype.card ι → Nat.card {w // representative X v i w} =
        2^(Fintype.card ι-1)) ∧
      (D-1 ≤ Fintype.card ι → constraint X (observations X v) v = 0 ∧
        ∀ w, w ≠ 0 → constraint X (observations X v) w = 0 →
        ∀ j, (design X w j).1 - (design X w j).2 ≠ 0 ∧
          (estimate X (observations X v) w j = v ∨ estimate X (observations X v) w j = -v)) := by
  have h := reshape_surjective e
  filter_upwards [ae_separated _ h v hv,ae_imp (ae_identifiable _ h v hv),
    ae_imp (ae_square_count _ h v hv i),ae_imp (ae_estimation _ h v hv)] with x hs ho hq he
  exact ⟨hs,fun hd => ho (by simpa using hd),
    fun hd => underdetermined _ _ (by simpa using hd),
    fun hd => hq (by simpa using hd),
    fun hd => he (by simp; omega)⟩

end
end GaussianComparison.Attention.Shortcut
