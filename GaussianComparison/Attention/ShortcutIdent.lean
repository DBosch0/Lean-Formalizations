import GaussianComparison.Attention.ShortcutReversal

/-! Paper VII, Appendix D. Recovery from noiseless target outputs. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def target (x y v : E) := output x y (teacher x y v)

theorem target_iff (x y v w : E) (h : x ≠ y) :
    target x y w = target x y v ↔ logit x (x-y) w = logit x (x-y) v := by
  constructor
  · intro he
    have hh := output_error x y (teacher x y w) (teacher x y v)
    unfold target at he
    rw [he, sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
    have ht := (mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr h)))
    have hs := sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
    unfold teacher at hs
    apply sigmoid_strictMono.injective
    linarith
  · intro he
    simp [target, teacher, he]

theorem logits_iff (a b c d : ℝ) (h : a ≠ b) :
    c*(c-d) = a*(a-b) ∧ d*(d-c) = b*(b-a) ↔
    (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ : (c-d)^2 = (a-b)^2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₃ with hp|hn
    · rw [hp] at h₁
      have hc := mul_right_cancel₀ (sub_ne_zero.mpr h) h₁
      exact Or.inl ⟨hc, by linarith⟩
    · rw [hn,mul_neg,← neg_mul] at h₁
      have hc := mul_right_cancel₀ (sub_ne_zero.mpr h) h₁
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> constructor <;> ring

theorem pair_iff (x y v w : E) (h : ⟪x,v⟫_ℝ ≠ ⟪y,v⟫_ℝ) :
    target x y w = target x y v ∧ target y x w = target y x v ↔
    (⟪x,w⟫_ℝ = ⟪x,v⟫_ℝ ∧ ⟪y,w⟫_ℝ = ⟪y,v⟫_ℝ) ∨
    (⟪x,w⟫_ℝ = -⟪x,v⟫_ℝ ∧ ⟪y,w⟫_ℝ = -⟪y,v⟫_ℝ) := by
  have hxy : x ≠ y := fun e => h (by rw [e])
  rw [target_iff _ _ _ _ hxy,target_iff _ _ _ _ hxy.symm]
  simp only [logit,inner_sub_left]
  exact logits_iff _ _ _ _ h


/-- Invert one mixture coefficient by projecting the observed output onto x-y. -/
def observedLogit (x y o : E) :=
  -Real.log (((⟪x-y,o-y⟫_ℝ / ‖x-y‖^2 - 0.18)/0.7)⁻¹ - 1)

theorem observe_target (x y v : E) (h : x ≠ y) :
    observedLogit x y (target x y v) = logit x (x-y) v := by
  have hn : ‖x-y‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  have he : target x y v - y = teacher x y v • (x-y) := by
    unfold target output
    module
  rw [observedLogit,he,inner_smul_right,real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ hn,teacher,add_sub_cancel_right,
      mul_comm,mul_div_cancel_right₀ _ (by norm_num : (0.7 : ℝ) ≠ 0),
      sigmoid_def, inv_inv,add_sub_cancel_left,Real.log_exp,neg_neg]

def decodePair (x y o p : E) : ℝ × ℝ :=
  let a := observedLogit x y o
  let b := observedLogit y x p
  (a / √(a+b), -b / √(a+b))

theorem decode_target (x y v : E) (h : ⟪x,v⟫_ℝ ≠ ⟪y,v⟫_ℝ) :
    decodePair x y (target x y v) (target y x v) =
      if ⟪y,v⟫_ℝ < ⟪x,v⟫_ℝ then (⟪x,v⟫_ℝ,⟪y,v⟫_ℝ) else (-⟪x,v⟫_ℝ,-⟪y,v⟫_ℝ) := by
  have hxy : x ≠ y := fun e => h (by rw [e])
  simp only [decodePair,observe_target _ _ _ hxy, observe_target _ _ _ hxy.symm,
    logit,inner_sub_left]
  generalize ⟪x,v⟫_ℝ = a, ⟪y,v⟫_ℝ = b at *
  rw [show a*(a-b)+b*(b-a) = (a-b)^2 by ring,Real.sqrt_sq_eq_abs]
  rcases h.lt_or_gt with hp|hp
  · rw [ite_eq_right hp.not_gt,abs_of_neg (sub_neg.mpr hp)]
    ext <;> apply (div_eq_iff (neg_ne_zero.mpr (sub_ne_zero.mpr h))).mpr <;> ring
  · rw [ite_eq_left hp,abs_of_pos (sub_pos.mpr hp)]
    ext <;> apply (div_eq_iff (sub_ne_zero.mpr h)).mpr <;> ring


variable {ι : Type*}

def design (X : ι → E × E) : E →ₗ[ℝ] (ι → ℝ × ℝ) :=
  LinearMap.pi fun i =>
    ((innerSL ℝ (X i).1).toLinearMap).prod ((innerSL ℝ (X i).2).toLinearMap)

def fits (X : ι → E × E) (v w : E) : Prop :=
  ∀ i, target (X i).1 (X i).2 w = target (X i).1 (X i).2 v ∧
       target (X i).2 (X i).1 w = target (X i).2 (X i).1 v

theorem fits_of_design (X : ι → E × E) (v w : E) (h : design X w = design X v) :
    fits X v w := by
  intro i
  have he : (⟪(X i).1,w⟫_ℝ,⟪(X i).2,w⟫_ℝ) =
      (⟪(X i).1,v⟫_ℝ,⟪(X i).2,v⟫_ℝ) := congrFun h i
  simp only [Prod.mk.injEq] at he
  simp [target,teacher,logit,inner_sub_left,he.1,he.2]

theorem underdetermined [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E × E) (v : E)
    (hd : 2 * Fintype.card ι < Module.finrank ℝ E) :
    ∃ w, w ≠ 0 ∧ w ≠ v ∧ w ≠ -v ∧ fits X v w := by
  have h : LinearMap.ker (design X) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_pi_fintype,Module.finrank_prod,mul_comm] using hd
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hz' : design X z = 0 := hz
  have hi : Function.Injective (fun t : ℝ => v + t • z) := by
    intro a b he
    exact smul_left_injective ℝ hne (add_left_cancel he)
  have hf : Set.Finite ((fun t : ℝ => v + t • z) ⁻¹' ({0,v,-v} : Set E)) :=
    (show Set.Finite ({0,v,-v} : Set E) by simp).preimage hi.injOn
  obtain ⟨t,ht⟩ := hf.exists_notMem
  simp only [Set.mem_preimage,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ht
  refine ⟨_,ht.1,ht.2.1,ht.2.2,fits_of_design X _ _ ?_⟩
  simp [hz']


def separated (X : ι → E × E) (v : E) :=
  ∀ i, ⟪(X i).1,v⟫_ℝ ≠ ⟪(X i).2,v⟫_ℝ

theorem fits_iff (X : ι → E × E) (v w : E) (h : separated X v) :
    fits X v w ↔ ∀ i, design X w i = design X v i ∨ design X w i = -design X v i := by
  unfold fits
  refine forall_congr' fun i => ?_
  rw [pair_iff _ _ _ _ (h i)]
  change _ ↔ (_,_) = (_,_) ∨ (_,_) = (_, _)
  simp only [Prod.mk.injEq]
  rfl

theorem field_ne_neg (X : ι → E × E) (v : E) (h : separated X v) (i : ι) :
    design X v i ≠ -design X v i := by
  intro he
  have h1 : ⟪(X i).1,v⟫_ℝ = -⟪(X i).1,v⟫_ℝ := congrArg Prod.fst he
  have h2 : ⟪(X i).2,v⟫_ℝ = -⟪(X i).2,v⟫_ℝ := congrArg Prod.snd he
  exact h i (by linarith)


def representative (X : ι → E × E) (v : E) (i : ι) (w : E) :=
  fits X v w ∧ design X w i = design X v i

theorem unique_orientation (X : ι → E × E) (v w : E) (h : separated X v)
    (i : ι) (hf : fits X v w) :
    (representative X v i w ∨ representative X v i (-w)) ∧
    ¬ (representative X v i w ∧ representative X v i (-w)) := by
  have hw := (fits_iff X v w h).mp hf
  constructor
  · rcases hw i with he|he
    · exact Or.inl ⟨hf,he⟩
    · right
      refine ⟨(fits_iff X v _ h).mpr (fun j => ?_), by simp [he]⟩
      rcases hw j with hj|hj <;> simp [hj]
  · rintro ⟨⟨_,hp⟩,⟨_,hn⟩⟩
    exact field_ne_neg X v h i (by simpa [hp] using hn.symm)

theorem square_count [Fintype ι] (X : ι → E × E) (v : E) (i : ι)
    (h : separated X v) (hb : Function.Bijective (design X)) :
    Nat.card {w // representative X v i w} = 2^(Fintype.card ι - 1) := by
  classical
  let f : {w // representative X v i w} → ({j // j ≠ i} → Bool) :=
    fun w j => decide (design X w.val j.val = design X v j.val)
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply hb.1
    funext j
    by_cases hj : j = i
    · subst j
      exact a.property.2.trans b.property.2.symm
    have he := congrFun hab ⟨j,hj⟩
    have hn := field_ne_neg X v h j
    rcases (fits_iff X v _ h).mp a.property.1 j with ha|ha <;>
      rcases (fits_iff X v _ h).mp b.property.1 j with hb|hb <;>
      simp [f,ha,hb,hn.symm] at he ⊢
  have hs : Function.Surjective f := by
    intro s
    let y := fun j => if hj : j ≠ i then
        (if s ⟨j,hj⟩ then design X v j else -design X v j) else design X v j
    obtain ⟨w,hw⟩ := hb.2 y
    have hf : fits X v w := by
      rw [fits_iff X v w h,hw]
      intro j
      unfold y
      split
      · split <;> simp
      · simp
    refine ⟨⟨w,hf,by simp [hw,y]⟩,?_⟩
    funext j
    cases he : s j <;> simp [f,hw,y,j.property,he,(field_ne_neg X v h j.val).symm]
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype_compl]


def observations (X : ι → E × E) (v : E) (i : ι) :=
  decodePair (X i).1 (X i).2 (target (X i).1 (X i).2 v) (target (X i).2 (X i).1 v)

def constraint (X : ι → E × E) (y : ι → ℝ × ℝ) (w : E) (i : ι) :=
  (y i).2 * (design X w i).1 - (y i).1 * (design X w i).2

theorem observation_sign (X : ι → E × E) (v : E) (h : separated X v) (i : ι) :
    observations X v i = design X v i ∨ observations X v i = -design X v i := by
  rw [observations,decode_target _ _ _ (h i)]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem constraint_iff (X : ι → E × E) (v w : E) (h : separated X v) :
    constraint X (observations X v) w = 0 ↔ constraint X (design X v) w = 0 := by
  rw [funext_iff,funext_iff (f := constraint X (design X v) w)]
  apply forall_congr'
  intro i
  rcases observation_sign X v h i with he|he
  · simp [constraint,he]
  · simp only [constraint,he,Prod.fst_neg,Prod.snd_neg,neg_mul,Pi.zero_apply]
    constructor <;> intro he' <;> linarith

theorem constraint_teacher (X : ι → E × E) (v : E) (h : separated X v) :
    constraint X (observations X v) v = 0 := by
  rw [constraint_iff _ _ _ h]
  funext i
  simp [constraint,mul_comm]

def estimate (X : ι → E × E) (y : ι → ℝ × ℝ) (w : E) (i : ι) :=
  (|(y i).1 - (y i).2| / |(design X w i).1 - (design X w i).2|) • w

theorem estimation (X : ι → E × E) (v : E) (h : separated X v)
    (rank : ∀ w, constraint X (design X v) w = 0 → ∃ t : ℝ, w = t • v)
    (w : E) (hw : w ≠ 0) (hc : constraint X (observations X v) w = 0) (i : ι) :
    (design X w i).1 - (design X w i).2 ≠ 0 ∧
    (estimate X (observations X v) w i = v ∨ estimate X (observations X v) w i = -v) := by
  obtain ⟨t,rfl⟩ := rank w ((constraint_iff _ _ _ h).mp hc)
  have ht : t ≠ 0 := by intro e; simp [e] at hw
  have hn : (design X v i).1 - (design X v i).2 ≠ 0 := sub_ne_zero.mpr (h i)
  have he : |(observations X v i).1 - (observations X v i).2| =
      |(design X v i).1 - (design X v i).2| := by
    rcases observation_sign X v h i with hp|hp
    · rw [hp]
    · rw [hp,Prod.fst_neg,Prod.snd_neg,neg_sub_neg,abs_sub_comm]
  simp only [estimate,he,map_smul,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,← mul_sub,abs_mul,smul_smul]
  refine ⟨mul_ne_zero ht hn,?_⟩
  rw [mul_comm |t|,← div_div,div_self (abs_ne_zero.mpr hn)]
  rcases ht.lt_or_gt with hp|hp
  · right
    rw [abs_of_neg hp,one_div,inv_neg,neg_mul,inv_mul_cancel₀ ht,neg_smul,one_smul]
  · left
    rw [abs_of_pos hp,one_div,inv_mul_cancel₀ ht,one_smul]


/-- Mixed signs are excluded when the signed teacher column is outside the range. -/
def signedFields (s : ι → Bool) (z : ι → ℝ × ℝ) :=
  fun i => if s i then z i else -z i

theorem identifiable (X : ι → E × E) (v : E) (h : separated X v)
    (hi : Function.Injective (design X))
    (hm : ∀ s : ι → Bool, (∃ i j, s i ≠ s j) →
      signedFields s (design X v) ∉ Set.range (design X))
    (w : E) (hf : fits X v w) : w = v ∨ w = -v := by
  classical
  let s : ι → Bool := fun i => decide (design X w i = design X v i)
  have he : design X w = signedFields s (design X v) := by
    funext i
    rcases (fits_iff X v w h).mp hf i with hp|hp
    · simp [signedFields,s,hp]
    · simp [signedFields,s,hp,(field_ne_neg X v h i).symm]
  by_cases hs : ∀ i, s i = true
  · left
    apply hi
    rw [he]
    funext i
    simp [signedFields,hs]
  · obtain ⟨i,hi'⟩ := not_forall.mp hs
    have hz (j : ι) : s j ≠ true := by
      intro hj
      exact hm s ⟨i,j,by rwa [hj]⟩ ⟨w,he⟩
    right
    apply hi
    rw [he,map_neg]
    funext j
    simp [signedFields,hz]

end
end GaussianComparison.Attention.Shortcut
