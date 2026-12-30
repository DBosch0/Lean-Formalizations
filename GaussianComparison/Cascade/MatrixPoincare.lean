import GaussianComparison.Cascade.MatrixBox

/-! The matrix-weighted Poincaré estimate on boxes, by successive elimination.
Only directions in s require a positive curvature lower bound. -/
open Matrix Finset
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw.Box
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
local notation "X" => J → ℝ
local notation "S" => C((X),ℝ)
local notation "V" => I → ℝ
local notation "M" => Matrix I I ℝ

omit [DecidableEq I] [DecidableEq J] in
private lemma emm (G : I → I → S) (x : X) (u : V) :
    (fun i => mm G u i x) = mat G x *ᵥ u := by
  funext i
  simp [mm,mat,mulVec,dotProduct,mul_comm,ContinuousMap.sum_apply]

omit [DecidableEq I] [DecidableEq J] in
private lemma edot (u : V) (b : I → S) (x : X) :
    dot u b x = u ⬝ᵥ (fun i => b i x) := by
  simp [dot,dotProduct,ContinuousMap.sum_apply]

omit [DecidableEq I] in
theorem test_of (G : I → I → S) (H : J → I → I → S) (K : J → J → I → I → S)
    (hs : ∀ x i j (u v : V), u ⬝ᵥ mat (K i j) x *ᵥ v = v ⬝ᵥ mat (K j i) x *ᵥ u)
    {is : List J} (hn : is.Nodup) (b : I → S) (d : J → I → S) (h : S)
    (he : ∀ x (u : J → (V)) (y : V),
      mat G x *ᵥ y = (fun i => b i x) + ∑ j ∈ is.toFinset, mat (H j) x *ᵥ u j →
      h x + 2 * (∑ j ∈ is.toFinset, u j ⬝ᵥ (fun i => d j i x)) +
        (∑ j ∈ is.toFinset, ∑ k ∈ is.toFinset, u j ⬝ᵥ mat (K j k) x *ᵥ u k) ≤
        y ⬝ᵥ mat G x *ᵥ y) :
    Test G H K is b d h := by
  induction is generalizing b d h with
  | nil =>
    rw [Test]
    intro x y hy
    simpa using he x 0 y (by simpa using hy)
  | cons j js ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hn
    rw [Test]
    intro v
    refine ih hn _ _ _ ?_
    intro x u y hy
    have hj' : j ∉ js.toFinset := by simpa
    let w := Function.update u j v
    have ew (k) (hk : k ∈ js.toFinset) : w k = u k :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    have ej : w j = v := Function.update_self _ _ _
    have es : (∑ k ∈ js.toFinset, mat (H k) x *ᵥ w k) =
        ∑ k ∈ js.toFinset, mat (H k) x *ᵥ u k :=
      sum_congr rfl fun k hk => by rw [ew k hk]
    have h1 := he x w y (by
      rw [List.toFinset_cons, sum_insert hj', ej, es, ← add_assoc]
      exact hy.trans (by rw [← emm]; rfl))
    simp only [List.toFinset_cons, sum_insert hj', ej, sum_add_distrib] at h1
    have e1 : (∑ k ∈ js.toFinset, w k ⬝ᵥ (fun i => d k i x)) =
        ∑ k ∈ js.toFinset, u k ⬝ᵥ (fun i => d k i x) :=
      sum_congr rfl fun k hk => by rw [ew k hk]
    have e2 : (∑ k ∈ js.toFinset, v ⬝ᵥ mat (K j k) x *ᵥ w k) =
        ∑ k ∈ js.toFinset, u k ⬝ᵥ mat (K k j) x *ᵥ v :=
      sum_congr rfl fun k hk => by rw [ew k hk, hs]
    have e3 : (∑ k ∈ js.toFinset, w k ⬝ᵥ mat (K k j) x *ᵥ v) =
        ∑ k ∈ js.toFinset, u k ⬝ᵥ mat (K k j) x *ᵥ v :=
      sum_congr rfl fun k hk => by rw [ew k hk]
    have e4 : (∑ k ∈ js.toFinset, ∑ l ∈ js.toFinset, w k ⬝ᵥ mat (K k l) x *ᵥ w l) =
        ∑ k ∈ js.toFinset, ∑ l ∈ js.toFinset, u k ⬝ᵥ mat (K k l) x *ᵥ u l :=
      sum_congr rfl fun k hk => sum_congr rfl fun l hl => by rw [ew k hk, ew l hl]
    rw [e1,e2,e3,e4] at h1
    have e5 (k : J) : (fun i => (d k + mm (K k j) v) i x) =
        (fun i => d k i x) + mat (K k j) x *ᵥ v := by rw [← emm]; rfl
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, edot, emm, e5,
      dotProduct_add, sum_add_distrib]
    linarith only [h1]

omit [DecidableEq I] [DecidableEq J] in
theorem symm (A : M) (h : A.IsHermitian) (u v : V) :
    u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  have e : Aᵀ = A := by simpa using h.eq
  rw [dotProduct_mulVec, ← e, vecMul_transpose, e, dotProduct_comm]

omit [DecidableEq I] [DecidableEq J] in
theorem square [Fintype J] {G : M} (hp : G.PosDef)
    (H : J → M) (hs : ∀ j, (H j).IsHermitian)
    (K : J → J → M) (s : Finset J) (f : V) (v u : J → (V)) (y : V)
    (hz : ∀ j ∉ s, v j = 0)
    (hy : G *ᵥ y = G *ᵥ f + ∑ j, H j *ᵥ u j)
    (curv : ∀ w : V, G *ᵥ w = ∑ j, H j *ᵥ u j →
      (∑ j ∈ s, u j ⬝ᵥ G *ᵥ u j) + (∑ j, ∑ k, u j ⬝ᵥ K j k *ᵥ u k) ≤ w ⬝ᵥ G *ᵥ w) :
    f ⬝ᵥ G *ᵥ f - (∑ j, v j ⬝ᵥ G *ᵥ v j) +
      2 * (∑ j, u j ⬝ᵥ (H j *ᵥ f + G *ᵥ v j)) +
      (∑ j, ∑ k, u j ⬝ᵥ K j k *ᵥ u k) ≤ y ⬝ᵥ G *ᵥ y := by
  have h := curv (y-f) (by rw [mulVec_sub,hy,add_sub_cancel_left])
  have eq := congrArg (fun z => f ⬝ᵥ z) hy
  simp only [dotProduct_add,dotProduct_sum] at eq
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,symm G hp.isHermitian y f] at h
  have est : 2 * (∑ j, u j ⬝ᵥ G *ᵥ v j) ≤ (∑ j ∈ s, u j ⬝ᵥ G *ᵥ u j) +
      (∑ j, v j ⬝ᵥ G *ᵥ v j) := by
    rw [← sum_subset (subset_univ s) (f := fun j => u j ⬝ᵥ G *ᵥ v j)
        (fun j _ hj => by simp [hz j hj]),
      ← sum_subset (subset_univ s) (f := fun j => v j ⬝ᵥ G *ᵥ v j)
        (fun j _ hj => by simp [hz j hj]), mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have h0 : 0 ≤ (u j-v j) ⬝ᵥ G *ᵥ (u j-v j) := by
      by_cases he : u j-v j = 0
      · simp [he]
      · simpa using (hp.dotProduct_mulVec_pos he).le
    rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,symm G hp.isHermitian (v j) (u j)] at h0
    linarith only [h0]
  simp only [dotProduct_add, sum_add_distrib, fun j => symm (H j) (hs j) (u j) f]
  linarith only [h,eq,est]

def energy (G : I → I → S) (v : (X) → (V)) (hv : Continuous v) : S :=
  ⟨fun x => v x ⬝ᵥ mat G x *ᵥ v x, by
    simp only [mat,mulVec,dotProduct,of_apply]
    fun_prop⟩

/-- Matrix-weighted Poincaré on a box. The hypothesis curv is the
contracted curvature inequality with the inverse written as a linear
system. The interval can be arbitrarily large. -/
theorem poincare [Fintype J] {l r : ℝ} (hl : l < r)
    (G : I → I → S) (H : J → I → I → S) (K : J → J → I → I → S)
    (hp : ∀ x, (mat G x).PosDef)
    (hg : ∀ j a b, Partial j (G a b) (H j a b))
    (hh : ∀ j k a b, Partial j (H k a b) (K j k a b))
    (hs : ∀ x j, (mat (H j) x).IsHermitian)
    (hm : ∀ x i j (u v : V), u ⬝ᵥ mat (K i j) x *ᵥ v = v ⬝ᵥ mat (K j i) x *ᵥ u)
    (s : Finset J)
    (curv : ∀ x (u : J → (V)) (w : V),
      mat G x *ᵥ w = ∑ j, mat (H j) x *ᵥ u j →
      (∑ j ∈ s, u j ⬝ᵥ mat G x *ᵥ u j) +
      (∑ j, ∑ k, u j ⬝ᵥ mat (K j k) x *ᵥ u k) ≤ w ⬝ᵥ mat G x *ᵥ w)
    (f : (X) → (V)) (df : J → (X) → (V))
    (cf : Continuous f) (cd : ∀ j, Continuous (df j))
    (hf : ∀ j (x : X) (t : ℝ), HasDerivAt (fun z => f (Function.update x j z))
      (df j (Function.update x j t)) t)
    (hz : ∀ j ∉ s, ∀ x, df j x = 0) (x : X) :
    ∃ c : V, integrate l r univ.toList
      (energy G (fun a => f a - c) (cf.sub continuous_const)) x ≤
      ∑ j, integrate l r univ.toList (energy G (df j) (cd j)) x := by
  let b (i : I) : S := ⟨fun a => (mat G a *ᵥ f a) i, by
    simp only [mat,mulVec,dotProduct,of_apply]; fun_prop⟩
  let d (j : J) (i : I) : S :=
    ⟨fun a => (mat (H j) a *ᵥ f a + mat G a *ᵥ df j a) i, by
      simp only [mat,mulVec,dotProduct,of_apply,Pi.add_apply]; fun_prop⟩
  let h := energy G f cf - ∑ j, energy G (df j) (cd j)
  have hb (j : J) (i : I) : Partial j (b i) (d j i) := by
    intro a t
    exact hasDerivAt_pi.mp (Interval.mv (G := fun z => mat G (Function.update a j z))
      (H := mat (H j) (Function.update a j t)) (fun m n => hg j m n a t) (hf j a t)) i
  have ht : Test G H K univ.toList b d h := by
    refine test_of G H K hm univ.nodup_toList b d h ?_
    intro a u y hy
    simp only [toList_toFinset] at hy ⊢
    simp only [h,ContinuousMap.sub_apply,ContinuousMap.sum_apply,energy,ContinuousMap.coe_mk]
    exact square (hp a) (fun j => mat (H j) a) (hs a) (fun j k => mat (K j k) a)
      s (f a) (fun j => df j a) u y (fun j hj => hz j hj a) hy (curv a u)
  obtain ⟨c,he,hh'⟩ := eliminate G H K hl hp hg hh univ.nodup_toList b d h hb ht x
  let L := integrate l r (univ : Finset J).toList
  have expand : energy G (fun a => f a - c) (cf.sub continuous_const) =
      energy G f cf - (2 : ℝ) • dot c b + dot c (mm G c) := by
    ext a
    simp only [energy,ContinuousMap.coe_mk,ContinuousMap.add_apply,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, edot, emm, b]
    rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,symm _ (hp a).isHermitian (f a) c]
    ring
  have e1 : L (dot c b) x = c ⬝ᵥ mat (fun i j => L (G i j)) x *ᵥ c := by
    rw [he]
    simp [dot,map_sum,ContinuousMap.sum_apply,dotProduct,L]
  have e2 : L (dot c (mm G c)) x = c ⬝ᵥ mat (fun i j => L (G i j)) x *ᵥ c := by
    simp [dot,mm,map_sum,ContinuousMap.sum_apply,dotProduct,mat,mulVec,mul_comm]
  refine ⟨c,?_⟩
  rw [expand]
  change L _ x ≤ ∑ j, L _ x
  change L h x ≤ c ⬝ᵥ mat (fun i j => L (G i j)) x *ᵥ c at hh'
  simp only [h,map_add,map_sub,map_sum,map_smul,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,e1,e2] at hh' ⊢
  linarith
end GaussianComparison.Cascade.FixedLaw.Box
