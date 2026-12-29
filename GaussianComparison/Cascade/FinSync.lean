/-
Paper V, **`lem:finsync`**: approximate synchronization at finite depth.

If the statement fails there are systems whose defects tend to `0` while the left side exceeds `δ/4 + η`. The laws of their
replica arrays (`sysLaw`) live on the compact space `ArrT r`; an ultrafilter limit satisfies `ScalarGG`. `limit_bound` then
gives `δ Σ_l Var(𝖪¹²|J=l) ≤ δ/4` for the limit: with `A` the almost sure event of `fact:sync`, the infimum `κ_l^−` and the
supremum `κ_l^+` of `𝖪¹²` over `A ∩ {J = l}` satisfy `0 ≤ κ_0^− ≤ κ_0^+ ≤ κ_1^− ≤ ⋯ ≤ κ_r^+ ≤ 1`.
-/
import GaussianComparison.Cascade.ArrLim
import GaussianComparison.Cascade.Positivity

open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {r : ℕ}

lemma dl_pos' (r : ℕ) : 0 < dl r := by unfold dl; positivity

/-! ### `Ĵ` -/

lemma Jhat_symm (γ γ' : Leaf r) : Jhat γ γ' = Jhat γ' γ := by
  have : meet γ γ' = meet γ' γ := by unfold meet; congr 1; funext l; exact propext eq_comm
  unfold Jhat; rw [this]

lemma Jhat_mem (γ γ' : Leaf r) : Jhat γ γ' ∈ Jval r :=
  ⟨meet γ γ', by simpa using Nat.lt_succ_of_le (meet_le γ γ'), rfl⟩

lemma Jhat_eq_sum (γ γ' : Leaf r) : Jhat γ γ' = ∑ l ∈ range (r + 1), dl r * if anc γ l = anc γ' l then 1 else 0 := by
  have h : ∀ l ∈ range (r + 1), (dl r * if anc γ l = anc γ' l then (1 : ℝ) else 0) = if l ∈ range (meet γ γ' + 1) then dl r else 0 := fun l hl => by
    have hl' : l ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have := le_meet_iff hl' γ γ'
    by_cases h : anc γ l = anc γ' l
    · rw [if_pos h, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (this.2 h))), mul_one]
    · rw [if_neg h, if_neg fun hm => h (this.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))), mul_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.range_subset_range.2 (Nat.succ_le_succ (meet_le γ γ')))]
  simp [Jhat]

lemma ind_psd {α : Type*} [DecidableEq α] {N : ℕ} (f : Fin N → α) (c : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * if f i = f j then (1 : ℝ) else 0 := by
  have e : ∑ i, ∑ j, c i * c j * (if f i = f j then (1 : ℝ) else 0) = ∑ a ∈ univ.image f, (∑ i, if f i = a then c i else 0) ^ 2 := by
    simp only [pow_two, Finset.sum_mul_sum]
    symm
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Finset.sum_eq_single_of_mem (f i) (Finset.mem_image_of_mem f (mem_univ i)) fun a _ ha => by rw [if_neg (Ne.symm ha), zero_mul]]
    by_cases h : f i = f j
    · simp [h]
    · simp [h, Ne.symm h]
  rw [e]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma Jhat_gram (r : ℕ) : GramK (Jhat (r := r)) where
  symm := Jhat_symm
  psd N x c := by
    simp only [Jhat_eq_sum, Finset.mul_sum]
    have e : ∑ i, ∑ j, ∑ l ∈ range (r + 1), c i * c j * (dl r * if anc (x i) l = anc (x j) l then (1 : ℝ) else 0) =
        ∑ l ∈ range (r + 1), dl r * ∑ i, ∑ j, c i * c j * if anc (x i) l = anc (x j) l then (1 : ℝ) else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm' (s := range (r + 1)) (t := fun _ => univ) (s' := fun _ => range (r + 1)) (t' := univ) (by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (dl_pos' r).le (ind_psd _ c)
  diag γ := by
    have : meet γ γ = r := le_antisymm (meet_le _ _) ((le_meet_iff le_rfl _ _).2 rfl)
    unfold Jhat dl; rw [this]; field_simp

lemma GramK.abs_le {S : Type*} {K : S → S → ℝ} (h : GramK K) (x y : S) : |K x y| ≤ 1 := by
  have key : ∀ c : ℝ, 0 ≤ 1 + 2 * c * K x y + c ^ 2 := fun c => by
    have := h.psd 2 ![x, y] ![1, c]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h.diag, h.symm y x] at this
    linarith
  exact _root_.abs_le.2 ⟨by linarith [key 1], by linarith [key (-1)]⟩

/-! ### The law of the arrays of a system -/

/-- The tent function that is `1{J = l}` on the values of `Ĵ`. -/
def tent (r l : ℕ) (t : ℝ) : ℝ := max 0 (1 - |t - (l + 1) * dl r| / dl r)

lemma cont_tent (r l : ℕ) : Continuous (tent r l) := by unfold tent; fun_prop

lemma tent_val (r l l' : ℕ) : tent r l (((l' : ℝ) + 1) * dl r) = if l' = l then 1 else 0 := by
  have hd := dl_pos' r
  have e : |((l' : ℝ) + 1) * dl r - (l + 1) * dl r| / dl r = |(l' : ℝ) - l| := by
    rw [show ((l' : ℝ) + 1) * dl r - (l + 1) * dl r = (l' - l) * dl r by ring, abs_mul, abs_of_pos hd, mul_div_cancel_right₀ _ hd.ne']
  unfold tent; rw [e]
  by_cases h : l' = l
  · simp [h]
  · rw [if_neg h, max_eq_left]
    have : (1 : ℝ) ≤ |(l' : ℝ) - l| := by
      have h1 : (1 : ℤ) ≤ |(l' : ℤ) - l| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
      exact_mod_cast h1
    linarith

lemma tent_mem (r l : ℕ) (t : ℝ) : tent r l t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by have : 0 ≤ |t - (l + 1) * dl r| / dl r := div_nonneg (abs_nonneg _) (dl_pos' r).le
                                           linarith)⟩

section Sys

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
  {G : Ω → Measure (Leaf r × S)} (hG : Measurable G) (hp : ∀ ω, IsProbabilityMeasure (G ω)) {K : Ω → S → S → ℝ}
  (hKm : Measurable fun x : Ω × S × S => K x.1 x.2.1 x.2.2) (hK : ∀ ω, GramK (K ω))

/-- The pair of arrays of a sequence of replicas. -/
def arrOf (hK : ∀ ω, GramK (K ω)) (z : Ω × (ℕ → Leaf r × S)) : ArrT r :=
  ⟨fun j i i' => if j = 0 then ⟨K z.1 (z.2 i).2 (z.2 i').2, abs_le.1 ((hK z.1).abs_le _ _)⟩ else
      ⟨Jhat (z.2 i).1 (z.2 i').1, abs_le.1 ((Jhat_gram r).abs_le _ _)⟩,
    fun j i => by fin_cases j <;> simp [(hK z.1).diag, (Jhat_gram r).diag],
    fun j i i' => by
      fin_cases j
      · simpa using (hK z.1).symm _ _
      · simpa using Jhat_symm _ _,
    fun j N c => by
      fin_cases j
      · simpa using (hK z.1).psd N (fun i => (z.2 i).2) c
      · simpa using (Jhat_gram r).psd N (fun i => (z.2 i).1) c,
    fun i i' => by simpa using Jhat_mem _ _⟩

lemma ent_arrOf0 (z : Ω × (ℕ → Leaf r × S)) (i i' : ℕ) : ent 0 i i' (arrOf hK z) = K z.1 (z.2 i).2 (z.2 i').2 := by simp [ent, arrOf]

lemma ent_arrOf1 (z : Ω × (ℕ → Leaf r × S)) (i i' : ℕ) : ent 1 i i' (arrOf hK z) = Jhat (z.2 i).1 (z.2 i').1 := by simp [ent, arrOf]

lemma measurable_Jhat : Measurable fun x : Leaf r × Leaf r => Jhat x.1 x.2 := measurable_of_countable _

include hKm in
lemma measurable_arrOf : Measurable (arrOf (r := r) hK) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun i' => ?_)
  have h2 : ∀ i, Measurable fun z : Ω × (ℕ → Leaf r × S) => z.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  by_cases hj : j = 0
  · simp only [hj, if_true]
    exact (hKm.comp (measurable_fst.prodMk ((h2 i).snd.prodMk (h2 i').snd))).subtype_mk
  · simp only [hj, if_false]
    exact (measurable_Jhat.comp ((h2 i).fst.prodMk (h2 i').fst)).subtype_mk

/-- The law of the arrays. -/
def sysLaw : Measure (ArrT r) := (repLaw P hG hp).map (arrOf hK)

include hKm in
lemma sysLaw_prob : IsProbabilityMeasure (sysLaw P hG hp hK) := by unfold sysLaw; infer_instance

include hKm in
lemma integral_sys {s : ℕ} (g : ArrT r → ℝ) (hg : Continuous g) {F : Ω → (Fin s → Leaf r × S) → ℝ}
    (hF : Measurable (Function.uncurry F)) {B : ℝ} (hB : ∀ ω x, |F ω x| ≤ B)
    (h : ∀ z, g (arrOf hK z) = F z.1 fun i => z.2 i) : ∫ x, g x ∂sysLaw P hG hp hK = repE P G s F := by
  unfold sysLaw
  rw [integral_map (measurable_arrOf hKm hK).aemeasurable hg.measurable.aestronglyMeasurable, ← integral_rep P hG hp hF hB]
  exact integral_congr_ae (Eventually.of_forall h)

include hKm in
lemma sysLaw_swap (a b : ℕ) : (sysLaw P hG hp hK).map (swA a b) = sysLaw P hG hp hK := by
  have hA := measurable_arrOf (r := r) hKm hK
  have hm : Measurable fun z : Ω × (ℕ → Leaf r × S) => (z.1, fun i => z.2 (Equiv.swap a b i)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd)
  unfold sysLaw
  rw [Measure.map_map (cont_swA a b).measurable hA]
  have e : swA a b ∘ arrOf (r := r) hK = arrOf hK ∘ fun z => (z.1, fun i => z.2 (Equiv.swap a b i)) := by
    funext z; rfl
  rw [e, ← Measure.map_map hA hm, repLaw_swap]

lemma measurable_kerKJ (a0 b0 : ℕ) {Θ : Type} [MeasurableSpace Θ] {f : Θ → Ω} (hf : Measurable f) {x y : Θ → Leaf r × S}
    (hx : Measurable x) (hy : Measurable y) (hKm : Measurable fun x : Ω × S × S => K x.1 x.2.1 x.2.2) :
    Measurable fun θ => kerKJ K a0 b0 (f θ) (x θ) (y θ) :=
  ((hKm.comp (hf.prodMk (hx.snd.prodMk hy.snd))).pow_const _).mul ((measurable_Jhat.comp (hx.fst.prodMk hy.fst)).pow_const _)

include hKm in
/-- The defect of a system is the defect of its array law. -/
lemma gDef_eq (i : DIdx) (hs : 2 ≤ i.s) : gDef P G i.s (i.phi K) (kerKJ K i.a0 i.b0) = |ggL (sysLaw P hG hp hK) i| := by
  have k1 : ∀ ω (x y : Leaf r × S), |kerKJ K i.a0 i.b0 ω x y| ≤ 1 := fun ω x y => by
    unfold kerKJ; rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ((hK ω).abs_le _ _)) (by positivity) (pow_le_one₀ (abs_nonneg _) ((Jhat_gram r).abs_le _ _))
  have k1' : ∀ ω (x y : Leaf r × S) (a b : ℕ), |K ω x.2 y.2 ^ a * Jhat x.1 y.1 ^ b| ≤ 1 := fun ω x y a b => by
    rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ((hK ω).abs_le _ _)) (by positivity) (pow_le_one₀ (abs_nonneg _) ((Jhat_gram r).abs_le _ _))
  have p1 : ∀ ω (x : Fin i.s → Leaf r × S), |i.phi K ω x| ≤ 1 := fun ω x => by
    unfold DIdx.phi; rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => ?_
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ => k1' ω _ _ _ _
  have mφ : ∀ {Θ : Type} [MeasurableSpace Θ] {f : Θ → Ω} (hf : Measurable f) {x : Θ → Fin i.s → Leaf r × S} (hx : ∀ a, Measurable fun θ => x θ a),
      Measurable fun θ => i.phi K (f θ) (x θ) := fun {Θ} _ {f} hf {x} hx =>
    Finset.measurable_prod _ fun a _ => Finset.measurable_prod _ fun b _ => measurable_kerKJ _ _ hf (hx a) (hx b) hKm
  have cφ : Continuous fun x : ArrT r => ∏ a : Fin i.s, ∏ b : Fin i.s, ent 0 a b x ^ (i.e a b).1 * ent 1 a b x ^ (i.e a b).2 :=
    continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ((cont_ent 0 a b).pow _).mul ((cont_ent 1 a b).pow _)
  have cκ : ∀ ℓ, Continuous fun x : ArrT r => ent 0 0 ℓ x ^ i.a0 * ent 1 0 ℓ x ^ i.b0 := fun ℓ => ((cont_ent 0 0 ℓ).pow _).mul ((cont_ent 1 0 ℓ).pow _)
  have eφ : ∀ z : Ω × (ℕ → Leaf r × S), (∏ a : Fin i.s, ∏ b : Fin i.s, ent 0 a b (arrOf hK z) ^ (i.e a b).1 * ent 1 a b (arrOf hK z) ^ (i.e a b).2) =
      i.phi K z.1 fun a => z.2 a := fun z => by simp only [ent_arrOf0, ent_arrOf1]; rfl
  have eκ : ∀ ℓ (z : Ω × (ℕ → Leaf r × S)), ent 0 0 ℓ (arrOf hK z) ^ i.a0 * ent 1 0 ℓ (arrOf hK z) ^ i.b0 =
      kerKJ K i.a0 i.b0 z.1 (z.2 0) (z.2 ℓ) := fun ℓ z => by simp only [ent_arrOf0, ent_arrOf1]; rfl
  have b2 : ∀ {u v : ℝ}, |u| ≤ 1 → |v| ≤ 1 → |u * v| ≤ 1 := fun {u v} hu hv => by rw [abs_mul]; exact mul_le_one₀ hu (abs_nonneg _) hv
  have mx : ∀ {s : ℕ} (a : Fin s), Measurable fun θ : Ω × (Fin s → Leaf r × S) => θ.2 a := fun a => (measurable_pi_apply a).comp measurable_snd
  have t1 := integral_sys P hG hp hKm hK (s := i.s) _ cφ (F := i.phi K) (mφ measurable_fst fun a => mx a) p1 eφ
  have t2 := integral_sys P hG hp hKm hK (s := 2) _ (cκ 1) (F := fun ω x => kerKJ K i.a0 i.b0 ω (x 0) (x 1))
    (measurable_kerKJ _ _ measurable_fst (mx 0) (mx 1) hKm) (fun ω x => k1 _ _ _) (eκ 1)
  have t3 : ∀ ℓ : Fin (i.s + 1), ∫ x, (∏ a : Fin i.s, ∏ b : Fin i.s, ent 0 a b x ^ (i.e a b).1 * ent 1 a b x ^ (i.e a b).2) *
      (ent 0 0 ℓ x ^ i.a0 * ent 1 0 ℓ x ^ i.b0) ∂sysLaw P hG hp hK =
      repE P G (i.s + 1) fun ω x => i.phi K ω (fun a => x a.castSucc) * kerKJ K i.a0 i.b0 ω (x 0) (x ℓ) := fun ℓ =>
    integral_sys P hG hp hKm hK (s := i.s + 1) _ (cφ.mul (cκ ℓ))
      (F := fun ω x => i.phi K ω (fun a => x a.castSucc) * kerKJ K i.a0 i.b0 ω (x 0) (x ℓ))
      ((mφ measurable_fst fun a => mx a.castSucc).mul (measurable_kerKJ _ _ measurable_fst (mx 0) (mx ℓ) hKm))
      (fun ω x => b2 (p1 _ _) (k1 _ _ _)) fun z => congrArg₂ (· * ·) (eφ z) (eκ ℓ z)
  unfold gDef ggL
  dsimp only
  have e1 := t3 (Fin.last i.s)
  rw [Fin.val_last] at e1
  rw [t1, t2, e1]
  congr 3
  have hsum : ∀ g : ℕ → ℝ, ∑ ℓ ∈ Ico 1 i.s, g ℓ = ∑ a : Fin i.s, if (a : ℕ) = 0 then 0 else g a := fun g => by
    rw [Fin.sum_univ_eq_sum_range (fun a => if a = 0 then 0 else g a) i.s, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (show 0 < i.s by omega) (fun a => if a = 0 then 0 else g a), if_pos rfl, zero_add, zero_add]
    exact Finset.sum_congr rfl fun a ha => by rw [if_neg (by have := (Finset.mem_Ico.1 ha).1; omega)]
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : (a : ℕ) = 0
  · rw [if_pos ha, if_pos ha]
  · rw [if_neg ha, if_neg ha]; exact (t3 a.castSucc).symm

include hKm in
lemma sys_J (l : ℕ) : ∫ x, tent r l (ent 1 0 1 x) ∂sysLaw P hG hp hK =
    repE P G 2 fun _ x => if meet (x 0).1 (x 1).1 = l then 1 else 0 := by
  have mx : ∀ {s : ℕ} (a : Fin s), Measurable fun θ : Ω × (Fin s → Leaf r × S) => θ.2 a := fun a => (measurable_pi_apply a).comp measurable_snd
  have mj : Measurable fun x : Leaf r × Leaf r => if meet x.1 x.2 = l then (1 : ℝ) else 0 := measurable_of_countable _
  refine integral_sys P hG hp hKm hK (s := 2) _ ((cont_tent r l).comp (cont_ent 1 0 1)) (B := 1)
    (F := fun _ x => if meet (x 0).1 (x 1).1 = l then 1 else 0) (mj.comp ((mx 0).fst.prodMk (mx 1).fst))
    (fun ω x => by split_ifs <;> simp) fun z => ?_
  show tent r l (ent 1 0 1 (arrOf hK z)) = _
  rw [ent_arrOf1]; exact tent_val r l _

include hKm in
lemma sys_K (l m : ℕ) : ∫ x, tent r l (ent 1 0 1 x) * ent 0 0 1 x ^ m ∂sysLaw P hG hp hK =
    repE P G 2 fun ω x => if meet (x 0).1 (x 1).1 = l then K ω (x 0).2 (x 1).2 ^ m else 0 := by
  have mx : ∀ {s : ℕ} (a : Fin s), Measurable fun θ : Ω × (Fin s → Leaf r × S) => θ.2 a := fun a => (measurable_pi_apply a).comp measurable_snd
  have ms : MeasurableSet {x : Leaf r × Leaf r | meet x.1 x.2 = l} := Set.Countable.measurableSet (Set.to_countable _)
  refine integral_sys P hG hp hKm hK (s := 2) _ (((cont_tent r l).comp (cont_ent 1 0 1)).mul ((cont_ent 0 0 1).pow m)) (B := 1)
    (F := fun ω x => if meet (x 0).1 (x 1).1 = l then K ω (x 0).2 (x 1).2 ^ m else 0)
    (Measurable.ite (ms.preimage ((mx 0).fst.prodMk (mx 1).fst)) ((hKm.comp (measurable_fst.prodMk ((mx 0).snd.prodMk (mx 1).snd))).pow_const m)
      measurable_const) (fun ω x => by
        split_ifs
        · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ((hK ω).abs_le _ _)
        · simp) fun z => ?_
  show tent r l (ent 1 0 1 (arrOf hK z)) * ent 0 0 1 (arrOf hK z) ^ m = _
  rw [ent_arrOf1, ent_arrOf0]
  have := tent_val r l (meet (z.2 0).1 (z.2 1).1)
  unfold Jhat; rw [this]
  show _ = if meet (z.2 0).1 (z.2 1).1 = l then K z.1 (z.2 0).2 (z.2 1).2 ^ m else 0
  split_ifs <;> simp

end Sys

/-! ### The bound for the limit -/

/-- `Var(𝖪¹² | J = l)` for a law of arrays. -/
def cVar (ν : Measure (ArrT r)) (l : ℕ) : ℝ :=
  (∫ x, tent r l (ent 1 0 1 x) * ent 0 0 1 x ^ 2 ∂ν) / dl r - ((∫ x, tent r l (ent 1 0 1 x) * ent 0 0 1 x ^ 1 ∂ν) / dl r) ^ 2

theorem limit_bound (ν : Measure (ArrT r)) [IsProbabilityMeasure ν] (h : ∀ i : DIdx, 2 ≤ i.s → ggL ν i = 0)
    (hsw : ∀ a b, ν.map (swA a b) = ν) (hJ : ∀ l ≤ r, ∫ x, tent r l (ent 1 0 1 x) ∂ν = dl r) :
    dl r * ∑ l ∈ range (r + 1), cVar ν l ≤ dl r / 4 := by
  have hd := dl_pos' r
  have hS := scalarGG_of_mono ν h hsw
  have hpos := posFact ν 2 _ hS 0 0 1 zero_ne_one
  obtain ⟨Lf, hLf, hsy⟩ := syncFact ν 2 _ hS
  have h0 := hsy 0 0 1 zero_ne_one
  have h1 := hsy 1 0 1 zero_ne_one
  set A : Set (ArrT r) := {x | 0 ≤ ent 0 0 1 x ∧ ent 0 0 1 x = Lf 0 (∑ i, ent i 0 1 x) ∧ ent 1 0 1 x = Lf 1 (∑ i, ent i 0 1 x)}
  have hA : ∀ᵐ x ∂ν, x ∈ A := by filter_upwards [hpos, h0, h1] with x a b c using ⟨a, b, c⟩
  set V : ℕ → Set ℝ := fun l => (ent (r := r) 0 0 1) '' (A ∩ {x | ent 1 0 1 x = ((l : ℝ) + 1) * dl r})
  have hV01 : ∀ l, V l ⊆ Set.Icc 0 1 := by
    rintro l _ ⟨x, hx, rfl⟩
    exact ⟨hx.1.1, (abs_le.1 (ent_mem 0 0 1 x)).2⟩
  have hVlt : ∀ l l', l < l' → ∀ a ∈ V l, ∀ b ∈ V l', a ≤ b := by
    rintro l l' hl _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hj : ent 1 0 1 x < ent 1 0 1 y := by
      rw [hx.2, hy.2]
      have : (l : ℝ) < l' := by exact_mod_cast hl
      exact mul_lt_mul_of_pos_right (by linarith) hd
    rw [hx.1.2.2, hy.1.2.2] at hj
    rw [hx.1.2.1, hy.1.2.1]
    exact (hLf 0).1 ((hLf 1).1.reflect_lt hj).le
  have htent : ∀ x : ArrT r, ∀ l, tent r l (ent 1 0 1 x) ≠ 0 → ent 1 0 1 x = ((l : ℝ) + 1) * dl r := fun x l hx => by
    obtain ⟨l', -, hl'⟩ := x.2.2.2.2 0 1
    have e : ent 1 0 1 x = ((l' : ℝ) + 1) * dl r := hl'.symm
    rw [e, tent_val] at hx
    rw [e]; by_cases hll : l' = l
    · rw [hll]
    · exact absurd (if_neg hll) hx
  have hVne : ∀ l ≤ r, (V l).Nonempty := fun l hl => by
    by_contra hcon
    have hz : ∀ᵐ x ∂ν, tent r l (ent 1 0 1 x) = 0 := by
      filter_upwards [hA] with x hx
      by_contra hne
      exact hcon ⟨_, x, ⟨hx, htent x l hne⟩, rfl⟩
    have := hJ l hl
    rw [integral_congr_ae hz, integral_zero] at this
    exact hd.ne this
  have hbb : ∀ l, BddBelow (V l) := fun l => bddBelow_Icc.mono (hV01 l)
  have hba : ∀ l, BddAbove (V l) := fun l => bddAbove_Icc.mono (hV01 l)
  set lo : ℕ → ℝ := fun l => sInf (V l)
  set hi : ℕ → ℝ := fun l => sSup (V l)
  have hstep : ∀ l, l + 1 ≤ r → hi l ≤ lo (l + 1) := fun l hl =>
    csSup_le (hVne l (by omega)) fun a ha => le_csInf (hVne _ hl) fun b hb => hVlt l (l + 1) (Nat.lt_succ_self l) a ha b hb
  have hlh : ∀ l ≤ r, 0 ≤ lo l ∧ lo l ≤ hi l ∧ hi l ≤ 1 := fun l hl => by
    obtain ⟨a, ha⟩ := hVne l hl
    exact ⟨le_csInf ⟨a, ha⟩ fun b hb => (hV01 l hb).1, (csInf_le (hbb l) ha).trans (le_csSup (hba l) ha), csSup_le ⟨a, ha⟩ fun b hb => (hV01 l hb).2⟩
  -- the variance at one level
  have hvar : ∀ l ≤ r, cVar ν l ≤ (hi l - lo l) / 4 := fun l hl => by
    obtain ⟨g0, g1, g2⟩ := hlh l hl
    have ct := (cont_tent r l).comp (cont_ent (r := r) 1 0 1)
    have int : ∀ g : ArrT r → ℝ, Continuous g → Integrable g ν := fun g hg =>
      (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable ν
    have im : ∀ m, Integrable (fun x : ArrT r => tent r l (ent 1 0 1 x) * ent 0 0 1 x ^ m) ν := fun m => int _ (ct.mul ((cont_ent 0 0 1).pow m))
    have i0 : Integrable (fun x : ArrT r => tent r l (ent 1 0 1 x)) ν := int _ ct
    have hle : ∫ x, tent r l (ent 1 0 1 x) * ent 0 0 1 x ^ 2 ∂ν ≤
        (lo l + hi l) * (∫ x, tent r l (ent 1 0 1 x) * ent 0 0 1 x ^ 1 ∂ν) - lo l * hi l * dl r := by
      rw [← hJ l hl, ← integral_const_mul, ← integral_const_mul, ← integral_sub ((im 1).const_mul _) (i0.const_mul _)]
      refine integral_mono_ae (im 2) (((im 1).const_mul _).sub (i0.const_mul _)) ?_
      filter_upwards [hA] with x hx
      by_cases hne : tent r l (ent 1 0 1 x) = 0
      · simp [hne]
      · have hv : ent 0 0 1 x ∈ V l := ⟨x, ⟨hx, htent x l hne⟩, rfl⟩
        have a1 : lo l ≤ ent 0 0 1 x := csInf_le (hbb l) hv
        have a2 : ent 0 0 1 x ≤ hi l := le_csSup (hba l) hv
        have := mul_nonneg (tent_mem r l (ent 1 0 1 x)).1 (mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2))
        simp only [pow_one]
        nlinarith
    unfold cVar
    set m1 := ∫ x, tent r l (ent 1 0 1 x) * ent 0 0 1 x ^ 1 ∂ν
    have h2 : (∫ x, tent r l (ent 1 0 1 x) * ent 0 0 1 x ^ 2 ∂ν) / dl r ≤ (lo l + hi l) * (m1 / dl r) - lo l * hi l := by
      rw [div_le_iff₀ hd]
      have : ((lo l + hi l) * (m1 / dl r) - lo l * hi l) * dl r = (lo l + hi l) * m1 - lo l * hi l * dl r := by field_simp
      rw [this]; exact hle
    have h3 : (hi l - lo l) ^ 2 ≤ hi l - lo l := by nlinarith
    nlinarith [sq_nonneg (m1 / dl r - (lo l + hi l) / 2)]
  have htel : ∀ N ≤ r, ∑ l ∈ range (N + 1), (hi l - lo l) ≤ hi N - lo 0 := by
    intro N
    induction N with
    | zero => intro _; simp
    | succ N ih =>
      intro hN
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), hstep N hN]
  have hsum : ∑ l ∈ range (r + 1), cVar ν l ≤ 1 / 4 := by
    calc ∑ l ∈ range (r + 1), cVar ν l ≤ ∑ l ∈ range (r + 1), (hi l - lo l) / 4 :=
          Finset.sum_le_sum fun l hl => hvar l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
      _ = (∑ l ∈ range (r + 1), (hi l - lo l)) / 4 := by rw [Finset.sum_div]
      _ ≤ 1 / 4 := by linarith [htel r le_rfl, (hlh r le_rfl).2.2, (hlh 0 (Nat.zero_le _)).1]
  calc dl r * ∑ l ∈ range (r + 1), cVar ν l ≤ dl r * (1 / 4) := mul_le_mul_of_nonneg_left hsum hd.le
    _ = dl r / 4 := by ring

/-! ### Compactness -/

instance : Countable DIdx := by
  have : Function.Injective fun i : DIdx => (⟨i.s, i.e, i.a0, i.b0⟩ : Σ s : ℕ, (Fin s → Fin s → ℕ × ℕ) × ℕ × ℕ) := by
    rintro ⟨s, e, a, b⟩ ⟨s', e', a', b'⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  exact this.countable

lemma cont_integral {ν : ℕ → ProbabilityMeasure (ArrT r)} {ν₀ : ProbabilityMeasure (ArrT r)} {F : Filter ℕ}
    (h : Tendsto ν F (𝓝 ν₀)) {g : ArrT r → ℝ} (hg : Continuous g) :
    Tendsto (fun j => ∫ x, g x ∂(ν j : Measure (ArrT r))) F (𝓝 (∫ x, g x ∂(ν₀ : Measure (ArrT r)))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)

/-- **`lem:finsync`** (approximate synchronization at finite depth). For every `r` and `η > 0`
there are finitely many defects and `ε₀ > 0`, depending on `(r,η)` only, such that for every random Gibbs measure on
pairs `(γ, R)` with `E⟨1{J=l}⟩ = δ` whose defects sum to at most `ε₀`,
`δ Σ_l Var(𝖪¹² | J = l) ≤ δ/4 + η`. -/
theorem lem_finsync (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ T : Finset DIdx, (∀ i ∈ T, 2 ≤ i.s) ∧ ∃ ε₀ > 0, ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
      (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → Measure (Leaf r × S)), Measurable G →
      (∀ ω, IsProbabilityMeasure (G ω)) → ∀ K : Ω → S → S → ℝ,
      (Measurable fun x : Ω × S × S => K x.1 x.2.1 x.2.2) → (∀ ω, GramK (K ω)) →
      (∀ l ≤ r, repE P G 2 (fun _ x => if meet (x 0).1 (x 1).1 = l then 1 else 0) = dl r) →
      ∑ i ∈ T, gDef P G i.s (i.phi K) (kerKJ K i.a0 i.b0) ≤ ε₀ →
      dl r * ∑ l ∈ range (r + 1), condVarK P G K l ≤ dl r / 4 + η := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat DIdx
  have hfin : ∀ j : ℕ, {i : DIdx | 2 ≤ i.s ∧ enc i ≤ j}.Finite := fun j =>
    Set.Finite.subset (Set.Finite.preimage henc.injOn (Set.finite_Iic j)) fun i hi => hi.2
  -- a law of arrays for each `j`
  have hex : ∀ j : ℕ, ∃ ν : ProbabilityMeasure (ArrT r), (∀ a b, (ν : Measure (ArrT r)).map (swA a b) = ν) ∧
      (∀ l ≤ r, ∫ x, tent r l (ent 1 0 1 x) ∂(ν : Measure (ArrT r)) = dl r) ∧
      (∀ i : DIdx, 2 ≤ i.s → enc i ≤ j → |ggL (ν : Measure (ArrT r)) i| ≤ ((j : ℝ) + 1)⁻¹) ∧
      dl r / 4 + η < dl r * ∑ l ∈ range (r + 1), cVar (ν : Measure (ArrT r)) l := fun j => by
    obtain ⟨Ω, S, _, _, P, _, G, hG, hp, K, hKm, hK, hJ, hdef, hbig⟩ := hcon (hfin j).toFinset (fun i hi => ((hfin j).mem_toFinset.1 hi).1)
      ((j : ℝ) + 1)⁻¹ (by positivity)
    have hν := sysLaw_prob P hG hp hKm hK
    refine ⟨⟨sysLaw P hG hp hK, hν⟩, fun a b => sysLaw_swap P hG hp hKm hK a b, fun l hl => (sys_J P hG hp hKm hK l).trans (hJ l hl),
      fun i hi hij => ?_, ?_⟩
    · show |ggL (sysLaw P hG hp hK) i| ≤ _
      rw [← gDef_eq P hG hp hKm hK i hi]
      exact (Finset.single_le_sum (f := fun i : DIdx => gDef P G i.s (i.phi K) (kerKJ K i.a0 i.b0)) (fun _ _ => abs_nonneg _)
        ((hfin j).mem_toFinset.2 ⟨hi, hij⟩)).trans hdef
    · refine hbig.trans_le (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      show condVarK P G K l = cVar (sysLaw P hG hp hK) l
      unfold condVarK cVar
      rw [sys_K P hG hp hKm hK l 2, sys_K P hG hp hKm hK l 1]
      simp only [hJ l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)), pow_one]
  choose ν hsw hJ hgg hbig using hex
  -- an ultrafilter limit
  set 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨ν₀, -, hν₀⟩ := (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure (ArrT r)))).ultrafilter_le_nhds (𝒰.map ν) (by simp)
  have hlim : Tendsto ν 𝒰 (𝓝 ν₀) := hν₀
  have hint : ∀ {g : ArrT r → ℝ}, Continuous g → Tendsto (fun j => ∫ x, g x ∂(ν j : Measure (ArrT r))) 𝒰 (𝓝 (∫ x, g x ∂(ν₀ : Measure (ArrT r)))) :=
    fun hg => cont_integral hlim hg
  have hsw0 : ∀ a b, (ν₀ : Measure (ArrT r)).map (swA a b) = ν₀ := fun a b => by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (cont_swA a b).measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    refine tendsto_nhds_unique (hint (g.continuous.comp (cont_swA a b))) ((hint g.continuous).congr fun j => ?_)
    conv_lhs => rw [← hsw j a b]
    exact integral_map (cont_swA a b).measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable
  have hJ0 : ∀ l ≤ r, ∫ x, tent r l (ent 1 0 1 x) ∂(ν₀ : Measure (ArrT r)) = dl r := fun l hl =>
    tendsto_nhds_unique (hint ((cont_tent r l).comp (cont_ent 1 0 1))) (tendsto_const_nhds.congr fun j => (hJ j l hl).symm)
  have hgg0 : ∀ i : DIdx, 2 ≤ i.s → ggL (ν₀ : Measure (ArrT r)) i = 0 := fun i hi => by
    have cφ : Continuous fun x : ArrT r => ∏ a : Fin i.s, ∏ b : Fin i.s, ent 0 a b x ^ (i.e a b).1 * ent 1 a b x ^ (i.e a b).2 :=
      continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ((cont_ent 0 a b).pow _).mul ((cont_ent 1 a b).pow _)
    have cκ : ∀ ℓ, Continuous fun x : ArrT r => ent 0 0 ℓ x ^ i.a0 * ent 1 0 ℓ x ^ i.b0 := fun ℓ => ((cont_ent 0 0 ℓ).pow _).mul ((cont_ent 1 0 ℓ).pow _)
    have h1 : Tendsto (fun j => ggL (ν j : Measure (ArrT r)) i) 𝒰 (𝓝 (ggL (ν₀ : Measure (ArrT r)) i)) :=
      ((hint (cφ.mul (cκ i.s))).sub (((hint cφ).mul (hint (cκ 1))).const_mul _)).sub ((tendsto_finsetSum _ fun ℓ _ => hint (cφ.mul (cκ ℓ))).const_mul _)
    have h2 : Tendsto (fun j => ggL (ν j : Measure (ArrT r)) i) 𝒰 (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).mono_left hU)
      filter_upwards [hU (eventually_ge_atTop (enc i))] with j hj using hgg j i hi hj
    exact tendsto_nhds_unique h1 h2
  have hc : ∀ l, Tendsto (fun j => cVar (ν j : Measure (ArrT r)) l) 𝒰 (𝓝 (cVar (ν₀ : Measure (ArrT r)) l)) := fun l => by
    have c := fun m : ℕ => hint (((cont_tent r l).comp (cont_ent 1 0 1)).mul ((cont_ent 0 0 1).pow m))
    exact ((c 2).div_const _).sub (((c 1).div_const _).pow 2)
  have h3 := ge_of_tendsto ((tendsto_finsetSum (range (r + 1)) fun l _ => hc l).const_mul (dl r)) (Eventually.of_forall fun j => (hbig j).le)
  linarith [limit_bound (ν₀ : Measure (ArrT r)) hgg0 hsw0 hJ0]

end GaussianComparison.Cascade
