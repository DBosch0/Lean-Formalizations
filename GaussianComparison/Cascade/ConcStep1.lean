/-
Paper V, `thm:conc_k`, Step 1 of the proof (`app:conc`), in the recursive form of the cascade.

Given `𝒢_l`, two replicas are conditionally independent with the law `condB`. For a bounded vector `s(x) = (s_α(x))_α`
with conditional mean `M_l` (`Mv`) and conditional covariance `C_l` (`Cm`), and `q(x¹,x²) = Σ_α s_α(x¹) s_α(x²)`:
`Ẽ[(q − c)² | 𝒢_l] = tr C_l² + 2 M_lᵀ C_l M_l + (|M_l|² − c)²` (`condPair_qsq`).
-/
import GaussianComparison.Cascade.Skew

open Finset Real MeasureTheory Filter Topology Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

lemma OB.mono' {X : Type*} [MeasurableSpace X] {C D : ℝ} {g : X → ℝ} (hg : OB C g) (hCD : C ≤ D) : OB D g :=
  ⟨hg.1, fun x => (hg.2 x).trans hCD⟩

section Step1

variable {M S ι : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace S] [Fintype ι] [DecidableEq ι] {r : ℕ} {P : ℕ → Measure M}
  {H : Branch M r → S → ℝ} {K C₀ : ℝ} {π₀ : Measure S} [IsFiniteMeasure π₀]
  (h : HOK H K C₀) (hP : ExpMom P) (hπ₀ : π₀ ≠ 0) {sv : ι → Branch M r × S → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hsm : ∀ α, Measurable (sv α)) (hsB : ∀ x, ∑ α, sv α x ^ 2 ≤ B)
include h hP hπ₀ hB hsm hsB

/-- **Step 1, the conditional identity**: `Ẽ[(q − c)² | 𝒢_l] = tr C_l² + 2M_lᵀC_lM_l + (|M_l|² − c)²`. -/
theorem condPair_qsq {l : ℕ} (hl : l ≤ r) (c : ℝ) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => (∑ α, sv α x * sv α y - c) ^ 2) ω =
      ∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2 +
        2 * ∑ α, ∑ β, Mv P π₀ H sv l α ω * Cm P π₀ H sv l ω α β * Mv P π₀ H sv l β ω +
        (∑ α, Mv P π₀ H sv l α ω ^ 2 - c) ^ 2 := by
  have hs : ∀ α, OB √B (sv α) := fun α => sv_OB h hP hπ₀ hB hsm hsB α
  have hss : ∀ t : ι × ι, OB (√B * √B) fun x => sv t.1 x * sv t.2 x := fun t => (hs t.1).mul (hs t.2)
  have hss' : ∀ t : ι × ι, OB (√B * √B) fun x => sv t.1 x * sv t.2 x := hss
  -- the three pieces
  set F1 : Branch M r × S → Branch M r × S → ℝ := fun x y =>
    ∑ t ∈ (univ : Finset (ι × ι)), (1 : ℝ) * ((sv t.1 x * sv t.2 x) * (sv t.1 y * sv t.2 y))
  set F2 : Branch M r × S → Branch M r × S → ℝ := fun x y =>
    ∑ α ∈ (univ : Finset ι), (1 : ℝ) * (sv α x * sv α y)
  have e : (fun x y => (∑ α, sv α x * sv α y - c) ^ 2) = fun x y => (F1 x y + (-2 * c) * F2 x y) + c ^ 2 := by
    funext x y
    simp only [F1, F2, one_mul]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    have : (∑ α, sv α x * sv α y) ^ 2 = ∑ α, ∑ β, sv α x * sv β x * (sv α y * sv β y) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [sub_sq, this]; ring
  have pF1 : PB _ F1 := pb_sum_prod univ (fun _ => (1 : ℝ)) (fun t _ => hss t) (fun t _ => hss t)
  have pF2 : PB _ F2 := pb_sum_prod univ (fun _ => (1 : ℝ)) (fun α _ => hs α) (fun α _ => hs α)
  rw [e, h.condPair_add hP hπ₀ hl (pF1.add (pF2.const_mul _)) (PB.const _),
    h.condPair_add hP hπ₀ hl pF1 (pF2.const_mul _), h.condPair_const_mul hP hπ₀ hl pF2,
    h.condPair_const hP hπ₀ hl]
  have c1 : condPair P π₀ H l F1 ω = ∑ t ∈ (univ : Finset (ι × ι)), (1 : ℝ) *
      (Qv P π₀ H sv l t.1 t.2 ω * Qv P π₀ H sv l t.1 t.2 ω) :=
    condPair_sum_prod h hP hπ₀ univ _ (fun t _ => hss t) (fun t _ => hss t) ω
  have c2 : condPair P π₀ H l F2 ω = ∑ α ∈ (univ : Finset ι), (1 : ℝ) *
      (Mv P π₀ H sv l α ω * Mv P π₀ H sv l α ω) :=
    condPair_sum_prod h hP hπ₀ univ _ (fun α _ => hs α) (fun α _ => hs α) ω
  rw [c1, c2, ← Finset.univ_product_univ, Finset.sum_product]
  have hQ : ∀ α β, Qv P π₀ H sv l α β ω = Cm P π₀ H sv l ω α β + Mv P π₀ H sv l α ω * Mv P π₀ H sv l β ω :=
    fun α β => by simp only [Cm]; ring
  simp only [hQ, one_mul]
  set m := fun α => Mv P π₀ H sv l α ω
  set C := Cm P π₀ H sv l ω
  have e1 : ∑ α, ∑ β, (C α β + m α * m β) * (C α β + m α * m β) =
      ∑ α, ∑ β, C α β ^ 2 + 2 * ∑ α, ∑ β, m α * C α β * m β + (∑ α, m α ^ 2) ^ 2 := by
    have : (∑ α, m α ^ 2) ^ 2 = ∑ α, ∑ β, (m α * m β) * (m α * m β) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [this, Finset.mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [e1]
  have e2 : ∑ α, m α * m α = ∑ α, m α ^ 2 := Finset.sum_congr rfl fun α _ => by ring
  rw [e2]; ring

/-- **Step 1, the variable `L_l`**: on the shell `|s|² = d`, put `L_l(x) = d − |s(x) − M_l|²`. Then
`Ẽ[(L_l − c)² | 𝒢_l] = 4M_lᵀC_lM_l + (|M_l|² − c)²`. -/
theorem condB_Lsq {l : ℕ} (hl : l ≤ r) {d : ℝ} (hd : ∀ x, ∑ α, sv α x ^ 2 = d) (c : ℝ) (ω : Branch M r) :
    condB P π₀ H l (fun x => (d - ∑ α, (sv α x - Mv P π₀ H sv l α ω) ^ 2 - c) ^ 2) ω =
      4 * ∑ α, ∑ β, Mv P π₀ H sv l α ω * Cm P π₀ H sv l ω α β * Mv P π₀ H sv l β ω +
        (∑ α, Mv P π₀ H sv l α ω ^ 2 - c) ^ 2 := by
  classical
  set m := fun α => Mv P π₀ H sv l α ω
  set A := ∑ α, m α ^ 2 + c
  have hs : ∀ α, OB √B (sv α) := fun α => sv_OB h hP hπ₀ hB hsm hsB α
  let T := (ι × ι) ⊕ (ι ⊕ Unit)
  let w : T → ℝ := fun t => match t with
    | Sum.inl ab => 4 * (m ab.1 * m ab.2)
    | Sum.inr (Sum.inl a) => -4 * A * m a
    | Sum.inr (Sum.inr _) => A ^ 2
  let g : T → Branch M r × S → ℝ := fun t => match t with
    | Sum.inl ab => fun x => sv ab.1 x * sv ab.2 x
    | Sum.inr (Sum.inl a) => sv a
    | Sum.inr (Sum.inr _) => fun _ => 1
  have hg : ∀ t ∈ (univ : Finset T), Nice π₀ H (B + √B + 1) (g t) := fun t _ => by
    have hB1 : √B * √B ≤ B + √B + 1 := by rw [Real.mul_self_sqrt hB]; have := Real.sqrt_nonneg B; linarith
    rcases t with ab | a | u
    · exact (((hs ab.1).mul (hs ab.2)).mono' hB1).nice h
    · exact ((hs a).mono' (by have := Real.sqrt_nonneg B; linarith)).nice h
    · exact ((OB.const (1 : ℝ)).mono' (by have := Real.sqrt_nonneg B; simp; linarith)).nice h
  have e : (fun x => (d - ∑ α, (sv α x - m α) ^ 2 - c) ^ 2) = fun x => ∑ t ∈ (univ : Finset T), w t * g t x := by
    funext x
    have hL : d - ∑ α, (sv α x - m α) ^ 2 - c = 2 * ∑ α, m α * sv α x - A := by
      have : ∑ α, (sv α x - m α) ^ 2 = d - 2 * ∑ α, m α * sv α x + ∑ α, m α ^ 2 := by
        rw [← hd x, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α _ => by ring
      rw [this]; simp only [A]; ring
    rw [hL]
    simp only [T, w, g, Fintype.sum_sum_type, ← Finset.univ_product_univ, Finset.sum_product, Fintype.sum_unique]
    have : (∑ α, m α * sv α x) ^ 2 = ∑ α, ∑ β, m α * m β * (sv α x * sv β x) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have h2 : ∑ a, -4 * A * m a * sv a x = -4 * A * ∑ a, m a * sv a x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    have h1 : ∑ a, ∑ b, 4 * (m a * m b) * (sv a x * sv b x) = 4 * ∑ α, ∑ β, m α * m β * (sv α x * sv β x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
                                                                    exact Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2, ← this]; ring
  rw [show (fun x => (d - ∑ α, (sv α x - Mv P π₀ H sv l α ω) ^ 2 - c) ^ 2) =
    (fun x => (d - ∑ α, (sv α x - m α) ^ 2 - c) ^ 2) from rfl, e,
    condB_sum h.hK hP hπ₀ h.int (h.lfE_lip hπ₀) univ w hg l ω]
  simp only [T, w, g, Fintype.sum_sum_type, ← Finset.univ_product_univ, Finset.sum_product, Fintype.sum_unique,
    h.condB_const hP hπ₀ hl]
  have hQ : ∀ α β, condB P π₀ H l (fun x => sv α x * sv β x) ω = Cm P π₀ H sv l ω α β + m α * m β :=
    fun α β => by simp only [Cm, Qv, m, Mv]; ring
  have hM : ∀ α, condB P π₀ H l (sv α) ω = m α := fun α => rfl
  simp only [hQ, hM]
  set C := Cm P π₀ H sv l ω
  have e1 : ∑ a, ∑ b, 4 * (m a * m b) * (C a b + m a * m b) =
      4 * ∑ α, ∑ β, m α * C α β * m β + 4 * (∑ α, m α ^ 2) ^ 2 := by
    have : (∑ α, m α ^ 2) ^ 2 = ∑ α, ∑ β, (m α * m β) * (m α * m β) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [this]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have e2 : ∑ a, -4 * A * m a * m a = -4 * A * ∑ α, m α ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1, e2]; simp only [A]; ring

/-- **Step 1** (pointwise in the conditioning): `Ẽ[(q − c)² | 𝒢_l] ≤ tr C_l² + Ẽ[(L_l − c)² | 𝒢_l]`. -/
theorem step1_cond {l : ℕ} (hl : l ≤ r) {d : ℝ} (hd : ∀ x, ∑ α, sv α x ^ 2 = d) (c : ℝ) (ω : Branch M r) :
    condPair P π₀ H l (fun x y => (∑ α, sv α x * sv α y - c) ^ 2) ω ≤
      ∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2 +
        condB P π₀ H l (fun x => (d - ∑ α, (sv α x - Mv P π₀ H sv l α ω) ^ 2 - c) ^ 2) ω := by
  rw [condPair_qsq h hP hπ₀ hB hsm hsB hl c ω, condB_Lsq h hP hπ₀ hB hsm hsB hl hd c ω]
  have := (Hm_bounds h hP hπ₀ hB hsm hsB hl (fun α => Mv P π₀ H sv l α ω) ω).2.2.1
  simp only [qf] at this
  linarith

omit hB hsm hsB in
lemma oB_diag {l : ℕ} (hl : l ≤ r) {G : Branch M r → Branch M r × S → ℝ} (hGm : Measurable (Function.uncurry G))
    {Cb : ℝ} (hGb : ∀ ω x, |G ω x| ≤ Cb) : OB Cb fun ω => condB P π₀ H l (G ω) ω :=
  ⟨h.condB_meas_diag hP hπ₀ l hGm hGb, fun ω =>
    (h.condB_OB hP hπ₀ hl (g := G ω) ⟨hGm.comp measurable_prodMk_left, hGb ω⟩).2 ω⟩

lemma Lfun_meas {l : ℕ} (hl : l ≤ r) (d c : ℝ) :
    Measurable (Function.uncurry fun (ω : Branch M r) (x : Branch M r × S) =>
      (d - ∑ α, (sv α x - Mv P π₀ H sv l α ω) ^ 2 - c) ^ 2) := by
  have hMv : ∀ α, Measurable (Mv P π₀ H sv l α) := fun α => (Mv_OB h hP hπ₀ hB hsm hsB hl α).1
  have : ∀ α, Measurable fun z : Branch M r × (Branch M r × S) => (sv α z.2 - Mv P π₀ H sv l α z.1) ^ 2 :=
    fun α => (((hsm α).comp measurable_snd).sub ((hMv α).comp measurable_fst)).pow_const 2
  exact ((measurable_const.sub (Finset.measurable_sum _ fun α _ => this α)).sub measurable_const).pow_const 2

lemma Lfun_bd {l : ℕ} (hl : l ≤ r) (d c : ℝ) (ω : Branch M r) (x : Branch M r × S) :
    |(d - ∑ α, (sv α x - Mv P π₀ H sv l α ω) ^ 2 - c) ^ 2| ≤ (|d| + 4 * B + |c|) ^ 2 := by
  set m := fun α => Mv P π₀ H sv l α ω
  have h1 : ∑ α, (sv α x - m α) ^ 2 ≤ 4 * B := by
    have : ∀ α, (sv α x - m α) ^ 2 ≤ 2 * sv α x ^ 2 + 2 * m α ^ 2 := fun α => by
      nlinarith [sq_nonneg (sv α x + m α)]
    have hm : ∑ α, m α ^ 2 ≤ B := sum_Mv_sq_le h hP hπ₀ hB hsm hsB hl ω
    calc _ ≤ ∑ α, (2 * sv α x ^ 2 + 2 * m α ^ 2) := Finset.sum_le_sum fun α _ => this α
      _ = 2 * ∑ α, sv α x ^ 2 + 2 * ∑ α, m α ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 4 * B := by linarith [hsB x]
  have h0 : 0 ≤ ∑ α, (sv α x - m α) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg (sq_nonneg _)]
  have : |d - ∑ α, (sv α x - m α) ^ 2 - c| ≤ |d| + 4 * B + |c| := by
    refine (abs_sub _ _).trans ?_
    have := abs_sub d (∑ α, (sv α x - m α) ^ 2)
    rw [abs_of_nonneg h0] at this
    linarith
  calc _ = |d - ∑ α, (sv α x - m α) ^ 2 - c| ^ 2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2

/-- **Step 1 of `thm:conc_k`**, integrated: `E⟨(q − c)²⟩_l ≤ Ẽ tr C_l² + Ẽ(L_l − c)²`, where `Ẽ(L_l − c)²` is
`Ẽ[Ẽ[(L_l − c)² | 𝒢_l]]`. -/
theorem step1 {l : ℕ} (hl : l ≤ r) {d : ℝ} (hd : ∀ x, ∑ α, sv α x ^ 2 = d) (c : ℝ) :
    lev P π₀ H l (fun x y => (∑ α, sv α x * sv α y - c) ^ 2) ≤
      tlt P (lfE π₀ H) (fun ω => ∑ α, ∑ β, Cm P π₀ H sv l ω α β ^ 2) +
        tlt P (lfE π₀ H) (fun ω =>
          condB P π₀ H l (fun x => (d - ∑ α, (sv α x - Mv P π₀ H sv l α ω) ^ 2 - c) ^ 2) ω) := by
  have hs : ∀ α, OB √B (sv α) := fun α => sv_OB h hP hπ₀ hB hsm hsB α
  obtain ⟨Cq, pq⟩ : ∃ Cq, PB Cq fun x y => (∑ α, sv α x * sv α y - c) ^ 2 := by
    have h0 := (PB.sum univ fun α _ => (hs α).pair (hs α)).sub_const c
    exact ⟨_, by simpa only [pow_two] using h0.mul h0⟩
  have oL := h.condPair_OB hP hπ₀ hl pq
  obtain ⟨C1, oC⟩ := frob_OB h hP hπ₀ hB hsm hsB (X := Cm P π₀ H sv l) fun α β =>
    Cm_OB h hP hπ₀ hB hsm hsB hl α β
  have oG := oB_diag h hP hπ₀ hl (Lfun_meas h hP hπ₀ hB hsm hsB hl d c) (Lfun_bd h hP hπ₀ hB hsm hsB hl d c)
  rw [lev_eq_tlt, ← h.tlt_add hP hπ₀ oC oG]
  exact h.tlt_mono hP hπ₀ oL (oC.add oG) fun ω => step1_cond h hP hπ₀ hB hsm hsB hl hd c ω

/-! ### `eq:Ldiff` -/

/-- The martingale property of `M_l`: `Ẽ[M_{l'} | 𝒢_l] = M_l` for `l ≤ l'`. -/
lemma Mv_tower {l l' : ℕ} (hll : l ≤ l') (hl' : l' ≤ r) (α : ι) (ω : Branch M r) :
    dcond P (lfE π₀ H) l (Mv P π₀ H sv l' α) ω = Mv P π₀ H sv l α ω := by
  have ha := (sv_OB h hP hπ₀ hB hsm hsB α).av h hπ₀
  simp only [Mv, condB_eq]
  exact dcond_dcond h.hK hP (h.lfE_lip hπ₀) ha.1 ha.2 hll hl' ω

/-- `Ẽ[M_l M_{l'}] = Ẽ[M_l²]` for `l ≤ l'`. -/
lemma tlt_cross {l l' : ℕ} (hll : l ≤ l') (hl' : l' ≤ r) (α : ι) :
    tlt P (lfE π₀ H) (fun ω => Mv P π₀ H sv l α ω * Mv P π₀ H sv l' α ω) =
      tlt P (lfE π₀ H) (fun ω => Mv P π₀ H sv l α ω ^ 2) := by
  have hl : l ≤ r := hll.trans hl'
  have o1 := Mv_OB h hP hπ₀ hB hsm hsB hl α
  have o2 := Mv_OB h hP hπ₀ hB hsm hsB hl' α
  have tw : ∀ ω, dcond P (lfE π₀ H) l (fun η => Mv P π₀ H sv l α η * dcond P (lfE π₀ H) l (Mv P π₀ H sv l' α) η) ω =
      dcond P (lfE π₀ H) l (fun η => Mv P π₀ H sv l α η * Mv P π₀ H sv l' α η) ω := fun ω =>
    dcond_tower h.hK hP (h.lfE_lip hπ₀) (a := l) (i := l) (φ := Mv P π₀ H sv l' α) (ψ := Mv P π₀ H sv l α)
      (EGf.of_OB o1) (Mv_upTo h hP hπ₀ hB hsm hsB l α) o2.1 o2.2 le_rfl hl ω
  have e : (fun η => Mv P π₀ H sv l α η * dcond P (lfE π₀ H) l (Mv P π₀ H sv l' α) η) =
      fun η => Mv P π₀ H sv l α η ^ 2 := funext fun η => by rw [Mv_tower h hP hπ₀ hB hsm hsB hll hl' α η]; ring
  rw [e] at tw
  have s1 : OB (√B * √B) fun ω => Mv P π₀ H sv l α ω ^ 2 := by
    simpa only [pow_two] using o1.mul o1
  have t1 : tlt P (lfE π₀ H) (dcond P (lfE π₀ H) l fun η => Mv P π₀ H sv l α η * Mv P π₀ H sv l' α η) =
      tlt P (lfE π₀ H) (fun ω => Mv P π₀ H sv l α ω * Mv P π₀ H sv l' α ω) :=
    tlt_dcond h hP hπ₀ hB hsm hsB (o1.mul o2) hl
  have t2 : tlt P (lfE π₀ H) (dcond P (lfE π₀ H) l fun η => Mv P π₀ H sv l α η ^ 2) =
      tlt P (lfE π₀ H) (fun ω => Mv P π₀ H sv l α ω ^ 2) :=
    tlt_dcond h hP hπ₀ hB hsm hsB s1 hl
  have t3 : (dcond P (lfE π₀ H) l fun η => Mv P π₀ H sv l α η ^ 2) =
      dcond P (lfE π₀ H) l fun η => Mv P π₀ H sv l α η * Mv P π₀ H sv l' α η := funext tw
  rw [← t1, ← t2, t3]

/-- `Ẽ(M_{l'} − M_l)² = Ẽ M_{l'}² − Ẽ M_l²` for `l ≤ l'`. -/
lemma tlt_Mdiff {l l' : ℕ} (hll : l ≤ l') (hl' : l' ≤ r) (α : ι) :
    tlt P (lfE π₀ H) (fun ω => (Mv P π₀ H sv l' α ω - Mv P π₀ H sv l α ω) ^ 2) =
      tlt P (lfE π₀ H) (fun ω => Mv P π₀ H sv l' α ω ^ 2) - tlt P (lfE π₀ H) (fun ω => Mv P π₀ H sv l α ω ^ 2) := by
  have hl : l ≤ r := hll.trans hl'
  have o1 := Mv_OB h hP hπ₀ hB hsm hsB hl α
  have o2 := Mv_OB h hP hπ₀ hB hsm hsB hl' α
  have s1 : OB (√B * √B) fun ω => Mv P π₀ H sv l α ω ^ 2 := by simpa [pow_two] using o1.mul o1
  have s2 : OB (√B * √B) fun ω => Mv P π₀ H sv l' α ω ^ 2 := by simpa [pow_two] using o2.mul o2
  have e : (fun ω => (Mv P π₀ H sv l' α ω - Mv P π₀ H sv l α ω) ^ 2) = fun ω =>
      (Mv P π₀ H sv l' α ω ^ 2 + (-2) * (Mv P π₀ H sv l α ω * Mv P π₀ H sv l' α ω)) + Mv P π₀ H sv l α ω ^ 2 :=
    funext fun ω => by ring
  rw [e, h.tlt_add hP hπ₀ (s2.add ((o1.mul o2).const_mul _)) s1, h.tlt_add hP hπ₀ s2 ((o1.mul o2).const_mul _),
    tlt_const_mul, tlt_cross h hP hπ₀ hB hsm hsB hll hl' α]
  ring

/-- The variable `L_l(x) = d − |s(x) − M_l|²` of Step 1, as a function of one replica. -/
def Lf (P : ℕ → Measure M) (π₀ : Measure S) (H : Branch M r → S → ℝ) (sv : ι → Branch M r × S → ℝ) (d : ℝ) (l : ℕ)
    (x : Branch M r × S) : ℝ :=
  d - ∑ α, (sv α x - Mv P π₀ H sv l α x.1) ^ 2

omit hB in
/-- Pointwise part of `eq:Ldiff`: `(L_l − L_{l'})² ≤ 16 d |M_l − M_{l'}|²`, and `−3d ≤ L_l ≤ d`. -/
lemma Lf_bounds {d : ℝ} (hd : ∀ x, ∑ α, sv α x ^ 2 = d) (hMd : ∀ l ≤ r, ∀ ω, ∑ α, Mv P π₀ H sv l α ω ^ 2 ≤ d)
    {l l' : ℕ} (hl : l ≤ r) (hl' : l' ≤ r) (x : Branch M r × S) :
    (Lf P π₀ H sv d l x - Lf P π₀ H sv d l' x) ^ 2 ≤
        16 * d * ∑ α, (Mv P π₀ H sv l' α x.1 - Mv P π₀ H sv l α x.1) ^ 2 ∧
      -3 * d ≤ Lf P π₀ H sv d l x ∧ Lf P π₀ H sv d l x ≤ d := by
  set m := fun α => Mv P π₀ H sv l α x.1
  set m' := fun α => Mv P π₀ H sv l' α x.1
  have hm := hMd l hl x.1
  have hm' := hMd l' hl' x.1
  have e : Lf P π₀ H sv d l x - Lf P π₀ H sv d l' x = ∑ α, (m' α - m α) * (m α + m' α - 2 * sv α x) := by
    simp only [Lf, m, m', ← Finset.sum_sub_distrib]
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have hb : ∑ α, (m α + m' α - 2 * sv α x) ^ 2 ≤ 16 * d := by
    have : ∀ α, (m α + m' α - 2 * sv α x) ^ 2 ≤ 4 * m α ^ 2 + 4 * m' α ^ 2 + 8 * sv α x ^ 2 := fun α => by
      nlinarith [sq_nonneg (m α - m' α), sq_nonneg (m α + m' α + 2 * sv α x), sq_nonneg (m α + 2 * sv α x),
        sq_nonneg (m' α + 2 * sv α x)]
    calc _ ≤ ∑ α, (4 * m α ^ 2 + 4 * m' α ^ 2 + 8 * sv α x ^ 2) := Finset.sum_le_sum fun α _ => this α
      _ = 4 * ∑ α, m α ^ 2 + 4 * ∑ α, m' α ^ 2 + 8 * ∑ α, sv α x ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 16 * d := by rw [hd x]; linarith
  have h0 : 0 ≤ ∑ α, (sv α x - m α) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∑ α, (sv α x - m α) ^ 2 ≤ 4 * d := by
    have : ∀ α, (sv α x - m α) ^ 2 ≤ 2 * sv α x ^ 2 + 2 * m α ^ 2 := fun α => by
      nlinarith [sq_nonneg (sv α x + m α)]
    calc _ ≤ ∑ α, (2 * sv α x ^ 2 + 2 * m α ^ 2) := Finset.sum_le_sum fun α _ => this α
      _ = 2 * ∑ α, sv α x ^ 2 + 2 * ∑ α, m α ^ 2 := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 4 * d := by rw [hd x]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h4 : 0 ≤ ∑ α, (m' α - m α) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hb h4]
  · simp only [Lf]; linarith
  · simp only [Lf]; linarith

/-- **`eq:Ldiff`**: on the shell `|s|² = d` (with `B = d`), for `l ≤ l' ≤ r`,
`Ẽ(L_l − L_{l'})² ≤ 16 d (g_{l'} − g_l)`, `g_l = Ẽ|M_l|²`. -/
theorem Ldiff {d : ℝ} (hd : ∀ x, ∑ α, sv α x ^ 2 = d) (hBd : B = d) {l l' : ℕ} (hll : l ≤ l') (hl' : l' ≤ r) :
    tlt P (lfE π₀ H) (av π₀ H fun x => (Lf P π₀ H sv d l x - Lf P π₀ H sv d l' x) ^ 2) ≤
      16 * d * (tlt P (lfE π₀ H) (fun ω => ∑ α, Mv P π₀ H sv l' α ω ^ 2) -
        tlt P (lfE π₀ H) (fun ω => ∑ α, Mv P π₀ H sv l α ω ^ 2)) := by
  have hl : l ≤ r := hll.trans hl'
  have hMd : ∀ a ≤ r, ∀ ω, ∑ α, Mv P π₀ H sv a α ω ^ 2 ≤ d := fun a ha ω =>
    hBd ▸ sum_Mv_sq_le h hP hπ₀ hB hsm hsB ha ω
  have o1 : ∀ α, OB √B (Mv P π₀ H sv l α) := fun α => Mv_OB h hP hπ₀ hB hsm hsB hl α
  have o2 : ∀ α, OB √B (Mv P π₀ H sv l' α) := fun α => Mv_OB h hP hπ₀ hB hsm hsB hl' α
  -- the observable
  have hLm : ∀ a ≤ r, Measurable (Lf P π₀ H sv d a) := fun a ha =>
    measurable_const.sub (Finset.measurable_sum _ fun α _ =>
      ((hsm α).sub ((Mv_OB h hP hπ₀ hB hsm hsB ha α).1.comp measurable_fst)).pow_const 2)
  have hLb : ∀ a ≤ r, ∀ x, |Lf P π₀ H sv d a x| ≤ 3 * d := fun a ha x => by
    obtain ⟨-, h1, h2⟩ := Lf_bounds h hP hπ₀ hsm hsB hd hMd ha ha x
    have : 0 ≤ d := by rw [← hd x]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_le]; constructor <;> linarith
  have oD : OB ((3 * d + 3 * d) * (3 * d + 3 * d)) fun x => (Lf P π₀ H sv d l x - Lf P π₀ H sv d l' x) ^ 2 := by
    have hD : OB (3 * d + 3 * d) fun x => Lf P π₀ H sv d l x - Lf P π₀ H sv d l' x :=
      ⟨(hLm l hl).sub (hLm l' hl'), fun x => (abs_sub _ _).trans (add_le_add (hLb l hl x) (hLb l' hl' x))⟩
    simpa only [pow_two] using hD.mul hD
  have oA := oD.av h hπ₀
  have oS : ∀ α, OB ((√B + √B) * (√B + √B)) fun ω => (Mv P π₀ H sv l' α ω - Mv P π₀ H sv l α ω) ^ 2 := fun α => by
    have h1 : OB (√B + √B) fun ω => Mv P π₀ H sv l' α ω - Mv P π₀ H sv l α ω :=
      ⟨(o2 α).1.sub (o1 α).1, fun ω => (abs_sub _ _).trans (add_le_add ((o2 α).2 ω) ((o1 α).2 ω))⟩
    simpa only [pow_two] using h1.mul h1
  have oR : OB _ fun ω => 16 * d * ∑ α, (Mv P π₀ H sv l' α ω - Mv P π₀ H sv l α ω) ^ 2 :=
    (OB.sum univ fun α _ => oS α).const_mul (16 * d)
  -- pointwise
  have hpt : ∀ ω, av π₀ H (fun x => (Lf P π₀ H sv d l x - Lf P π₀ H sv d l' x) ^ 2) ω ≤
      16 * d * ∑ α, (Mv P π₀ H sv l' α ω - Mv P π₀ H sv l α ω) ^ 2 := fun ω => by
    have := tilted_prob hπ₀ h.int ω
    unfold av
    calc ∫ s, (Lf P π₀ H sv d l (ω, s) - Lf P π₀ H sv d l' (ω, s)) ^ 2 ∂π₀.tilted (H ω)
        ≤ ∫ s, 16 * d * ∑ α, (Mv P π₀ H sv l' α ω - Mv P π₀ H sv l α ω) ^ 2 ∂π₀.tilted (H ω) :=
          integral_mono_of_nonneg (Eventually.of_forall fun s => sq_nonneg _) (integrable_const _)
            (Eventually.of_forall fun s => (Lf_bounds h hP hπ₀ hsm hsB hd hMd hl hl' (ω, s)).1)
      _ = _ := by simp
  refine (h.tlt_mono hP hπ₀ oA oR hpt).trans (le_of_eq ?_)
  rw [tlt_const_mul, tlt_sum_EG h.hK hP (h.lfE_lip hπ₀) univ (fun α _ => EG.of_OB (oS α)),
    tlt_sum_EG h.hK hP (h.lfE_lip hπ₀) univ (fun α _ => EG.of_OB (by simpa only [pow_two] using (o2 α).mul (o2 α))),
    tlt_sum_EG h.hK hP (h.lfE_lip hπ₀) univ (fun α _ => EG.of_OB (by simpa only [pow_two] using (o1 α).mul (o1 α))),
    ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun α _ => tlt_Mdiff h hP hπ₀ hB hsm hsB hll hl' α

end Step1

end GaussianComparison.Cascade
