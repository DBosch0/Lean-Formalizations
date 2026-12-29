/-
Paper V, `cor:statbound` (stationary upper bound), from `thm:matrix_typeall` (b): the soft minimum over `Λ^p` is at
most the one over a type class, and the ground state is at most the soft minimum.
-/
import GaussianComparison.Cascade.TypeAllC
import GaussianComparison.Cascade.TypeMod

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k m : ℕ}

/-! ### Types near a given law -/

lemma exists_fun_card (N : Fin m → ℕ) (h : ∑ x, N x = p) :
    ∃ c : Fin p → Fin m, ∀ x, ((univ.filter fun i => c i = x).card : ℕ) = N x := by
  set e : Fin p ≃ (Σ x, Fin (N x)) := (finCongr h.symm).trans finSigmaFinEquiv.symm
  refine ⟨fun i => (e i).1, fun x => ?_⟩
  have h1 : (univ.filter fun i => (e i).1 = x).card = (univ.filter fun s : (Σ x, Fin (N x)) => s.1 = x).card :=
    Finset.card_bij (fun i _ => e i) (fun i hi => by simpa using hi) (fun i _ i' _ h => e.injective h)
      (fun s hs => ⟨e.symm s, by simpa using hs, by simp⟩)
  rw [h1]
  have h2 : (univ.filter fun s : (Σ x, Fin (N x)) => s.1 = x) = (univ : Finset (Fin (N x))).map
      ⟨fun i => ⟨x, i⟩, fun i i' h => by simpa using h⟩ := by
    ext ⟨y, i⟩
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩; exact (Sigma.mk.inj_iff.1 hj).1.symm
  rw [h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every law is within `m/p` of a type of `Λ^p`. -/
lemma exists_type_near (hm : 0 < m) (hp : 0 < p) {ν : Fin m → ℝ} (hν : ν ∈ stdSimplex ℝ (Fin m)) :
    ∃ ν', IsType p ν' ∧ ∀ x, |ν' x - ν x| ≤ m / p := by
  classical
  set x₀ : Fin m := ⟨0, hm⟩
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  set fl : Fin m → ℕ := fun y => ⌊(p : ℝ) * ν y⌋₊
  have hfl : ∀ y, (fl y : ℝ) ≤ p * ν y := fun y => Nat.floor_le (mul_nonneg hpr.le (hν.1 y))
  have hfl' : ∀ y, (p : ℝ) * ν y < fl y + 1 := fun y => Nat.lt_floor_add_one _
  set S := ∑ y ∈ univ.erase x₀, fl y
  have hS : (S : ℝ) ≤ p := by
    push_cast [S]
    calc ∑ y ∈ univ.erase x₀, (fl y : ℝ) ≤ ∑ y ∈ univ.erase x₀, (p : ℝ) * ν y := Finset.sum_le_sum fun y _ => hfl y
      _ ≤ ∑ y, (p : ℝ) * ν y := Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun y _ _ => mul_nonneg hpr.le (hν.1 y)
      _ = p := by rw [← Finset.mul_sum, hν.2, mul_one]
  have hSp : S ≤ p := by exact_mod_cast hS
  set N : Fin m → ℕ := fun y => if y = x₀ then p - S else fl y
  have hN : ∑ x, N x = p := by
    rw [← Finset.add_sum_erase _ _ (mem_univ x₀)]
    have : ∑ x ∈ univ.erase x₀, N x = S := Finset.sum_congr rfl fun y hy => by simp [N, ne_of_mem_erase hy]
    rw [this]; simp [N, Nat.sub_add_cancel hSp]
  obtain ⟨c, hc⟩ := exists_fun_card N hN
  refine ⟨typ c, ⟨c, rfl⟩, fun x => ?_⟩
  have htyp : typ c x = (N x : ℝ) / p := by rw [typ, hc x]
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have key : |((N x : ℕ) : ℝ) - p * ν x| ≤ m := by
    by_cases hx : x = x₀
    · subst hx
      have e1 : ((N x₀ : ℕ) : ℝ) = p - S := by simp only [N, if_true]; push_cast [Nat.cast_sub hSp]; ring
      have e2 : (p : ℝ) - S - p * ν x₀ = ∑ y ∈ univ.erase x₀, ((p : ℝ) * ν y - fl y) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have : ∑ y ∈ univ.erase x₀, ν y = 1 - ν x₀ := by
          rw [← hν.2, ← Finset.add_sum_erase _ _ (mem_univ x₀)]; ring
        rw [this]; push_cast [S]; ring
      have h0 : 0 ≤ ∑ y ∈ univ.erase x₀, ((p : ℝ) * ν y - fl y) :=
        Finset.sum_nonneg fun y _ => by linarith [hfl y]
      have h1 : ∑ y ∈ univ.erase x₀, ((p : ℝ) * ν y - fl y) ≤ m := by
        calc _ ≤ ∑ _y ∈ univ.erase x₀, (1 : ℝ) := Finset.sum_le_sum fun y _ => by linarith [hfl' y]
          _ ≤ ∑ _y : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => zero_le_one
          _ = m := by simp
      rw [e1, e2, abs_le]; constructor <;> linarith
    · have e1 : ((N x : ℕ) : ℝ) = fl x := by simp [N, hx]
      rw [e1, abs_le]; constructor <;> linarith [hfl x, hfl' x]
  rw [htyp, show ((N x : ℕ) : ℝ) / p - ν x = (((N x : ℕ) : ℝ) - p * ν x) / p by field_simp, abs_div,
    abs_of_pos hpr]
  exact div_le_div_of_nonneg_right key hpr.le

/-- Types `ν_p → ν` along a sequence of sizes `p → ∞`. -/
lemma exists_types_tendsto (hm : 0 < m) {p : ℕ → ℕ} (hp : ∀ j, 0 < p j) (hpt : Tendsto p atTop atTop) {ν : Fin m → ℝ}
    (hν : ν ∈ stdSimplex ℝ (Fin m)) :
    ∃ νp : ℕ → Fin m → ℝ, (∀ j, IsType (p j) (νp j)) ∧ Tendsto νp atTop (𝓝 ν) := by
  choose νp hνp hd using fun j => exists_type_near hm (hp j) hν
  refine ⟨νp, hνp, tendsto_pi_nhds.2 fun x => ?_⟩
  have h0 : Tendsto (fun j => (m : ℝ) / p j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hpt)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun j => norm_nonneg _) (fun j => by rw [Real.norm_eq_abs]; exact hd j x) h0

/-! ### Soft minima over `Λ^p` and over type classes -/

/-- The partition function over all of `Λ^p`. -/
def Zall (μ : Fin m → ℝ) (E : (Fin p → Fin m) → ℝ) : ℝ := ∑ c, (∏ i, μ (c i)) * exp (E c)

lemma integral_prodM {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (g : Mat p k → ℝ) :
    ∫ R, g R ∂prodM p V μ = ∑ c, (∏ i, μ (c i)) * g (rowsV V c) := by
  have := integral_sum_smul_dirac (X := Mat p k) (univ : Finset (Fin p → Fin m)) (fun c => ∏ i, μ (c i))
    (fun c => Finset.prod_nonneg fun i _ => hμ _) (rowsV V) g
  exact this

lemma Fmu_eq {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (lam : ℝ) (u : (Fin k → ℝ) → ℝ) :
    Fmu n p lam V μ u = -(lam * n)⁻¹ * ∫ ω, log (Zall μ (Eng n lam u V ω)) ∂gam n p k := by
  simp only [Fmu, Sys.FF]
  congr 2; funext ω
  rw [integral_prodM hμ]; rfl

lemma sum_prod_weights {μ : Fin m → ℝ} (hsum : ∑ x, μ x = 1) : ∑ c : Fin p → Fin m, ∏ i, μ (c i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin p) x => μ x)]; simp [hsum]

lemma Zty_le_Zall {μ : Fin m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (E : (Fin p → Fin m) → ℝ) (ν : Fin m → ℝ) :
    Zty μ E ν ≤ Zall μ E :=
  Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hμ _) (exp_pos _).le

/-- The setting: a finite `Λ`, a loss with the bound of `loss_bound`. -/
structure SBSet (n p : ℕ) (V : Fin m → Fin k → ℝ) (μ : Fin m → ℝ) (u : (Fin k → ℝ) → ℝ) (a b : ℝ) : Prop where
  hn : 0 < n
  hp : 0 < p
  hV : FinSet V μ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hu : Continuous u
  hab : ∀ (Y Y' : Mat n k), |sepPhi n u Y - sepPhi n u Y'| ≤
    a * √(n : ℝ) * √(frob (Y - Y') (Y - Y')) + b * √(frob (Y - Y') (Y - Y')) * √(frob (Y + Y') (Y + Y'))

variable {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} {u : (Fin k → ℝ) → ℝ} {a b lam : ℝ}

lemma SBSet.const_type (h : SBSet n p V μ u a b) : IsType p (typ fun _ : Fin p => (⟨0, h.hV.ne⟩ : Fin m)) :=
  ⟨_, rfl⟩

lemma SBSet.Zall_le (h : SBSet n p V μ u a b) (hlam : 0 < lam) (ω : Noise n p k → ℝ) :
    Zall μ (Eng n lam u V ω) ≤ exp (lam * Bnd n u V a b ω) := by
  calc Zall μ (Eng n lam u V ω) ≤ ∑ c : Fin p → Fin m, (∏ i, μ (c i)) * exp (lam * Bnd n u V a b ω) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (le_of_abs_le (Eng_abs_le h.hp h.ha h.hb h.hab hlam V ω c)))
          (Finset.prod_nonneg fun i _ => (h.hV.pos _).le)
    _ = _ := by rw [← Finset.sum_mul, sum_prod_weights h.hV.sum, one_mul]

lemma SBSet.logZall_integrable (h : SBSet n p V μ u a b) (hlam : 0 < lam) :
    Integrable (fun ω => log (Zall μ (Eng n lam u V ω))) (gam n p k) := by
  have hpos := h.hV.pos
  have hT := h.const_type
  have hI := logZ_integrable h.hn h.hp h.hu h.ha h.hb h.hab hlam V hpos hT
  have hcont : Continuous fun ω : Noise n p k → ℝ => Zall μ (Eng n lam u V ω) := by
    unfold Zall
    exact continuous_finsetSum _ fun c _ => continuous_const.mul ((Eng_cont h.hu n lam V c).rexp)
  have hZ0 : ∀ ω : Noise n p k → ℝ, 0 < Zty μ (Eng n lam u V ω) (typ fun _ : Fin p => (⟨0, h.hV.ne⟩ : Fin m)) :=
    fun ω => Zty_pos hpos _ hT
  have hZ : ∀ ω : Noise n p k → ℝ, 0 < Zall μ (Eng n lam u V ω) := fun ω =>
    (hZ0 ω).trans_le (Zty_le_Zall (fun x => (hpos x).le) _ _)
  refine (hI.norm.add ((Bnd_integrable h.hn h.hp u V a b).const_mul lam)).mono'
    (hcont.log fun ω => (hZ ω).ne').aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have l1 := Real.log_le_log (hZ0 ω) (Zty_le_Zall (fun x => (hpos x).le) (Eng n lam u V ω) _)
  have l2 := Real.log_le_log (hZ ω) (h.Zall_le hlam ω)
  rw [Real.log_exp] at l2
  have hB : 0 ≤ lam * Bnd n u V a b ω :=
    (abs_nonneg _).trans (Eng_abs_le h.hp h.ha h.hb h.hab hlam V ω (fun _ => ⟨0, h.hV.ne⟩))
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply, Real.norm_eq_abs]
  constructor <;> linarith [le_abs_self (log (Zty μ (Eng n lam u V ω) (typ fun _ : Fin p => (⟨0, h.hV.ne⟩ : Fin m)))),
    neg_abs_le (log (Zty μ (Eng n lam u V ω) (typ fun _ : Fin p => (⟨0, h.hV.ne⟩ : Fin m))))]

/-- `F^μ_n ≤ F_{n,ν'}` for every type `ν'`: the sum over `Λ^p` contains the one over `T_{p,ν'}`. -/
lemma SBSet.Fmu_le_Fnu (h : SBSet n p V μ u a b) (hlam : 0 < lam) {ν' : Fin m → ℝ} (hν' : IsType p ν') :
    Fmu n p lam V μ u ≤ Fnu n p lam V μ u ν' := by
  have hpos := h.hV.pos
  rw [Fmu_eq (fun x => (hpos x).le), Fnu_eq (fun x => (hpos x).le)]
  have hc : 0 < (lam * n)⁻¹ := inv_pos.2 (mul_pos hlam (by exact_mod_cast h.hn))
  have := integral_mono (logZ_integrable h.hn h.hp h.hu h.ha h.hb h.hab hlam V hpos hν')
    (h.logZall_integrable hlam) fun ω => Real.log_le_log (Zty_pos hpos _ hν')
      (Zty_le_Zall (fun x => (hpos x).le) _ _)
  nlinarith

lemma gsV_le (h : SBSet n p V μ u a b) (ω : Noise n p k → ℝ) (c : Fin p → Fin m) :
    gsV n p V u 0 ω ≤ sepPhi n u (Xc ω * rowsV V c) := by
  have : sepPhi n u (Xc ω * rowsV V c) = sepPhi n u (Xc ω * rowsV V c) + p * (0 : (Fin m → ℝ) → ℝ) (typ c) := by
    simp
  rw [this]
  exact csInf_le (Set.finite_range _).bddBelow ⟨c, rfl⟩

lemma SBSet.gsV_bd (h : SBSet n p V μ u a b) (hlam : 0 < lam) (ω : Noise n p k → ℝ) :
    |gsV n p V u 0 ω| ≤ Bnd n u V a b ω := by
  have hE : ∀ c, |sepPhi n u (Xc ω * rowsV V c)| ≤ Bnd n u V a b ω := fun c => by
    have := Eng_abs_le h.hp h.ha h.hb h.hab hlam V ω c
    rw [Eng, abs_mul, abs_neg, abs_of_pos hlam] at this
    exact le_of_mul_le_mul_left this hlam
  set c₀ : Fin p → Fin m := fun _ => ⟨0, h.hV.ne⟩
  haveI : Nonempty (Fin p → Fin m) := ⟨c₀⟩
  rw [abs_le]; constructor
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨c, rfl⟩
    have := (abs_le.1 (hE c)).1
    show -Bnd n u V a b ω ≤ sepPhi n u (Xc ω * rowsV V c) + (p : ℝ) * (0 : (Fin m → ℝ) → ℝ) (typ c)
    rw [Pi.zero_apply, mul_zero, add_zero]; exact this
  · exact (gsV_le h ω c₀).trans (le_of_abs_le (hE c₀))

lemma SBSet.gsV_meas (h : SBSet n p V μ u a b) : Measurable fun ω : Noise n p k → ℝ => gsV n p V u 0 ω := by
  have hs : Continuous (sepPhi n u) := by
    unfold sepPhi
    exact continuous_finsetSum _ fun i _ => h.hu.comp (continuous_apply i)
  have : (fun ω : Noise n p k → ℝ => gsV n p V u 0 ω) = fun ω =>
      ⨅ c : Fin p → Fin m, (sepPhi n u (Xc ω * rowsV V c) + p * (0 : (Fin m → ℝ) → ℝ) (typ c)) := rfl
  rw [this]
  exact Measurable.iInf fun c => ((hs.comp ((continuous_Xc (n := n) (p := p) (k := k)).matrix_mul
    continuous_const)).add continuous_const).measurable

/-- The ground state is at most the soft minimum: `n⁻¹ E min Φ ≤ F^μ_n(λ)`. -/
lemma SBSet.EgsV_le_Fmu (h : SBSet n p V μ u a b) (hlam : 0 < lam) : EgsV n p V u 0 ≤ Fmu n p lam V μ u := by
  have hpos := h.hV.pos
  rw [Fmu_eq (fun x => (hpos x).le), EgsV]
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hgi : Integrable (fun ω => gsV n p V u 0 ω) (gam n p k) :=
    (Bnd_integrable h.hn h.hp u V a b).mono' h.gsV_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.gsV_bd hlam ω)
  have hpt : ∀ ω, gsV n p V u 0 ω ≤ -lam⁻¹ * log (Zall μ (Eng n lam u V ω)) := fun ω => by
    set g := gsV n p V u 0 ω
    have hZ : Zall μ (Eng n lam u V ω) ≤ exp (-lam * g) := by
      calc Zall μ (Eng n lam u V ω) ≤ ∑ c : Fin p → Fin m, (∏ i, μ (c i)) * exp (-lam * g) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
              simp only [Eng]; have := gsV_le h ω c; nlinarith))
              (Finset.prod_nonneg fun i _ => (hpos _).le)
        _ = _ := by rw [← Finset.sum_mul, sum_prod_weights h.hV.sum, one_mul]
    have hZ0 : 0 < Zall μ (Eng n lam u V ω) :=
      (Zty_pos hpos _ h.const_type).trans_le (Zty_le_Zall (fun x => (hpos x).le) _ _)
    have := Real.log_le_log hZ0 hZ
    rw [Real.log_exp] at this
    have hl : 0 < lam⁻¹ := inv_pos.2 hlam
    have : lam * g ≤ -log (Zall μ (Eng n lam u V ω)) := by linarith
    calc g = lam⁻¹ * (lam * g) := by field_simp
      _ ≤ lam⁻¹ * -log (Zall μ (Eng n lam u V ω)) := mul_le_mul_of_nonneg_left this hl.le
      _ = _ := by ring
  have := integral_mono hgi ((h.logZall_integrable hlam).const_mul (-lam⁻¹)) hpt
  rw [integral_const_mul] at this
  rw [div_le_iff₀ hn]
  have e : -(lam * n)⁻¹ * (∫ ω, log (Zall μ (Eng n lam u V ω)) ∂gam n p k) * n =
      -lam⁻¹ * ∫ ω, log (Zall μ (Eng n lam u V ω)) ∂gam n p k := by
    field_simp
  linarith [e]

/-! ### `cor:statbound` -/

lemma Loss.bound {ℓ : Loss k} (hℓ : ℓ.OK) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ Continuous ℓ.u ∧ ∀ (n : ℕ) (Y Y' : Mat n k),
      |sepPhi n ℓ.u Y - sepPhi n ℓ.u Y'| ≤
        a * √(n : ℝ) * √(frob (Y - Y') (Y - Y')) + b * √(frob (Y - Y') (Y - Y')) * √(frob (Y + Y') (Y + Y')) := by
  cases ℓ with
  | lip u QL => exact loss_bound (Or.inl hℓ.1)
  | quad H =>
    refine loss_bound (Or.inr ⟨H, ?_, rfl⟩)
    have := hℓ.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- The statement of `thm:matrix_typeall` (b). -/
def TypeAllB (α : ℝ) (ℓ : Loss k) (C : ℝ) : Prop :=
  ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → UnitV V → ∀ {lam : ℝ}, 0 < lam →
      ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ {ν : Fin m → ℝ}, IntType ν → ∀ {νp : ℕ → Fin m → ℝ},
      (∀ j, IsType (p j) (νp j)) → Tendsto νp atTop (𝓝 ν) →
      ∃ A B : ℝ → KM k, StatPair α lam V μ ℓ ν C A B ∧
        LimsupLe (fun j => Fnu (n j) (p j) lam V μ ℓ.u (νp j)) (Pnu α lam V μ ℓ ν A B)

/-- **`cor:statbound`** from `thm:matrix_typeall` (b) (as a hypothesis). -/
theorem cor_statbound_of {α : ℝ} {ℓ : Loss k} (hℓ : ℓ.OK) {C : ℝ} (hb : TypeAllB α ℓ C)
    {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hU : UnitV V) {lam : ℝ} (hlam : 0 < lam)
    {n p : ℕ → ℕ} (hs : Sizes α n p) {ν : Fin m → ℝ} (hν : IntType ν) :
    limsup (fun j => ((EgsV (n j) (p j) V ℓ.u 0 : ℝ) : EReal)) atTop ≤
        limsup (fun j => ((Fmu (n j) (p j) lam V μ ℓ.u : ℝ) : EReal)) atTop ∧
      limsup (fun j => ((Fmu (n j) (p j) lam V μ ℓ.u : ℝ) : EReal)) atTop ≤ SstatNu α lam V μ ℓ ν C := by
  obtain ⟨a, b, ha, hb', hcont, hab⟩ := Loss.bound hℓ
  have hSB : ∀ j, SBSet (n j) (p j) V μ ℓ.u a b := fun j =>
    ⟨(hs.pos j).1, (hs.pos j).2, hV, ha, hb', hcont, hab (n j)⟩
  obtain ⟨νp, hνp, hlim⟩ := exists_types_tendsto hV.ne (fun j => (hs.pos j).2) hs.tend hν.1
  obtain ⟨A, B, hst, hls⟩ := hb hV hU hlam hs hν hνp hlim
  refine ⟨Filter.limsup_le_limsup (Eventually.of_forall fun j =>
    EReal.coe_le_coe_iff.2 ((hSB j).EgsV_le_Fmu hlam)), ?_⟩
  refine le_trans ?_ (le_iSup_of_le A (le_iSup_of_le B (le_iSup_of_le hst le_rfl)))
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hx : Pnu α lam V μ ℓ ν A B < x := EReal.coe_lt_coe_iff.1 hx1
  refine le_trans (Filter.limsup_le_of_le (by isBoundedDefault) ?_) hx2.le
  filter_upwards [hls (x - Pnu α lam V μ ℓ ν A B) (by linarith)] with j hj
  refine EReal.coe_le_coe_iff.2 (((hSB j).Fmu_le_Fnu hlam (hνp j)).trans ?_)
  linarith

-- `cor_statbound` is proved in `ProductCor.lean`.

/-! ### `cor:matrix_compact` (c), the upper bound -/

/-- The bound on `|Φ(XR)|` for `R` with rows of norm at most one. -/
def BndR (n : ℕ) (u : (Fin k → ℝ) → ℝ) (a b : ℝ) (ω : Noise n p k → ℝ) : ℝ :=
  |sepPhi n u 0| + a * √(n : ℝ) * (Wop ω / √(p : ℝ)) * √(p : ℝ) + b * (Wop ω / √(p : ℝ)) ^ 2 * p

lemma BndR_integrable (hn : 0 < n) (hp : 0 < p) (u : (Fin k → ℝ) → ℝ) (a b : ℝ) :
    Integrable (BndR (p := p) n u a b) (gam n p k) := by
  obtain ⟨⟨h1, -⟩, -, -⟩ := noise_expect (k := k) hn hp
  have h2 := (opn_sq_integral_le (k := k) hn hp).1
  have e : BndR (p := p) n u a b = fun ω : Noise n p k → ℝ => |sepPhi n u 0| + (a * √(n : ℝ) / √(p : ℝ) * √(p : ℝ)) *
      Wop ω + (b / p * p) * Wop (p := p) ω ^ 2 := by
    funext ω; simp only [BndR]
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp
    rw [div_pow, Real.sq_sqrt hpr.le]; ring
  rw [e]
  exact ((integrable_const _).add (h1.const_mul _)).add (h2.const_mul _)

lemma frob_rowSet {Λs : Set (Fin k → ℝ)} (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) {R : Mat p k} (hR : R ∈ rowSet p Λs) :
    frob R R ≤ p := by
  calc frob R R = ∑ i, R i ⬝ᵥ R i := by simp [frob, dotProduct]
    _ ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ => hunit _ (hR i)
    _ = p := by simp

lemma sepPhi_rowSet_bd (hp : 0 < p) {u : (Fin k → ℝ) → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : ∀ (Y Y' : Mat n k), |sepPhi n u Y - sepPhi n u Y'| ≤
      a * √(n : ℝ) * √(frob (Y - Y') (Y - Y')) + b * √(frob (Y - Y') (Y - Y')) * √(frob (Y + Y') (Y + Y')))
    {Λs : Set (Fin k → ℝ)} (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) (ω : Noise n p k → ℝ) {R : Mat p k}
    (hR : R ∈ rowSet p Λs) : |sepPhi n u (Xc ω * R)| ≤ BndR n u a b ω := by
  have h := hab (Xc ω * R) 0
  simp only [sub_zero, add_zero] at h
  have hx := sqrt_frob_Xc_mul hp ω R
  have hr : √(frob R R) ≤ √(p : ℝ) := Real.sqrt_le_sqrt (frob_rowSet hunit hR)
  have hW : 0 ≤ Wop ω / √(p : ℝ) := by have : 0 ≤ Wop ω := norm_nonneg _; positivity
  have hy : √(frob (Xc ω * R) (Xc ω * R)) ≤ Wop ω / √(p : ℝ) * √(p : ℝ) :=
    hx.trans (mul_le_mul_of_nonneg_left hr hW)
  have hy0 := Real.sqrt_nonneg (frob (Xc ω * R) (Xc ω * R))
  have t1 : a * √(n : ℝ) * √(frob (Xc ω * R) (Xc ω * R)) ≤ a * √(n : ℝ) * (Wop ω / √(p : ℝ)) * √(p : ℝ) := by
    rw [mul_assoc (a * √(n : ℝ))]; exact mul_le_mul_of_nonneg_left hy (by positivity)
  have t2 : b * √(frob (Xc ω * R) (Xc ω * R)) * √(frob (Xc ω * R) (Xc ω * R)) ≤ b * (Wop ω / √(p : ℝ)) ^ 2 * p := by
    have := mul_le_mul hy hy hy0 (by positivity)
    have e : Wop ω / √(p : ℝ) * √(p : ℝ) * (Wop ω / √(p : ℝ) * √(p : ℝ)) = (Wop ω / √(p : ℝ)) ^ 2 * p := by
      rw [show Wop ω / √(p : ℝ) * √(p : ℝ) * (Wop ω / √(p : ℝ) * √(p : ℝ)) =
        (Wop ω / √(p : ℝ)) ^ 2 * (√(p : ℝ) * √(p : ℝ)) by ring, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [mul_assoc b, mul_assoc b]; exact mul_le_mul_of_nonneg_left (this.trans_eq e) hb
  have := abs_sub_abs_le_abs_sub (sepPhi n u (Xc ω * R)) (sepPhi n u 0)
  unfold BndR; linarith

lemma rowSet_eq (Λs : Set (Fin k → ℝ)) : rowSet p Λs = Set.pi Set.univ fun _ : Fin p => Λs := by
  ext R
  exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩

/-- The ground state over `Λ^p` is at most the one over the net: `n⁻¹E min_{Λ^p} Φ ≤ n⁻¹E min_{Λ_κ^p} Φ`. -/
lemma EgsK_le_EgsV (h : SBSet n p V μ u a b) {Λs : Set (Fin k → ℝ)} (hc : IsCompact Λs)
    (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) (hV : ∀ x, V x ∈ Λs) : EgsK n p Λs u ≤ EgsV n p V u 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hrow : ∀ c : Fin p → Fin m, rowsV V c ∈ rowSet p Λs := fun c i => hV (c i)
  have hs : Continuous (sepPhi n u) := by
    unfold sepPhi
    exact continuous_finsetSum _ fun i _ => h.hu.comp (continuous_apply i)
  have hcK : IsCompact (rowSet p Λs) := by rw [rowSet_eq]; exact isCompact_univ_pi fun _ => hc
  have hbdd : ∀ ω : Noise n p k → ℝ, BddBelow ((fun R => sepPhi n u (Xc ω * R)) '' rowSet p Λs) := fun ω =>
    ⟨-BndR n u a b ω, by rintro _ ⟨R, hR, rfl⟩; exact (abs_le.1 (sepPhi_rowSet_bd h.hp h.ha h.hb h.hab hunit ω hR)).1⟩
  have hgK : Integrable (fun ω => groundV (rowSet p Λs) (fun _ => sepPhi n u) ω) (gam n p k) := by
    have hcont : Continuous fun ω : Noise n p k → ℝ => groundV (rowSet p Λs) (fun _ => sepPhi n u) ω :=
      hcK.continuous_sInf (f := fun (ω : Noise n p k → ℝ) (R : Mat p k) => sepPhi n u (Xc ω * R))
        (hs.comp (((continuous_Xc (n := n) (p := p) (k := k)).comp continuous_fst).matrix_mul continuous_snd))
    refine (BndR_integrable h.hn h.hp u a b).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    set c₀ : Fin p → Fin m := fun _ => ⟨0, h.hV.ne⟩
    rw [Real.norm_eq_abs, abs_le]; constructor
    · exact le_csInf ⟨_, rowsV V c₀, hrow c₀, rfl⟩ (by
        rintro _ ⟨R, hR, rfl⟩; exact (abs_le.1 (sepPhi_rowSet_bd h.hp h.ha h.hb h.hab hunit ω hR)).1)
    · exact (csInf_le (hbdd ω) ⟨_, hrow c₀, rfl⟩).trans
        (abs_le.1 (sepPhi_rowSet_bd h.hp h.ha h.hb h.hab hunit ω (hrow c₀))).2
  have hgi : Integrable (fun ω => gsV n p V u 0 ω) (gam n p k) :=
    (Bnd_integrable h.hn h.hp u V a b).mono' h.gsV_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.gsV_bd (lam := 1) one_pos ω)
  have hpt : ∀ ω, groundV (rowSet p Λs) (fun _ => sepPhi n u) ω ≤ gsV n p V u 0 ω := fun ω => by
    have : Nonempty (Fin p → Fin m) := ⟨fun _ => ⟨0, h.hV.ne⟩⟩
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨c, rfl⟩
    show groundV (rowSet p Λs) (fun _ => sepPhi n u) ω ≤
      sepPhi n u (Xc ω * rowsV V c) + (p : ℝ) * (0 : (Fin m → ℝ) → ℝ) (typ c)
    rw [Pi.zero_apply, mul_zero, add_zero]
    exact csInf_le (hbdd ω) ⟨_, hrow c, rfl⟩
  unfold EgsK EgsV
  exact div_le_div_of_nonneg_right (integral_mono hgK hgi hpt) hn.le

/-- **`cor:matrix_compact` (c)**, upper bound, from `thm:matrix_typeall` (b) (as a hypothesis). -/
theorem cor_matrix_compact_c_ub_of {α : ℝ} {ℓ : Loss k} (hℓ : ℓ.OK) {C : ℝ} (hb : TypeAllB α ℓ C)
    {Λs : Set (Fin k → ℝ)} (hc : IsCompact Λs) (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) {κ : ℝ} (hκ : 0 < κ)
    {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) (hnet : IsNetV Λs κ V) {lam : ℝ} (hlam : 0 < lam)
    {ν : Fin m → ℝ} (hν : IntType ν) {n p : ℕ → ℕ} (hs : Sizes α n p) :
    limsup (fun j => ((EgsK (n j) (p j) Λs ℓ.u : ℝ) : EReal)) atTop ≤ SstatNu α lam V μ ℓ ν C := by
  have hU : UnitV V := fun x => hunit _ (hnet.1 x)
  obtain ⟨a, b, ha, hb', hcont, hab⟩ := Loss.bound hℓ
  have hSB : ∀ j, SBSet (n j) (p j) V μ ℓ.u a b := fun j =>
    ⟨(hs.pos j).1, (hs.pos j).2, hV, ha, hb', hcont, hab (n j)⟩
  obtain ⟨h1, h2⟩ := cor_statbound_of hℓ hb hV hU hlam hs hν
  refine le_trans (Filter.limsup_le_limsup (Eventually.of_forall fun j => EReal.coe_le_coe_iff.2
    (EgsK_le_EgsV (hSB j) hc hunit hnet.1))) (h1.trans h2)

-- `cor_matrix_compact_c_ub` is proved in `ProductCor.lean`.

/-! ### `cor:matrix_compact` (c), the limit -/

lemma near_net {Λs : Set (Fin k → ℝ)} {κ : ℝ} (hκ : 0 < κ) (hnet : IsNetV Λs κ V) {R : Mat p k}
    (hR : R ∈ rowSet p Λs) : ∃ c : Fin p → Fin m, frob (R - rowsV V c) (R - rowsV V c) ≤ p * κ ^ 2 := by
  choose c hc using fun i => hnet.2 (R i) (hR i)
  refine ⟨c, ?_⟩
  calc frob (R - rowsV V c) (R - rowsV V c) = ∑ i, (R i - V (c i)) ⬝ᵥ (R i - V (c i)) := by
        simp [frob, dotProduct, rowsV, Matrix.sub_apply]
    _ ≤ ∑ _i : Fin p, κ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h0 : 0 ≤ (R i - V (c i)) ⬝ᵥ (R i - V (c i)) := by
          simpa [dotProduct, ← pow_two] using Finset.sum_nonneg fun a _ => sq_nonneg ((R i - V (c i)) a)
        have := hc i
        rw [Real.sqrt_le_left hκ.le] at this
        exact this
    _ = p * κ ^ 2 := by simp

lemma frob_add_rowSet {Λs : Set (Fin k → ℝ)} (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) {R R' : Mat p k}
    (hR : R ∈ rowSet p Λs) (hR' : R' ∈ rowSet p Λs) : frob (R + R') (R + R') ≤ 4 * p := by
  have h1 := frob_rowSet hunit hR
  have h2 := frob_rowSet hunit hR'
  have : frob (R + R') (R + R') ≤ 2 * frob R R + 2 * frob R' R' := by
    simp only [frob, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (R i a - R' i a)]
  linarith

/-- Moving the rows to the net changes the ground state by at most `aκ√n ‖W‖ + 2bκ‖W‖²`. -/
lemma gsV_le_groundV (h : SBSet n p V μ u a b) {Λs : Set (Fin k → ℝ)} (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) {κ : ℝ}
    (hκ : 0 < κ) (hnet : IsNetV Λs κ V) (ω : Noise n p k → ℝ) :
    gsV n p V u 0 ω ≤ groundV (rowSet p Λs) (fun _ => sepPhi n u) ω +
      (a * κ * √(n : ℝ) * Wop ω + 2 * b * κ * Wop ω ^ 2) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast h.hp
  have hrow : ∀ c : Fin p → Fin m, rowsV V c ∈ rowSet p Λs := fun c i => hnet.1 (c i)
  have hW0 : 0 ≤ Wop ω := norm_nonneg _
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_, rowsV V fun _ => ⟨0, h.hV.ne⟩, hrow _, rfl⟩ ?_
  rintro _ ⟨R, hR, rfl⟩
  obtain ⟨c, hcR⟩ := near_net hκ hnet hR
  have hle : gsV n p V u 0 ω ≤ sepPhi n u (Xc ω * rowsV V c) := gsV_le h ω c
  have hd := h.hab (Xc ω * rowsV V c) (Xc ω * R)
  rw [← Matrix.mul_sub, ← Matrix.mul_add] at hd
  have e1 : √(frob (Xc ω * (rowsV V c - R)) (Xc ω * (rowsV V c - R))) ≤ Wop ω * κ := by
    refine (sqrt_frob_Xc_mul h.hp ω _).trans ?_
    have : frob (rowsV V c - R) (rowsV V c - R) = frob (R - rowsV V c) (R - rowsV V c) := by
      simp only [frob, Matrix.sub_apply]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    calc Wop ω / √(p : ℝ) * √(frob (R - rowsV V c) (R - rowsV V c)) ≤ Wop ω / √(p : ℝ) * √(p * κ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcR) (by positivity)
      _ = Wop ω * κ := by
          rw [Real.sqrt_mul hpr.le, Real.sqrt_sq hκ.le]; field_simp
  have e2 : √(frob (Xc ω * (rowsV V c + R)) (Xc ω * (rowsV V c + R))) ≤ 2 * Wop ω := by
    refine (sqrt_frob_Xc_mul h.hp ω _).trans ?_
    calc Wop ω / √(p : ℝ) * √(frob (rowsV V c + R) (rowsV V c + R)) ≤ Wop ω / √(p : ℝ) * √(4 * p) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (frob_add_rowSet hunit (hrow c) hR)) (by positivity)
      _ = 2 * Wop ω := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          field_simp
  have s0 := Real.sqrt_nonneg (frob (Xc ω * (rowsV V c - R)) (Xc ω * (rowsV V c - R)))
  have hb1 : b * √(frob (Xc ω * (rowsV V c - R)) (Xc ω * (rowsV V c - R))) *
      √(frob (Xc ω * (rowsV V c + R)) (Xc ω * (rowsV V c + R))) ≤ 2 * b * κ * Wop ω ^ 2 := by
    have := mul_le_mul e1 e2 (Real.sqrt_nonneg _) (by positivity)
    calc _ = b * (√(frob (Xc ω * (rowsV V c - R)) (Xc ω * (rowsV V c - R))) *
          √(frob (Xc ω * (rowsV V c + R)) (Xc ω * (rowsV V c + R)))) := by ring
      _ ≤ b * (Wop ω * κ * (2 * Wop ω)) := mul_le_mul_of_nonneg_left this h.hb
      _ = _ := by ring
  have ha1 : a * √(n : ℝ) * √(frob (Xc ω * (rowsV V c - R)) (Xc ω * (rowsV V c - R))) ≤
      a * κ * √(n : ℝ) * Wop ω := by
    have := mul_le_mul_of_nonneg_left e1 (mul_nonneg h.ha (Real.sqrt_nonneg _) : 0 ≤ a * √(n : ℝ))
    linarith [this]
  have := (abs_le.1 hd).2
  linarith

/-- `E W ≤ √(c₁(n+p))`, `E W² ≤ c₂(n+p)`. -/
def cW1 : ℝ := 32 * GaussianComparison.Gauss.gm 1 + 1
def cW2 : ℝ := 2 * 16 * GaussianComparison.Gauss.gm 1

lemma EgsV_le_EgsK (h : SBSet n p V μ u a b) {Λs : Set (Fin k → ℝ)} (hc : IsCompact Λs)
    (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) {κ : ℝ} (hκ : 0 < κ) (hnet : IsNetV Λs κ V) :
    EgsV n p V u 0 ≤ EgsK n p Λs u + κ * (a * √(cW1 * (1 + (p : ℝ) / n)) + 2 * b * (cW2 * (1 + (p : ℝ) / n))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast h.hp
  obtain ⟨⟨i1, b1⟩, -, -⟩ := noise_expect (k := k) h.hn h.hp
  obtain ⟨i2, b2⟩ := opn_sq_integral_le (k := k) h.hn h.hp
  have hrow : ∀ c : Fin p → Fin m, rowsV V c ∈ rowSet p Λs := fun c i => hnet.1 (c i)
  -- integrability, as in `EgsK_le_EgsV`
  have hs : Continuous (sepPhi n u) := by
    unfold sepPhi
    exact continuous_finsetSum _ fun i _ => h.hu.comp (continuous_apply i)
  have hcK : IsCompact (rowSet p Λs) := by rw [rowSet_eq]; exact isCompact_univ_pi fun _ => hc
  have hbdd : ∀ ω : Noise n p k → ℝ, BddBelow ((fun R => sepPhi n u (Xc ω * R)) '' rowSet p Λs) := fun ω =>
    ⟨-BndR n u a b ω, by rintro _ ⟨R, hR, rfl⟩; exact (abs_le.1 (sepPhi_rowSet_bd h.hp h.ha h.hb h.hab hunit ω hR)).1⟩
  have hgK : Integrable (fun ω => groundV (rowSet p Λs) (fun _ => sepPhi n u) ω) (gam n p k) := by
    have hcont : Continuous fun ω : Noise n p k → ℝ => groundV (rowSet p Λs) (fun _ => sepPhi n u) ω :=
      hcK.continuous_sInf (f := fun (ω : Noise n p k → ℝ) (R : Mat p k) => sepPhi n u (Xc ω * R))
        (hs.comp (((continuous_Xc (n := n) (p := p) (k := k)).comp continuous_fst).matrix_mul continuous_snd))
    refine (BndR_integrable h.hn h.hp u a b).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    set c₀ : Fin p → Fin m := fun _ => ⟨0, h.hV.ne⟩
    rw [Real.norm_eq_abs, abs_le]; constructor
    · exact le_csInf ⟨_, rowsV V c₀, hrow c₀, rfl⟩ (by
        rintro _ ⟨R, hR, rfl⟩; exact (abs_le.1 (sepPhi_rowSet_bd h.hp h.ha h.hb h.hab hunit ω hR)).1)
    · exact (csInf_le (hbdd ω) ⟨_, hrow c₀, rfl⟩).trans
        (abs_le.1 (sepPhi_rowSet_bd h.hp h.ha h.hb h.hab hunit ω (hrow c₀))).2
  have hgi : Integrable (fun ω => gsV n p V u 0 ω) (gam n p k) :=
    (Bnd_integrable h.hn h.hp u V a b).mono' h.gsV_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.gsV_bd (lam := 1) one_pos ω)
  have hD : Integrable (fun ω : Noise n p k → ℝ => a * κ * √(n : ℝ) * Wop ω + 2 * b * κ * Wop ω ^ 2) (gam n p k) :=
    (i1.const_mul _).add (i2.const_mul _)
  have hmono := integral_mono hgi (hgK.add hD) fun ω => gsV_le_groundV h hunit hκ hnet ω
  rw [integral_add' hgK hD, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul] at hmono
  -- bounds on the moments
  have hEW : a * κ * √(n : ℝ) * ∫ ω, Wop ω ∂gam n p k ≤ a * κ * √(n : ℝ) * √(cW1 * (n + p)) :=
    mul_le_mul_of_nonneg_left b1 (by have := h.ha; positivity)
  have hEW2 : 2 * b * κ * ∫ ω, Wop ω ^ 2 ∂gam n p k ≤ 2 * b * κ * (cW2 * (n + p)) :=
    mul_le_mul_of_nonneg_left b2 (by have := h.hb; positivity)
  have e1 : √(n : ℝ) * √(cW1 * (n + p)) = n * √(cW1 * (1 + (p : ℝ) / n)) := by
    rw [← Real.sqrt_mul hn.le, show (n : ℝ) * (cW1 * (n + p)) = n ^ 2 * (cW1 * (1 + (p : ℝ) / n)) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
  have e2 : cW2 * ((n : ℝ) + p) = n * (cW2 * (1 + (p : ℝ) / n)) := by field_simp
  unfold EgsV EgsK
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  have : a * κ * √(n : ℝ) * √(cW1 * (n + p)) = κ * (a * √(cW1 * (1 + (p : ℝ) / n))) * n := by
    rw [mul_assoc (a * κ), e1]; ring
  rw [e2] at hEW2
  nlinarith [hmono, hEW, hEW2, this]

/-- A sequence of sizes with `n/p → α`. -/
lemma exists_sizes {α : ℝ} (hα : 0 < α) : ∃ n p : ℕ → ℕ, Sizes α n p := by
  refine ⟨fun j => ⌈α * (j + 1)⌉₊, fun j => j + 1, ⟨fun j => ⟨Nat.ceil_pos.2 (by positivity), Nat.succ_pos j⟩,
    tendsto_add_atTop_nat 1, ?_⟩⟩
  have hp : ∀ j : ℕ, (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := fun j => by positivity
  have lo : ∀ j : ℕ, α ≤ (⌈α * (j + 1)⌉₊ : ℝ) / ((j + 1 : ℕ) : ℝ) := fun j => by
    rw [le_div_iff₀ (hp j)]; push_cast; exact Nat.le_ceil _
  have hi : ∀ j : ℕ, (⌈α * (j + 1)⌉₊ : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ α + 1 / ((j + 1 : ℕ) : ℝ) := fun j => by
    rw [div_le_iff₀ (hp j), add_mul, one_div, inv_mul_cancel₀ (hp j).ne']; push_cast
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : Tendsto (fun j : ℕ => α + 1 / ((j + 1 : ℕ) : ℝ)) atTop (𝓝 α) := by
    have := (tendsto_const_nhds (x := α)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 lo hi

/-- The constant of `EgsV_le_EgsK` is eventually at most `K`. -/
lemma Kn_eventually {α : ℝ} (hα : 0 < α) {n p : ℕ → ℕ} (hs : Sizes α n p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ j in atTop, a * √(cW1 * (1 + (p j : ℝ) / n j)) + 2 * b * (cW2 * (1 + (p j : ℝ) / n j)) ≤
      a * √(cW1 * (2 + α⁻¹)) + 2 * b * (cW2 * (2 + α⁻¹)) := by
  have hr : Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 α⁻¹) := by
    have := hs.ratio.inv₀ hα.ne'
    refine this.congr fun j => ?_
    rw [inv_div]
  have hc1 : 0 ≤ cW1 := by
    unfold cW1; have : 0 ≤ GaussianComparison.Gauss.gm 1 := by
      unfold GaussianComparison.Gauss.gm; exact integral_nonneg fun t => (even_two_mul 1).pow_nonneg t
    linarith
  have hc2 : 0 ≤ cW2 := by
    unfold cW2; have : 0 ≤ GaussianComparison.Gauss.gm 1 := by
      unfold GaussianComparison.Gauss.gm; exact integral_nonneg fun t => (even_two_mul 1).pow_nonneg t
    linarith
  filter_upwards [hr.eventually (gt_mem_nhds (by linarith : α⁻¹ < α⁻¹ + 1))] with j hj
  have h1 : 1 + (p j : ℝ) / n j ≤ 2 + α⁻¹ := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hc1)) ha)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc2) (by positivity))

/-- Ground-state convergence on one sequence of nets suffices. -/
theorem compact_net_sequence {α : ℝ} (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) {Λs : Set (Fin k → ℝ)}
    (hc : IsCompact Λs) (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) {κ : ℕ → ℝ} (hκ : ∀ i, 0 < κ i)
    (hκ0 : Tendsto κ atTop (𝓝 0)) {mm : ℕ → ℕ} {V : ∀ i, Fin (mm i) → Fin k → ℝ} {μ : ∀ i, Fin (mm i) → ℝ}
    (hV : ∀ i, FinSet (V i) (μ i)) (hnet : ∀ i, IsNetV Λs (κ i) (V i))
    (Lκ : ℕ → ℝ) (hLn : ∀ i,
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) (V i) ℓ.u 0) atTop (𝓝 (Lκ i))) :
    ∃ L : ℝ,
      Tendsto Lκ atTop (𝓝 L) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsK (n j) (p j) Λs ℓ.u) atTop (𝓝 L) := by
  obtain ⟨a, b, ha, hb', hcont, habd⟩ := Loss.bound hℓ
  set K := a * √(cW1 * (2 + α⁻¹)) + 2 * b * (cW2 * (2 + α⁻¹))
  have hK : 0 ≤ K := by
    have : 0 ≤ cW2 := by
      unfold cW2; have : 0 ≤ GaussianComparison.Gauss.gm 1 := by
        unfold GaussianComparison.Gauss.gm; exact integral_nonneg fun t => (even_two_mul 1).pow_nonneg t
      linarith
    positivity
  -- the key estimate: eventually `EgsK ≤ EgsV_i ≤ EgsK + K κ_i`
  have key : ∀ i {n p : ℕ → ℕ}, Sizes α n p → ∀ᶠ j in atTop,
      EgsK (n j) (p j) Λs ℓ.u ≤ EgsV (n j) (p j) (V i) ℓ.u 0 ∧
        EgsV (n j) (p j) (V i) ℓ.u 0 ≤ EgsK (n j) (p j) Λs ℓ.u + K * κ i := fun i n p hs => by
    have hSB : ∀ j, SBSet (n j) (p j) (V i) (μ i) ℓ.u a b := fun j =>
      ⟨(hs.pos j).1, (hs.pos j).2, hV i, ha, hb', hcont, habd (n j)⟩
    filter_upwards [Kn_eventually hα hs ha hb'] with j hj
    refine ⟨EgsK_le_EgsV (hSB j) hc hunit (hnet i).1, (EgsV_le_EgsK (hSB j) hc hunit (hκ i) (hnet i)).trans ?_⟩
    have := mul_le_mul_of_nonneg_left hj (hκ i).le
    linarith
  -- the net limits are Cauchy
  obtain ⟨n₀, p₀, hs₀⟩ := exists_sizes hα
  have hdiff : ∀ i i', Lκ i - Lκ i' ≤ K * κ i := fun i i' => by
    have ht := (hLn i hs₀).sub (hLn i' hs₀)
    refine le_of_tendsto ht ?_
    filter_upwards [key i hs₀, key i' hs₀] with j h1 h2
    linarith [h1.2, h2.1]
  have hcau : CauchySeq Lκ := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hev : ∀ᶠ i in atTop, K * κ i < ε := by
      have : Tendsto (fun i => K * κ i) atTop (𝓝 0) := by simpa using hκ0.const_mul K
      exact this.eventually (gt_mem_nhds hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun i hi => ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := hdiff N i; have := hN N le_rfl; linarith
    · have := hdiff i N; have := hN i hi; linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, hL, fun {n p} hs => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ i in atTop, K * κ i < ε / 3 ∧ |Lκ i - L| < ε / 3 := by
    have h1 : Tendsto (fun i => K * κ i) atTop (𝓝 0) := by simpa using hκ0.const_mul K
    refine (h1.eventually (gt_mem_nhds (by positivity))).and ?_
    have := (Metric.tendsto_atTop.1 hL) (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := this
    exact eventually_atTop.2 ⟨N, fun i hi => by rw [← Real.dist_eq]; exact hN i hi⟩
  obtain ⟨i, hi1, hi2⟩ := hev.exists
  have h3 := (Metric.tendsto_atTop.1 (hLn i hs)) (ε / 3) (by positivity)
  obtain ⟨N₁, hN₁⟩ := h3
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (key i hs)
  refine ⟨max N₁ N₂, fun j hj => ?_⟩
  have a1 := hN₁ j (le_of_max_le_left hj)
  have a2 := hN₂ j (le_of_max_le_right hj)
  rw [Real.dist_eq] at a1 ⊢
  rw [abs_lt] at a1 hi2 ⊢
  constructor <;> linarith [a2.1, a2.2]

/-- **`cor:matrix_compact` (c)**, the limit, from the limits for the nets (`cor:matrix_compact` (a), as a hypothesis). -/
theorem cor_matrix_compact_c_lim_of {α : ℝ} (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) {Λs : Set (Fin k → ℝ)}
    (hc : IsCompact Λs) (hunit : ∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) {κ : ℕ → ℝ} (hκ : ∀ i, 0 < κ i)
    (hκ0 : Tendsto κ atTop (𝓝 0)) {mm : ℕ → ℕ} {V : ∀ i, Fin (mm i) → Fin k → ℝ} {μ : ∀ i, Fin (mm i) → ℝ}
    (hV : ∀ i, FinSet (V i) (μ i)) (hnet : ∀ i, IsNetV Λs (κ i) (V i))
    (hab : ∀ i, ∃ L : ℝ, Tendsto (fun lam => infS α lam (V i) (μ i) ℓ 0) atTop (𝓝 (L : EReal)) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) (V i) ℓ.u 0) atTop (𝓝 L)) :
    ∃ (Lκ : ℕ → ℝ) (L : ℝ),
      (∀ i, Tendsto (fun lam => infS α lam (V i) (μ i) ℓ 0) atTop (𝓝 ((Lκ i : ℝ) : EReal))) ∧
      Tendsto Lκ atTop (𝓝 L) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsK (n j) (p j) Λs ℓ.u) atTop (𝓝 L) := by
  choose Lκ hLlam hLn using hab
  obtain ⟨L,hL,hlim⟩ := compact_net_sequence hα hℓ hc hunit hκ hκ0 hV hnet Lκ hLn
  exact ⟨Lκ,L,hLlam,hL,hlim⟩

-- `cor_matrix_compact_c_lim` is in `CompactAB.lean` (it uses (a), proved there).

end GaussianComparison.Cascade
