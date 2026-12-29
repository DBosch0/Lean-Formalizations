/-
Paper V, `lem:skew_vanish`, `eq:thetap`: on `𝔖_ε`, `W_br ≤ W ≤ W_br + θ_p`, at every `λ` and for every landscape.

The state cascade is the case `S(R) = R`, `N = p`, `y_γ = −λ√α g_γ` of `Skew.lean`: the marks are the Gaussian vectors
`Noise n p k → ℝ`, the exponent is `S.Hn` (the exponent set to zero off the outer set, which changes no average), and the
coordinates of the outer field `g` at depth `j` are the directions of integration by parts. `eq:Wsplit` is `lev_split`.
-/
import GaussianComparison.Cascade.SkewVanish

open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Cascade

variable {n p k r : ℕ}

/-- The coordinate `(i,a)` of the outer field `g` in a Gaussian mark. -/
def vg (α : Fin p × Fin k) : Noise n p k → ℝ := Pi.single (Sum.inr (Sum.inl α)) 1

lemma Xc_add_vg (z : Noise n p k → ℝ) (α : Fin p × Fin k) (t : ℝ) : Xc (z + t • vg α) = Xc z := by
  ext i j; simp [Xc, Xof, vg]

lemma hc_add_vg (z : Noise n p k → ℝ) (α : Fin p × Fin k) (t : ℝ) : hc (z + t • vg α) = hc z := by
  ext i j; simp [hc, Xof, vg]

lemma gc_add_vg (z : Noise n p k → ℝ) (α : Fin p × Fin k) (t : ℝ) (i : Fin p) (c : Fin k) :
    gc (z + t • vg α) i c = gc z i c + t * (if (i, c) = α then 1 else 0) := by
  simp [gc, Xof, vg, Pi.single_apply]

lemma sh_vg_apply (j : Fin (r + 1)) (α : Fin p × Fin k) (s : ℝ) (ω : Branch (Noise n p k → ℝ) r) (l : Fin (r + 1)) :
    sh j (vg α) s ω l = if l = j then ω l + s • vg α else ω l := by
  by_cases hl : l = j
  · subst hl; simp [sh]
  · simp [sh, hl]

lemma Yst_sh (s : State k) (j : Fin (r + 1)) (α : Fin p × Fin k) (t : ℝ) (ω : Branch (Noise n p k → ℝ) r)
    (R : Mat p k) : Yst s (sh j (vg α) t ω) R = Yst s ω R := by
  have hX : Xc (sh j (vg α) t ω 0) = Xc (ω 0) := by
    rw [sh_vg_apply]; split_ifs
    · exact Xc_add_vg _ _ _
    · rfl
  have hh : hF s.2.2 (sh j (vg α) t ω) = hF s.2.2 ω := by
    simp only [hF]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sh_vg_apply]; split_ifs
    · rw [hc_add_vg]
    · rfl
  simp only [Yst, hX, hh]

lemma gF_sh (a : ℕ → KM k) (j : Fin (r + 1)) (α : Fin p × Fin k) (t : ℝ) (ω : Branch (Noise n p k → ℝ) r)
    (i : Fin p) (b : Fin k) :
    gF a (sh j (vg α) t ω) i b = gF a ω i b + t * (if i = α.1 then skT a j α.2 b else 0) := by
  simp only [gF, Matrix.sum_apply, Matrix.mul_apply]
  have : ∀ l : Fin (r + 1), ∑ c, gc (sh j (vg α) t ω l) i c * msq (a l - prevM a l) c b =
      ∑ c, gc (ω l) i c * msq (a l - prevM a l) c b + if l = j then t * (if i = α.1 then skT a j α.2 b else 0)
        else 0 := fun l => by
    rw [sh_vg_apply]
    by_cases hl : l = j
    · subst hl
      simp only [if_true, gc_add_vg, add_mul, Finset.sum_add_distrib]
      congr 1
      by_cases hi : i = α.1
      · rw [if_pos hi, Finset.sum_eq_single α.2]
        · simp [Prod.ext_iff, hi, skT]
        · intro c _ hc; simp [Prod.ext_iff, hc]
        · simp
      · rw [if_neg hi, mul_zero]
        exact Finset.sum_eq_zero fun c _ => by simp [Prod.ext_iff, hi]
    · simp [hl]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]

/-- `T̃_j = −λ√α (δ_{ii'} T_j)`. -/
def thTt (S : Sys n p k) (s : State k) (j : ℕ) (α γ : Fin p × Fin k) : ℝ :=
  -S.lam * √((n : ℝ) / p) * skTt s.2.1 j α γ

/-- The observables `s_{(i,a)} = R_{ia}` (zero off the outer set). -/
def thSv (SR : Set (Mat p k)) (α : Fin p × Fin k) (x : Rep n p k r) : ℝ := Rn SR x α.1 α.2

open Classical in
lemma dirD_Hn (S : Sys n p k) (SR : Set (Mat p k)) (s : State k) (j : Fin (r + 1)) (α : Fin p × Fin k) :
    DirD j (vg α) (fun x : Rep n p k r => S.Hn SR s x.1 x.2) (Hp (thTt S s) (thSv SR) j α) := by
  intro ω R
  have hHp : Hp (thTt S s) (thSv SR) j α (ω, R) =
      if R ∈ SR then -S.lam * √((n : ℝ) / p) * ∑ b, skT s.2.1 j α.2 b * R α.1 b else 0 := by
    simp only [Hp, thTt, thSv, Rn, skTt, Fintype.sum_prod_type]
    split_ifs with hR
    · rw [Finset.sum_eq_single α.1]
      · simp only [if_true, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      · intro i _ hi; simp [Ne.symm hi]
      · simp
    · simp
  have e : (fun t => S.Hn SR s (sh j (vg α) t (ω, R).1) (ω, R).2) =
      fun t => S.Hn SR s ω R + t * Hp (thTt S s) (thSv SR) j α (ω, R) := by
    funext t
    rw [hHp]
    simp only [Sys.Hn]
    split_ifs with hR
    · simp only [Sys.H, Yst_sh, trace_T_mul, gF_sh, add_mul, Finset.sum_add_distrib]
      have e2 : ∑ i, ∑ b, t * (if i = α.1 then skT s.2.1 j α.2 b else 0) * R i b =
          t * ∑ b, skT s.2.1 j α.2 b * R α.1 b := by
        rw [Finset.sum_eq_single α.1]
        · simp only [if_true, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        · intro i _ hi; simp [hi]
        · simp
      rw [e2]; ring
    · simp
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Hp (thTt S s) (thSv SR) j α (ω, R))).const_add (S.Hn SR s ω R)

lemma dirD_thSv (SR : Set (Mat p k)) (j : Fin (r + 1)) (α γ : Fin p × Fin k) :
    DirD j (vg α) (thSv (n := n) (r := r) SR γ) fun _ => (0 : ℝ) := by
  intro ω R
  have e : (fun t => thSv (n := n) SR γ (sh j (vg α) t (ω, R).1, (ω, R).2)) = fun _ => thSv SR γ (ω, R) := rfl
  rw [e]; exact hasDerivAt_const _ _

lemma thTt_low (S : Sys n p k) (s : State k) {c : ℝ} (hc : 0 ≤ c) {j : ℕ} (hj : 1 ≤ j)
    (hD : (s.2.1 j - s.2.1 (j - 1) - c • (1 : KM k)).PosSemidef) (w : Fin p × Fin k → ℝ) :
    (S.lam ^ 2 * ((n : ℝ) / p) * c) * ∑ γ, w γ ^ 2 ≤ ∑ κ, (∑ γ, w γ * thTt S s j γ κ) ^ 2 := by
  have h1 := skTt_low (N := p) hc hj hD w
  have hα : 0 ≤ (n : ℝ) / p := by positivity
  have e : ∀ κ, (∑ γ, w γ * thTt S s j γ κ) ^ 2 = (S.lam ^ 2 * ((n : ℝ) / p)) * (∑ γ, w γ * skTt s.2.1 j γ κ) ^ 2 :=
    fun κ => by
    simp only [thTt]
    rw [show ∑ γ, w γ * (-S.lam * √((n : ℝ) / p) * skTt s.2.1 j γ κ) =
      (-S.lam * √((n : ℝ) / p)) * ∑ γ, w γ * skTt s.2.1 j γ κ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ => by ring]
    rw [mul_pow, neg_mul, neg_sq, mul_pow, Real.sq_sqrt hα]
  simp only [e, ← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ S.lam ^ 2 * ((n : ℝ) / p))
  linarith

lemma thTt_symm (S : Sys n p k) (s : State k) (j : ℕ) (α β : Fin p × Fin k) : thTt S s j α β = thTt S s j β α := by
  simp only [thTt, skTt_symm]

variable {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}

lemma GRn_eq_GmS (x y : Rep n p k r) : GRn SR x y = GmS (thSv SR) x y := by
  ext a b
  simp only [GRn, cg, GmS, thSv, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Matrix.of_apply]

/-- The thermal part `δ Σ_l E⟨‖Γ_R¹² − S_l‖²⟩_l`. -/
def Sys.Wth (S : Sys n p k) (r : ℕ) (s : State k) : ℝ :=
  dl r * ∑ l ∈ range (r + 1), S.lev r s l fun x y =>
    frob (ovRR x y - S.Scond r s l x.1) (ovRR x y - S.Scond r s l x.1)

lemma th_scond (h : S.Good QL QR SR) (s : State k) (l : ℕ) :
    S.Scond r s l = Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l := by
  funext ω; ext a b
  simp only [Sys.Scond, Sl, Matrix.of_apply]
  rw [h.condPair_n s l (F' := fun x y => GmS (thSv SR) x y a b) fun x y hx hy => by rw [GRn_eq hx hy, GRn_eq_GmS]]

lemma th_hsB (h : S.Good QL QR SR) (x : Rep n p k r) : ∑ α, thSv SR α x ^ 2 ≤ p * trace QR := by
  have := h.frob_Rn x
  simp only [frob] at this
  simpa only [thSv, Fintype.sum_prod_type, pow_two] using this

lemma th_hsm (h : S.Good QL QR SR) (α : Fin p × Fin k) : Measurable (thSv (n := n) (r := r) SR α) := by
  obtain ⟨C, hC⟩ := h.Rn_OB (r := r)
  exact (hC α.1 α.2).1

lemma th_split (h : S.Good QL QR SR) {s : State k} (hs : s.1 ∈ Set.Icc (0 : ℝ) 1) :
    S.W r s = S.Wbr r s + S.Wth r s := by
  haveI := h.prob
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) hs
  have hB : (0 : ℝ) ≤ p * trace QR := mul_nonneg (Nat.cast_nonneg _) h.trQR
  simp only [Sys.W, Sys.Wbr, Sys.Wth, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (fun t => dl r * t) (Finset.sum_congr rfl fun l hl => ?_)
  have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
  rw [h.lev_n s l (F' := fun x y => frob (GmS (thSv SR) x y - S.rho r s l) (GmS (thSv SR) x y - S.rho r s l))
      fun x y hx hy => by rw [GRn_eq hx hy, GRn_eq_GmS],
    h.lev_n s l (F' := fun x _ => frob (Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1 - S.rho r s l)
      (Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1 - S.rho r s l)) fun x y hx hy => by rw [th_scond h],
    h.lev_n s l (F' := fun x y => frob (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)
      (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)) fun x y hx hy => by
        rw [GRn_eq hx hy, GRn_eq_GmS, th_scond h]]
  exact lev_split hH expMom_gauss h.outer.nz hB (th_hsm h) (th_hsB h) hlr _

lemma th_pairB (h : S.Good QL QR SR) (s : State k) :
    S.Wth r s = pairB (mkL n p k) S.π₀ (S.Hn (r := r) SR s) fun l x y =>
      frob (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)
        (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1) := by
  simp only [Sys.Wth, pairB]
  refine congrArg (fun t => dl r * t) (Finset.sum_congr rfl fun l _ => ?_)
  exact h.lev_n s l fun x y hx hy => by rw [GRn_eq hx hy, GRn_eq_GmS, th_scond h]

set_option maxHeartbeats 1000000 in
lemma th_thermal_of (h : S.Good QL QR SR) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {s : State k}
    (ht : s.1 ∈ Set.Icc (0 : ℝ) 1)
    (hainc : ∀ l < r, (s.2.1 (l + 1) - s.2.1 l - (ε * dl r) • (1 : KM k)).PosSemidef) :
    S.Wth r s ≤ thetaP n p r QR S.lam ε := by
  haveI := h.prob
  have hπ₀ : S.π₀ ≠ 0 := h.outer.nz
  obtain ⟨K, C₀, hH⟩ := h.HnOK (r := r) ht
  have hP : ExpMom (mkL n p k) := expMom_gauss
  rw [th_pairB h s]
  rcases (h.trQR).lt_or_eq with hQ | hQ
  · have hlam := h.hlam
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.hn
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 h.hp
    have hμ : 0 < S.lam ^ 2 * ((n : ℝ) / p) * ε := by have := hε.1; positivity
    have hlow : ∀ j, 1 ≤ j → j ≤ r → ∀ w : Fin p × Fin k → ℝ,
        (S.lam ^ 2 * ((n : ℝ) / p) * ε * dl r) * ∑ γ, w γ ^ 2 ≤ ∑ κ, (∑ γ, w γ * thTt S s j γ κ) ^ 2 :=
      fun j hj hjr w => by
      have h1 := thTt_low S s (mul_pos hε.1 (dl_pos r)).le hj (by
        have := hainc (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this) w
      have e : S.lam ^ 2 * ((n : ℝ) / p) * (ε * dl r) = S.lam ^ 2 * ((n : ℝ) / p) * ε * dl r := by ring
      rwa [e] at h1
    have hglv : ∀ (j : ℕ) (γ α : Fin p × Fin k) (z : Noise n p k → ℝ) (t : ℝ),
        (z + t • vg (n := n) α) (Sum.inr (Sum.inl γ)) = z (Sum.inr (Sum.inl γ)) + t * (if γ = α then 1 else 0) :=
      fun j γ α z t => by simp [vg, Pi.single_apply]
    have := skew_thermal_bound hH hP hπ₀ hQ h.hp (th_hsm h) (th_hsB h) (v := fun _ α => vg α)
      (gl := fun _ α z => z (Sum.inr (Sum.inl α))) (Tt := thTt S s) (fun j _ α => ibpDir_gauss _)
      (fun j γ => continuous_apply _) (fun j γ z => norm_le_pi_norm z _) hglv
      (fun j _ α => dirD_Hn S SR s j α) (fun j _ α γ => dirD_thSv SR j α γ) hμ hlow (thTt_symm S s)
    refine this.trans (le_of_eq ?_)
    simp only [thetaP]
  · -- `tr Q_R = 0`: the outer variable vanishes
    have hz : ∀ x : Rep n p k r, ∀ α, thSv SR α x = 0 := fun x α => by
      have h1 := th_hsB h x
      rw [← hQ, mul_zero] at h1
      have h2 : ∑ α, thSv SR α x ^ 2 = 0 := le_antisymm h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 α (mem_univ α)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hG : ∀ x y : Rep n p k r, GmS (thSv SR) x y = 0 := fun x y => by
      ext a b; simp only [GmS, Matrix.of_apply, hz, zero_mul, Finset.sum_const_zero, mul_zero, Matrix.zero_apply]
    have hSl : ∀ l ≤ r, ∀ ω, Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l ω = 0 := fun l hl ω => by
      ext a b
      have e : (fun x y : Rep n p k r => GmS (thSv SR) x y a b) = fun _ _ => 0 := by
        funext x y; rw [hG]; rfl
      rw [Matrix.zero_apply, show Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l ω a b =
        condPair (mkL n p k) S.π₀ (S.Hn SR s) l (fun x y : Rep n p k r => GmS (thSv SR) x y a b) ω from rfl, e]
      exact hH.condPair_const hP hπ₀ hl 0 ω
    have e : ∀ l ∈ range (r + 1), lev (mkL n p k) S.π₀ (S.Hn SR s) l (fun (x y : Rep n p k r) =>
        frob (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)
          (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)) = 0 := fun l hl => by
      have hlr : l ≤ r := by have := Finset.mem_range.1 hl; omega
      have e2 : (fun (x y : Rep n p k r) =>
          frob (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)
            (GmS (thSv SR) x y - Sl (mkL n p k) S.π₀ (S.Hn SR s) (thSv SR) l x.1)) = fun _ _ => 0 := by
        funext x y; rw [hG, hSl l hlr]; simp [frob]
      rw [e2]; exact hH.lev_const hP hπ₀ hlr 0
    rw [pairB, Finset.sum_congr rfl e, Finset.sum_const_zero, mul_zero]
    have : (0 : ℝ) ≤ thetaP n p r QR S.lam ε := by
      simp only [thetaP, ← hQ]; simp
    exact this

lemma th_thermal (h : S.Good QL QR SR) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {s : State k}
    (hs : SEps r QL QR ε s) : S.Wth r s ≤ thetaP n p r QR S.lam ε :=
  th_thermal_of h hε hs.t hs.ainc

/-- **`lem:skew_vanish`**, `eq:thetap`: on `𝔖_ε`, at every `λ` and for every landscape, `W_br ≤ W ≤ W_br + θ_p`. -/
theorem lem_skew_vanish_theta (h : S.Good QL QR SR) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {s : State k}
    (hs : SEps r QL QR ε s) :
    S.Wbr r s ≤ S.W r s ∧ S.W r s ≤ S.Wbr r s + thetaP n p r QR S.lam ε := by
  have h1 := th_split (r := r) h hs.t
  have h2 : 0 ≤ S.Wth r s := mul_nonneg (dl_pos r).le (Finset.sum_nonneg fun l _ =>
    S.lev_nonneg s l fun x y => frob_self_nonneg _)
  have h3 := th_thermal h hε hs
  constructor <;> linarith

end GaussianComparison.Cascade
