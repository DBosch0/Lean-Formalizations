import GaussianComparison.Attention.ShortcutSampling
import GaussianComparison.Attention.ShortcutTaylor

/-! Paper VII. Coefficients and fifth-order error for the exact empirical map. -/
namespace GaussianComparison.Attention.Shortcut
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev RealCLM (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] := A →L[ℝ] B

abbrev CubicMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  RealCLM E (RealCLM E (RealCLM E E))

def rowThird (x p : E) (k : ℝ) : CubicMap E :=
  (-k/8) • (innerSL ℝ x).smulRight ((innerSL ℝ p).smulRight (symOp x p))

def rowEnvelope (x p : E) (k : ℝ) := |k| * (‖x‖*‖p‖)^3/2

theorem row_update_error (x p w : E) (k t : ℝ) (ht : |t| ≤ 1/2) :
    ‖(-2:ℝ) • rowGrad x p k t w - (k*t/2) • symOp x p w -
      rowThird x p k w w w‖ ≤ rowEnvelope x p k * ‖w‖^5 := by
  have he : (-2:ℝ) • rowGrad x p k t w - (k*t/2) • symOp x p w -
      rowThird x p k w w w = (-k) • remainderGrad x p t w := by
    simp only [rowGrad,rowThird,smul_apply,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply,remainderGrad,rowSlope,score,logit]
    module
  rw [he,norm_smul,Real.norm_eq_abs,abs_neg]
  apply (mul_le_mul_of_nonneg_left (gradient_fifth ht x p w) (abs_nonneg k)).trans
  exact le_of_eq (by unfold rowEnvelope; ring)

def pairThird (X : Example E) (g : E) :=
  rowThird (X.x+g) (X.p+2 • g) X.k + rowThird (X.y-g) (-(X.p+2 • g)) X.k

def pairEnvelope (X : Example E) (g : E) :=
  rowEnvelope (X.x+g) (X.p+2 • g) X.k + rowEnvelope (X.y-g) (-(X.p+2 • g)) X.k

theorem pair_update_error (X : Example E) (g w : E) (ht : |X.t| ≤ 1/2) (hs : |X.s| ≤ 1/2) :
    ‖(-2:ℝ) • (X.grad g w - X.hess g w) - pairThird X g w w w‖ ≤
      pairEnvelope X g * ‖w‖^5 := by
  let p := X.p+2 • g
  have he : X.hess g w = (-X.k*X.t/4) • symOp (X.x+g) p w +
      (-X.k*X.s/4) • symOp (X.y-g) (-p) w := by
    simp only [Example.hess,Example.weighted,Example.total,p,smul_apply,sym_apply,
      inner_add_left,inner_sub_left,inner_neg_left,real_inner_smul_left]
    module
  have h₁ := row_update_error (X.x+g) p w X.k X.t ht
  have h₂ := row_update_error (X.y-g) (-p) w X.k X.s hs
  rw [he,pairEnvelope,add_mul]
  simp only [Example.grad,pairThird,add_apply]
  convert (norm_add_le _ _).trans (add_le_add h₁ h₂) using 2
  unfold p
  module

variable {ι : Type*} [Fintype ι]

def averageMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : ι → F) :=
  (Fintype.card ι:ℝ)⁻¹ • ∑ i, x i

theorem empirical_step_error (X : ι → Example E) (ρ : ℝ) (g w : E)
    (ht : ∀ i, |(X i).t| ≤ 1/2) (hs : ∀ i, |(X i).s| ≤ 1/2) :
    ‖update X ρ g w - linearStep X ρ g w -
      averageMap (fun i => pairThird (X i) g) w w w‖ ≤
    averageMap (fun i => pairEnvelope (X i) g) * ‖w‖^5 := by
  let e := fun i => (-2:ℝ) • ((X i).grad g w - (X i).hess g w) - pairThird (X i) g w w w
  have he : update X ρ g w - linearStep X ρ g w -
      averageMap (fun i => pairThird (X i) g) w w w = averageMap e := by
    simp only [update,linearStep,empGrad,empHess,averageMap,e,smul_apply,add_apply,
      sub_apply,sum_apply,ContinuousLinearMap.id_apply,Finset.sum_sub_distrib,
      ← Finset.smul_sum]
    module
  rw [he,averageMap,averageMap,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    smul_eq_mul,mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    pair_update_error (X i) g w (ht i) (hs i))


theorem cubic_map_norm (T : CubicMap E) (x y z : E) :
    ‖T x y z‖ ≤ ‖T‖*‖x‖*‖y‖*‖z‖ := by
  apply ((T x y).le_opNorm z).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact ((T x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _))

theorem cubic_map_change (T : CubicMap E) {x z : E} {r : ℝ} (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖T x x x - T z z z‖ ≤ 3*‖T‖*r^2*‖x-z‖ := by
  have hr := (norm_nonneg x).trans hx
  rw [show T x x x - T z z z = T (x-z) x x + T z (x-z) x + T z z (x-z) by
    simp only [map_sub,sub_apply]; abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add (cubic_map_norm _ _ _ _)
    (cubic_map_norm _ _ _ _))) (cubic_map_norm _ _ _ _)).trans
  calc
    _ ≤ ‖T‖*‖x-z‖*r*r + ‖T‖*r*‖x-z‖*r + ‖T‖*r*r*‖x-z‖ := by gcongr
    _ = _ := by ring

/-- Coefficient errors on the finite sample before solving the recurrence. -/
structure SampleBounds (G : Growing E) (D : E → Bool → E) (δ H : ℝ) : Prop where
  nonneg : 0 ≤ δ
  scale : 0 ≤ H
  gate : ∀ b, ∃ T : CubicMap E, ‖T‖ ≤ H ∧ (∀ x, G.P x b = G.y (T x x x)) ∧
    ∀ x, ‖x‖ ≤ 1 → ‖D x b - G.M x b - T x x x‖ ≤ H*(δ*‖x‖+‖x‖^5)

variable {G : Growing E} {D : E → Bool → E} {δ H : ℝ}

theorem sample_local (hs : SampleBounds G D δ H) {R : ℝ} (hr : R ≤ 1)
    (hR : 3*H*(δ+R^2) ≤ 0.01) : LocalControl G D δ (3*H) R := by
  have hd := hs.nonneg
  have hH := hs.scale
  have h1 (x : E) (b : Bool) (hx : ‖x‖ ≤ R) :
      ‖D x b - G.M x b‖ ≤ 3*H*(δ*‖x‖ + ‖x‖^3) := by
    obtain ⟨T,hT,_,he⟩ := hs.gate b
    have ht : ‖T x x x‖ ≤ H*‖x‖^3 := by
      apply (cubic_map_norm T x x x).trans
      rw [show ‖T‖*‖x‖*‖x‖*‖x‖ = ‖T‖*‖x‖^3 by ring]
      gcongr
    have h5 : ‖x‖^5 ≤ ‖x‖^3 := pow_le_pow_of_le_one (norm_nonneg _) (hx.trans hr) (by decide)
    have hh := norm_le_norm_sub_add (D x b-G.M x b) (T x x x)
    linarith only [ht,hh,he x (hx.trans hr),mul_le_mul_of_nonneg_left h5 hH,
      mul_nonneg hH (mul_nonneg hd (norm_nonneg x)),mul_nonneg hH (pow_nonneg (norm_nonneg x) 3)]
  refine ⟨hd,by positivity,?_,h1,?_⟩
  · intro x b hx
    have he := norm_le_norm_sub_add (D x b) (G.M x b)
    have hb : 3*H*(δ+‖x‖^2) ≤ 0.01 := by
      apply le_trans _ hR
      gcongr
    linarith only [he,h1 x b hx,G.growth x b,mul_le_mul_of_nonneg_right hb (norm_nonneg x)]
  · intro x z b r hx hz h
    have h0 := (norm_nonneg x).trans hx
    obtain ⟨T,hT,hP,he⟩ := hs.gate b
    rw [hP,← G.teacher,← map_sub,← map_sub]
    apply (G.ynorm _).trans
    apply (norm_sub_le_norm_sub_add_norm_sub _ (T x x x) _).trans
    apply (add_le_add (he x (hx.trans (h.trans hr))) (cubic_map_change T hx hz)).trans
    calc
      _ ≤ H*(δ*r+r^5) + 3*H*r^2*‖x-z‖ := by gcongr
      _ ≤ _ := by linarith only [mul_nonneg hH (show 0 ≤ δ*r+r^5 by positivity)]


abbrev Coefficients (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  RealCLM E E × CubicMap E × ℝ

def coefficients (X : Example E) (g : E) : Coefficients E :=
  ((-2:ℝ) • X.hess g,pairThird X g,pairEnvelope X g)

def coeffStep (ρ : ℝ) (A : Coefficients E) (x : E) := (1-2*ρ) • x + A.1 x

theorem empirical_linear (X : ι → Example E) (ρ : ℝ) (g w : E) :
    linearStep X ρ g w = coeffStep ρ (averageMap (fun i => coefficients (X i) g)) w := by
  simp only [linearStep,empHess,averageMap,coeffStep,coefficients,sub_apply,add_apply,
    smul_apply,ContinuousLinearMap.id_apply,Prod.smul_fst,Prod.fst_sum,sum_apply,← Finset.smul_sum]
  module

theorem empirical_sample_bounds (X : ι → Example E) (ρ : ℝ) (g : Bool → E)
    (ht : ∀ i, |(X i).t| ≤ 1/2) (hs : ∀ i, |(X i).s| ≤ 1/2)
    (A : Bool → Coefficients E)
    (hl : ∀ x b, G.M x b = coeffStep ρ (A b) x)
    (hc : ∀ x b, G.P x b = G.y ((A b).2.1 x x x))
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hH : 0 ≤ H) (ha : ∀ b, ‖A b‖ ≤ H)
    (he : ∀ b, ‖averageMap (fun i => coefficients (X i) (g b)) - A b‖ ≤ H*δ) :
    SampleBounds G (fun x b => update X ρ (g b) x) δ (2*H) := by
  refine ⟨hδ,by positivity,fun b => ?_⟩
  have hT := (norm_fst_le (A b).2).trans ((norm_snd_le (A b)).trans (ha b))
  refine ⟨(A b).2.1,by linarith,fun x => hc x b,?_⟩
  intro x hx
  let B := averageMap (fun i => coefficients (X i) (g b))
  have hm : ‖B - A b‖ ≤ H*δ := he b
  have hB : ‖B‖ ≤ 2*H := by
    linarith [norm_le_norm_sub_add B (A b),ha b,mul_le_of_le_one_right hH hd]
  have h3 : B.2.2 ≤ 2*H := by
    exact (le_abs_self _).trans ((norm_snd_le B.2).trans ((norm_snd_le B).trans hB))
  have hr : ‖update X ρ (g b) x - coeffStep ρ B x - B.2.1 x x x‖ ≤ 2*H*‖x‖^5 := by
    have h := empirical_step_error X ρ (g b) x ht hs
    rw [empirical_linear] at h
    have he1 : B.2.1 = averageMap (fun i => pairThird (X i) (g b)) := by
      simp only [B,averageMap,coefficients,Prod.smul_snd,Prod.smul_fst,Prod.snd_sum,Prod.fst_sum]
    have he2 : B.2.2 = averageMap (fun i => pairEnvelope (X i) (g b)) := by
      simp only [B,averageMap,coefficients,Prod.smul_snd,Prod.snd_sum]
    rw [he1]
    rw [he2] at h3
    exact h.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hL : ‖(B-A b).1 x‖ ≤ H*δ*‖x‖ :=
    ((B-A b).1.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((norm_fst_le _).trans hm) (norm_nonneg x))
  have hC : ‖(B-A b).2.1 x x x‖ ≤ H*δ*‖x‖ := by
    apply (cubic_map_norm _ _ _ _).trans
    have ht' := (norm_fst_le (B-A b).2).trans ((norm_snd_le _).trans hm)
    rw [show ∀ a z : ℝ, a*z*z*z = a*z^3 by intros; ring]
    have hpow : ‖x‖^3 ≤ ‖x‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg x) hx (show 1 ≤ 3 by decide)
    exact mul_le_mul ht' hpow (by positivity) (by positivity)
  rw [hl,show update X ρ (g b) x - coeffStep ρ (A b) x - (A b).2.1 x x x =
      (update X ρ (g b) x - coeffStep ρ B x - B.2.1 x x x) +
      (B-A b).1 x + (B-A b).2.1 x x x by
        simp only [coeffStep,Prod.fst_sub,Prod.snd_sub,sub_apply]
        abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add hr hL)) hC).trans
  exact le_of_eq (by ring)


open Module

variable {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def testFields (A : Bool → Ω → F) (j : Bool × Fin (finrank ℝ F)) (x : Ω) :=
  (finBasis ℝ F).coord j.2 (A j.1 x)

omit [IsProbabilityMeasure μ] in
theorem tests_square {A : Bool → Ω → F} (h : ∀ b, MemLp (A b) 2 μ)
    (j : Bool × Fin (finrank ℝ F)) : MemLp (testFields A j) 2 μ := by
  let L := ((finBasis ℝ F).coord j.2).toContinuousLinearMap
  refine ((h j.1).norm.const_mul ‖L‖).mono' ?_ (ae_of_all _ fun x => L.le_opNorm _)
  exact L.continuous.comp_aestronglyMeasurable (h j.1).aestronglyMeasurable

def basisSize (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :=
  ∑ i, ‖finBasis ℝ F i‖

theorem tests_bound {A : Bool → Ω → F} (h : ∀ b, MemLp (A b) 2 μ)
    {n : ℕ} {X : Fin n → Ω} (hc : closeAverages μ (testFields A) δ X) (b : Bool) :
    ‖averageMap (fun i => A b (X i)) - ∫ x, A b x ∂μ‖ ≤ basisSize F * δ := by
  let B := finBasis ℝ F
  let u := averageMap (fun i => A b (X i)) - ∫ x, A b x ∂μ
  have hcoord (i) : |B.repr u i| ≤ δ := by
    let L := (B.coord i).toContinuousLinearMap
    have hh : |average (fun x => L (A b x)) X - ∫ x, L (A b x) ∂μ| ≤ δ := hc (b,i)
    change |L u| ≤ δ
    rw [L.integral_comp_comm ((h b).integrable (by norm_num))] at hh
    simp only [u,averageMap,map_sub,map_smul,map_sum,smul_eq_mul,Fintype.card_fin]
    simpa only [average,div_eq_inv_mul] using hh
  change ‖u‖ ≤ _
  conv_lhs => rw [← B.sum_repr u]
  unfold basisSize
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (hcoord i) (norm_nonneg _)


open Filter Topology Real
variable [FiniteDimensional ℝ E]

def sampleCoefficients (X : Ω → Example E) (g : Bool → E) (b : Bool) (x : Ω) :=
  coefficients (X x) (g b)

def reference (μ : Measure Ω) (X : Ω → Example E) (g : Bool → E) (b : Bool) :=
  ∫ a, sampleCoefficients X g b a ∂μ

def sampleStep {n : ℕ} (X : Ω → Example E) (g : Bool → E) (ρ : ℝ)
    (p : Fin n → Ω) (w : E) (b : Bool) := update (X ∘ p) ρ (g b) w

theorem coefficient_test {X : Ω → Example E} {g : Bool → E}
    (hi : ∀ b, MemLp (sampleCoefficients X g b) 2 μ)
    (ht : ∀ x, |(X x).t| ≤ 1/2) (hs : ∀ x, |(X x).s| ≤ 1/2)
    (ρ : ℝ) (hl : ∀ x b, G.M x b = coeffStep ρ (reference μ X g b) x)
    (hc : ∀ x b, G.P x b = G.y ((reference μ X g b).2.1 x x x))
    (hH : 0 ≤ H) (hb : basisSize (Coefficients E) ≤ H)
    (ha : ∀ b, ‖reference μ X g b‖ ≤ H)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) {R : ℝ} (hr : R ≤ 1) (hR : 6*H*(δ+R^2) ≤ 0.01)
    {n : ℕ} {p : Fin n → Ω} (hp : closeAverages μ (testFields (sampleCoefficients X g)) δ p) :
    LocalControl G (sampleStep X g ρ p) δ (6*H) R := by
  have h := empirical_sample_bounds (X ∘ p) ρ g (fun i => ht _) (fun i => hs _)
    (reference μ X g) hl hc hδ hd hH ha
    (fun b => (tests_bound hi hp b).trans (mul_le_mul_of_nonneg_right hb hδ))
  rw [show 6*H = 3*(2*H) by ring] at hR ⊢
  exact sample_local h hr hR


def failsOrder (y : E →ₗ[ℝ] ℝ) (D : E → Bool → E) (w : E) (ε : ℝ) :=
  ¬(∀ T : ℕ, (T:ℝ) ≤ log (1/ε) → ∀ s : List Bool, s.length = T → s ≠ sortedGates s →
      |y (s.foldl D (ε • w))| < |y ((sortedGates s).foldl D (ε • w))|)

theorem empirical_growing {X : Ω → Example E} {g : Bool → E}
    (hi : ∀ b, MemLp (sampleCoefficients X g b) 2 μ)
    (ht : ∀ x, |(X x).t| ≤ 1/2) (hs : ∀ x, |(X x).s| ≤ 1/2)
    (w : E) {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    ∃ V : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n : ℕ, (1/ε)^5 ≤ (n:ℝ) →
    ∀ (G : Growing E) (ρ : ℝ),
    c ≤ G.y w → k ≤ G.K*G.y w*(G.m w)^2 →
    (∀ x b, G.M x b = coeffStep ρ (reference μ X g b) x) →
    (∀ x b, G.P x b = G.y ((reference μ X g b).2.1 x x x)) →
    (sampleLaw μ n).real {p | failsOrder G.y (sampleStep X g ρ p) w ε} ≤
      V * ε^(0.004:ℝ) := by
  let B := basisSize (Coefficients E)
  let H := 1 + |B| + ‖reference μ X g false‖ + ‖reference μ X g true‖
  have hh : 0 < H := by unfold H; positivity
  have hb : B ≤ H := by
    unfold H
    linarith [le_abs_self B,norm_nonneg (reference μ X g false),norm_nonneg (reference μ X g true)]
  have ha (b : Bool) : ‖reference μ X g b‖ ≤ H := by
    unfold H
    cases b <;> linarith [abs_nonneg B,norm_nonneg (reference μ X g false),
      norm_nonneg (reference μ X g true)]
  let R := min 1 (0.01/(12*H))
  have hr : 0 < R := by unfold R; positivity
  have hr1 : R ≤ 1 := min_le_left _ _
  have hR : R*(12*H) ≤ 0.01 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hlim : Tendsto (fun ε : ℝ => ε^(2.498:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hh := (continuousAt_id.rpow_const (x := (0:ℝ)) (p := (2.498:ℝ))
      (Or.inr (by norm_num))).tendsto
    simpa [Real.zero_rpow (by norm_num : (2.498:ℝ) ≠ 0)] using hh.mono_left nhdsWithin_le_nhds
  let F := testFields (sampleCoefficients X g)
  refine ⟨∑ i, Var[F i; μ],?_⟩
  filter_upwards [sampling_order_epsilon (E := E) (tests_square hi) (max 1 ‖w‖)
    (6*H) R c k (le_max_left _ _) hr hc hk,hlim.eventually_lt_const hr,
    self_mem_nhdsWithin] with ε hε hd he
  change 0 < ε at he
  intro n hn G ρ hy hp hl hP
  apply hε n hn G (sampleStep X g ρ) w (le_max_right _ _) hy hp
  intro p hclose
  apply coefficient_test hi ht hs ρ hl hP hh.le hb ha (by positivity) (hd.le.trans hr1) hr1 _ hclose
  have h2 : R^2 ≤ R := by nlinarith
  linarith only [hR,mul_le_mul_of_nonneg_left (add_le_add hd.le h2) hh.le]

end
end GaussianComparison.Attention.Shortcut
