import GaussianComparison.Attention.ShortcutThreeTests

/-! Paper VII, Sections 6.3–6.4. Perturbing Gram weights on a fixed design. -/
namespace GaussianComparison.Attention.Shortcut
open Real
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def gramLinear (Y : Fin n → Example E) (r : Fin n → ℝ) (ρ : ℝ) :=
  ((1-2*ρ) • (LinearMap.id : E →ₗ[ℝ] E)) +
    ((n:ℝ)⁻¹/2) • ∑ i, r i • (symOp (Y i).p (Y i).weighted).toLinearMap

theorem gramLinear_apply (Y : Fin n → Example E) (r : Fin n → ℝ) (ρ : ℝ) (w : E) :
    gramLinear Y r ρ w = (1-2*ρ) • w + ((n:ℝ)⁻¹/2) •
      ∑ i, r i • symOp (Y i).p (Y i).weighted w := by
  simp [gramLinear,LinearMap.sum_apply]

theorem gramLinear_exact (v : E) (d ρ : ℝ) (X : TrainingPairs E n) :
    gramLinear (offData v d X) (fun i => (offData v d X i).k) ρ = offOperator v d ρ X := by
  ext w
  rw [gramLinear_apply,off_apply]
  simp only [offRow,offData,Function.comp_apply,sym_apply]
  module

theorem gram_change_pairing {Y : Fin n → Example E} {r s : Fin n → ℝ} {B ε : ℝ}
    (hd : DesignBound Y B) (hb : 0 ≤ B) (he : 0 ≤ ε) (hr : ∀ i, |r i - s i| ≤ ε)
    (ht : ∀ i, |(Y i).t| ≤ 1/2) (hs : ∀ i, |(Y i).s| ≤ 1/2)
    (ρ : ℝ) {w z : E} (hz : ‖z‖ = ‖w‖) :
    ⟪gramLinear Y r ρ w - gramLinear Y s ρ w,z⟫_ℝ ≤ ε*B/2*‖w‖^2 := by
  let f := fun i => ⟪symOp (Y i).p (Y i).weighted w,z⟫_ℝ
  have hi (i : Fin n) : r i*f i - s i*f i ≤ ε/2*(pairEnergy (Y i) w + pairEnergy (Y i) z) := by
    let X := Y i
    have h := weighted_energy X (ht i) (hs i)
    have hf : |f i| ≤ (pairEnergy X w+pairEnergy X z)/2 := by
      change |⟪symOp X.p X.weighted w,z⟫_ℝ| ≤ _
      rw [sym_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left,abs_le]
      constructor <;> nlinarith only [h w,h z,
        sq_nonneg (⟪X.p,w⟫_ℝ+⟪X.weighted,z⟫_ℝ),sq_nonneg (⟪X.p,w⟫_ℝ-⟪X.weighted,z⟫_ℝ),
        sq_nonneg (⟪X.p,z⟫_ℝ+⟪X.weighted,w⟫_ℝ),sq_nonneg (⟪X.p,z⟫_ℝ-⟪X.weighted,w⟫_ℝ)]
    rw [← sub_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hr i) hf (abs_nonneg _) he)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib] at hu
  have h := hu.trans (mul_le_mul_of_nonneg_left (add_le_add (hd w) (hd z)) (by positivity))
  rw [hz] at h
  rw [gramLinear_apply,gramLinear_apply,add_sub_add_left_eq_sub,← smul_sub,
    real_inner_smul_left,inner_sub_left,sum_inner,sum_inner]
  simp only [real_inner_smul_left]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)⁻¹/2)).trans ?_
  by_cases hn : (n:ℝ) = 0
  · rw [hn,inv_zero,zero_div,zero_mul]; positivity
  field_simp
  exact le_of_eq (by ring)


theorem gram_change {Y : Fin n → Example E} {r s : Fin n → ℝ} {B ε : ℝ}
    (hd : DesignBound Y B) (hb : 0 ≤ B) (he : 0 ≤ ε) (hr : ∀ i, |r i - s i| ≤ ε)
    (ht : ∀ i, |(Y i).t| ≤ 1/2) (hs : ∀ i, |(Y i).s| ≤ 1/2) (ρ : ℝ) (w : E) :
    ‖gramLinear Y r ρ w - gramLinear Y s ρ w‖ ≤ ε*B/2*‖w‖ := by
  let y := gramLinear Y r ρ w - gramLinear Y s ρ w
  change ‖y‖ ≤ _
  by_cases hw : w = 0
  · simp [y,hw]
  by_cases hy : y = 0
  · rw [hy,norm_zero]; positivity
  have hp := norm_pos_iff.mpr hy
  let z := (‖w‖/‖y‖) • y
  have hz : ‖z‖ = ‖w‖ := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have hx : ⟪y,z⟫_ℝ = ‖w‖*‖y‖ := by
    unfold z
    rw [inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hh : ⟪y,z⟫_ℝ ≤ _ := gram_change_pairing hd hb he hr ht hs ρ hz
  rw [hx] at hh
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hw)).mp
  exact hh.trans (le_of_eq (by ring))

def halfOperator (v : E) (d ρ : ℝ) (X : TrainingPairs E n) :=
  gramLinear (offData v d X) (fun _ => 1/2) ρ

theorem half_change {v : E} {d B ε : ℝ} {X : TrainingPairs E n}
    (h : DesignBound (offData v d X) B) (hb : 0 ≤ B) (he : 0 ≤ ε)
    (hr : ∀ i, |(offData v d X i).k - 1/2| ≤ ε) (ρ : ℝ) (w : E) :
    ‖offOperator v d ρ X w - halfOperator v d ρ X w‖ ≤ ε*B/2*‖w‖ := by
  rw [← gramLinear_exact]
  exact gram_change h hb he hr (fun i => target_bound v (X i))
    (fun i => target_bound v (X i).swap) ρ w

private theorem inner_change (x y w z : E) :
    |⟪x,w⟫_ℝ-⟪y,z⟫_ℝ| ≤ ‖x-y‖*‖w‖+‖y‖*‖w-z‖ := by
  have h := (abs_add_le ⟪x-y,w⟫_ℝ ⟪y,w-z⟫_ℝ).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  rw [inner_sub_left,inner_sub_right,sub_add_sub_cancel] at h
  exact h

theorem testMoments_change {v : E} {M N : E →ₗ[ℝ] E} {K δ : ℝ}
    (hv : ‖v‖ = 1) (hk : 1 ≤ K) (hd : 0 ≤ δ) (hm : ∀ w, ‖M w‖ ≤ K*‖w‖)
    (hn : ∀ w, ‖N w‖ ≤ K*‖w‖) (he : ∀ w, ‖M w-N w‖ ≤ δ*‖w‖) :
    dist (testMoments M v) (testMoments N v) ≤ 3*K^2*δ := by
  have hk' : 0 ≤ K := by linarith
  have a := hm v
  have b := hn v
  have c := he v
  rw [hv,mul_one] at a b c
  have h₁ : δ ≤ K*δ := by nlinarith
  have h₂ : K*δ ≤ K^2*δ := by nlinarith [mul_le_mul_of_nonneg_right h₁ hk']
  have h₃ : ‖M (M v)-N (N v)‖ ≤ δ*K+K*δ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (N (M v)) _).trans (add_le_add
      ((he _).trans (mul_le_mul_of_nonneg_left a hd)) ?_)
    rw [← map_sub]
    exact (hn _).trans (mul_le_mul_of_nonneg_left c hk')
  simp only [testMoments,Prod.dist_eq,Real.dist_eq,max_le_iff]
  refine ⟨?_,?_,?_⟩
  · rw [← inner_sub_right]
    apply (abs_real_inner_le_norm _ _).trans
    rw [hv,one_mul]; linarith
  · rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    refine (inner_change _ _ _ _).trans ?_
    linarith [mul_le_mul c a (norm_nonneg _) hd,mul_le_mul b c (norm_nonneg _) hk']
  · refine (inner_change _ _ _ _).trans ?_
    have h₄ := (hm (M v)).trans (mul_le_mul_of_nonneg_left a hk')
    linarith only [mul_le_mul c h₄ (norm_nonneg _) hd,mul_le_mul b h₃ (norm_nonneg _) hk']


theorem half_moments {v : E} {d ε ρ : ℝ} {X : TrainingPairs E n}
    (hv : ‖v‖ = 1) (hd : 0 < d) (hn : (n:ℝ) ≤ 5*d) (hρ : |1-2*ρ| ≤ 2)
    (h : DesignBound (offData v d X) 4.4) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hr : ∀ i, |(offData v d X i).k - 1/2| ≤ ε) :
    dist (testMoments (offOperator v d ρ X) v) (testMoments (halfOperator v d ρ X) v) ≤
      20000*ε := by
  have hm (w : E) : ‖offOperator v d ρ X w‖ ≤ 51*‖w‖ := by
    refine (off_operator_bound hd (by norm_num) (by norm_num) hn h ρ w).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hc := half_change h (by norm_num) he hr ρ
  refine (testMoments_change (K := 54) hv (by norm_num) (by positivity)
    (fun w => (hm w).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)))
    ?_ hc).trans (by linarith)
  intro w
  have ht := norm_le_norm_sub_add (halfOperator v d ρ X w) (offOperator v d ρ X w)
  rw [norm_sub_rev] at ht
  refine ht.trans ((add_le_add (hc w) (hm w)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end
end GaussianComparison.Attention.Shortcut
