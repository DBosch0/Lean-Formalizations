import GaussianComparison.Attention.ShortcutDelayBall
import GaussianComparison.Static.MGordon
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Metric Finset
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {A N L K r : ℝ} {S : Set E}
    {ι : Type*} [Fintype ι]

theorem diameter_union (D : ι → Set E) (hn : 0 ≤ N) (ha : 0 ≤ A)
    (hs : S ⊆ ⋃ i, D i) (hd : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, ‖x-y‖ ≤ exp (-A)*√N) :
    (stdGaussian E).real S ≤ Fintype.card ι * exp (N-A*((finrank ℝ E:ℝ)-1)) := by
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le D).trans ?_)
  simpa using sum_le_sum (s := univ) (fun i _ => gaussian_diameter hn ha (hd i))

theorem score_cover (V : Submodule ℝ F) (f : E → F) (label : E → ι)
    (hn : 0 ≤ N) (ha : 0 ≤ A) (hl : 0 ≤ L) (hk : 0 ≤ K) (hr : 0 < r)
    (he : K*(4*r) ≤ exp (-A)*√N)
    (hb : ∀ x ∈ S, ‖x‖ ≤ 8*√N)
    (hu : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ L*‖x-y‖)
    (hi : ∀ x ∈ S, ∀ y ∈ S, label x = label y → ‖x-y‖ ≤ K*‖f x-f y‖)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∃ v : V, ‖f x-f y-(v:F)‖ ≤ r) :
    (stdGaussian E).real S ≤ Fintype.card ι *
      (1+2*(16*L*√N+r)/r)^finrank ℝ V * exp (N-A*((finrank ℝ E:ℝ)-1)) := by
  classical
  rcases S.eq_empty_or_nonempty with hem|⟨a,ha'⟩
  · rw [hem,measureReal_empty]; positivity
  let R := 16*L*√N+r
  obtain ⟨C,_,hc,hnet⟩ := GaussianComparison.Static.net_of_bounded
    (S := {v : V | ‖v‖ ≤ R}) hr (by unfold R; positivity : 0 ≤ R) (fun _ h => h)
  let D := fun j : ι × ↥C => {x ∈ S | label x = j.1 ∧ ‖f x-f a-(j.2.val:F)‖ ≤ 2*r}
  have hc' : (Fintype.card (ι × ↥C):ℝ) ≤ Fintype.card ι *
      (1+2*(16*L*√N+r)/r)^finrank ℝ V := by
    rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  refine le_trans (diameter_union D hn ha ?_ ?_) (mul_le_mul_of_nonneg_right hc' (by positivity))
  · intro x hx
    obtain ⟨v,hv⟩ := hs x hx a ha'
    have hv' : ‖v‖ ≤ R := by
      have h₁ := (hu x hx a ha').trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hb _ hx) (hb _ ha'))) hl)
      change ‖(v:F)‖ ≤ _
      unfold R
      linarith only [h₁,hv,norm_sub_norm_le (v:F) (f x-f a),norm_sub_rev (v:F) (f x-f a)]
    obtain ⟨q,hq,he'⟩ := hnet v hv'
    rw [dist_eq_norm] at he'
    change ‖(v:F)-(q:F)‖ ≤ r at he'
    refine Set.mem_iUnion.mpr ⟨(label x,⟨q,hq⟩),hx,rfl,?_⟩
    change ‖f x-f a-(q:F)‖ ≤ _
    exact (norm_sub_le_norm_sub_add_norm_sub _ (v:F) _).trans (by linarith)
  · rintro j x ⟨hx,hx',hx''⟩ y ⟨hy,hy',hy''⟩
    apply (hi x hx y hy (hx'.trans hy'.symm)).trans
    apply le_trans _ he
    apply mul_le_mul_of_nonneg_left _ hk
    rw [← sub_sub_sub_cancel_right (f x) (f y) (f a),
      ← sub_sub_sub_cancel_right (f x-f a) (f y-f a) (j.2.val:F)]
    exact (norm_sub_le _ _).trans (by linarith only [hx'',hy''])

end
end GaussianComparison.Attention.Shortcut
