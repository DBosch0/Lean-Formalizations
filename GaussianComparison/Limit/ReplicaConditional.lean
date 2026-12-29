/- Paper III. Conditional on the matrix, with the original code integrated out. -/
import GaussianComparison.Limit.ReplicaSite
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica
open FiniteRank

set_option maxHeartbeats 1000000 in
theorem conditional_diagonal {dimB : ℕ → ℕ} (s : Band dimB) (n m : ℕ → ℕ) (X : ∀ j, Mat (n j) (dimB j+1))
    (r : ℕ → ℝ) {α β κ L U l q : ℝ} (ha : 0 < α) (hk : 0 < κ) (hb : κ < β)
    (hL : 0 < L) (hq : 0 < q) (scale : (q-l) / √q = 1/(α*κ))
    (hn : ∀ j, 0 < n j) (hr : ∀ j, 0 < r j)
    (hsize : ∀ j, r j * (↑(dimB j+1 : ℕ):ℝ) = n j) (hr' : Tendsto r atTop (𝓝 α))
    (hl : ∀ j, s.l j = dW (r j) (X j) (s.o j))
    (hd : ∀ j, s.d j = fun i => dW (r j) (X j) ((s.o j).succAbove i))
    (hmin : ∀ j i, s.l j ≤ dW (r j) (X j) i)
    (bounds : ∀ j i, dW (r j) (X j) i ∈ Icc L U)
    (hbot : Tendsto s.l atTop (𝓝 l)) (hlo : Tendsto s.b atTop (𝓝 q))
    (hhi : Tendsto s.c atTop (𝓝 q))
    (hloc : Tendsto (fun j => ((m j:ℝ)+1) * s.test j (mix (m j) β (X j) 1) (s.inside j)ᶜ)
      atTop (𝓝 0)) :
    Tendsto (fun j => ((m j:ℝ)+1) * ∫ y, mix (m j) β (X j) 2
      (ray (s.o j) (s.l j) (s.d j) y) ∂gaussPi (dimB j+1)) atTop (𝓝 (1 - κ/β)) := by
  have hb0 := (hk.trans hb).le
  let f := fun j => mix (m j) β (X j) 1
  let M := fun j => (m j:ℝ)+1
  have hnorm (j) : M j * (∫ y, f j (ray (s.o j) (s.l j) (s.d j) y) ∂gaussPi (dimB j+1)) = 1 := by
    rw [hl,hd]
    exact mix_normalised _ hb0 (hn j) (hr j) (hsize j) _ _
  let S := of_weight s f M (fun j => mix_properties _ hb0 _ 1) (by intro j; unfold M; positivity)
    (by intro j; simpa only [Band.test,indicator_univ,Function.comp_def] using hnorm j)
    hloc hbot hlo hhi
  have hfull (j i) : dfull (s.o j) (s.l j) (s.d j) i = dW (r j) (X j) i := by
    rw [hl,hd,dfull_dW]
  have hbox : ∀ᶠ j in atTop, ∀ᵐ z ∂S.μ j, z ∈ Icc ![L,L,0,0] ![U,U,1,1] := by
    filter_upwards with j
    exact selected_bounds (o := s.o j) (l := s.l j) (d := s.d j)
      (fun i => (hfull j i).symm ▸ bounds j i) (M j) (f j)
  let v := (1-s.h)/(α*κ)
  have he := compact_test S hL hbox hq (g := fun z => |excess z - v|)
    (by unfold excess; fun_prop) (by intro z hz; unfold excess; fun_prop (disch := positivity))
  have hv : excess (point l q (1-s.h)) = v := by
    change (1-s.h)*(q-l) / √q = v
    rw [mul_div_assoc,scale]; unfold v; ring
  rw [hv,sub_self,abs_zero] at he
  have hz := compact_test S hL hbox hq (g := fun z => z 2) (by fun_prop)
    (by intros; exact (continuous_apply _).continuousAt)
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (s.growth.eventually (eventually_gt_atTop 0))
  let a : ∀ j, Frame (dimB (j+J)) (n (j+J)) (m (j+J)) := fun j =>
    ⟨hJ _ (Nat.le_add_left _ _),X _,s.o _,s.l (j+J),s.d _,β,hb0,
      by rw [hl]; exact hL.trans_le (bounds _ _).1,
      by intro i; rw [hd]; exact hmin _ _⟩
  have hj := tendsto_add_atTop_nat J
  have hp : Tendsto (fun j : ℕ => (↑(dimB (j+J):ℕ):ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp (s.growth.comp hj))
  have ht : Tendsto (fun j => (a j).site.b / ((↑(dimB (j+J):ℕ):ℝ)+1)) atTop (𝓝 (β*α)) := by
    apply ((hr'.comp hj).const_mul β).congr'
    filter_upwards with j
    change β * r (j+J) = β * ↑(n (j+J)) / _
    rw [← hsize]
    push_cast
    field_simp
  have hc := collision (fun j => (a j).site) (fun j => (a j).regular (hnorm _))
    hp ha (sub_pos.mpr s.condensed) hk hb ht
    ((hz.comp hj).congr' (Eventually.of_forall fun j => (a j).bottom.symm))
    ((he.comp hj).congr' (Eventually.of_forall fun j =>
      ((a j).score_law (U := U) (by
        intro i
        change dfull (s.o (j+J)) (s.l (j+J)) (s.d (j+J)) i ∈ Icc (s.l (j+J)) U
        rw [hfull]
        exact ⟨hmin _ _,(bounds _ _).2⟩) v).symm))
  apply (tendsto_add_atTop_iff_nat J).mp
  exact hc.congr' (Eventually.of_forall fun j => (a j).diagonal)
end GaussianComparison.Limit.Replica
