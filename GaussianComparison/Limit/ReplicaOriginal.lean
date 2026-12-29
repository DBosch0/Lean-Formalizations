/- Paper III, Proposition 10.15 under the same two edge inputs as root conditioning. -/
import GaussianComparison.Limit.ReplicaPaths
open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open GaussianComparison.Gauss GaussianComparison.Static
noncomputable section
namespace GaussianComparison.Limit.Replica

/-- No spectral sets, energy localisation or overlap hypotheses are required. -/
theorem original_bulk {dimB : ℕ → ℕ} (growth : Tendsto dimB atTop atTop) {α γ β : ℝ} {n : ℕ → ℕ} (T : Test)
    (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < β)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hs : Sizes α n (fun j => dimB j+1))
    (hg : EdgeGap α n (fun j => dimB j+1)) (hi : EdgeStieltjes α n (fun j => dimB j+1)) :
    Tendsto (fun j => orig0 γ β (n j) (dimB j+1) fun _ _ i k => if i = k then 1 else 0)
      atTop (𝓝 (1 - kstar α γ/β)) ∧
    Tendsto (fun j => joint T γ β (n j) (dimB j+1) /
      (1 - orig0 γ β (n j) (dimB j+1) fun _ _ i k => if i = k then 1 else 0))
      atTop (𝓝 (target T.F (A0star α γ) (B0star α γ))) := by
  obtain ⟨N,K,H,hp,hN,hK,hne,hm,hbad,hbounds,he⟩ := typical_sets hα hs hg hi
  let r := fun j => aspect (N j) (dimB j)
  have hr (j) : 0 < r j := aspect_pos (hp j) (dimB j)
  have ht : Tendsto r atTop (𝓝 α) := by
    apply hs.ratio.congr'
    filter_upwards [hN] with j hj
    simp [r,aspect,hj]
  have hsize (j) : r j * (↑(dimB j+1 : ℕ):ℝ) = N j := div_mul_cancel₀ _ (by positivity)
  have hM (j : ℕ) : Mcode γ (dimB j+1) = Mcode γ (dimB j+1)-1+1 :=
    (Nat.sub_add_cancel (Mcode_pos ..)).symm
  have h := original_edge_limits growth N (fun j => Mcode γ (dimB j+1)-1) r T hα hγ hb hbelow
    hp hr hsize ht hM H hne hm hbad (by
      intro X hx
      obtain ⟨o,g,hmin,hbot,hgap,hg',hst⟩ := typical_path growth (by linarith : 0 < α) hr ht hK
        X (he.mono fun j hj => hj _ (hx j))
      exact ⟨o,_,_,g,lt_min one_pos (div_pos (wm_pos hα) (by norm_num)),hmin,
        fun j => hbounds j _ (hx j),hbot,hgap,hg',hst⟩)
  refine ⟨h.1.congr' ?_,h.2.congr' ?_⟩ <;> filter_upwards [hN] with j hj <;> rw [hj]
/-- The column count may repeat or skip values. Only divergence is used. -/
theorem original_pair {α γ β : ℝ} {n p : ℕ → ℕ} (T : Test)
    (hα : 1 < α) (hγ : 0 < γ) (hb : kstar α γ < β)
    (hbelow : sq α γ < 1 - α ^ (-(1 / 2 : ℝ)))
    (hs : Sizes α n p)
    (hg : EdgeGap α n p) (hi : EdgeStieltjes α n p) :
    Tendsto (fun j => orig0 γ β (n j) (p j) fun _ _ i k => if i = k then 1 else 0)
      atTop (𝓝 (1 - kstar α γ/β)) ∧
    Tendsto (fun j => joint T γ β (n j) (p j) /
      (1 - orig0 γ β (n j) (p j) fun _ _ i k => if i = k then 1 else 0))
      atTop (𝓝 (target T.F (A0star α γ) (B0star α γ))) := by
  let d := fun j => p j - 1
  have ht : Tendsto d atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hs.tend.eventually (eventually_ge_atTop (k+1))] with j hj
    unfold d; omega
  have he : p = fun j => d j + 1 := funext fun j => (Nat.sub_add_cancel (hs.pos j).2).symm
  rw [he] at hs hg hi ⊢
  exact original_bulk ht T hα hγ hb hbelow hs hg hi
end GaussianComparison.Limit.Replica
