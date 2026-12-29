import GaussianComparison.Attention.ShortcutDelayWindows
import GaussianComparison.Attention.ShortcutDelayPassage
namespace GaussianComparison.Attention.Shortcut
open Real Metric Filter Topology Module
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v h : E} {d p B M C δ m c L r b : ℝ} {w : ℕ → E} {n : ℕ} {Y : TrainingPairs E n}

theorem CleanArray.step_bound (hy : CleanArray d Y) (v : E) (hu : ‖u‖ ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hw : FollowsGates (sampleDesign v d Y) r u h w)
    (i : ℕ) : ‖w (i+1)‖ ≤ 513*‖w i‖ := by
  obtain ⟨g,hg,he⟩ := hw.2 i
  have hg' : ‖g‖ ≤ 1 := by rcases hg with rfl|rfl; simp; exact hu
  rw [he]
  apply (hy.rough v hg').growth _ (by rw [abs_le]; constructor <;> linarith)
  intro j
  have h₁ := (hy.good (.inl j) (.inr j)).2 (by simp)
  change |gramWeight d (Y j)-1/2| ≤ 0.000000001/2 at h₁
  exact sample_valid (by norm_num) h₁

def Delayed (X : Fin n → Example E) (u h : E) (r b d B M : ℝ) :=
  ∀ K, let z := switchRun X r u h K
       ∃ T, ReachesRadius (fun i => ‖z i‖) b T ∧
         ∀ t, (t ≤ T+slowLength d ∨ t ≤ T+boundedLength B M d ∧ runRadius z t ≤ M) →
           OutsideTraps X u r (z t)

theorem delay_dimensions (hm : 0 < m) (hd : 0 < δ) (hb : 0 < B) (hp : 0 < p)
    (L : ℝ) (h : 0 < b) (M : ℝ) :
    ∀ᶠ d : ℝ in atTop, 1 ≤ d ∧ log d ≤ δ*d ∧ 10400000000 < m*d^(1/8:ℝ) ∧
      WindowSize B M d ∧ d^(-p)*L < b := by
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hs := (tendsto_rpow_neg_atTop hp).mul_const L
  rw [zero_mul] at hs
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds hd),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).const_mul_atTop hm).eventually
      (eventually_gt_atTop 10400000000),window_eventually hb M,hs.eventually (gt_mem_nhds h)]
      with d hd hi he hw hh
  exact ⟨hd,((div_lt_iff₀ (by linarith : 0 < d)).mp hi).le,he,hw,hh⟩


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ} {U V H : ∀ d, F d}

theorem gaussian_delay_reduction (hm : 0 < m) (hc : 0 < c)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hB : 0 < B) (hB' : B ≤ 1) (hM : 0 < M)
    (hp : 0 < p) (hp₁ : 160*p ≤ B) (hp₂ : p+C*B ≤ 3/8) (ha : 3.9 ≤ α) (hu : α ≤ 4)
    (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (hv : ∀ᶠ d in atTop, Axes (U d) (V d))
    (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (hL : 2 ≤ L)
    (hh : ∀ᶠ d in atTop, ⟪U d,H d⟫_ℝ = m ∧ ⟪V d,H d⟫_ℝ = c ∧ ‖H d‖ ≤ L) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ s in trainingFilter F N,
      let X := sampleDesign (V s.1) s.1 s.2
      let r := 0.01/((N s.1:ℝ)/s.1)
      let z := (s.1:ℝ)^(-p) • H s.1
      AllFresh X (U s.1) (V s.1) z r C δ s.1 → Delayed X (U s.1) z r b s.1 B M := by
  filter_upwards [gaussian_early_passage hm hc hp (by linarith) ha hu hd hv hN hL hh,
    self_mem_nhdsWithin, (ge_mem_nhds (by norm_num : (0:ℝ) < 1) : Set.Iic 1 ∈ 𝓝 (0:ℝ)) |>
      mem_nhdsWithin_of_mem_nhds] with b hb hb' hb₁
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have ht : Tendsto (fun s => (s.1:ℝ)) (trainingFilter F N) atTop :=
    tendsto_natCast_atTop_atTop.comp hi
  filter_upwards [hb,hi.eventually hv,hi.eventually hh,gaussian_traps hd ha hu hN V,
    gaussian_clean hd ha hu hN,ht.eventually (delay_dimensions hm hδ hB hp L
      (show 0 < b from hb') M)] with s hs hv' hh' htrap hy hd'
  intro X r z hf K w
  obtain ⟨hd₁,hl,he,hsize,hz⟩ := hd'
  have hd₀ : 0 < (s.1:ℝ) := by linarith
  have hn : (s.1:ℝ) ≤ N s.1 := by linarith [hy.lower]
  have hr : 1 ≤ (N s.1:ℝ)/s.1 := (le_div_iff₀ hd₀).mpr (by linarith)
  have hr₀ : 0 < (N s.1:ℝ)/s.1 := zero_lt_one.trans_le hr
  obtain ⟨T,hT,hreach⟩ := hs K
  have hw : FollowsGates X r (U s.1) z w := switch_follows _ _ _ _ _
  have hi₀ : ‖w 0‖ < b := by
    rw [hw.1]
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (s.1:ℝ)^(-p))]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh'.2.2 (by positivity)) hz
  have hT₀ : 0 < T := Nat.pos_of_ne_zero fun h => by
    subst T
    exact (not_lt_of_ge (show b ≤ ‖w 0‖ from hreach.1)) hi₀
  have hg := hy.step_bound (V s.1) hv'.unitU.le (by unfold r; positivity : 0 ≤ r)
    ((div_le_iff₀ hr₀).mpr (by linarith)) hw
  refine ⟨T,hreach,fun t htime => ?_⟩
  apply hf.budget hv' hh'.1 hm hw _ hd₁ hn hp₂ hC hl hB' he
  · exact window_sum (fun i hi => (hreach.2 i hi).le.trans (show b ≤ 1 from hb₁))
      hT₀ hg hT hp₁ hB hM hsize htime
  · intro g hg x R hx
    have hu' : ‖g‖ ≤ 1 := by rcases hg with rfl|rfl; simp; exact hv'.unitU.le
    exact (htrap g x R hu' hx).1

end
end GaussianComparison.Attention.Shortcut
