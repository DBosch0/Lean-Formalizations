import GaussianComparison.Attention.ShortcutShiftGram
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Module
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {X : TrainingPairs E n} {u w : E} {d r R : ℝ}

def RoughBalls (f : E → E) (d : ℝ) :=
  ∀ w R, 100000000*(1+‖w‖) ≤ R*√d →
    BallExpansion f w R (20/(d*R)) (R/40000000)

theorem CleanArray.balls (h : CleanArray d X) (v : E) (hu : ‖u‖ ≤ 1) (hr : 0 ≤ r) :
    RoughBalls (update (sampleDesign v d X) r u) d := by
  intro w R hw
  have hd : 0 < d := by linarith [h.large]
  have hn : d ≤ (n:ℝ) := by linarith [h.lower]
  have hn' : 0 < n := by exact_mod_cast hd.trans_le hn
  have hp : 0 < R := pos_of_mul_pos_left (by linarith [norm_nonneg w] : 0 < R*√d) (sqrt_nonneg _)
  obtain ⟨x,y,hx,hy,h₁,h₂,h₃⟩ := (h.rough v hu).expand hn' hr
    (hw.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hn) hp.le))
  exact ⟨x,y,hx,hy,h₁,h₂.trans (by gcongr),h₃⟩

omit [InnerProductSpace ℝ E] in
theorem RoughBalls.small {f : E → E} (h : RoughBalls f d) (hd : 0 < d)
    (hc : ∀ x y, ‖x-w‖ < R → ‖y-w‖ < R → ‖f y-f x‖ ≤ ‖y-x‖) :
    R < 100000000*(1+‖w‖)/√d := by
  rw [lt_div_iff₀ (by positivity)]
  by_contra! he
  have hp : 0 < R := pos_of_mul_pos_left (by linarith [norm_nonneg w] : 0 < R*√d) (sqrt_nonneg _)
  obtain ⟨x,y,hx,hy,_,h₁,h₂⟩ := h w R he
  have hi := (le_div_iff₀ (by positivity)).mp (h₂.trans ((hc x y hx hy).trans h₁))
  have hj := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100000000)
    (show 100000000 ≤ R*√d by linarith [norm_nonneg w]) 2
  rw [mul_pow,sq_sqrt hd.le] at hj
  linarith

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ}

theorem gaussian_clean (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hu : α ≤ 4) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ∀ᶠ s in trainingFilter F N, CleanArray s.1 s.2 := by
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have ht : Tendsto (fun s => (s.1:ℝ)) (trainingFilter F N) atTop :=
    tendsto_natCast_atTop_atTop.comp hi
  filter_upwards [ht.eventually (eventually_ge_atTop (10^20)),
    hi.eventually (hN.eventually (lt_mem_nhds (by linarith : 3.8 < α))),
    hi.eventually (hN.eventually (gt_mem_nhds (by linarith : α < 4.2))),
    gaussian_row_checks hd (ratio_five hN hu) (by norm_num : (0:ℝ) < 0.000000001) (by norm_num),
    gaussian_field_bound hd ha hN] with s hs hl hr hg hf
  have hp : 0 < (s.1:ℝ) := by linarith
  exact ⟨hs,((lt_div_iff₀ hp).mp hl).le,((div_lt_iff₀ hp).mp hr).le,hg,hf⟩

theorem gaussian_expansion (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hu : α ≤ 4) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) :
    ∀ᶠ s in trainingFilter F N, ∀ (v u : F s.1) (r : ℝ), ‖u‖ ≤ 1 → 0 ≤ r →
      RoughBalls (update (sampleDesign v s.1 s.2) r u) s.1 :=
  (gaussian_clean hd ha hu hN).mono fun _ h v _ _ hu hr => h.balls v hu hr


theorem gaussian_no_modulus (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hu : α ≤ 4) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (B : ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in trainingFilter F N, ∀ (v u w : F s.1) (r : ℝ), ‖u‖ ≤ 1 → 0 ≤ r → ‖w‖ ≤ B →
      BallExpansion (update (sampleDesign v s.1 s.2) r u) w R δ (R/40000000) := by
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have ht : Tendsto (fun s => (s.1:ℝ)) (trainingFilter F N) atTop :=
    tendsto_natCast_atTop_atTop.comp hi
  filter_upwards [gaussian_expansion hd ha hu hN,ht.eventually (eventually_gt_atTop 0),
    ((Real.tendsto_sqrt_atTop.comp ht).const_mul_atTop hR).eventually
      (eventually_ge_atTop (100000000*(1+B))),
    ((ht.atTop_mul_const hR).const_mul_atTop hδ).eventually (eventually_ge_atTop 20)]
    with s h hs hb ht'
  intro v u w r hu hr hw
  obtain ⟨x,y,hx,hy,h₁,h₂,h₃⟩ := h v u r hu hr w R
    (le_trans (by linarith : 100000000*(1+‖w‖) ≤ 100000000*(1+B)) hb)
  exact ⟨x,y,hx,hy,h₁,h₂.trans ((div_le_iff₀ (by positivity)).mpr ht'),h₃⟩

end
end GaussianComparison.Attention.Shortcut
