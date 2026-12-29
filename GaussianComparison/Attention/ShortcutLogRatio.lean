import GaussianComparison.Attention.ShortcutBadOrbit
import GaussianComparison.Attention.ShortcutGaussianRough
import GaussianComparison.Attention.ShortcutScaledModulus
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Module
noncomputable section

variable {d p q : ℝ} {m : ℕ}

theorem log_horizon_size (hd : 0 < d)
    (hm : (m:ℝ) ≤ q/log 1024*log d) :
    1024^m*d^(-p) ≤ d^(q-p) := by
  rw [sub_eq_add_neg,Real.rpow_add hd]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.rpow_def_of_pos hd,← Real.log_le_log_iff (by positivity) (by positivity),
    log_pow,log_exp]
  have hh := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 1024))).mp
    (show (m:ℝ) ≤ log d*q/log 1024 by convert hm using 1; ring)
  exact hh

theorem log_horizon_ratio {n e j : ℝ} (hd : 0 < d) (hn : d ≤ n)
    (he : 0 < e) (he' : e ≤ (d^(q-p))^2) (hj : n*(d^(-p))^4/10^38 ≤ j) :
    d^(1-2*p-2*q)/10^38 ≤ j/e := by
  rw [le_div_iff₀ he]
  apply le_trans (mul_le_mul_of_nonneg_left he' (by positivity))
  apply le_trans _ hj
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (d^(-p))^4))
  rw [← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd,
    show d*d^(-p*(↑(4:ℕ):ℝ)) = d^(1 + -p*(↑(4:ℕ):ℝ)) by rw [Real.rpow_add hd,Real.rpow_one]]
  push_cast
  exact le_of_eq (by congr 1; ring)


variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ}

theorem gaussian_bad_start (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hu : α ≤ 4) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (hp : 0 < p) (hp' : p < 1/2) :
    ∃ q : ℝ, 0 < q ∧ q < p ∧ 0 < 1-2*p-2*q ∧
    ∀ᶠ s in trainingFilter F N, ∀ (v u : F s.1) (r : ℝ), ‖u‖ ≤ 1 → 0 ≤ r → r ≤ 1 →
      let X := sampleDesign v s.1 s.2
      let D := (s.1:ℝ)
      ∃ w, ‖w‖ = D^(-p) ∧
        designChange clippedChange X u w (update X r u w-w) ≤ 27000000*(D^(-p))^2 ∧
        ∀ m : ℕ, (m:ℝ) ≤ q/log 1024*log D →
          let z := fun j => (update X r u)^[j] w
          ‖z m‖ ≤ D^(q-p) ∧ (0 < m → 0 < stepEnergy z m ∧
            D^(1-2*p-2*q)/10^38 ≤ pathChange rawCost X u z m/stepEnergy z m) := by
  let q := min (p/2) ((1-2*p)/4)
  refine ⟨q,lt_min (by linarith) (by linarith),(min_le_left _ _).trans_lt (by linarith),
    by linarith [show q ≤ (1-2*p)/4 from min_le_right _ _],?_⟩
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have ht : Tendsto (fun s => (s.1:ℝ)) (trainingFilter F N) atTop :=
    tendsto_natCast_atTop_atTop.comp hi
  filter_upwards [gaussian_clean hd ha hu hN,
    ((tendsto_rpow_atTop (by linarith : 0 < -p+1/2)).comp ht).eventually
      (eventually_ge_atTop (10^11))] with s h hs
  intro v u r hU hr hr' X D
  have hd' : 0 < D := by unfold D; linarith [h.large]
  have hn : D ≤ (N s.1:ℝ) := by unfold D at *; linarith [h.lower]
  have hv : ∀ i, validPair (X i) := by
    intro i
    have hg := (h.good (.inl i) (.inr i)).2 (by simp)
    change |gramWeight s.1 (s.2 i)-1/2| ≤ 0.000000001/2 at hg
    exact sample_valid (by norm_num) hg
  have hT : 10^11 ≤ D^(-p)*√(N s.1:ℝ) := by
    change 10^11 ≤ D^(-p+1/2) at hs
    rw [Real.rpow_add hd',← Real.sqrt_eq_rpow] at hs
    exact hs.trans (by gcongr)
  have hn' : 0 < N s.1 := by exact_mod_cast hd'.trans_le hn
  obtain ⟨w,hw,hc,hz⟩ := (h.rough v hU).bad_orbit hv ⟨0,hn'⟩ hr hr' (by positivity) hT
  refine ⟨w,hw,hc,fun m hm => ?_⟩
  have hm' := log_horizon_size (p := p) hd' hm
  refine ⟨(hz m).1.trans hm',fun hm₀ => ?_⟩
  obtain ⟨he,he',hj⟩ := (hz m).2 hm₀
  exact ⟨he,log_horizon_ratio hd' hn he (he'.trans (pow_le_pow_left₀ (by positivity) hm' 2)) hj⟩

end
end GaussianComparison.Attention.Shortcut
