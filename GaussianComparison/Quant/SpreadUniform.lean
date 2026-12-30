import GaussianComparison.Quant.SpreadTransfer
import GaussianComparison.Quant.PrefixMaximal

namespace GaussianComparison.Quant.SpreadUniform
open Variational HaarPath HaarSpace SpreadBound SpreadTransfer FreeTrace CompressedMetric
open MeasureTheory Filter Topology
noncomputable section
variable {p k : ℕ} {A ε r H : ℝ}

theorem rate (hk : k+2 ≤ p) (ha : (p:ℝ)/(p-k:ℕ) ≤ A) (he : 0 < ε) (H : ℝ) :
    k*(14*H^2/((p-k:ℕ):ℝ)^2)^2/(ε/(p+1))^2 ≤
      (28*H^2*A^2/ε)^2/p := by
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hp' : 0 < (p:ℝ) := by linarith
  have hd : 0 < ((p-k:ℕ):ℝ) := by exact_mod_cast (show 0 < p-k by omega)
  have h1 : (p:ℝ)+1 ≤ 2*p := by linarith
  have hk' : (k:ℝ) ≤ p := by exact_mod_cast (show k ≤ p by omega)
  calc
    _ ≤ p*(14*H^2/((p-k:ℕ):ℝ)^2)^2/(ε/(2*p))^2 := by gcongr
    _ = (28*H^2*((p:ℝ)/(p-k:ℕ))^2/ε)^2/p := by field_simp; ring
    _ ≤ _ := by gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : MetricData E) (e : OrthonormalBasis (Fin p) ℝ E)

def bad (k : ℕ) (ε : ℝ) := {O | ∃ hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ,
  ∃ i ≤ k, ∃ hi : i ≤ p, ε < |spread (op (embed e hi hO) m) (p-i) -
    ((p-i:ℕ):ℝ)/p * spread (full m) p|}

theorem uniform (hh : 0 < H) (he : 0 < ε) (hr : 0 < r) (A : ℝ) :
    ∃ D : ℕ, ∀ {p k : ℕ}, D ≤ p-k → (p:ℝ)/(p-k:ℕ) ≤ A →
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (m : MetricData E) (e : OrthonormalBasis (Fin p) ℝ E),
        (∀ x, ‖x‖ = 1 → m.H x x ≤ H) → ∀ {η : Measure (Matrix (Fin p) (Fin p) ℝ)},
          Limit.IsHaarO p η → η.real (bad m e k ε) < r := by
  have h (C : ℝ) : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨D,hD⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and
    (((h (2*H^2)).eventually (gt_mem_nhds (half_pos he))).and
      ((h ((28*H^2*A^2/(ε/2))^2)).eventually (gt_mem_nhds hr))))
  refine ⟨D,?_⟩
  intro p k hk ha E _ _ _ m e hb η hη
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hk' : k+2 ≤ p := by have := (hD (p-k) hk).1; omega
  obtain ⟨_,h1,h2⟩ := hD p (by omega)
  refine lt_of_le_of_lt (le_trans (measureReal_mono ?_ (by have := hη.prob; exact measure_ne_top _ _))
    (SpreadTransfer.maximal m e hη hk' hh hb (half_pos he)))
    ((rate hk' ha (half_pos he) H).trans_lt h2)
  rintro O ⟨hO,i,hi,hip,hbad⟩
  exact ⟨hO,i,hi,lt_of_le_of_lt (by linarith : ε/2+2*H^2/p ≤ ε) hbad⟩

end
end GaussianComparison.Quant.SpreadUniform
