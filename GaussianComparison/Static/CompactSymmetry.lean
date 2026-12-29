import GaussianComparison.Static.MGordonQuant
import GaussianComparison.Static.RsbCases

/-! Symmetric cross-Grams on one side give the exact comparison on sets with a modulus. -/
open GaussianComparison.Gauss
open Finset Matrix MeasureTheory Real Filter Topology
noncomputable section
namespace GaussianComparison.Static
set_option maxHeartbeats 550000

theorem symmetric_comparison {n p k : ℕ} (hn : 0 < n) (hp : 0 < p)
    {QL QR Ah Bh : Matrix (Fin k) (Fin k) ℝ}
    (hAh : Ah * Ahᵀ = QL) (hBh : Bh * Bhᵀ = QR)
    {SL : Set (Mat n k)} {SR : Set (Mat p k)} (hL0 : SL.Nonempty) (hR0 : SR.Nonempty)
    (hL : ∀ L ∈ SL, OnShell (n:ℝ) QL L) (hR : ∀ R ∈ SR, OnShell (p:ℝ) QR R)
    {f : Mat n k → Mat p k → ℝ} {ϖ : ℝ → ℝ} (hw : Modulus ϖ) (hf : ModCont ϖ SL SR f)
    (hs : (∀ L ∈ SL, ∀ L' ∈ SL, (Lᵀ * L')ᵀ = Lᵀ * L') ∨
      (∀ R ∈ SR, ∀ R' ∈ SR, (Rᵀ * R')ᵀ = Rᵀ * R')) :
    EVc Ah Bh SL SR f 0 ≤ EVc Ah Bh SL SR f 1 := by
  classical
  let C := √(n : ℝ) * (√((32 * gm 1 + 1) * (n + p)) * (√(trace QR) + √(trace QL)) +
        √(p * k + 1) * √(frob Ah Ah) + √(n * k + 1) * √(frob Bh Bh))
  have ht : Tendsto (fun δ => 2 * (δ * C + n * ϖ δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((h0.mul_const C).add (hw.tendsto.const_mul (n:ℝ))).const_mul (2:ℝ)
  apply sub_nonpos.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  obtain ⟨_,_,el⟩ := net_exists k QL
  obtain ⟨_,_,er⟩ := net_exists k QR
  obtain ⟨NL,sl,_,cl⟩ := el n hn SL hL δ hδ
  obtain ⟨NR,sr,_,cr⟩ := er p hp SR hR δ hδ
  obtain ⟨L,hLs⟩ := hL0
  obtain ⟨R,hRs⟩ := hR0
  obtain ⟨l,hl,_⟩ := cl L hLs
  obtain ⟨r,hr,_⟩ := cr R hRs
  have : Nonempty NL := ⟨⟨l,hl⟩⟩
  have : Nonempty NR := ⟨⟨r,hr⟩⟩
  have close (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) := EVc_net_le (Ah := Ah) (Bh := Bh) hn hp hL hR ⟨L,hLs⟩ ⟨R,hRs⟩
    (f_bdd_net hw.mono hf sl sr cl cr) hw.mono hf sl sr ⟨l,hl⟩ ⟨r,hr⟩ cl cr hδ.1.le ht
  have comp : EVc Ah Bh NL NR f 0 ≤ EVc Ah Bh NL NR f 1 := by
    obtain ⟨N,A,B,hg,e⟩ := EVc_net_eq hn hp hAh hBh NL NR f
    rw [e, e]
    simp only [Ht, Real.sqrt_zero, zero_smul, sub_zero, Real.sqrt_one, one_smul, zero_add,
      sub_self, add_zero]
    refine thm_rsb_b (A := A) (B := B) _ (by exact_mod_cast hn) (by exact_mod_cast hp)
      (by rw [← hAh,transpose_mul,transpose_transpose]) (by rw [← hBh,transpose_mul,transpose_transpose])
      (fun x : NL => hL x.1 (sl x.2)) (fun y : NR => hR y.1 (sr y.2)) hg ?_
    exact hs.imp (fun h x y => h x.1 (sl x.2) y.1 (sl y.2))
      (fun h x y => h x.1 (sr x.2) y.1 (sr y.2))
  unfold C
  linarith [(abs_le.mp (close (t := 0) (by simp))).2, (abs_le.mp (close (t := 1) (by simp))).1]

end GaussianComparison.Static
