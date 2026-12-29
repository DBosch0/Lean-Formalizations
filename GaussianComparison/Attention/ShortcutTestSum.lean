import GaussianComparison.Attention.ShortcutMeshTest
namespace GaussianComparison.Attention.Shortcut
open Real Set
noncomputable section
abbrev TestSum := MeshHull × MeshHull × MeshHull

def AxisBox.testBatch (c : AxisBox) (i k : ℕ) : TestSum :=
  (hullBatch c.gain i k,hullBatch c.cross i k,hullBatch c.rest i k)

def mergeTest (A B : TestSum) : TestSum :=
  (A.1.plus B.1,A.2.1.plus B.2.1,A.2.2.plus B.2.2)

def AxisBox.Matched (c : AxisBox) := c.shift = if c.sem then 0 else 64

def TestBatchCert (c : AxisBox) (i k : ℕ) (A : TestSum) :=
  ∀ a b q, c.Valid a b → c.Matched → MeshInputs → q ∈ Icc a b →
    RowCert (c.F q) i k A.1 ∧ RowCert (c.Cross q) i k A.2.1 ∧ RowCert (c.Rest q) i k A.2.2

variable {c : AxisBox} {i k m : ℕ} {A B : TestSum} {a b q l r : ℝ}

theorem TestBatchCert.join (ha : TestBatchCert c i k A) (hb : TestBatchCert c (i+k) m B) :
    TestBatchCert c i (k+m) (mergeTest A B) := by
  intro a b q h he ht hq
  obtain ⟨h₁,h₂,h₃⟩ := ha a b q h he ht hq
  obtain ⟨h₄,h₅,h₆⟩ := hb a b q h he ht hq
  exact ⟨h₁.join h₄,h₂.join h₅,h₃.join h₆⟩

theorem test_batch (hk : i+k ≤ 641) (hh : c.testBatch i k = A) : TestBatchCert c i k A := by
  subst A
  intro a b q h he ht hq
  refine ⟨?_,?_,?_⟩
  · refine batch_valid (g := c.gain) ?_ hk
    intro i j hi hj
    exact (meshDensity_sound hi hj).times ((meshEll_sound c.shift i j).times
      ((h.sig hq hi hj).factor (c.label_sound ht hi hj)))
  · exact batch_valid (g := c.cross) (fun _ _ hi hj => (h.tests ht hq he hi hj).1) hk
  · exact batch_valid (g := c.rest) (fun _ _ hi hj => (h.tests ht hq he hi hj).2) hk

attribute [local irreducible] meshMean

theorem RowCert.multiplier_bound {F : Fields → ℝ} {z : MeshHull} (h : RowCert F 0 641 z)
    (he : MeshMultiplier F) (hz : z.Covers 2 l r) (ρ : ℝ) :
    multiplier ρ F - (1-2*ρ) ∈ Icc l r := by
  refine h.scaled (by norm_num : (0:ℝ) ≤ 2) ?_ hz.1 hz.2
  rw [show multiplier ρ F - (1-2*ρ) - -2*meshMean F =
    multiplier ρ F - (1-2*ρ-2*meshMean F) by ring]
  exact he ρ

theorem AxisBox.Valid.multiplier (h : c.Valid a b) (hc : b ≤ if c.sem then (3/4:ℝ) else 1/4)
    (hq : q ∈ Icc a b) : MeshMultiplier (c.Cross q) ∧ MeshMultiplier (c.Rest q) := by
  have hb := hq.2.trans hc
  rw [← abs_of_nonneg (h.low.nonneg.trans hq.1)] at hb
  cases hs : c.sem <;> simp only [AxisBox.Cross,AxisBox.Rest,hs,Bool.false_eq_true,↓reduceIte] at hb ⊢
  · exact transverse_mesh hb
  · exact ⟨semantic_mesh hb (by norm_num),semantic_mesh hb (by norm_num)⟩

def TestRange (G : ℝ → ℝ) (U V : ℝ → Fields → ℝ) (a b l r u v : ℝ) :=
  ∀ ρ q : ℝ, 2*ρ ∈ Icc (0.005:ℝ) 0.01 → q ∈ Icc a b → G q = 2*ρ →
    multiplier ρ (U q) ∈ Icc l r ∧ multiplier ρ (V q) ∈ Icc u v

theorem TestRange.join {G : ℝ → ℝ} {U V : ℝ → Fields → ℝ} {d u v : ℝ}
    (h : TestRange G U V a b l r u v) (k : TestRange G U V b d l r u v) :
    TestRange G U V a d l r u v := by
  intro ρ q hρ hq he
  rcases le_total q b with h'|h'
  · exact h ρ q hρ ⟨hq.1,h'⟩ he
  · exact k ρ q hρ ⟨h',hq.2⟩ he

theorem TestBatchCert.cell {u v gl gu xl xu yl yu : ℝ}
    (hh : TestBatchCert c 0 641 A) (h : c.Valid a b) (ht : MeshInputs)
    (hm : c.Matched) (hb : b ≤ if c.sem then (3/4:ℝ) else 1/4)
    (hg : A.1.Covers 4 gl gu) (hx : A.2.1.Covers 2 xl xu) (hy : A.2.2.Covers 2 yl yu)
    (hl : l ≤ 1-min 0.01 gu+xl) (hr : 1-max 0.005 gl+xu ≤ r)
    (hu : u ≤ 1-min 0.01 gu+yl) (hv : 1-max 0.005 gl+yu ≤ v) :
    TestRange (axialGain c.L c.T) c.Cross c.Rest a b l r u v := by
  intro ρ q hρ hq he
  obtain ⟨g,x,y⟩ := hh a b q h hm ht hq
  have hz : c.sem = true → c.shift = 0 := by
    intro hs; simpa [AxisBox.Matched,hs] using hm
  have hd := g.scaled (by norm_num : (0:ℝ) ≤ 4) (h.error ⟨hz,hb⟩ q hq).1 hg.1 hg.2
  rw [he] at hd
  have hd₁ := max_le hρ.1 hd.1
  have hd₂ := le_min hρ.2 hd.2
  obtain ⟨e₁,e₂⟩ := h.multiplier hb hq
  obtain ⟨hx₁,hx₂⟩ := x.multiplier_bound e₁ hx ρ
  obtain ⟨hy₁,hy₂⟩ := y.multiplier_bound e₂ hy ρ
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
end
end GaussianComparison.Attention.Shortcut
