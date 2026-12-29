import GaussianComparison.Attention.ShortcutEdgeIndex

namespace GaussianComparison.Attention.Shortcut
open Real Set MeasureTheory
noncomputable section

def edgeInterval (a : ℝ) := Icc (a/768-1/1536) (a/768+1/1536)
def edgeRect (a b : ℝ) := edgeInterval a ×ˢ edgeInterval b
def edgePair (a b : ℝ) := edgeRect a b ∪ edgeRect (-a) (-b)
def edgePatch (i r : ℕ) :=
  let a := (i:ℝ)
  let b := (r:ℝ)-i
  if edgeJ i r = i then edgePair a b else edgePair a b ∪ edgePair b a

theorem edge_rect_mem {z : Fields} {a b : ℝ} :
    z ∈ edgeRect a b ↔ |z.1-a/768| ≤ 1/1536 ∧ |z.2-b/768| ≤ 1/1536 := by
  simp only [edgeRect,edgeInterval,mem_prod,mem_Icc,abs_le]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem edge_pair_neg {z : Fields} {a b : ℝ} (hz : -z ∈ edgePair a b) :
    z ∈ edgePair a b := by
  simp only [edgePair,mem_union,edge_rect_mem,Prod.fst_neg,Prod.snd_neg,neg_div] at hz ⊢
  rcases hz with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · right
    rw [← abs_neg (-z.1-a/768),neg_sub,sub_neg_eq_add,add_comm] at h₁
    rw [← abs_neg (-z.2-b/768),neg_sub,sub_neg_eq_add,add_comm] at h₂
    simpa only [sub_neg_eq_add] using And.intro h₁ h₂
  · left
    rw [neg_sub_neg,abs_sub_comm] at h₁ h₂
    exact ⟨h₁,h₂⟩

theorem edge_patch_neg {z : Fields} {i r : ℕ} (hz : -z ∈ edgePatch i r) :
    z ∈ edgePatch i r := by
  simp only [edgePatch] at *
  split_ifs at * <;> first | exact edge_pair_neg hz |
    exact Or.imp edge_pair_neg edge_pair_neg hz

theorem edge_patch_swap {z : Fields} {i r : ℕ} (hr : r ≤ 2*i) (hz : z.swap ∈ edgePatch i r) :
    z ∈ edgePatch i r := by
  have he (a b : ℝ) : z.swap ∈ edgePair a b → z ∈ edgePair b a := by
    simp only [edgePair,mem_union,edgeRect,mem_prod,Prod.fst_swap,Prod.snd_swap]
    tauto
  simp only [edgePatch] at hz ⊢
  split_ifs at *
  next h =>
    have hn : r = 0 ∨ r = 2*i := by unfold edgeJ at h; omega
    have hh := he _ _ hz
    rcases hn with h|h
    · rw [h,Nat.cast_zero,zero_sub] at hh ⊢
      simpa only [edgePair,neg_neg,union_comm] using hh
    · rw [show (r:ℝ)-i = i by rw [h]; push_cast; ring] at hh ⊢
      exact hh
  · exact Or.symm (Or.imp (he _ _) (he _ _) hz)

theorem edge_round {x : ℝ} (hx : |x| ≤ 2.5) :
    ∃ i : ℤ, -1920 ≤ i ∧ i ≤ 1920 ∧ |x-i/768| ≤ 1/1536 := by
  let i := ⌊768*x+0.5⌋
  have hl : (i:ℝ) ≤ 768*x+0.5 := Int.floor_le _
  have hu : 768*x+0.5 < (i:ℝ)+1 := Int.lt_floor_add_one _
  rw [abs_le] at hx
  have ha : (-1921:ℝ) < i := by linarith
  have hb : (i:ℝ) < 1921 := by linarith
  have hc : (-1921:ℤ) < i := by exact_mod_cast ha
  have hd : i < 1921 := by exact_mod_cast hb
  exact ⟨i,by omega,by omega,abs_le.mpr ⟨by linarith,by linarith⟩⟩


def EdgeCovered (z : Fields) : Prop := ∃ i ≤ 1920, ∃ r ≤ 2*i, z ∈ edgePatch i r

theorem edge_cover_right {z : Fields} {a b : ℤ} (ha : a ≤ 1920) (hb : b ≤ a)
    (hl : -a ≤ b) (hz : z ∈ edgeRect a b) : EdgeCovered z := by
  have he : ((a.toNat:ℕ):ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a)
  have hf : (((a+b).toNat:ℕ):ℝ) = (a:ℝ)+b := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a+b)
  refine ⟨a.toNat,by omega,(a+b).toNat,by omega,?_⟩
  simp only [edgePatch,he,hf,add_sub_cancel_left]
  split <;> first | exact Or.inl hz | exact Or.inl (Or.inl hz)

theorem edge_cover_wide {z : Fields} {a b : ℤ} (ha : -1920 ≤ a) (hu : a ≤ 1920)
    (hb : b.natAbs ≤ a.natAbs) (hz : z ∈ edgeRect a b) : EdgeCovered z := by
  by_cases h : 0 ≤ a
  · exact edge_cover_right hu (by omega) (by omega) hz
  have hn : -z ∈ edgeRect ((-a:ℤ):ℝ) ((-b:ℤ):ℝ) := by
    rw [edge_rect_mem] at hz ⊢
    simp only [Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_div,neg_sub_neg]
    exact ⟨by rw [abs_sub_comm]; exact hz.1,by rw [abs_sub_comm]; exact hz.2⟩
  obtain ⟨i,hi,r,hr,he⟩ := edge_cover_right (by omega) (by omega) (by omega) hn
  exact ⟨i,hi,r,hr,edge_patch_neg he⟩

theorem edge_cover {z : Fields} (hz : z ∈ box2 2.5) : EdgeCovered z := by
  obtain ⟨a,ha,ha',hx⟩ := edge_round (abs_le.mpr hz.1)
  obtain ⟨b,hb,hb',hy⟩ := edge_round (abs_le.mpr hz.2)
  rcases le_total b.natAbs a.natAbs with h|h
  · exact edge_cover_wide ha ha' h (edge_rect_mem.mpr ⟨hx,hy⟩)
  obtain ⟨i,hi,r,hr,he⟩ := edge_cover_wide (z := z.swap) hb hb' h (edge_rect_mem.mpr ⟨hy,hx⟩)
  exact ⟨i,hi,r,hr,edge_patch_swap hr he⟩


theorem edge_integrand_neg (t : Bool) (z : Fields) :
    edgeIntegrand t (-z) = edgeIntegrand t z := by
  have h (x y : ℝ) : -x*(-x - -y) = x*(x-y) := by ring
  simp only [edgeIntegrand,density2,Prod.fst_neg,Prod.snd_neg,neg_sq,edgeFunction,
    teacherField,teacherLogit,Prod.fst_swap,Prod.snd_swap,h]

theorem edge_integrand_swap (t : Bool) (z : Fields) :
    edgeIntegrand t z.swap = edgeIntegrand t z := by
  simp only [edgeIntegrand,density2,Prod.fst_swap,Prod.snd_swap,edgeFunction,
    Prod.swap_swap,edgeMoment,edgeLambda,add_comm (z.2^2) (z.1^2),
    add_comm (teacherField z.swap) (teacherField z),← neg_sub (teacherField z) (teacherField z.swap),
    neg_sq]

theorem edge_patch_bound (t : Bool) {i r : ℕ} (hi : i ≤ 1920) (hr : r ≤ 2*i)
    {z : Fields} (hz : z ∈ edgePatch i r) :
    edgeIntegrand t z ≤ edgeScale t * edgeNode t i r := by
  have ha {w : Fields} (h : w ∈ edgePair i ((r:ℝ)-i)) :
      edgeIntegrand t w ≤ edgeScale t * edgeNode t i r := by
    rcases h with h|h
    · exact edge_node_bound t hi hr (edge_rect_mem.mp h).1 (edge_rect_mem.mp h).2
    rw [← edge_integrand_neg t w]
    have hn : -w ∈ edgeRect i ((r:ℝ)-i) := by
      rw [edge_rect_mem] at h ⊢
      simp only [Prod.fst_neg,Prod.snd_neg,neg_div,abs_le] at h ⊢
      exact ⟨⟨by linarith [h.1.1,h.1.2],by linarith [h.1.1,h.1.2]⟩,
        by linarith [h.2.1,h.2.2],by linarith [h.2.1,h.2.2]⟩
    exact edge_node_bound t hi hr (edge_rect_mem.mp hn).1 (edge_rect_mem.mp hn).2
  simp only [edgePatch] at hz
  split at hz
  · exact ha hz
  rcases hz with h|h
  · exact ha h
  rw [← edge_integrand_swap t z]
  apply ha
  simp only [edgePair,mem_union,edgeRect,mem_prod,Prod.fst_swap,Prod.snd_swap] at h ⊢
  tauto

end
end GaussianComparison.Attention.Shortcut
