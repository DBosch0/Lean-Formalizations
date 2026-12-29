import GaussianComparison.Attention.ShortcutStripRect
namespace GaussianComparison.Attention.Shortcut
open Complex Set MeasureTheory intervalIntegral
noncomputable section
variable {f : ℂ → ℂ}

def meshNode (j : ℕ) : ℝ := -5 + j/64
def meshSide (j : ℕ) : ℝ := meshNode j - 1/128
def meshRegion := Icc (-641/128) (641/128) ×ℂ Icc (-1/10) (1/10)
structure MeshControl (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f meshRegion
  size : ∀ z ∈ meshRegion, ‖f z‖ ≤ 10^6
  small : ∀ z ∈ meshRegion, 5 ≤ |z.re| → ‖f z‖ ≤ 1/10^14

theorem mesh_next (j : ℕ) : meshSide (j+1) = meshNode j + 1/128 := by
  unfold meshSide meshNode
  push_cast
  ring

theorem mesh_contained {j : ℕ} (hj : j < 641) : meshBox (meshNode j) ⊆ meshRegion := by
  intro z hz
  obtain ⟨⟨hl,hu⟩,hi⟩ := hz
  unfold meshNode at hl hu
  exact ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) j],by
    linarith [show (j:ℝ) ≤ 640 by exact_mod_cast (show j ≤ 640 by omega)]⟩,hi⟩

theorem MeshControl.segment (hf : MeshControl f) {a b : ℝ} (ha : -641/128 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 641/128) :
    IntervalIntegrable (fun x => f (meshPoint x 0)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  apply hf.diff.continuousOn.comp (f := fun x => meshPoint x 0) (by unfold meshPoint; fun_prop)
  intro x hx
  rw [meshRegion,Complex.mem_reProdIm]
  simp only [meshPoint,ofReal_zero,zero_mul,add_zero,ofReal_re,ofReal_im]
  exact ⟨⟨ha.trans hx.1,hx.2.trans hb⟩,by constructor <;> norm_num⟩

theorem MeshControl.partial_sum (hf : MeshControl f) {k : ℕ} (hk : k ≤ 641) :
    ‖horizontal f (meshSide 0) (meshSide k) 0 + connector f (meshSide k) -
      connector f (meshSide 0) -
      ∑ j ∈ Finset.range k, (1/64:ℂ)*f (meshNode j)‖ ≤ k*(4/10^11/64:ℝ) := by
  induction k with
  | zero => simp [horizontal]
  | succ j ih =>
    have hh := mesh_contained (show j < 641 from hk)
    have hm := mesh_panel (hf.diff.mono hh) (fun z hz => hf.size z (hh hz))
    rw [← mesh_next] at hm
    have he : meshSide 0 ≤ meshSide j := by
      unfold meshSide meshNode
      simp
      positivity
    have hj : meshSide j ≤ meshSide (j+1) := by rw [mesh_next,meshSide]; linarith
    have hu : meshSide (j+1) ≤ 641/128 := by
      unfold meshSide meshNode
      linarith [show ((j+1:ℕ):ℝ) ≤ 641 by exact_mod_cast hk]
    have hi : -641/128 ≤ meshSide 0 := by norm_num [meshSide,meshNode]
    have hsum : horizontal f (meshSide 0) (meshSide j) 0 +
        horizontal f (meshSide j) (meshSide (j+1)) 0 =
        horizontal f (meshSide 0) (meshSide (j+1)) 0 :=
      integral_add_adjacent_intervals (hf.segment hi he (hj.trans hu)) (hf.segment (hi.trans he) hj hu)
    have h := (norm_add_le _ _).trans (add_le_add (ih (by omega)) hm)
    rw [← hsum,Finset.sum_range_succ,Nat.cast_succ]
    unfold meshSide at *
    convert h using 1
    · congr 1
      ring
    · ring

theorem MeshControl.edge (hf : MeshControl f) {x y : ℝ}
    (hx : 5 ≤ |x|) (hu : |x| ≤ 641/128) (hy : y ∈ Icc (-1/10:ℝ) (1/10)) :
    ‖f (meshPoint x y)‖ ≤ 1/10^14 := by
  apply hf.small
  · rw [meshRegion,Complex.mem_reProdIm]
    simp only [meshPoint,add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,
      neg_zero,add_zero,zero_add]
    exact ⟨by simpa only [neg_div,mem_Icc] using abs_le.mp hu,hy⟩
  · simpa [meshPoint] using hx

theorem MeshControl.connector_bound (hf : MeshControl f) {x : ℝ}
    (hx : 5 ≤ |x|) (hu : |x| ≤ 641/128) : ‖connector f x‖ ≤ 1/10^14 := by
  apply (norm_sub_le _ _).trans
  unfold edgeTerm vertical
  rw [norm_mul,norm_mul,norm_I,one_mul,one_mul]
  have h₁ (y : ℝ) (hy : y ∈ uIoc (-1/10:ℝ) (1/10)) :
      ‖meshEdgeWeight y*f (meshPoint x y)‖ ≤ 1/10^14 := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (edge_bound y)).trans
    apply hf.edge hx hu
    rw [uIoc_of_le (by norm_num : (-1/10:ℝ) ≤ 1/10)] at hy
    exact ⟨hy.1.le,hy.2⟩
  have h₂ (y : ℝ) (hy : y ∈ uIoc (-1/10:ℝ) 0) : ‖f (meshPoint x y)‖ ≤ 1/10^14 := by
    rw [uIoc_of_le (by norm_num : (-1/10:ℝ) ≤ 0)] at hy
    exact hf.edge hx hu ⟨hy.1.le,hy.2.trans (by norm_num)⟩
  exact (add_le_add (norm_integral_le_of_norm_le_const h₁)
    (norm_integral_le_of_norm_le_const h₂)).trans (by norm_num)

theorem MeshControl.ends (hf : MeshControl f) {a b : ℝ}
    (h : a = -641/128 ∧ b = -5 ∨ a = 5 ∧ b = 641/128) :
    ‖horizontal f a b 0‖ ≤ 1/10^14 := by
  have hi (x : ℝ) (hx : x ∈ uIoc a b) : ‖f (meshPoint x 0)‖ ≤ 1/10^14 := by
    rw [uIoc_of_le (by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num : a ≤ b)] at hx
    obtain ⟨hl,hu⟩ := hx
    apply hf.edge _ _ (by constructor <;> norm_num)
    · rw [le_abs]
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · right; linarith
      · left; linarith
    · rw [abs_le]
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> linarith
  exact (norm_integral_le_of_norm_le_const hi).trans (by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num)

def meshTrap (f : ℂ → ℂ) :=
  (∑ j ∈ Finset.range 641, (1/64:ℂ)*f (meshNode j)) - (1/128:ℂ)*(f (-5)+f 5)

theorem MeshControl.quadrature (hf : MeshControl f) :
    ‖(∫ x in (-5:ℝ)..5, f x) - meshTrap f‖ ≤ 5/10^10 := by
  have hs := hf.partial_sum (k := 641) le_rfl
  rw [show meshSide 0 = -641/128 by norm_num [meshSide,meshNode],
    show meshSide 641 = 641/128 by norm_num [meshSide,meshNode]] at hs
  have hl := hf.segment (a := -641/128) (b := -5) le_rfl (by norm_num) (by norm_num)
  have hm := hf.segment (a := -5) (b := 5) (by norm_num) (by norm_num) (by norm_num)
  have hr := hf.segment (a := 5) (b := 641/128) (by norm_num) (by norm_num) le_rfl
  have hh : horizontal f (-641/128) (-5) 0 + horizontal f (-5) 5 0 +
      horizontal f 5 (641/128) 0 = horizontal f (-641/128) (641/128) 0 := by
    unfold horizontal
    rw [integral_add_adjacent_intervals hl hm,integral_add_adjacent_intervals (hl.trans hm) hr]
  have h₁ := hf.connector_bound (x := 641/128) (by norm_num) (by norm_num)
  have h₂ := hf.connector_bound (x := -641/128) (by norm_num) (by norm_num)
  have h₃ := hf.ends (Or.inl ⟨rfl,rfl⟩)
  have h₄ := hf.ends (Or.inr ⟨rfl,rfl⟩)
  have hx (x : ℝ) (he : |x| = 5) : ‖f x‖ ≤ 1/10^14 := by
    simpa [meshPoint] using hf.edge he.ge (he.le.trans (by norm_num))
      (show (0:ℝ) ∈ Icc (-1/10:ℝ) (1/10) by constructor <;> norm_num)
  have h₅ : ‖(1/128:ℂ)*(f (-5)+f 5)‖ ≤ 1/10^14 := by
    rw [norm_mul]
    have he : ‖f (-5)+f 5‖ ≤ 1/10^14+1/10^14 := by
      simpa using (norm_add_le _ _).trans (add_le_add (hx (-5) (by norm_num)) (hx 5 (by norm_num)))
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans (by norm_num)
  rw [← hh] at hs
  have hh' := (norm_sub_le _ _).trans (add_le_add hs h₁)
  have hq := (norm_add_le _ _).trans (add_le_add hh' h₂)
  have hj := (norm_sub_le _ _).trans (add_le_add hq h₃)
  have hk := (norm_sub_le _ _).trans (add_le_add hj h₄)
  have ht := (norm_add_le _ _).trans (add_le_add hk h₅)
  rw [show (∫ x in (-5:ℝ)..5, f x) = horizontal f (-5) 5 0 by simp [horizontal,meshPoint]]
  unfold meshTrap
  apply le_trans _ (ht.trans (by norm_num : _ ≤ (5:ℝ)/10^10))
  exact le_of_eq (congrArg norm (by ring))
end
end GaussianComparison.Attention.Shortcut
