import GaussianComparison.Attention.ShortcutStripEdges
namespace GaussianComparison.Attention.Shortcut
open Complex Set MeasureTheory intervalIntegral
noncomputable section
variable {f : ℂ → ℂ} {a b c y t : ℝ}

def horizontal (f : ℂ → ℂ) (a b y : ℝ) :=
  ∫ x in a..b, f (meshPoint x y)

def vertical (f : ℂ → ℂ) (x t : ℝ) :=
  I * ∫ y in (-1/10:ℝ)..t, f (meshPoint x y)

def edgeTerm (f : ℂ → ℂ) (x : ℝ) :=
  I * ∫ y in (-1/10:ℝ)..(1/10:ℝ), meshEdgeWeight y * f (meshPoint x y)

def connector (f : ℂ → ℂ) (x : ℝ) := edgeTerm f x - vertical f x 0

theorem point_mem {x : ℝ} (hx : x ∈ Icc (c-1/128) (c+1/128))
    (hy : y ∈ Icc (-1/10:ℝ) (1/10)) : meshPoint x y ∈ meshBox c := by
  simpa [meshBox,Complex.mem_reProdIm,meshPoint] using And.intro hx hy

theorem mesh_rect (hf : DifferentiableOn ℂ f (meshBox c))
    (ht : t ∈ Icc (-1/10:ℝ) (1/10)) :
    horizontal f (c-1/128) (c+1/128) (-1/10) - horizontal f (c-1/128) (c+1/128) t +
      vertical f (c+1/128) t - vertical f (c-1/128) t = 0 := by
  have hi : DifferentiableOn ℂ f
      (uIcc (c-1/128) (c+1/128) ×ℂ uIcc (-1/10:ℝ) t) := by
    rw [uIcc_of_le (by linarith : c-1/128 ≤ c+1/128),uIcc_of_le ht.1]
    exact hf.mono fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans ht.2⟩
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (meshPoint (c-1/128) (-1/10)) (meshPoint (c+1/128) t)
  simp [meshPoint,smul_eq_mul] at h hi
  simpa [horizontal,vertical,meshPoint] using h hi

theorem mesh_horiz_int (hf : ContinuousOn f (meshBox c)) (hy : y ∈ Icc (-1/10:ℝ) (1/10)) :
    IntervalIntegrable (fun x => f (meshPoint x y)) volume (c-1/128) (c+1/128) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith : c-1/128 ≤ c+1/128)]
  exact hf.comp (f := fun x => meshPoint x y) (by unfold meshPoint; fun_prop)
    (fun _ hx => point_mem hx hy)

theorem weight_cont : Continuous meshEdgeWeight := by
  unfold meshEdgeWeight
  apply Continuous.inv₀ (by fun_prop)
  intro y
  rw [show (128:ℂ)*Real.pi*y = ↑(128*Real.pi*y:ℝ) by push_cast; rfl,
    ← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem vertical_split (hf : ContinuousOn f (meshBox c)) (x : ℝ)
    (hx : x = c-1/128 ∨ x = c+1/128) :
    vertical (meshQuot f c) x (1/10) =
      edgeTerm f x - I*(∫ y in (-1/10:ℝ)..(1/10:ℝ), meshEdgeWeight y*f c) := by
  have hi : x ∈ Icc (c-1/128) (c+1/128) := by
    rcases hx with rfl|rfl <;> constructor <;> linarith
  have hc : ContinuousOn (fun y => f (meshPoint x y)) (uIcc (-1/10:ℝ) (1/10)) := by
    rw [uIcc_of_le (by norm_num : (-1/10:ℝ) ≤ 1/10)]
    exact hf.comp (f := meshPoint x) (by unfold meshPoint; fun_prop) (fun _ hy => point_mem hi hy)
  unfold vertical edgeTerm
  simp_rw [mesh_edge f c x _ hx,mul_sub]
  rw [integral_sub (f := fun y => meshEdgeWeight y * f (meshPoint x y)) (g := fun y => meshEdgeWeight y * f c) (weight_cont.continuousOn.mul hc).intervalIntegrable
    ((weight_cont.mul continuous_const).intervalIntegrable _ _),mul_sub]

theorem mesh_balance (hf : DifferentiableOn ℂ f (meshBox c)) :
    let a := c-1/128
    let b := c+1/128
    horizontal f a b 0 + connector f b - connector f a =
      horizontal f a b (-1/10) - horizontal (meshQuot f c) a b (-1/10) +
      horizontal (meshQuot f c) a b (1/10) := by
  have h₁ := mesh_rect hf (show (0:ℝ) ∈ Icc (-1/10:ℝ) (1/10) by constructor <;> norm_num)
  have h₂ := mesh_rect (mesh_analytic hf)
    (show (1/10:ℝ) ∈ Icc (-1/10:ℝ) (1/10) by constructor <;> norm_num)
  rw [vertical_split hf.continuousOn _ (Or.inr rfl),vertical_split hf.continuousOn _ (Or.inl rfl)] at h₂
  dsimp only [connector]
  linear_combination h₂ - h₁

theorem mesh_panel (hf : DifferentiableOn ℂ f (meshBox c))
    (hb : ∀ z ∈ meshBox c, ‖f z‖ ≤ 10^6) :
    ‖horizontal f (c-1/128) (c+1/128) 0 + connector f (c+1/128) - connector f (c-1/128)
      - (1/64:ℂ)*f c‖ ≤ 4/10^11/64 := by
  let a := c-1/128
  let b := c+1/128
  have hab : a ≤ b := by unfold a b; linarith
  have hw : b-a = 1/64 := by unfold a b; ring
  have hc := hb c (mem_of_mem_nhds (mesh_center c))
  have hi : (-1/10:ℝ) ∈ Icc (-1/10:ℝ) (1/10) := by constructor <;> norm_num
  have hj : (1/10:ℝ) ∈ Icc (-1/10:ℝ) (1/10) := by constructor <;> norm_num
  have hx {x} (h : x ∈ uIoc a b) : x ∈ Icc a b :=
    uIcc_of_le hab ▸ uIoc_subset_uIcc h
  let g := meshQuot f c
  have h₁ : ‖horizontal g a b (1/10)‖ ≤ 2/10^11/64 := by
    unfold horizontal
    apply le_trans (norm_integral_le_of_norm_le_const
      (fun x h => mesh_upper hc (hb _ (point_mem (hx h) hj))))
    rw [abs_of_nonneg (sub_nonneg.mpr hab),hw]
    norm_num
  have h₂ : ‖horizontal g a b (-1/10) - (horizontal f a b (-1/10) - (1/64:ℂ)*f c)‖ ≤
      2/10^11/64 := by
    have he : (1/64:ℂ)*f c = ∫ _x in a..b, f c := by
      rw [intervalIntegral.integral_const,hw,Complex.real_smul]
      push_cast
      rfl
    have hm := mesh_horiz_int hf.continuousOn hi
    have hn := mesh_horiz_int (mesh_analytic hf).continuousOn hi
    unfold horizontal
    rw [he,← integral_sub hm intervalIntegrable_const,
      ← integral_sub hn (hm.sub intervalIntegrable_const)]
    apply le_trans (norm_integral_le_of_norm_le_const
      (fun x h => mesh_lower hc (hb _ (point_mem (hx h) hi))))
    rw [abs_of_nonneg (sub_nonneg.mpr hab),hw]
    norm_num
  have hh := mesh_balance hf
  dsimp only at hh
  rw [hh]
  change ‖horizontal f a b (-1/10) - horizontal g a b (-1/10) +
    horizontal g a b (1/10) - (1/64:ℂ)*f c‖ ≤ _
  rw [show horizontal f a b (-1/10) - horizontal g a b (-1/10) +
    horizontal g a b (1/10) - (1/64:ℂ)*f c =
    horizontal g a b (1/10) - (horizontal g a b (-1/10) -
      (horizontal f a b (-1/10) - (1/64:ℂ)*f c)) by ring]
  exact (norm_sub_le _ _).trans (by linarith)
end
end GaussianComparison.Attention.Shortcut
