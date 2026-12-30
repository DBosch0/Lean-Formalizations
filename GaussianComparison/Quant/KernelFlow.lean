import GaussianComparison.Quant.PathGram

/-! Affinity of the evolving test kernel once the fitting evolution is fixed. -/
namespace GaussianComparison.Quant.KernelFlow
open Set Filter Topology PathGram
noncomputable section

abbrev Kernel := ℝ → ℝ → ℝ → ℝ
def mid (K L : Kernel) : Kernel := fun t z y => (K t z y + L t z y)/2

def Regular (K : Kernel) :=
  ∀ T ≥ (0:ℝ), ∀ R ≥ (0:ℝ), ∃ (U : Set (ℂ × ℂ)) (M : ℝ) (F : ℝ → ℂ × ℂ → ℂ),
    IsOpen U ∧ (∀ x ∈ Icc (0:ℝ) R, ∀ y ∈ Icc (0:ℝ) R, ((x:ℂ),(y:ℂ)) ∈ U) ∧
    ∀ t ∈ Icc 0 T, AnalyticOnNhd ℂ (F t) U ∧ (∀ w ∈ U, ‖F t w‖ ≤ M) ∧
      ∀ x ≥ (0:ℝ), ∀ y ≥ (0:ℝ), ((x:ℂ),(y:ℂ)) ∈ U → F t (x,y) = K t x y

theorem regular {K L : Kernel} (hk : Regular K) (hl : Regular L) : Regular (mid K L) := by
  intro T ht R hr
  obtain ⟨U,M,F,ho,hu,hf⟩ := hk T ht R hr
  obtain ⟨V,N,G,hp,hv,hg⟩ := hl T ht R hr
  refine ⟨U ∩ V,(M+N)/2,fun t w => (F t w + G t w)/2,ho.inter hp,
    fun x hx y hy => ⟨hu x hx y hy,hv x hx y hy⟩,fun t ht => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hf t ht
  obtain ⟨hd,he,hi⟩ := hg t ht
  refine ⟨fun w hw => ((ha w hw.1).add (hd w hw.2)).div_const,fun w hw => ?_,
    fun x hx y hy hxy => ?_⟩
  · rw [norm_div,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add (hb w hw.1) (he w hw.2))) (by norm_num)
  dsimp only
  rw [hc x hx y hy hxy.1,hi x hx y hy hxy.2,mid]
  push_cast
  rfl

def op (D b z : ℝ) (f : ℝ → ℝ) :=
  D*(derivWithin f (Ici 0) z - b*dd f z 0)

theorem affine (D b : ℝ) {z : ℝ} (hz : 0 ≤ z) {f g : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f (Ici 0) z)
    (hg : DifferentiableWithinAt ℝ g (Ici 0) z) :
    op D b z (fun x => (f x+g x)/2) = (op D b z f + op D b z g)/2 := by
  have he := ((hf.hasDerivWithinAt.add hg.hasDerivWithinAt).div_const 2).derivWithin
    (uniqueDiffOn_Ici 0 z hz)
  simp only [Pi.add_apply] at he
  unfold op dd
  split <;> rw [he] <;> ring

structure Coeff where
  D : ℝ → ℝ → ℝ
  b : ℝ → ℝ
  source : Kernel

def rhs (c : Coeff) (K : Kernel) (t z y : ℝ) :=
  op (c.D t z) (c.b t) z (fun x => K t x y) + op (c.D t y) (c.b t) y (K t z) +
    c.source t z y

structure Solves (c : Coeff) (K : Kernel) : Prop where
  reg : Regular K
  left : ∀ t ≥ 0, ∀ z ≥ 0, ∀ y ≥ 0, DifferentiableWithinAt ℝ (fun x => K t x y) (Ici 0) z
  right : ∀ t ≥ 0, ∀ z ≥ 0, ∀ y ≥ 0, DifferentiableWithinAt ℝ (K t z) (Ici 0) y
  time : ∀ t ≥ 0, ∀ z ≥ 0, ∀ y ≥ 0, HasDerivWithinAt (fun u => K u z y) (rhs c K t z y) (Ici 0) t

variable {c : Coeff} {K L : Kernel}
theorem average (hk : Solves c K) (hl : Solves c L) : Solves c (mid K L) := by
  refine ⟨regular hk.reg hl.reg,fun t ht z hz y hy =>
    ((hk.left t ht z hz y hy).add (hl.left t ht z hz y hy)).div_const 2,
    fun t ht z hz y hy => ((hk.right t ht z hz y hy).add (hl.right t ht z hz y hy)).div_const 2,
    fun t ht z hz y hy => ?_⟩
  have he : rhs c (mid K L) t z y = (rhs c K t z y + rhs c L t z y)/2 := by
    unfold rhs mid
    rw [affine _ _ hz (hk.left t ht z hz y hy) (hl.left t ht z hz y hy),
      affine _ _ hy (hk.right t ht z hz y hy) (hl.right t ht z hz y hy)]
    ring
  rw [he]
  exact ((hk.time t ht z hz y hy).add (hl.time t ht z hz y hy)).div_const 2


def Unique (c : Coeff) :=
  ∀ K L, Solves c K → Solves c L →
    (∀ x ≥ 0, ∀ y ≥ 0, K 0 x y = L 0 x y) → ∀ t ≥ 0, K t 0 0 = L t 0 0

theorem terminal {P : Kernel} (hk : Solves c K) (hl : Solves c L) (hp : Solves c P)
    (hu : Unique c) (hi : ∀ x ≥ 0, ∀ y ≥ 0, P 0 x y = (K 0 x y + L 0 x y)/2)
    {a b d : ℝ} (ha : Tendsto (fun t => K t 0 0) atTop (𝓝 a))
    (hb : Tendsto (fun t => L t 0 0) atTop (𝓝 b))
    (hd : Tendsto (fun t => P t 0 0) atTop (𝓝 d)) : (a+b)/2 = d := by
  apply tendsto_nhds_unique _ hd
  refine ((ha.add hb).div_const 2).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (hu P (mid K L) hp (average hk hl) hi t ht).symm

theorem rational {P : Kernel} (hk : Solves c K) (hl : Solves c L) (hp : Solves c P)
    (hi : ∀ q r : ℚ, P 0 |(q:ℝ)| |(r:ℝ)| = (K 0 |(q:ℝ)| |(r:ℝ)| + L 0 |(q:ℝ)| |(r:ℝ)|)/2)
    (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (hy : 0 ≤ y) :
    P 0 x y = (K 0 x y + L 0 x y)/2 := by
  have hm := average hk hl
  have h1 {F : Kernel} (hf : Solves c F) {z : ℝ} (hz : 0 ≤ z) :
      Continuous (fun u : ℝ => F 0 z |u|) := by
    apply ContinuousOn.comp_continuous (s:=Ici 0) _ continuous_abs (fun u => abs_nonneg u)
    exact fun t ht => (hf.right 0 le_rfl z hz t ht).continuousWithinAt
  have h2 {F : Kernel} (hf : Solves c F) :
      Continuous (fun u : ℝ => F 0 |u| y) := by
    exact ContinuousOn.comp_continuous (s:=Ici 0)
      (g:=fun t => F 0 t y) (fun t ht => (hf.left 0 le_rfl t ht y hy).continuousWithinAt)
      continuous_abs (fun u => abs_nonneg u)
  have h3 (q : ℚ) : P 0 |(q:ℝ)| y = mid K L 0 |(q:ℝ)| y := by
    have he := Rat.denseRange_cast.equalizer (h1 hp (abs_nonneg (q:ℝ)))
      (h1 hm (abs_nonneg (q:ℝ))) (funext (hi q))
    simpa [abs_of_nonneg hy] using congrFun he y
  have he := Rat.denseRange_cast.equalizer (h2 hp) (h2 hm) (funext h3)
  simpa [abs_of_nonneg hx,mid] using congrFun he x

end
end GaussianComparison.Quant.KernelFlow
