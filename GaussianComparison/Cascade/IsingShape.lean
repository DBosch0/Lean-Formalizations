import GaussianComparison.Cascade.IsingComparison

/-! Convexity of a level observable as a function of conditional magnetization.
Three-point determinants express this property without inverting a mean map. -/
open MeasureTheory Real
noncomputable section
namespace GaussianComparison.Cascade.Ising

abbrev Point := ℝ × ℝ
def area (p q r : Point) :=
  (q.1-p.1)*(r.2-q.2) - (q.2-p.2)*(r.1-q.1)

lemma cyclic (p q r : Point) : area p q r = area q r p := by unfold area; ring
lemma swap (p q r : Point) : area p q r = -area q p r := by unfold area; ring

structure Shape (g : ℝ → Point) : Prop where
  inc : ∀ x y, x ≤ y → |(g y).2 - (g x).2| ≤ 2*((g y).1 - (g x).1)
  turn : ∀ x y z, x ≤ y → y ≤ z → 0 ≤ area (g x) (g y) (g z)

variable {g : ℝ → Point}

lemma Shape.mono (h : Shape g) : Monotone fun x => (g x).1 := by
  intro x y he
  dsimp; linarith [(abs_nonneg _).trans (h.inc x y he)]

lemma Shape.square {m : ℝ → ℝ} (hm : Monotone m) (hb : ∀ x, |m x| ≤ 1) :
    Shape fun x => (m x, m x ^ 2) := by
  constructor
  · intro x y e
    dsimp
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hm e))]
    exact mul_le_mul_of_nonneg_right ((abs_add_le (m y) (m x)).trans (show |m y| + |m x| ≤ 2 by linarith [hb x,hb y]))
      (sub_nonneg.mpr (hm e))
  intro x y z hxy hyz
  unfold area; dsimp
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hm hxy)) (sub_nonneg.mpr (hm hyz)))
    (sub_nonneg.mpr (hm (hxy.trans hyz)))
  linarith only [hp]

lemma Shape.support (h : Shape g) (t : ℝ) :
    ∃ k : ℝ, ∀ x y, x ≤ y → (y ≤ t → (g y).2-(g x).2 ≤ k*((g y).1-(g x).1)) ∧
      (t ≤ x → k*((g y).1-(g x).1) ≤ (g y).2-(g x).2) := by
  let S := insert (-2 : ℝ) {a | ∃ x y, x ≤ y ∧ y ≤ t ∧ (g x).1 < (g y).1 ∧
    a = ((g y).2-(g x).2)/((g y).1-(g x).1)}
  have hb : BddAbove S := by
    refine ⟨2,fun a ha => ?_⟩
    rcases ha with rfl|⟨x,y,hxy,_,e,rfl⟩
    · norm_num
    exact (div_le_iff₀ (sub_pos.mpr e)).mpr (abs_le.mp (h.inc x y hxy)).2
  refine ⟨sSup S,fun x y hxy => ⟨fun hy => ?_,fun hx => ?_⟩⟩
  · rcases (h.mono hxy).eq_or_lt with e|e
    · dsimp at e; rw [e,sub_self,mul_zero]
      linarith [(abs_le.mp (h.inc x y hxy)).2]
    exact (div_le_iff₀ (sub_pos.mpr e)).mp (le_csSup hb (Set.mem_insert_of_mem _ ⟨x,y,hxy,hy,e,rfl⟩))
  rcases (h.mono hxy).eq_or_lt with e|e
  · dsimp at e; rw [e,sub_self,mul_zero]
    linarith [(abs_le.mp (h.inc x y hxy)).1]
  refine (le_div_iff₀ (sub_pos.mpr e)).mp (csSup_le ⟨-2,Set.mem_insert _ _⟩ ?_)
  rintro a (rfl|⟨u,v,huv,hv,he,rfl⟩)
  · exact (le_div_iff₀ (sub_pos.mpr e)).mpr (by linarith [(abs_le.mp (h.inc x y hxy)).1])
  rw [div_le_div_iff₀ (sub_pos.mpr he) (sub_pos.mpr e)]
  have hvx := hv.trans hx
  rcases (h.mono hvx).eq_or_lt with eq|lt
  · dsimp at eq
    have eq' : (g v).2 = (g x).2 := by
      have hh := h.inc v x hvx
      rw [eq,sub_self,mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
      exact hh.symm
    have hh := h.turn u x y (huv.trans hvx) hxy
    unfold area at hh; rw [eq,eq']; linarith
  have h1 := h.turn u v x huv hvx
  have h2 := h.turn v x y hvx hxy
  unfold area at h1 h2
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  dsimp
  linarith only [mul_nonneg h1 (sub_pos.mpr e).le,mul_nonneg h2 (sub_pos.mpr he).le]

theorem Shape.crossing {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (h : Shape g) (Z : Ω → ℝ) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {u v : Ω → Point} (hu : ∀ w, u w = g (a*Z w+c)) (hv : ∀ w, v w = g (b*Z w+d))
    (iu : Integrable (fun w => (u w).1) P) (iv : Integrable (fun w => (v w).1) P)
    (iu2 : Integrable (fun w => (u w).2) P) (iv2 : Integrable (fun w => (v w).2) P)
    (he : ∫ w, (u w).1 ∂P = ∫ w, (v w).1 ∂P) :
    (∫ w, (u w).2 ∂P) ≤ ∫ w, (v w).2 ∂P := by
  let t := (c-d)/(b-a)
  have et : a*t+c = b*t+d := by
    have := div_mul_cancel₀ (c-d) (sub_ne_zero.mpr hab.ne')
    unfold t; linarith
  obtain ⟨k,hk⟩ := h.support (a*t+c)
  have hp (w) : (u w).2 - k*(u w).1 ≤ (v w).2 - k*(v w).1 := by
    rw [hu,hv]
    rcases le_total (Z w) t with l|l
    · linarith only [(hk (b*Z w+d) (a*Z w+c) (by nlinarith)).1 (by nlinarith)]
    · linarith only [(hk (a*Z w+c) (b*Z w+d) (by nlinarith)).2 (by nlinarith)]
  have hh := integral_mono (iu2.sub (iu.const_mul k)) (iv2.sub (iv.const_mul k)) hp
  simp only [Pi.sub_apply] at hh
  rw [integral_sub iu2 (iu.const_mul _),integral_sub iv2 (iv.const_mul _),
    integral_const_mul,integral_const_mul,he] at hh
  linarith only [hh]

end GaussianComparison.Cascade.Ising
