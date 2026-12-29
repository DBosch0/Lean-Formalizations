import GaussianComparison.Cascade.IsingShape

/-! Composition of three-point inequalities by integration. -/
open MeasureTheory Real
noncomputable section
namespace GaussianComparison.Cascade.Ising

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {Q : Measure Ξ}

private def Mass (P : Measure Ω) (f : Ω → ℝ) (a : ℝ) := Integrable f P ∧ ∫ x, f x ∂P = a
variable {f g : Ω → ℝ} {a b : ℝ}
private lemma Mass.add (h : Mass P f a) (k : Mass P g b) :
    Mass P (fun z => f z + g z) (a+b) :=
  ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2]⟩
private lemma Mass.sub (h : Mass P f a) (k : Mass P g b) :
    Mass P (fun z => f z - g z) (a-b) :=
  ⟨h.1.sub k.1,by rw [integral_sub h.1 k.1,h.2,k.2]⟩
private lemma Mass.prod [SFinite P] [SFinite Q] {u : Ξ → ℝ} (h : Mass P f a) (k : Mass Q u b) :
    Mass (P.prod Q) (fun z => f z.1 * u z.2) (a*b) :=
  ⟨h.1.mul_prod k.1,by rw [integral_prod_mul,h.2,k.2]⟩
private lemma Mass.nn (h : Mass P f a) (hp : ∀ x, 0 ≤ f x) : 0 ≤ a := by
  rw [← h.2]; exact integral_nonneg hp

structure Average (P : Measure Ω) (m : Ω → Point) (w : Ω → ℝ) (p : Point) : Prop where
  pos : ∀ x, 0 < w x
  integrable : Integrable w P
  unit : ∫ x, w x ∂P = 1
  int1 : Integrable (fun x => w x * (m x).1) P
  fst : ∫ x, w x * (m x).1 ∂P = p.1
  int2 : Integrable (fun x => w x * (m x).2) P
  snd : ∫ x, w x * (m x).2 ∂P = p.2

variable {m : Ω → Point} {u v w : Ω → ℝ} {p q r : Point}
private lemma Average.one (h : Average P m u p) : Mass P u 1 := ⟨h.integrable,h.unit⟩
private lemma Average.left (h : Average P m u p) : Mass P (fun x => u x*(m x).1) p.1 := ⟨h.int1,h.fst⟩
private lemma Average.right (h : Average P m u p) : Mass P (fun x => u x*(m x).2) p.2 := ⟨h.int2,h.snd⟩

private def vol (u v w : Ω → ℝ) (m : Ω → Point) (x : Ω × Ω × Ω) :=
  u x.1 * v x.2.1 * w x.2.2 * area (m x.1) (m x.2.1) (m x.2.2)

private lemma Average.vol [SFinite P] (h : Average P m u p) (j : Average P m v q) (k : Average P m w r) :
    Mass (P.prod (P.prod P)) (Ising.vol u v w m) (area p q r) := by
  have H := (((((h.one.prod (j.left.prod k.right)).add (h.left.prod (j.right.prod k.one))).add
    (h.right.prod (j.one.prod k.left))).sub (h.one.prod (j.right.prod k.left))).sub
    (h.left.prod (j.one.prod k.right))).sub (h.right.prod (j.left.prod k.one))
  convert H using 1
  · funext x; unfold Ising.vol area; ring
  · unfold area; ring

omit [MeasurableSpace Ω] in
private lemma joint {Z : Ω → ℝ} {d : Ω → Point}
    (hm : ∀ x y z, Z x ≤ Z y → Z y ≤ Z z → 0 ≤ area (m x) (m y) (m z))
    (hd : ∀ x y z, Z x ≤ Z y → Z y ≤ Z z → 0 ≤ area (d x) (d y) (d z))
    (x y z : Ω) : 0 ≤ area (m x) (m y) (m z) * area (d x) (d y) (d z) := by
  let F := fun x y z => area (m x) (m y) (m z) * area (d x) (d y) (d z)
  have a (x y z) : F x y z = F y z x := by unfold F; rw [cyclic (m x),cyclic (d x)]
  have b (x y z) : F x y z = F y x z := by unfold F; rw [swap (m x),swap (d x),neg_mul_neg]
  have ok (x y z) (h : Z x ≤ Z y) (e : Z y ≤ Z z) : 0 ≤ F x y z :=
    mul_nonneg (hm x y z h e) (hd x y z h e)
  change 0 ≤ F x y z
  rcases le_total (Z x) (Z y) with l|l
  · rcases le_total (Z y) (Z z) with e|e
    · exact ok _ _ _ l e
    rcases le_total (Z z) (Z x) with t|t
    · rw [← a z x y]; exact ok _ _ _ t l
    rw [b,a]; exact ok _ _ _ t e
  rcases le_total (Z x) (Z z) with e|e
  · rw [b]; exact ok _ _ _ l e
  rcases le_total (Z z) (Z y) with t|t
  · rw [b,a,a]; exact ok _ _ _ t l
  rw [a]; exact ok _ _ _ t e

lemma Average.turn [SFinite P] {Z : Ω → ℝ}
    (h : Average P m u p) (j : Average P m v q) (k : Average P m w r)
    (hm : ∀ x y z, Z x ≤ Z y → Z y ≤ Z z → 0 ≤ area (m x) (m y) (m z))
    (hd : ∀ x y z, Z x ≤ Z y → Z y ≤ Z z →
      0 ≤ area (w x/v x,u x/v x) (w y/v y,u y/v y) (w z/v z,u z/v z)) :
    0 ≤ area p q r := by
  have H := (((((h.vol j k).add (j.vol k h)).add (k.vol h j)).sub (j.vol h k)).sub
    (h.vol k j)).sub (k.vol j h)
  have e := H.nn (by
    rintro ⟨x,y,z⟩
    have hh := joint (d := fun x => (w x/v x,u x/v x)) hm hd x y z
    refine (mul_nonneg hh (mul_nonneg (mul_nonneg (j.pos x).le (j.pos y).le) (j.pos z).le)).trans_eq ?_
    have hx := j.pos x
    have hy := j.pos y
    have hz := j.pos z
    simp only [Ising.vol,area]
    field_simp
    ring)
  unfold area at *
  linarith only [e]

private lemma mono_avg [SFinite P] {M : Ω → ℝ} {a b : ℝ} (hu : Mass P u 1) (hv : Mass P v 1)
    (ha : Mass P (fun z => u z * M z) a) (hb : Mass P (fun z => v z * M z) b)
    (hs : ∀ x y, 0 ≤ (v y * u x - v x * u y)*(M y - M x)) : a ≤ b := by
  have e := ((((hu.prod hb).sub (ha.prod hv)).sub (hv.prod ha)).add (hb.prod hu)).nn (by
    rintro ⟨x,y⟩
    dsimp; linarith only [hs x y])
  linarith only [e]

lemma Average.inc [SFinite P] {Z : Ω → ℝ} (h : Average P m u p) (j : Average P m v q)
    (hm : ∀ x y, Z x ≤ Z y → |(m y).2-(m x).2| ≤ 2*((m y).1-(m x).1))
    (hd : ∀ x y, Z x ≤ Z y → v x/u x ≤ v y/u y) :
    |q.2-p.2| ≤ 2*(q.1-p.1) := by
  have aux (c : ℝ) (hc : c = 1 ∨ c = -1) :
      2*p.1+c*p.2 ≤ 2*q.1+c*q.2 := by
    have mass {p : Point} {u : Ω → ℝ} (h : Average P m u p) :
        Mass P (fun z => u z * (2*(m z).1+c*(m z).2)) (2*p.1+c*p.2) := by
      have hh := Mass.add
        (show Mass P (fun z => 2 * (u z * (m z).1)) (2*p.1) from
          ⟨h.int1.const_mul _,by rw [integral_const_mul,h.fst]⟩)
        (show Mass P (fun z => c * (u z * (m z).2)) (c*p.2) from
          ⟨h.int2.const_mul _,by rw [integral_const_mul,h.snd]⟩)
      convert hh using 1; funext; ring
    refine mono_avg (M := fun z => 2*(m z).1+c*(m z).2) h.one j.one (mass h) (mass j) ?_
    have H (x y) (e : Z x ≤ Z y) :
        0 ≤ (v y * u x - v x * u y)*((2*(m y).1+c*(m y).2)-(2*(m x).1+c*(m x).2)) := by
      refine mul_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ (h.pos x) (h.pos y)).mp (hd x y e))) ?_
      rcases hc with rfl|rfl <;> linarith [abs_le.mp (hm x y e)]
    intro x y
    rcases le_total (Z x) (Z y) with l|l
    · exact H x y l
    exact (H y x l).trans_eq (by ring)
  exact abs_le.mpr ⟨by linarith [aux 1 (.inl rfl)],by linarith [aux (-1) (.inr rfl)]⟩

end GaussianComparison.Cascade.Ising
