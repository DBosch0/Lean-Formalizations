import GaussianComparison.Attention.ShortcutLattice

/-! Paper VII, Appendix A. Error propagation at a quadrature node. -/
namespace GaussianComparison.Attention.Shortcut
open Real
noncomputable section

structure CloseNode (M ε x y : ℝ) : Prop where
  left : |x| ≤ M
  right : |y| ≤ M
  error : |x-y| ≤ ε

namespace CloseNode
variable {M N ε δ x y u v : ℝ}

theorem exactVal (h : |x| ≤ M) : CloseNode M 0 x x := ⟨h,h,by simp⟩

theorem add (a : CloseNode M ε x y) (b : CloseNode N δ u v) :
    CloseNode (M+N) (ε+δ) (x+u) (y+v) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add a.left b.left),
    (abs_add_le _ _).trans (add_le_add a.right b.right),?_⟩
  rw [show x+u-(y+v) = (x-y)+(u-v) by ring]
  exact (abs_add_le _ _).trans (add_le_add a.error b.error)

theorem sub (a : CloseNode M ε x y) (b : CloseNode N δ u v) :
    CloseNode (M+N) (ε+δ) (x-u) (y-v) := by
  refine ⟨(abs_sub _ _).trans (add_le_add a.left b.left),
    (abs_sub _ _).trans (add_le_add a.right b.right),?_⟩
  rw [show x-u-(y-v) = (x-y)-(u-v) by ring]
  exact (abs_sub _ _).trans (add_le_add a.error b.error)

theorem mul (a : CloseNode M ε x y) (b : CloseNode N δ u v) :
    CloseNode (M*N) (ε*N+M*δ) (x*u) (y*v) := by
  have hm := (abs_nonneg _).trans a.left
  have he := (abs_nonneg _).trans a.error
  constructor
  · rw [abs_mul]; exact mul_le_mul a.left b.left (abs_nonneg _) hm
  · rw [abs_mul]; exact mul_le_mul a.right b.right (abs_nonneg _) hm
  · rw [show x*u-y*v = (x-y)*u+y*(u-v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul a.error b.left (abs_nonneg _) he)
      (mul_le_mul a.right b.error (abs_nonneg _) hm)

theorem enlarge (a : CloseNode M ε x y) (hm : M ≤ N) (he : ε ≤ δ) : CloseNode N δ x y :=
  ⟨a.left.trans hm,a.right.trans hm,a.error.trans he⟩

end CloseNode

def rowEntry (t u x y : ℝ) := (2*t*x-(t+u)*y)/4

def nodeValue (k : TeacherIndex) (t u x y : ℝ) :=
  let a := rowEntry t u x y
  let b := rowEntry u t y x
  match k with
  | .tau => t
  | .beta => t * (x*(x-y))
  | .energy => a^2+b^2
  | .third => rowEntry t u a b * a + rowEntry u t b a * b

theorem nodeValue_exact (k : TeacherIndex) (x y : ℝ) :
    nodeValue k (teacherField (x,y)) (teacherField (y,x)) x y = k.realFn (x,y) := by
  cases k <;> simp only [nodeValue,rowEntry,TeacherIndex.realFn,teacherScore,
    blockEnergy,thirdForm,blockForm,pairDot,blockMul,Prod.swap,teacherLogit] <;> ring

abbrev fieldSlack : ℝ := 2*10^(-24:ℤ)

theorem close_entry {t u t' u' x y x' y' M ε : ℝ}
    (ht : CloseNode (1/2) fieldSlack t t') (hu : CloseNode (1/2) fieldSlack u u')
    (hx : CloseNode M ε x x') (hy : CloseNode M ε y y') :
    CloseNode (M/2) (fieldSlack*M+ε/2) (rowEntry t u x y) (rowEntry t' u' x' y') := by
  have h := (((CloseNode.exactVal (by norm_num : |(2:ℝ)| ≤ 2)).mul ht).mul hx).sub
    ((ht.add hu).mul hy)
  have he := h.mul (CloseNode.exactVal (by norm_num : |(4:ℝ)⁻¹| ≤ 1/4))
  unfold rowEntry
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact he.enlarge (le_of_eq (by ring)) (le_of_eq (by ring))

theorem node_bound (k : TeacherIndex) {t u t' u' x y : ℝ}
    (ht : CloseNode (1/2) fieldSlack t t') (hu : CloseNode (1/2) fieldSlack u u')
    (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    CloseNode 32 (192*10^(-24:ℤ)) (nodeValue k t u x y) (nodeValue k t' u' x y) := by
  have a := CloseNode.exactVal hx
  have b := CloseNode.exactVal hy
  have c := close_entry ht hu a b
  have d := close_entry hu ht b a
  cases k
  · exact ht.enlarge (by norm_num) (by norm_num [fieldSlack])
  · exact (ht.mul (a.mul (a.sub b))).enlarge (by norm_num) (by norm_num [fieldSlack])
  · simp only [nodeValue,sq]
    exact ((c.mul c).add (d.mul d)).enlarge (by norm_num) (by norm_num [fieldSlack])
  · exact (((close_entry ht hu c d).mul c).add ((close_entry hu ht d c).mul d)).enlarge
      (by norm_num) (by norm_num [fieldSlack])


def gridPoint (i : ℤ) : ℝ := (i:ℝ)/384

def gridFactor (i : ℤ) := decodeGrid (gridExp (2*i^2).natAbs)

def nodeApprox (k : TeacherIndex) (i j : ℤ) :=
  (2/gridPi * (gridFactor i * gridFactor j)) *
    nodeValue k (readTarget (i*(i-j))) (readTarget (j*(j-i))) (gridPoint i) (gridPoint j)

theorem grid_point_bound {i : ℤ} (hi : |i| ≤ 1536) : |gridPoint i| ≤ 4 := by
  have h : |(i:ℝ)| ≤ 1536 := by exact_mod_cast hi
  rw [gridPoint,abs_div,abs_of_pos (by norm_num : (0:ℝ)<384)]
  linarith

theorem node_field {i j : ℤ} (hi : |i| ≤ 1536) (hj : |j| ≤ 1536) :
    CloseNode (1/2) fieldSlack (readTarget (i*(i-j))) (teacherField (gridPoint i,gridPoint j)) := by
  have hm : (i*(i-j)).natAbs ≤ 2*1536^2 := by
    have hh : |i*(i-j)| ≤ 2*1536^2 := by
      rw [abs_mul]
      exact (mul_le_mul hi ((abs_sub _ _).trans (add_le_add hi hj))
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [abs_le] at hh
    omega
  have he := grid_target_error hm
  rw [show ((↑(i*(i-j):ℤ):ℝ)/384^2) = teacherLogit (gridPoint i,gridPoint j) by
    unfold teacherLogit gridPoint; push_cast; ring] at he
  have ht (x : ℝ) : |deviationAt x| ≤ 38/100 := by
    have hh := complexField_bound (a := x) (by norm_num)
    rw [complexField_real,Complex.norm_real,Real.norm_eq_abs] at hh
    exact hh
  unfold teacherField
  refine ⟨?_,deviation_bound _,he⟩
  have hb := ht (teacherLogit (gridPoint i,gridPoint j))
  rw [abs_le] at hb he ⊢
  norm_num at he
  constructor <;> linarith

theorem node_factor {i : ℤ} (hi : |i| ≤ 1536) :
    CloseNode 1 (10^(-24:ℤ)) (gridFactor i) (exp (-2*gridPoint i^2)) := by
  have hm : (2*i^2).natAbs ≤ 2*1536^2 := by
    have hh : |2*i^2| ≤ 2*1536^2 := by
      rw [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<2)]
      gcongr
    rw [abs_le] at hh
    omega
  have he := grid_exp_uniform hm
  have heq : -((2*i^2).natAbs:ℝ)/384^2 = -2*gridPoint i^2 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2*i^2)]
    unfold gridPoint
    push_cast
    ring
  rw [heq] at he
  have hp := grid_range (grid_exp_range (2*i^2).natAbs)
  refine ⟨?_,?_,he⟩
  · rw [gridFactor,abs_of_nonneg hp.1]; exact hp.2
  rw [abs_of_pos (exp_pos _),exp_le_one_iff]
  nlinarith [sq_nonneg (gridPoint i)]

theorem node_density {i j : ℤ} (hi : |i| ≤ 1536) (hj : |j| ≤ 1536) :
    CloseNode 1 (2*10^(-20:ℤ)) (2/gridPi*(gridFactor i*gridFactor j))
      (density2 (1/4) (gridPoint i,gridPoint j)) := by
  have hp : 3 < gridPi := by norm_num [gridPi]
  have ht : CloseNode 1 (10^(-20:ℤ)) (2/gridPi) (2/π) := by
    refine ⟨?_,?_,grid_pi_error⟩
    · rw [abs_of_pos (by positivity),div_le_iff₀ (by linarith : 0 < gridPi)]
      linarith
    · rw [abs_of_pos (by positivity),div_le_iff₀ pi_pos]
      linarith [pi_gt_three]
  have he := ht.mul ((node_factor hi).mul (node_factor hj))
  rw [← exp_add] at he
  have heq (x y : ℝ) : density2 (1/4) (x,y) = 2/π*exp (-2*x^2 + -2*y^2) := by
    unfold density2
    norm_num
    ring_nf
  rw [heq]
  exact he.enlarge (by norm_num) (by norm_num)

theorem node_accuracy (k : TeacherIndex) {i j : ℤ} (hi : |i| ≤ 1536) (hj : |j| ≤ 1536) :
    |nodeApprox k i j - k.integrand (gridPoint i) (gridPoint j)| ≤ 10^(-18:ℤ) := by
  have hn := node_bound k (node_field hi hj) (node_field hj hi)
    (grid_point_bound hi) (grid_point_bound hj)
  rw [nodeValue_exact] at hn
  exact ((node_density hi hj).mul hn).error.trans (by norm_num)

end
end GaussianComparison.Attention.Shortcut
