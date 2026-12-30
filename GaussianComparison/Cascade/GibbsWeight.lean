import GaussianComparison.Cascade.MatrixExhaust
import GaussianComparison.Cascade.SoftmaxCurvature

/-! The covariance matrix of a probability vector has constants in its
kernel. Add the square of a fixed coordinate, then work with fields
vanishing at that coordinate. This gives a positive definite weight. -/

open Matrix Finset
noncomputable section
namespace GaussianComparison.Cascade.FixedLaw.Gibbs
variable {I J : Type} [Fintype I] [DecidableEq I]
local notation "V" => I → ℝ
local notation "M" => Matrix I I ℝ

def pin (o : I) (u : V) : V := fun i => u i - u o

def W (o : I) (p : V) : M := Matrix.of fun i k =>
  (if i = k then p i else 0) - p i * p k + (if i = o ∧ k = o then 1 else 0)

def W1 (p b : V) : M := Matrix.of fun i k =>
  (if i = k then b i else 0) - (b i * p k + p i * b k)

def W2 (p b c d : V) : M := Matrix.of fun i k =>
  (if i = k then d i else 0) - (d i * p k + b i * c k + (c i * b k + p i * d k))

def C (o : I) (p a : V) (r : ℝ) (v : V) : V := pin o (conn p a v) + r • v

def D (p a b u : V) : V := fun i =>
  -(cov p b a * ctr p u i + cov p b u * ctr p a i)

theorem action (o : I) (p u : V) (i : I) :
    (W o p *ᵥ u) i = B p u i + if i = o then u o else 0 := by
  simp only [W,mulVec,dotProduct,of_apply,add_mul,sub_mul,ite_mul,zero_mul,one_mul,
    sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum,B,ctr,mean]
  by_cases he : i = o
  · subst i; simp [mul_sub]
  · simp [he,mul_sub]

theorem form (o : I) (p u v : V) :
    v ⬝ᵥ W o p *ᵥ u = cov p u v + u o * v o := by
  unfold cov dotProduct
  simp_rw [action,mul_add,mul_ite,mul_zero,sum_add_distrib]
  rw [sum_ite_eq' univ o]
  simp [mul_comm]

omit [DecidableEq I] in
private lemma cp {p : V} (hp : ∑ i, p i = 1) (o : I) (u : V) (i : I) :
    ctr p (pin o u) i = ctr p u i := by
  simp only [ctr,pin,mean,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]
  ring

omit [DecidableEq I] in
theorem pin_cov {p : V} (hp : ∑ i, p i = 1) (o : I) (u v : V) :
    cov p (pin o u) (pin o v) = cov p u v := by
  simp only [cov_center hp,cp hp]

theorem positive (o : I) {p : V} (hp : ∑ i, p i = 1) (h : ∀ i, 0 < p i) :
    (W o p).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · ext i j
    simp [W,eq_comm,and_comm,mul_comm]
    split_ifs with he
    · rw [he]
    · rfl
  · intro v hv
    simp only [star_trivial,form,cov_center hp]
    let f (i : I) := p i * ctr p v i * ctr p v i
    have hf (i : I) : 0 ≤ f i := by
      unfold f; rw [mul_assoc]; exact mul_nonneg (h i).le (mul_self_nonneg _)
    by_contra! he
    have hs : 0 ≤ ∑ i, f i := sum_nonneg fun i _ => hf i
    change (∑ i, f i) + v o * v o ≤ 0 at he
    have hz : v o = 0 := by nlinarith
    have hall (i : I) : v i = mean p v := by
      have hi := single_le_sum (f := f) (fun k _ => hf k) (mem_univ i)
      have h0 : f i = 0 := le_antisymm (by nlinarith) (hf i)
      unfold f at h0
      rw [mul_assoc] at h0
      exact sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (h i).ne'))
    exact hv (funext fun i => (hall i).trans ((hall o).symm.trans hz))

omit [Fintype I] in
private lemma w1_deriv {p : ℝ → (V)} {t : ℝ} {b : V}
    (hd : ∀ i, HasDerivAt (fun s => p s i) (b i) t) (o i k : I) :
    HasDerivAt (fun s => W o (p s) i k) (W1 (p t) b i k) t := by
  simp only [W,W1,of_apply]
  split_ifs with he
  all_goals first
    | exact ((hd i).sub ((hd i).mul (hd k))).add_const _
    | exact ((hasDerivAt_const t (0:ℝ)).sub ((hd i).mul (hd k))).add_const _

omit [Fintype I] in
private lemma w2_deriv {p b : ℝ → (V)} {t : ℝ} {c d : V}
    (hp : ∀ i, HasDerivAt (fun s => p s i) (c i) t)
    (hb : ∀ i, HasDerivAt (fun s => b s i) (d i) t) (i k : I) :
    HasDerivAt (fun s => W1 (p s) (b s) i k) (W2 (p t) (b t) c d i k) t := by
  simp only [W1,W2,of_apply]
  split_ifs
  · exact (hb i).sub (((hb i).mul (hp k)).add ((hp i).mul (hb k)))
  · exact (hasDerivAt_const t (0:ℝ)).sub (((hb i).mul (hp k)).add ((hp i).mul (hb k)))

theorem connection (o : I) {p : V} (hp : ∑ i, p i = 1) (a v : V) :
    W1 p (B p a) *ᵥ v = W o p *ᵥ pin o (conn p a v) := by
  have hmean : mean p (conn p a v) = cov p a v := by
    rw [cov_center hp]; simp [mean,conn,mul_assoc]
  funext i
  rw [action]
  have hz : (if i = o then pin o (conn p a v) o else 0) = 0 := by simp [pin]
  rw [hz,add_zero,B,cp hp,ctr,hmean]
  simp only [W1,mulVec,dotProduct,of_apply,sub_mul,ite_mul,zero_mul,add_mul,sum_sub_distrib,
    sum_add_distrib,mul_assoc,← mul_sum,sum_ite_eq,mem_univ,ite_true]
  simp only [B,conn,ctr,mean,cov,mul_assoc]
  ring

def G (o : I) (p : V) (r : ℝ) := r • W o p
def H (o : I) (p a : V) (r s : ℝ) :=
  (r*s) • W o p + r • W1 p (B p a)
def K (o : I) (p a b : V) (r s t h : ℝ) :=
  (r*t*s + r*(-h)) • W o p + (r*s) • W1 p (B p b) +
    ((r*t) • W1 p (B p a) + r • W2 p (B p a) (B p b) (B p (conn p b a)))

theorem H_action (o : I) {p : V} (hp : ∑ i, p i = 1) (a v : V) (r s : ℝ) :
    H o p a r s *ᵥ v = G o p r *ᵥ C o p a s v := by
  simp only [G,H,C,add_mulVec,smul_mulVec,mulVec_add,mulVec_smul,smul_smul,connection o hp]
  rw [add_comm,mul_comm r s]

theorem H_sym (o : I) (p a : V) (r s : ℝ) : (H o p a r s).IsHermitian := by
  ext i j
  simp only [H,W,W1,conjTranspose_apply,star_trivial,Matrix.add_apply,Matrix.smul_apply,of_apply,smul_eq_mul]
  simp only [show j = o ∧ i = o ↔ i = o ∧ j = o from and_comm,show j = i ↔ i = j from eq_comm]
  split_ifs with he
  all_goals try subst j
  all_goals ring

theorem K_sym (o : I) (p a b : V) (r s t h : ℝ) (u v : V) :
    u ⬝ᵥ K o p a b r s t h *ᵥ v = v ⬝ᵥ K o p b a r t s h *ᵥ u := by
  have he : (K o p a b r s t h)ᵀ = K o p b a r t s h := by
    have ec : conn p a b = conn p b a := funext fun i => mul_comm _ _
    ext i j
    simp only [K,W,W1,W2,transpose_apply,Matrix.add_apply,Matrix.smul_apply,of_apply,smul_eq_mul,ec]
    simp only [show j = o ∧ i = o ↔ i = o ∧ j = o from and_comm,show j = i ↔ i = j from eq_comm]
    split_ifs with he
    all_goals try subst j
    all_goals ring
  rw [dotProduct_mulVec,← he, mulVec_transpose,dotProduct_comm]

section
variable {p : ℝ → I → ℝ} {r s : ℝ → ℝ} {z t h : ℝ} {b : I → ℝ}

theorem G_deriv (o : I) (dp : ∀ i, HasDerivAt (fun y => p y i) (B (p z) b i) z)
    (dr : HasDerivAt r (r z * t) z) (i k : I) :
    HasDerivAt (fun y => G o (p y) (r y) i k) (H o (p z) b (r z) t i k) z :=
  by simp only [G,H,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; exact dr.mul (w1_deriv dp o i k)

theorem H_deriv (o : I) (a : V) (hp : ∑ i, p z i = 1)
    (dp : ∀ i, HasDerivAt (fun y => p y i) (B (p z) b i) z)
    (dr : HasDerivAt r (r z * t) z) (ds : HasDerivAt s (-h) z) (i k : I) :
    HasDerivAt (fun y => H o (p y) a (r y) (s y) i k)
      (K o (p z) a b (r z) (s z) t h i k) z :=
  by
  simp only [H,K,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((dr.mul ds).mul (w1_deriv dp o i k)).add
    (dr.mul (w2_deriv (b := fun y => B (p y) a) dp (B_deriv hp dp a) i k))

theorem K_action (o : I) (a v : V) (hp : ∀ y, ∑ i, p y i = 1)
    (dp : ∀ i, HasDerivAt (fun y => p y i) (B (p z) b i) z)
    (dr : HasDerivAt r (r z * t) z) (ds : HasDerivAt s (-h) z) :
    K o (p z) a b (r z) (s z) t h *ᵥ v =
      H o (p z) b (r z) t *ᵥ C o (p z) a (s z) v +
      G o (p z) (r z) *ᵥ (pin o (D (p z) a b v) + (-h) • v) := by
  have dc : HasDerivAt (fun y => C o (p y) a (s y) v)
      (pin o (D (p z) a b v) + (-h) • v) z :=
    hasDerivAt_pi.mpr fun i => ((conn_deriv dp a v i).sub (conn_deriv dp a v o)).add
      (ds.mul_const _)
  have h1 := Interval.mv (G := fun y => H o (p y) a (r y) (s y))
    (H_deriv o a (hp z) dp dr ds) (hasDerivAt_const z v)
  have h2 := Interval.mv (G := fun y => G o (p y) (r y)) (G_deriv o dp dr) dc
  simp only [mulVec_zero,add_zero,fun y => H_action o (hp y) a v] at h1
  exact h1.unique h2
end


theorem curvature [Fintype J] [DecidableEq J] (o : I) {p : V}
    (hp : ∑ i, p i = 1) (h0 : ∀ i, 0 ≤ p i) {r : ℝ} (hr : 0 < r)
    (a : J → (V)) (t : J → ℝ) (h : J → J → ℝ) (s : Finset J)
    (hh : ∀ v : J → ℝ, ∑ j ∈ s, v j ^ 2 ≤ ∑ j, ∑ k, h j k * (v k * v j))
    (u : J → (V)) (w : V)
    (hw : G o p r *ᵥ w = ∑ j, H o p (a j) r (t j) *ᵥ u j)
    (hk : ∀ k j, K o p (a j) (a k) r (t j) (t k) (h j k) *ᵥ u j =
      H o p (a k) r (t k) *ᵥ C o p (a j) (t j) (u j) +
      G o p r *ᵥ (pin o (D p (a j) (a k) (u j)) + (-h j k) • u j)) :
    (∑ j ∈ s, u j ⬝ᵥ G o p r *ᵥ u j) +
    (∑ k, ∑ j, u k ⬝ᵥ K o p (a j) (a k) r (t j) (t k) (h j k) *ᵥ u j) ≤
    w ⬝ᵥ G o p r *ᵥ w := by
  let v (j : J) := C o p (a j) (t j) (u j)
  let d (j k : J) := D p (a j) (a k) (u j)
  have he : (∑ k, ∑ j, u k ⬝ᵥ H o p (a k) r (t k) *ᵥ v j) =
      w ⬝ᵥ G o p r *ᵥ w := by
    simp_rw [fun k j => Box.symm _ (H_sym o p (a k) r (t k)) (u k) (v j)]
    rw [sum_comm]
    simp_rw [← dotProduct_sum,← hw]
    have hg : (G o p r).IsHermitian := by
      ext i j
      simp [G,W,mul_comm,and_comm,eq_comm]
      split_ifs with h1
      · left; rw [h1]
      · exact Or.inl rfl
    simp_rw [fun j => Box.symm _ hg (v j) w, ← dotProduct_sum]
    congr 1
    exact (show (∑ j, G o p r *ᵥ v j) = G o p r *ᵥ w by
      rw [hw]; exact sum_congr rfl fun j _ => (H_action o hp _ _ _ _).symm)
  have ef (k j : J) :
      u k ⬝ᵥ G o p r *ᵥ (pin o (d j k) + (-h j k) • u j) =
      r * (cov p (u k) (d j k) - h j k * (u k ⬝ᵥ W o p *ᵥ u j)) := by
    rw [G, smul_mulVec,mulVec_add,mulVec_smul,dotProduct_smul,dotProduct_add,dotProduct_smul,
      smul_eq_mul,smul_eq_mul, form o p (pin o (d j k)),show pin o (d j k) o = 0 by simp [pin]]
    have e : cov p (pin o (d j k)) (u k) = cov p (u k) (d j k) := by
      simp only [cov_center hp,cp hp]
      exact sum_congr rfl fun i _ => by ring
    rw [e]; ring
  have h1 := curvature_bound hp h0 a u s h hh d (fun _ _ _ => rfl)
  have h2 := hh fun j => u j o
  have h3 : (∑ j ∈ s, u j ⬝ᵥ W o p *ᵥ u j) ≤
      ∑ j, ∑ k, (h j k * (u k ⬝ᵥ W o p *ᵥ u j) - cov p (u k) (d j k)) := by
    have ec (j k : J) : cov p (u j) (u k) + u j o * u k o =
        cov p (u k) (u j) + u k o * u j o := by
      rw [mul_comm, cov_center hp,cov_center hp]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    simp only [form]
    conv_rhs => enter [2,j,2,k]; rw [ec j k]
    simp only [sum_add_distrib,mul_add,sum_sub_distrib,sq] at h1 h2 ⊢
    linarith
  change (∑ j ∈ s, u j ⬝ᵥ G o p r *ᵥ u j) + _ ≤ _
  simp only [hk,dotProduct_add,sum_add_distrib]
  rw [he]
  have ec (j : J) : u j ⬝ᵥ G o p r *ᵥ u j = r * (u j ⬝ᵥ W o p *ᵥ u j) := by
    rw [G,smul_mulVec,dotProduct_smul,smul_eq_mul]
  unfold d at ef h3
  simp only [ec,ef,← mul_sum]
  rw [sum_comm (f := fun k j => cov p (u k) (D p (a j) (a k) (u j)) - h j k * (u k ⬝ᵥ W o p *ᵥ u j))]
  simp only [sum_sub_distrib] at h3 ⊢
  linarith only [mul_le_mul_of_nonneg_left h3 hr.le]

end GaussianComparison.Cascade.FixedLaw.Gibbs
