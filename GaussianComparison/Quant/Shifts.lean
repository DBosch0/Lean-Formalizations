import GaussianComparison.Quant.Refit

/-! Rational filters from prescribed positive shifts. -/
namespace GaussianComparison.Quant.Shifts
open Polynomial Finset Real
noncomputable section

def den (s : Finset ℝ) (x : ℝ) := ∏ a ∈ s, (x+a)

def phase (s : Finset ℝ) (x : ℝ) : ℂ :=
  ∏ a ∈ s, ((√x : ℂ) + Complex.I * √a)^2

private theorem factor (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    ((√x : ℂ) + Complex.I * √a)^2 =
    ((x-a : ℝ) : ℂ) + Complex.I * (√x : ℂ) * ((2*√a : ℝ) : ℂ) := by
  push_cast
  rw [add_sq,mul_pow,Complex.I_sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    sq_sqrt hx,sq_sqrt ha.le]
  ring

private theorem extension (s : Finset ℝ) (hs : ∀ a ∈ s, 0 < a) (l : ℝ) (hl : 0 < l) :
    ∃ P Q : ℝ[X], P.natDegree ≤ s.card ∧ Q.natDegree ≤ s.card ∧
    (∀ x : ℝ, 0 ≤ x → phase s x =
      Complex.ofReal (P.eval x) + Complex.I * (√x : ℂ) * Complex.ofReal (Q.eval x)) ∧
    (∀ x, (P.eval x)^2 + x*(Q.eval x)^2 = den s x ^ 2) ∧
    (0 < P.eval (-l) ∧ Q.eval (-l) ≤ 0 ∨ P.eval (-l) < 0 ∧ 0 ≤ Q.eval (-l)) ∧
    (s.Nonempty → Q.eval (-l) ≠ 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0, by simp, by simp, by simp [phase], by simp [den], by simp, by simp⟩
  | @insert a s ha ih =>
    have pos := hs a (mem_insert_self _ _)
    have sr := Real.sqrt_pos.mpr pos
    obtain ⟨P,Q,hp,hq,ph,eq,sg,_⟩ := ih (fun b hb => hs b (mem_insert_of_mem hb))
    let U := (X-C a)*P - X*(C (2*√a)*Q)
    let V := C (2*√a)*P + (X-C a)*Q
    have eu (x : ℝ) : U.eval x = (x-a)*P.eval x - x*(2*√a*Q.eval x) := by simp [U]
    have ev (x : ℝ) : V.eval x = 2*√a*P.eval x + (x-a)*Q.eval x := by simp [V]
    have signs : 0 < U.eval (-l) ∧ V.eval (-l) < 0 ∨
        U.eval (-l) < 0 ∧ 0 < V.eval (-l) := by
      rw [eu,ev]
      rcases sg with ⟨hp',hq'⟩ | ⟨hp',hq'⟩
      · right
        have h := mul_neg_of_neg_of_pos (show -l-a < 0 by linarith) hp'
        have h' := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hl.le)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*√a) hq')
        exact ⟨by linarith,add_pos_of_pos_of_nonneg (by positivity)
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) hq')⟩
      · left
        exact ⟨sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le)
          (by positivity)).trans_lt (mul_pos_of_neg_of_neg (by linarith) hp')),
          add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by positivity) hp')
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq')⟩
    have dx : (X-C a).natDegree ≤ 1 := by simp
    have dc := (natDegree_C_mul_le (2*√a) Q).trans hq
    have dd := (natDegree_C_mul_le (2*√a) P).trans hp
    refine ⟨U,V,?_,?_,?_,?_,by rcases signs with h|h; exact Or.inl ⟨h.1,h.2.le⟩; exact Or.inr ⟨h.1,h.2.le⟩, by intro; rcases signs with h|h; exact h.2.ne; exact h.2.ne'⟩
    · dsimp only [U]
      rw [card_insert_of_notMem ha,add_comm s.card 1]
      simpa only [max_self] using natDegree_sub_le_of_le (natDegree_mul_le_of_le dx hp)
        (natDegree_mul_le_of_le (le_of_eq (natDegree_X (R := ℝ))) dc)
    · dsimp only [V]
      rw [card_insert_of_notMem ha,add_comm s.card 1]
      simpa only [max_self] using natDegree_add_le_of_le (dd.trans (Nat.le_add_left s.card 1)) (natDegree_mul_le_of_le dx hq)
    · intro x hx
      rw [phase,prod_insert ha, factor x a hx pos, ← phase, ph x hx,eu,ev]
      push_cast
      have h : (√x : ℂ)^2 = x := by rw [← Complex.ofReal_pow,sq_sqrt hx]
      linear_combination (2:ℂ)*√a*Complex.ofReal (Q.eval x)*((√x : ℂ)^2*Complex.I_sq - h)
    · intro x
      rw [eu,ev,den,prod_insert ha,← den,mul_pow,← eq]
      linear_combination 4*x*((P.eval x)^2+x*(Q.eval x)^2) * Real.sq_sqrt pos.le


private theorem partial_fractions (s : Finset ℝ) (hs : ∀ a ∈ s, 0 < a)
    (q : ℝ[X]) (hd : q.degree < s.card) :
    ∃ w : ℝ → ℝ, ∀ x : ℝ, 0 ≤ x → q.eval x / den s x = ∑ a ∈ s, w a / (x+a) := by
  classical
  let w := fun a => q.eval (-a) * ∏ b ∈ s.erase a, (-a - -b)⁻¹
  refine ⟨w,fun x hx => ?_⟩
  have hinj : Set.InjOn (fun a : ℝ => -a) s := fun a _ b _ h => neg_injective h
  have h := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hinj hd)
  simp only [Lagrange.interpolate_apply,Lagrange.basis,Lagrange.basisDivisor,eval_finsetSum,
    eval_prod,eval_mul,eval_C,eval_sub,eval_X,sub_neg_eq_add] at h
  rw [h,sum_div]
  refine sum_congr rfl fun a ha => ?_
  unfold den w
  rw [← mul_prod_erase s (fun a => x+a) ha,prod_mul_distrib]
  have hp := prod_pos (s := s.erase a) (fun b hb => add_pos_of_nonneg_of_pos hx
    (hs b (mem_of_mem_erase hb)))
  simp only [sub_neg_eq_add]
  rw [← mul_assoc, mul_div_mul_right _ _ hp.ne']

def filterQ (s : Finset ℝ) (P : ℝ[X]) (l x : ℝ) :=
  (1-den s (-l)*P.eval x/(P.eval (-l)*den s x))/(x+l)

private theorem expand (s : Finset ℝ) (hs : ∀ a ∈ s, 0 < a)
    (P : ℝ[X]) (hp : P.natDegree ≤ s.card) (l : ℝ) (hl : 0 < l) (he : P.eval (-l) ≠ 0) :
    ∃ w : ℝ → ℝ, ∀ x : ℝ, 0 ≤ x → filterQ s P l x = ∑ a ∈ s, w a / (x+a) := by
  let B : ℝ[X] := ∏ a ∈ s, (X+C a)
  have be (x : ℝ) : B.eval x = den s x := by simp [B,den,eval_prod]
  let N := B - C (den s (-l)/P.eval (-l))*P
  have ne : N.eval (-l) = 0 := by simp [N, be, he]
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot N (-l) from ne)
  have hd : q.degree < s.card := by
    by_cases hz : q = 0
    · simp [hz]
    have db : B.natDegree ≤ s.card := by
      unfold B
      exact (natDegree_prod_le _ _).trans (by simp)
    have dn : N.natDegree ≤ s.card := by
      unfold N
      simpa using natDegree_sub_le_of_le db ((natDegree_C_mul_le (den s (-l)/P.eval (-l)) P).trans hp)
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hz, natDegree_X_sub_C] at dn
    exact (natDegree_lt_iff_degree_lt hz).mp (by omega)
  obtain ⟨w,hw⟩ := partial_fractions s hs q hd
  refine ⟨w,fun x hx => ?_⟩
  have h := congrArg (Polynomial.eval x) hq
  simp only [N, eval_sub,be,eval_mul,eval_C,eval_X,sub_neg_eq_add] at h
  have hd0 : 0 < den s x := prod_pos fun a ha => add_pos_of_nonneg_of_pos hx (hs a ha)
  rw [← hw x hx, filterQ]
  have hx' : 0 < x+l := by positivity
  field_simp
  field_simp at h
  linarith


def rate (s : Finset ℝ) (P : ℝ[X]) (l : ℝ) := |den s (-l)/P.eval (-l)|

theorem filter_exists (s : Finset ℝ) (hs : ∀ a ∈ s, 0 < a) (hne : s.Nonempty)
    (l : ℝ) (hl : 0 < l) :
    ∃ P : ℝ[X], (∀ x, 0 ≤ x → P.eval x = (phase s x).re) ∧ P.eval (-l) ≠ 0 ∧
      rate s P l < 1 ∧ (∃ w : ℝ → ℝ, ∀ x : ℝ, 0 ≤ x →
        filterQ s P l x = ∑ a ∈ s, w a / (x+a)) ∧
      ∀ x : ℝ, 0 ≤ x → |1-(x+l)*filterQ s P l x| ≤ rate s P l := by
  obtain ⟨P,Q,hp,_,ph,eq,_,hn⟩ := extension s hs l hl
  have h : |den s (-l)| < |P.eval (-l)| := by
    apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
    rw [sq_abs,sq_abs,← eq]
    nlinarith [mul_pos hl (sq_pos_of_ne_zero (hn hne))]
  have he := abs_pos.mp ((abs_nonneg _).trans_lt h)
  refine ⟨P,fun x hx => ?_,he,?_,expand s hs P hp l hl he,fun x hx => ?_⟩
  · rw [ph x hx]; simp
  · rw [rate,abs_div,div_lt_one (abs_pos.mpr he)]
    exact h
  · have hd : 0 < den s x := prod_pos fun a ha => add_pos_of_nonneg_of_pos hx (hs a ha)
    have hb : |P.eval x| ≤ den s x := by
      apply le_of_sq_le_sq _ hd.le
      rw [sq_abs, ← eq]
      exact le_add_of_nonneg_right (by positivity)
    rw [filterQ, mul_div_cancel₀ _ (by positivity : x+l ≠ 0), sub_sub_cancel,
      ← div_mul_div_comm,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by
      rw [abs_div,abs_of_pos hd,div_le_one hd]; exact hb)

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convert a relative error measured from the unknown solution to a
computable radius centred at a rescaled iterate. -/
theorem recenter (X Z : E) {η : ℝ} (hη : 0 ≤ η) (hu : η < 1) (h : ‖X-Z‖ ≤ η*‖X‖) :
    let Y := (1-η^2)⁻¹ • Z
    ‖X-Y‖ ≤ η*‖Y‖ := by
  intro Y
  have hd : 0 < 1-η^2 := by nlinarith
  have he : Z = (1-η^2) • Y := by unfold Y; rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [he,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hd.le] at h2
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real]
  apply le_of_mul_le_mul_left _ hd
  linarith

variable [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E}

/-- Functional calculus in an orthonormal eigenbasis. -/
def applyFilter (h : A.IsSymmetric) (q : ℝ → ℝ) (z : E) :=
  let U := h.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  let a := h.eigenvalues (n := Module.finrank ℝ E) rfl
  ∑ i, (q (a i) * ⟪U i,z⟫) • U i

theorem iteration (h : A.IsSymmetric) (ha : ∀ x, 0 ≤ ⟪A x,x⟫)
    (l ρ : ℝ) (q : ℝ → ℝ) (hr : 0 ≤ ρ) (hr1 : ρ < 1)
    (hq : ∀ x, 0 ≤ x → |1-(x+l)*q x| ≤ ρ)
    (F X : E) (rhs : A X + l • X = F) (Z : ℕ → E) (hz : Z 0 = 0)
    (step : ∀ k, Z (k+1) = Z k + applyFilter h q (F - (A (Z k)+l • Z k)))
    {k : ℕ} (hk : 0 < k) :
    let Y := (1-(ρ^k)^2)⁻¹ • Z k
    ‖X-Y‖ ≤ ρ^k * ‖Y‖ := by
  let n := Module.finrank ℝ E
  let U := h.eigenvectorBasis (n := n) rfl
  let a := h.eigenvalues (n := n) rfl
  have he (i : Fin n) : A (U i) = a i • U i := h.apply_eigenvectorBasis rfl i
  have pos (i : Fin n) : 0 ≤ a i := by
    have hi := ha (U i)
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,U.orthonormal.norm_eq_one i] at hi
    simpa using hi
  have coord (z : E) (i : Fin n) :
      ⟪U i,applyFilter h q z⟫ = q (a i) * ⟪U i,z⟫ := by
    change ⟪U i,∑ j, (q (a j)*⟪U j,z⟫) • U j⟫ = _
    simp [inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp U.orthonormal]
  have ha' (z : E) (i : Fin n) : ⟪U i,A z⟫ = a i * ⟪U i,z⟫ := by
    rw [← h (U i) z, he, real_inner_smul_left]
  have contr (j : ℕ) : ‖X-Z (j+1)‖ ≤ ρ * ‖X-Z j‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← U.sum_sq_inner_right, ← U.sum_sq_inner_right, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hj : ⟪U i,X-Z (j+1)⟫ = (1-(a i+l)*q (a i))*⟪U i,X-Z j⟫ := by
      rw [step,inner_sub_right,inner_add_right,coord,← rhs]
      simp only [inner_sub_right,inner_add_right,real_inner_smul_right,ha']
      ring
    rw [hj,mul_pow]
    have hq' := pow_le_pow_left₀ (abs_nonneg _) (hq _ (pos i)) 2
    rw [sq_abs] at hq'
    exact mul_le_mul_of_nonneg_right hq' (sq_nonneg _)
  have bound (j : ℕ) : ‖X-Z j‖ ≤ ρ^j*‖X‖ := by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (contr j).trans (mul_le_mul_of_nonneg_left ih hr)
  exact recenter X (Z k) (pow_nonneg hr _) (pow_lt_one₀ hr hr1 hk.ne') (bound k)

section Concrete
open Matrix Refit
open scoped Matrix.Norms.Frobenius MatrixOrder
variable {I : Type*} [Fintype I] [LinearOrder I]

local instance matrixInner : InnerProductSpace ℝ (Matrix I I ℝ) where
  inner X Y := (X*Yᵀ).trace
  norm_sq_eq_re_inner X := frob X
  conj_inner_symm X Y := by
    simp only [starRingEnd_apply,star_trivial]
    rw [← trace_transpose,transpose_mul,transpose_transpose]
  add_left X Y Z := by rw [Matrix.add_mul,trace_add]
  smul_left X Y c := by simp

def strict (I : Type*) [LinearOrder I] : Submodule ℝ (Matrix I I ℝ) :=
  LinearMap.ker (lower - LinearMap.id)

omit [Fintype I] in
private theorem fixed (X : strict I) : lower X.val = X.val :=
  sub_eq_zero.mp (show lower X.val - X.val = 0 from X.property)

def operator (S : Matrix I I ℝ) : strict I →ₗ[ℝ] strict I where
  toFun X := ⟨lower (S*X.val), by
    change lower (lower (S*X.val)) - lower (S*X.val) = 0
    rw [sub_eq_zero]
    ext i j; simp [lower]; grind⟩
  map_add' X Y := by apply Subtype.ext; simp [Matrix.mul_add]
  map_smul' c X := by apply Subtype.ext; simp

theorem operator_symm (S : Matrix I I ℝ) (hS : 0 ≤ S) : (operator S).IsSymmetric := by
  intro X Y
  change (lower (S*X.val) * Y.valᵀ).trace = (X.val * (lower (S*Y.val))ᵀ).trace
  have h : Sᵀ = S := by simpa using hS.posSemidef.isHermitian.eq
  rw [← project _ _ (fixed Y), ← trace_transpose (X.val * _),
    transpose_mul,transpose_transpose, ← project _ _ (fixed X)]
  rw [← trace_transpose,transpose_mul,transpose_transpose,transpose_mul,h,
    ← Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

theorem operator_psd (S : Matrix I I ℝ) (hS : 0 ≤ S) (X : strict I) :
    0 ≤ ⟪operator S X,X⟫ := by
  change 0 ≤ (lower (S*X.val)*X.valᵀ).trace
  rw [← project _ _ (fixed X),Matrix.mul_assoc]
  exact trace_nonneg hS (by simpa using (posSemidef_self_mul_conjTranspose X.val).nonneg)

/-- The relative bound expressed directly in the Frobenius norm on the
strictly lower triangular matrices in the change-of-contrast equation. -/
theorem direct_shift (S : Matrix I I ℝ) (hS : 0 ≤ S)
    (s : Finset ℝ) (hs : ∀ a ∈ s, 0 < a) (hne : s.Nonempty)
    (l : ℝ) (hl : 0 < l) (F X : strict I) (rhs : operator S X + l • X = F) :
    ∃ P : ℝ[X], (∀ x, 0 ≤ x → P.eval x = (phase s x).re) ∧ P.eval (-l) ≠ 0 ∧
      rate s P l < 1 ∧ (∃ w : ℝ → ℝ, ∀ x : ℝ, 0 ≤ x →
        filterQ s P l x = ∑ a ∈ s, w a / (x+a)) ∧
      ∀ Z : ℕ → strict I, Z 0 = 0 →
        (∀ k, Z (k+1) = Z k + applyFilter (operator_symm S hS) (filterQ s P l)
          (F - (operator S (Z k)+l • Z k))) →
        ∀ k : ℕ, 0 < k →
          let η := rate s P l ^ k
          let Y := (1-η^2)⁻¹ • (Z k).val
          ‖X.val-Y‖ ≤ η*‖Y‖ := by
  obtain ⟨P,hp,hz,hr,hw,hq⟩ := filter_exists s hs hne l hl
  refine ⟨P,hp,hz,hr,hw,fun Z h0 step k hk => ?_⟩
  exact iteration (operator_symm S hS) (operator_psd S hS) l (rate s P l)
    (filterQ s P l) (abs_nonneg _) hr hq F X rhs Z h0 step hk

end Concrete
end
end GaussianComparison.Quant.Shifts
