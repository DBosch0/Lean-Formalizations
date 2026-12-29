import GaussianComparison.Attention.ShortcutProjectedExit

/-! Paper VII, Theorem 6.4. Spectral cutoff and the Rayleigh test. -/
namespace GaussianComparison.Attention.Shortcut
open Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : E →ₗ[ℝ] E}

def spectralMap (h : M.IsSymmetric) (f : ℝ → ℝ) : E →ₗ[ℝ] E :=
  let b := h.eigenvectorBasis rfl
  let l := h.eigenvalues rfl
  { toFun := fun x => b.repr.symm (WithLp.toLp 2 fun i => f (l i) * b.repr x i)
    map_add' := by
      intro x y
      rw [← map_add]
      congr 1
      apply PiLp.ext
      intro i
      simp [mul_add]
    map_smul' := by
      intro a x
      simp only [RingHom.id_apply, ← map_smul]
      congr 1
      apply PiLp.ext
      intro i
      simp [mul_left_comm] }

theorem spectral_coord (h : M.IsSymmetric) (f : ℝ → ℝ) (x : E) (i : Fin (finrank ℝ E)) :
    (h.eigenvectorBasis rfl).repr (spectralMap h f x) i =
      f (h.eigenvalues rfl i) * (h.eigenvectorBasis rfl).repr x i := by
  simp [spectralMap]

private theorem self_coord (h : M.IsSymmetric) (x : E) (i : Fin (finrank ℝ E)) :
    (h.eigenvectorBasis rfl).repr (M x) i =
      h.eigenvalues rfl i * (h.eigenvectorBasis rfl).repr x i := by
  simpa using h.eigenvectorBasis_apply_self_apply rfl x i

private theorem coords_inner (h : M.IsSymmetric) (x y : E) :
    ⟪x,y⟫_ℝ = ∑ i, (h.eigenvectorBasis rfl).repr x i * (h.eigenvectorBasis rfl).repr y i := by
  rw [← (h.eigenvectorBasis rfl).sum_inner_mul_inner x y]
  exact Finset.sum_congr rfl fun i _ => by
    rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,real_inner_comm x]

private theorem coords_sq (h : M.IsSymmetric) (x : E) :
    ‖x‖^2 = ∑ i, ((h.eigenvectorBasis rfl).repr x i)^2 := by
  rw [← real_inner_self_eq_norm_sq,coords_inner h]
  simp only [pow_two]

theorem spectral_eigen (h : M.IsSymmetric) (f : ℝ → ℝ) {x : E} {a : ℝ} (hx : M x = a • x) :
    spectralMap h f x = f a • x := by
  apply (h.eigenvectorBasis rfl).repr.injective
  apply PiLp.ext
  intro i
  have hi := self_coord h x i
  rw [hx, map_smul,PiLp.smul_apply,smul_eq_mul] at hi
  rw [spectral_coord,map_smul,PiLp.smul_apply,smul_eq_mul]
  by_cases hz : (h.eigenvectorBasis rfl).repr x i = 0
  · simp [hz]
  · rw [mul_right_cancel₀ hz hi]


theorem spectral_intertwine {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {N : F →ₗ[ℝ] F} (h : M.IsSymmetric) (g : N.IsSymmetric)
    (f : ℝ → ℝ) (U : E →ₗ[ℝ] F) (hu : ∀ x, N (U x) = U (M x)) (x : E) :
    spectralMap g f (U x) = U (spectralMap h f x) := by
  rw [← (h.eigenvectorBasis rfl).sum_repr x]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  have hi : M (h.eigenvectorBasis rfl i) = h.eigenvalues rfl i • h.eigenvectorBasis rfl i := by
    simp
  rw [spectral_eigen h f hi,spectral_eigen g f (a := h.eigenvalues rfl i)
    (by rw [hu,hi,map_smul]),map_smul]

def highPart (h : M.IsSymmetric) (s : ℝ) :=
  spectralMap h (fun a => if s ≤ a then 1 else 0)

theorem high_commute (h : M.IsSymmetric) (s : ℝ) (x : E) :
    highPart h s (M x) = M (highPart h s x) :=
  spectral_intertwine h h _ M (fun _ => rfl) x

theorem high_norm (h : M.IsSymmetric) (s : ℝ) (x : E) : ‖highPart h s x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [coords_sq h,coords_sq h x]
  apply Finset.sum_le_sum
  intro i _
  rw [highPart,spectral_coord]
  split <;> simp [sq_nonneg]

theorem high_pair (h : M.IsSymmetric) (s : ℝ) (x y : E) :
    ⟪highPart h s x,highPart h s y⟫_ℝ = ⟪x,highPart h s y⟫_ℝ := by
  rw [coords_inner h,coords_inner h x]
  apply Finset.sum_congr rfl
  intro i _
  simp only [highPart,spectral_coord]
  split <;> simp

theorem high_expansion (h : M.IsSymmetric) {s : ℝ} (hs : 0 ≤ s) (x : E) :
    s*‖highPart h s x‖ ≤ ‖highPart h s (M x)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,coords_sq h,coords_sq h (highPart h s (M x)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [highPart,spectral_coord,self_coord]
  split
  · simp only [one_mul,mul_pow]
    gcongr
  · simp

theorem high_rayleigh (h : M.IsSymmetric) (s : ℝ) {K : ℝ}
    (hk : ∀ x, ‖M x‖ ≤ K*‖x‖) (x : E) :
    ⟪x,M x⟫_ℝ ≤ s*‖x‖^2 + (K-s)*‖highPart h s x‖^2 := by
  rw [coords_inner h,coords_sq h,coords_sq h (highPart h s x),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [highPart,spectral_coord,self_coord]
  have hi := hk (h.eigenvectorBasis rfl i)
  simp only [h.apply_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,norm_smul,
    OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs] at hi
  generalize (h.eigenvectorBasis rfl).repr x i = t
  split
  · nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp hi).2 (sq_nonneg t)]
  · rename_i hl
    nlinarith [mul_le_mul_of_nonneg_right (not_le.mp hl).le (sq_nonneg t)]


theorem high_idempotent (h : M.IsSymmetric) (s : ℝ) (x : E) :
    highPart h s (highPart h s x) = highPart h s x := by
  apply (h.eigenvectorBasis rfl).repr.injective
  apply PiLp.ext
  intro i
  simp only [highPart,spectral_coord]
  split <;> simp

theorem high_transfer (h : M.IsSymmetric) (s : ℝ) {K : ℝ}
    (hk : ∀ x, ‖M x‖ ≤ K*‖x‖) (y v : E) (a b : ℝ) :
    ‖highPart h s y‖ ≤ ‖y - (a • v + b • M v)‖ + (|a|+|b| *K)*‖highPart h s v‖ := by
  have he := high_norm h s (y - (a • v + b • M v))
  rw [map_sub] at he
  have hi := (norm_sub_norm_le (highPart h s y) (highPart h s (a • v + b • M v))).trans he
  rw [map_add,map_smul,map_smul,high_commute] at hi
  have ht := norm_add_le (a • highPart h s v) (b • M (highPart h s v))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at ht
  nlinarith only [hi,ht,mul_le_mul_of_nonneg_left (hk (highPart h s v)) (abs_nonneg b)]

theorem rayleigh_observation (h : M.IsSymmetric) {s K : ℝ} (hK : s < K)
    (hk : ∀ x, ‖M x‖ ≤ K*‖x‖) {y v : E} {a b D H ε : ℝ} (hH : 0 < H)
    (hy : s*‖y‖^2 + (K-s)*D^2 ≤ ⟪y,M y⟫_ℝ)
    (he : ‖y - (a • v + b • M v)‖ ≤ ε) (hb : |a|+|b| *K ≤ H) :
    (D-ε)/H ≤ ‖highPart h s v‖ := by
  have hs := hy.trans (high_rayleigh h s hk y)
  have hd : D ≤ ‖highPart h s y‖ :=
    le_of_sq_le_sq ((mul_le_mul_iff_right₀ (sub_pos.mpr hK)).mp (by linarith)) (norm_nonneg _)
  rw [div_le_iff₀ hH]
  linarith [high_transfer h s hk y v a b,
    mul_le_mul_of_nonneg_right hb (norm_nonneg (highPart h s v))]

theorem initial_observation (h : M.IsSymmetric) {s c α ε : ℝ} {v u : E}
    (hv : ‖v‖ = 1) (hc : 0 ≤ c) (ha : 0 ≤ α) (he : 0 ≤ ε)
    (hm : α ≤ ‖highPart h s v‖)
    (hu : -c*α^2/2 ≤ ⟪u,highPart h s v⟫_ℝ) :
    (c*α^2/2)*ε ≤ ‖highPart h s (ε • (c • v + u))‖ := by
  let P := highPart h s
  have hl : ‖P v‖ ≤ 1 := (high_norm h s v).trans hv.le
  have ht := (real_inner_le_norm (P (c • v + u)) (P v)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hl)
  have hz : ⟪v,P v⟫_ℝ = ‖P v‖^2 := by rw [← high_pair h s,real_inner_self_eq_norm_sq]
  rw [high_pair h s,inner_add_left,real_inner_smul_left,hz] at ht
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg he,mul_comm _ ε]
  apply mul_le_mul_of_nonneg_left _ he
  change c*α^2/2 ≤ ‖P (c • v + u)‖
  change -c*α^2/2 ≤ ⟪u,P v⟫_ℝ at hu
  change α ≤ ‖P v‖ at hm
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hm 2) hc]

end
end GaussianComparison.Attention.Shortcut
