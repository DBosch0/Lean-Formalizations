import GaussianComparison.Attention.ShortcutSpectral

/-! Paper VII, Proposition 8.2. Deterministic compression and overlap estimates. -/
namespace GaussianComparison.Attention.Shortcut
open Real Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E →ₗ[ℝ] E} {v x : E} {a b c L : ℝ}

structure Compression (M : E →ₗ[ℝ] E) (v : E) (a b c : ℝ) : Prop where
  symm : M.IsSymmetric
  unit : ‖v‖ = 1
  diag : ⟪M v,v⟫_ℝ ≤ a
  cross : ∀ y, ⟪v,y⟫_ℝ = 0 → ⟪M v,y⟫_ℝ ^ 2 ≤ b * ‖y‖^2
  bulk : ∀ y, ⟪v,y⟫_ℝ = 0 → ⟪M y,y⟫_ℝ ≤ c * ‖y‖^2

theorem split_axis (hv : ‖v‖ = 1) (x : E) :
    ∃ y, ⟪v,y⟫_ℝ = 0 ∧ x = ⟪v,x⟫_ℝ • v + y ∧ ‖x‖^2 = ⟪v,x⟫_ℝ^2 + ‖y‖^2 := by
  refine ⟨x - ⟪v,x⟫_ℝ • v,by simp [inner_sub_right,real_inner_smul_right,hv],
    by abel,?_⟩
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x v,norm_smul,hv,
    Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem Compression.upper (h : Compression M v a b c)
    (ha : a < L) (hb : b ≤ (L-a)*(L-c)) (x : E) :
    ⟪M x,x⟫_ℝ ≤ L*‖x‖^2 := by
  obtain ⟨y,hy,he,hn⟩ := split_axis h.unit x
  let t := ⟪v,x⟫_ℝ
  have ht : ⟪M x,x⟫_ℝ = t^2*⟪M v,v⟫_ℝ + 2*t*⟪M v,y⟫_ℝ + ⟪M y,y⟫_ℝ := by
    change x = t • v + y at he
    rw [he,map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      h.symm y v,real_inner_comm y (M v)]
    ring
  have hi := (h.cross y hy).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have hw : 2*t*⟪M v,y⟫_ℝ ≤ (L-a)*t^2+(L-c)*‖y‖^2 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
    linarith only [hi,sq_nonneg ((L-a)*t-⟪M v,y⟫_ℝ)]
  rw [ht,hn]
  change _ ≤ L*(t^2+_)
  linarith only [hw,h.bulk y hy,mul_le_mul_of_nonneg_left h.diag (sq_nonneg t)]


theorem Compression.overlap (h : Compression M v a b c) (hx : ‖x‖ = 1)
    (he : M x = L • x) (hpos : 0 ≤ b) {g : ℝ} (hg : 0 < g) (hl : c+g ≤ L) :
    g^2 ≤ (b+g^2)*⟪v,x⟫_ℝ^2 := by
  obtain ⟨y,hy,hx',hn⟩ := split_axis h.unit x
  rw [hx,one_pow] at hn
  have hi := congrArg (fun z => ⟪z,y⟫_ℝ) he
  let t := ⟪v,x⟫_ℝ
  change x = t • v + y at hx'
  rw [hx',map_add,map_smul,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_add_left,real_inner_smul_left,hy,real_inner_self_eq_norm_sq] at hi
  have ht : g*‖y‖^2 ≤ t*⟪M v,y⟫_ℝ := by
    linarith [h.bulk y hy,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖y‖)]
  have hu := (pow_le_pow_left₀ (by positivity) ht 2)
  rw [mul_pow,mul_pow] at hu
  have hs := mul_le_mul_of_nonneg_left (h.cross y hy) (sq_nonneg t)
  have hb : g^2*‖y‖^2 ≤ t^2*b := by
    by_cases hz : ‖y‖ = 0
    · rw [hz]; simp; positivity
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
    linarith only [hu,hs]
  change _ ≤ (b+g^2)*t^2
  change 1 = t^2+_ at hn
  linarith only [hb,congrArg (fun z => z*g^2) hn]

theorem Compression.interlace (h : Compression M v a b c) (hx : ‖x‖ = 1)
    (he : M x = L • x) (hl : c < L) (y : E) (hy : ⟪x,y⟫_ℝ = 0) :
    ⟪M y,y⟫_ℝ ≤ c*‖y‖^2 := by
  have hv : ⟪v,x⟫_ℝ ≠ 0 := by
    intro hz
    have hi := h.bulk x hz
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hx] at hi
    linarith
  let t := ⟪v,y⟫_ℝ/⟪v,x⟫_ℝ
  have ht : ⟪v,y-t • x⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,show t*⟪v,x⟫_ℝ = ⟪v,y⟫_ℝ from div_mul_cancel₀ _ hv,sub_self]
  have ha := h.bulk _ ht
  rw [map_sub,map_smul,he,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    h.symm y x,he,real_inner_smul_right,real_inner_comm x y,hy,
    real_inner_smul_left,real_inner_smul_left,hy,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_sub_sq_real,real_inner_smul_right,real_inner_comm x y,hy,norm_smul,
    Real.norm_eq_abs,hx,mul_one,sq_abs] at ha
  linarith only [ha,mul_le_mul_of_nonneg_right hl.le (sq_nonneg t)]


theorem Compression.lower (h : Compression M v a b c)
    (hd : 1.1519 ≤ ⟪M v,v⟫_ℝ) (hb : b ≤ 0.00115)
    (hl : ∀ y, ⟪v,y⟫_ℝ = 0 → 0.4*‖y‖^2 ≤ ⟪M y,y⟫_ℝ) (x : E) :
    0.398*‖x‖^2 ≤ ⟪M x,x⟫_ℝ := by
  have hn : Compression (-M) v (-1.1519) 0.00115 (-0.4) := by
    refine ⟨?_,h.unit,?_,?_,?_⟩
    · intro y z
      simp [h.symm y z]
    · simpa using neg_le_neg hd
    · intro y hy
      simpa using (h.cross y hy).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    · intro y hy
      simpa using neg_le_neg (hl y hy)
  have hi := hn.upper (L := -0.398) (by norm_num) (by norm_num) x
  simpa using hi

theorem spectral_witness [FiniteDimensional ℝ E] (h : M.IsSymmetric)
    (ht : L*‖x‖^2 < ⟪M x,x⟫_ℝ) :
    ∃ i, L < h.eigenvalues rfl i := by
  by_contra! hn
  let e := h.eigenvectorBasis rfl
  have he (i : Fin (finrank ℝ E)) :
      ⟪M x,e i⟫_ℝ *⟪e i,x⟫_ℝ ≤ L*(⟪x,e i⟫_ℝ *⟪e i,x⟫_ℝ) := by
    rw [h x (e i),show M (e i) = h.eigenvalues rfl i • e i from h.apply_eigenvectorBasis rfl i,
      real_inner_smul_right,real_inner_comm x]
    nlinarith only [mul_le_mul_of_nonneg_right (hn i) (sq_nonneg ⟪x,e i⟫_ℝ)]
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  rw [← Finset.mul_sum,e.sum_inner_mul_inner,e.sum_inner_mul_inner,real_inner_self_eq_norm_sq] at hi
  exact ht.not_ge hi

end
end GaussianComparison.Attention.Shortcut
