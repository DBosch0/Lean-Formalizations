import GaussianComparison.Attention.ShortcutMargins
import GaussianComparison.Attention.ShortcutLinearLimit

namespace GaussianComparison.Attention.Shortcut
open Real Module MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def flipTeacher (e : Fin 3 → E) : Fin 3 → E := ![e 0,-e 1,e 2]

theorem flipTeacher_ortho {e : Fin 3 → E} (h : Orthonormal ℝ e) :
    Orthonormal ℝ (flipTeacher e) := by
  constructor
  · intro i
    fin_cases i <;> simp [flipTeacher,h.1]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      simp [flipTeacher,inner_neg_left,inner_neg_right,h.2 (show (0:Fin 3) ≠ 1 by decide),
        h.2 (show (0:Fin 3) ≠ 2 by decide),h.2 (show (1:Fin 3) ≠ 2 by decide),
        h.2 (show (1:Fin 3) ≠ 0 by decide),h.2 (show (2:Fin 3) ≠ 1 by decide),
        h.2 (show (2:Fin 3) ≠ 0 by decide)]

theorem design_flip_teacher (v : E) (d : ℝ) (X : TrainingPairs E n) :
    sampleDesign (-v) d X = sampleDesign v d X := by
  have ht (x : E × E) : targetField (-v) x = targetField v x := by
    simp [targetField,teacherField,teacherLogit,field,innerSL_apply_apply]; congr 1; ring
  funext i
  simp [sampleDesign,gaussianExample,ht]

theorem linear_constant (X : Fin n → Example E) (u w : E) (p g : ℝ) (k : ℕ) :
    linearIter X u w p (fun _ => g) k = (linearStep X p (g • u))^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [linearIter,ih,Function.iterate_succ_apply']

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ}

theorem gaussian_mixed_path (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    {q α : ℝ} {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 q)) (hα : 0 < α)
    (hn : Tendsto N atTop atTop) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (g : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun x : Σ d, TrainingPairs (F d) (N d) =>
      ⟪e x.1 1,linearIter (sampleDesign (e x.1 1) x.1 x.2) (e x.1 0)
        (e x.1 0) (p x.1) g k⟫_ℝ) (trainingFilter F N) (𝓝 0) := by
  have ht (b : ∀ d, Fin 3 → F d) (hb : ∀ᶠ d in atTop, Orthonormal ℝ (b d)) :=
    (linear_overlap_limit hd b hb 1 0 one_ne_zero (tendsto_const_nhds (x := (0:ℝ)))
      hp hα hn hN g k).snd_nhds.fst_nhds
  have hi := ((ht e he).sub (ht (fun d => flipTeacher (e d))
    (he.mono fun _ h => flipTeacher_ortho h))).div_const 2
  rw [sub_self,zero_div] at hi
  apply hi.congr
  intro x
  simp [signedOverlaps,synthesize,Fin.sum_univ_succ,flipTeacher,design_flip_teacher,
    inner_neg_left]


theorem Leading.mixed_bound {M : E →L[ℝ] E} {L q : ℝ} {u v e : E}
    (h : Leading M L q e) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : ℕ) :
    |⟪u,e⟫_ℝ| * |⟪v,e⟫_ℝ| ≤ |⟪v,M^[k] u⟫_ℝ| + q^k := by
  have ht := (abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left
    (h.gap u k) (norm_nonneg v))
  rw [hu,hv,mul_one,one_mul,inner_sub_right,along,real_inner_smul_right,real_inner_comm u e,
    flight_linear,real_inner_smul_right] at ht
  have hl := one_le_pow₀ h.expands.le (n := k)
  have hp : 0 < L^k := zero_lt_one.trans_le hl
  have hi := abs_sub_abs_le_abs_sub ((⟪u,e⟫_ℝ)*⟪v,e⟫_ℝ) ((L^k)⁻¹*⟪v,M^[k] u⟫_ℝ)
  rw [abs_sub_comm,abs_mul,abs_mul,abs_inv,abs_of_pos hp] at hi
  linarith [mul_le_of_le_one_left (abs_nonneg ⟪v,M^[k] u⟫_ℝ) (inv_le_one_of_one_le₀ hl)]


theorem gaussian_mixed_modes (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    {q α : ℝ} {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 q)) (hα : 0 < α)
    (hn : Tendsto N atTop atTop) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    (g : ℝ) {r ε : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hε : 0 < ε) :
    ∀ᶠ x in trainingFilter F N,
      let u := e x.1 0
      let v := e x.1 1
      let A := linearStep (sampleDesign v x.1 x.2) (p x.1) (g • u)
      ∀ L a w, Leading A L a w → a ≤ r → |⟪u,w⟫_ℝ| * |⟪v,w⟫_ℝ| < ε := by
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually
    (gt_mem_nhds (half_pos hε))).exists
  have hi : Tendsto Sigma.fst (trainingFilter F N) atTop := probable_index _
  have ht := (gaussian_mixed_path hd e he hp hα hn hN (fun _ => g) k).abs
  rw [abs_zero] at ht
  filter_upwards [hi.eventually he,ht.eventually (gt_mem_nhds (half_pos hε))]
    with x hx hz
  dsimp only
  intro L a w hw ha
  rw [linear_constant] at hz
  exact (hw.mixed_bound (hx.1 0) (hx.1 1) k).trans_lt
    ((add_lt_add hz ((pow_le_pow_left₀ hw.lo ha k).trans_lt hk)).trans_eq (add_halves ε))

theorem gaussian_opposite (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d)
    (e : ∀ d, Fin 3 → F d) (he : ∀ᶠ d in atTop, Orthonormal ℝ (e d))
    {q α : ℝ} {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 q)) (hα : 0 < α)
    (hn : Tendsto N atTop atTop) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in trainingFilter F N,
      let u := e x.1 0
      let v := e x.1 1
      let A := linearStep (sampleDesign v x.1 x.2) (p x.1)
      (∀ L w, SeparatedMode (A 0) v 1.05375 1.070 1.0525 0.05 L w → |⟪u,w⟫_ℝ| < ε) ∧
      (∀ L w, SeparatedMode (A u) u 1.1519 1.165 1.070 0.92 L w → |⟪v,w⟫_ℝ| < ε) := by
  have ht := fun g => gaussian_mixed_modes hd e he hp hα hn hN g
    (by norm_num : (0:ℝ) ≤ 0.999) (by norm_num) (show 0 < 0.05*ε by positivity)
  filter_upwards [ht 0,ht 1] with x ha hb
  simp only [zero_smul,one_smul] at ha hb
  constructor
  · intro L w h
    have hi := ha _ _ _ h.leading ((div_le_iff₀ (zero_lt_one.trans h.leading.expands)).mpr
      (by linarith [h.lower]))
    by_contra! hn'
    exact hi.not_ge (by nlinarith [h.overlap])
  · intro L w h
    have hi := hb _ _ _ h.leading ((div_le_iff₀ (zero_lt_one.trans h.leading.expands)).mpr
      (by linarith [h.lower]))
    by_contra! hn'
    exact hi.not_ge (by nlinarith [h.overlap])

end
end GaussianComparison.Attention.Shortcut
