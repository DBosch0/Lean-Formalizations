import GaussianComparison.Attention.ShortcutDeparture

/-! Paper VII, Theorem 7.1. A uniform estimate with an arbitrary number of final steps. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {M : E →L[ℝ] E} {L C K b r : ℝ} {x y : E}

def flight (f : E → E) (L : ℝ) (n : ℕ) (x : E) := f^[n] ((L^n)⁻¹ • x)

theorem flight_shift (f : E → E) (L : ℝ) (n k : ℕ) (x : E) :
    flight f L (n+k) x = f^[k] (flight f L n ((L^k)⁻¹ • x)) := by
  unfold flight
  rw [pow_add,mul_inv,← smul_smul,add_comm,Function.iterate_add_apply]

theorem flight_linear (M : E →L[ℝ] E) (L : ℝ) (n : ℕ) (x : E) :
    flight M L n x = (L^n)⁻¹ • M^[n] x := by
  have he (a : ℝ) : M^[n] (a • x) = a • M^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_smul,Function.iterate_succ_apply']
  exact he _

theorem Departure.lin_norm (h : Departure f M L C) (n : ℕ) (x : E) :
    ‖flight M L n x‖ ≤ ‖x‖ := by
  have hl := zero_lt_one.trans h.expands
  rw [flight_linear,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (h.bound _).trans (mul_le_mul_of_nonneg_left ih hl.le)

theorem Departure.flight_lip (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) (n : ℕ) :
    dist (flight f L n x) (flight f L n y) ≤ 2*dist x y := by
  have hl := zero_lt_one.trans h.expands
  have he (x : E) (hx : ‖x‖ ≤ b) : ‖(L^n)⁻¹ • x‖ ≤ (L^n)⁻¹*b := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  rw [dist_eq_norm,dist_eq_norm]
  apply (h.iter_lip d (he x hx) (he y hy) n (by rw [mul_inv_cancel_left₀ (by positivity)])).trans
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact le_of_eq (by field_simp)

theorem Departure.split (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hx : 2*‖x‖ ≤ b) (j i : ℕ) :
    dist (flight f L (j+i) x) (flight f L j (flight M L i x)) ≤
      2*K*‖x‖^3*((L⁻¹)^j)^2 := by
  have hl := zero_lt_one.trans h.expands
  let y := (L^(j+i))⁻¹ • x
  have hs : L^i*‖y‖ = (L^j)⁻¹*‖x‖ := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),pow_add]
    field_simp
  have hb : L^i*‖y‖ ≤ b := by
    rw [hs]
    have ht : (L^j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.expands.le)
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (by linarith [norm_nonneg x])
  have hu : L^j*(2*(L^i*‖y‖)) ≤ b := by
    rw [hs,mul_left_comm,mul_inv_cancel_left₀ (by positivity)]
    exact hx
  have hv : ‖M^[i] y‖ ≤ 2*(L^i*‖y‖) := by
    have ht := h.lin_norm i y
    rw [flight_linear,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity)] at ht
    linarith [norm_nonneg (M^[i] y)]
  have he : (L^j)⁻¹ • flight M L i x = M^[i] y := by
    rw [flight_linear,smul_smul,← mul_inv,← pow_add]
    suffices ∀ (i : ℕ) (a : ℝ), M^[i] (a • x) = a • M^[i] x from (this i _).symm
    intro n a
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_smul,Function.iterate_succ_apply']
  rw [flight,flight,Function.iterate_add_apply,he,dist_eq_norm]
  apply (h.iter_lip d (h.doubled d (le_refl ‖y‖) i hb) hv j hu).trans
  apply (mul_le_mul_of_nonneg_left (h.iter_error d (le_refl ‖y‖) i hb) (by positivity)).trans
  rw [hs,inv_pow]
  exact le_of_eq (by field_simp)


theorem flight_eigen (hx : M x = L • x) (hl : 0 < L) (i : ℕ) : flight M L i x = x := by
  have he : M^[i] x = L^i • x := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,map_smul,hx,smul_smul,pow_succ]
  rw [flight_linear,he,inv_smul_smul₀ (by positivity)]

theorem Departure.decay (h : Departure f M L C) (A : ℝ) :
    Tendsto (fun j : ℕ => A*((L⁻¹)^j)^2) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans h.expands).le)
    (inv_lt_one_of_one_lt₀ h.expands)
  simpa using (ht.pow 2).const_mul A

theorem Departure.cauchy (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hx : 2*‖x‖ ≤ b) (he : M x = L • x) : CauchySeq (fun n => flight f L n x) := by
  refine cauchySeq_of_le_tendsto_0' _ ?_ (h.decay (2*K*‖x‖^3))
  intro j n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [dist_comm]
  simpa only [flight_eigen he (zero_lt_one.trans h.expands)] using h.split d hx j i

theorem Departure.limit [CompleteSpace E] (h : Departure f M L C)
    (hf : Continuous f) (he : M x = L • x) :
    ∃ w, Tendsto (fun n => flight f L n x) atTop (𝓝 w) := by
  obtain ⟨K,b,d⟩ := h.radius
  have hl := zero_lt_one.trans h.expands
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hl.le)
    (inv_lt_one_of_one_lt₀ h.expands)
  have hs : Tendsto (fun n : ℕ => 2*‖(L^n)⁻¹ • x‖) atTop (𝓝 0) := by
    simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,abs_of_pos hl]
    simpa [inv_pow] using (ht.mul_const ‖x‖).const_mul 2
  obtain ⟨k,hk⟩ := (hs.eventually (gt_mem_nhds d.radius)).exists
  have hh : M ((L^k)⁻¹ • x) = L • (L^k)⁻¹ • x := by rw [map_smul,he,smul_comm]
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (h.cauchy d hk.le hh)
  refine ⟨f^[k] w,(tendsto_add_atTop_iff_nat k).mp ?_⟩
  simp only [flight_shift]
  exact (hf.iterate k).continuousAt.tendsto.comp hw
end
end GaussianComparison.Attention.Shortcut
