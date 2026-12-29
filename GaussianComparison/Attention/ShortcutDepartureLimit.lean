import GaussianComparison.Attention.ShortcutFlight

/-! Paper VII, Theorem 7.1. Convergence for varying inputs. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {M : E →L[ℝ] E} {L C K b : ℝ} {x y w : E}

theorem flight_cont (hf : Continuous f) (L : ℝ) (n : ℕ) : Continuous (flight f L n) :=
  (hf.iterate n).comp (continuous_const.smul continuous_id)

theorem Departure.local_limit (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hf : Continuous f) (hx : 2*‖x‖ ≤ b)
    (hy : Tendsto (fun n => flight M L n x) atTop (𝓝 y))
    (hw : Tendsto (fun n => flight f L n y) atTop (𝓝 w)) :
    Tendsto (fun n => flight f L n x) atTop (𝓝 w) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := h.decay (2*K*‖x‖^3)
  obtain ⟨j,hj,hj'⟩ := ((ht.eventually (gt_mem_nhds (by linarith : 0 < ε/3))).and
    (Metric.tendsto_nhds.mp hw (ε/3) (by linarith))).exists
  have hs := (flight_cont hf L j).continuousAt.tendsto.comp (hy.comp (tendsto_sub_atTop_nat j))
  filter_upwards [eventually_ge_atTop j,Metric.tendsto_nhds.mp hs (ε/3) (by linarith)] with n hn hn'
  have he := h.split d hx j (n-j)
  rw [Nat.add_sub_of_le hn] at he
  apply (dist_triangle _ (flight f L j (flight M L (n-j) x)) _).trans_lt
  change dist (flight f L j (flight M L (n-j) x)) (flight f L j y) < ε/3 at hn'
  linarith only [he,hj,hj',hn',dist_triangle (flight f L j (flight M L (n-j) x))
    (flight f L j y) w]

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {u : ι → E}

theorem Departure.vary (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hx : ‖x‖ < b) (hw : Tendsto (fun j => flight f L j x) atTop (𝓝 w))
    (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => flight f L (n i) (u i)) l (𝓝 w) := by
  have hd : Tendsto (fun i => 2*dist (u i) x) l (𝓝 0) := by
    simpa using (hu.dist (tendsto_const_nhds (x := x))).const_mul 2
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hu.norm.eventually (gt_mem_nhds hx),hd.eventually (gt_mem_nhds (half_pos he)),
    Metric.tendsto_nhds.mp (hw.comp hn) _ (half_pos he)] with i hi hi' hi''
  apply (dist_triangle _ (flight f L (n i) x) _).trans_lt
  exact (add_lt_add ((h.flight_lip d hi.le hx.le (n i)).trans_lt hi') hi'').trans_eq (add_halves ε)

theorem flight_factor (M : E →L[ℝ] E) (L : ℝ) (n : ℕ) (c : ℝ) (x : E) :
    flight M L n (c • x) = c • flight M L n x := by
  rw [flight_linear,flight_linear,smul_comm c]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_smul,Function.iterate_succ_apply']

theorem Departure.joint [CompleteSpace E] (h : Departure f M L C) (hf : Continuous f)
    (hy : Tendsto (fun j => flight M L j x) atTop (𝓝 y)) (he : M y = L • y)
    (hw : Tendsto (fun j => flight f L j y) atTop (𝓝 w))
    (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => flight f L (n i) (u i)) l (𝓝 w) := by
  obtain ⟨K,b,d⟩ := h.radius
  have hl := zero_lt_one.trans h.expands
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hl.le)
    (inv_lt_one_of_one_lt₀ h.expands)
  have hs : Tendsto (fun i : ℕ => 2*‖(L^i)⁻¹ • x‖) atTop (𝓝 0) := by
    simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,abs_of_pos hl]
    simpa [inv_pow] using (ht.mul_const ‖x‖).const_mul 2
  obtain ⟨k,hk⟩ := (hs.eventually (gt_mem_nhds d.radius)).exists
  let a := (L^k)⁻¹
  have hh : M (a • y) = L • a • y := by rw [map_smul,he,smul_comm]
  obtain ⟨z,hz⟩ := h.limit hf hh
  have heq : f^[k] z = w := by
    apply tendsto_nhds_unique _ ((tendsto_add_atTop_iff_nat k).mpr hw)
    simp only [flight_shift]
    exact (hf.iterate k).continuousAt.tendsto.comp hz
  have ha : Tendsto (fun j => flight M L j (a • x)) atTop (𝓝 (a • y)) := by
    simp only [flight_factor]
    exact tendsto_const_nhds.smul hy
  have hlx := h.local_limit d hf hk.le ha hz
  have ht' := h.vary d (by change 2*‖a • x‖ < b at hk; linarith [norm_nonneg (a • x)]) hlx
    ((tendsto_sub_atTop_nat k).comp hn) (tendsto_const_nhds.smul hu)
  rw [← heq]
  apply ((hf.iterate k).continuousAt.tendsto.comp ht').congr'
  filter_upwards [hn.eventually (eventually_ge_atTop k)] with i hi
  simpa only [Function.comp_apply,a,Nat.sub_add_cancel hi] using
    (flight_shift f L (n i-k) k (u i)).symm


def depart (f : E → E) (L : ℝ) (x : E) := limUnder atTop (fun n => flight f L n x)

variable [CompleteSpace E]

theorem Departure.depart_limit (h : Departure f M L C) (hf : Continuous f) (he : M x = L • x) :
    Tendsto (fun n => flight f L n x) atTop (𝓝 (depart f L x)) :=
  tendsto_nhds_limUnder (h.limit hf he)

theorem Departure.depart_shift (h : Departure f M L C) (hf : Continuous f)
    (he : M x = L • x) : f (depart f L x) = depart f L (L • x) := by
  have hl := zero_lt_one.trans h.expands
  have hh := h.depart_limit hf (show M (L • x) = L • L • x by rw [map_smul,he])
  apply tendsto_nhds_unique _ ((tendsto_add_atTop_iff_nat 1).mpr hh)
  simp only [flight_shift,pow_one,inv_smul_smul₀ hl.ne',Function.iterate_one]
  exact hf.continuousAt.tendsto.comp (h.depart_limit hf he)

theorem Departure.depart_neg (h : Departure f M L C) (hf : Continuous f)
    (ho : ∀ z, f (-z) = -f z) (he : M x = L • x) : depart f L (-x) = - depart f L x := by
  have hh := h.depart_limit hf (show M (-x) = L • -x by rw [map_neg,he,smul_neg])
  apply tendsto_nhds_unique hh
  have hg (n : ℕ) (z : E) : f^[n] (-z) = -f^[n] z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,ho,Function.iterate_succ_apply']
  simp only [flight,smul_neg,hg]
  exact (h.depart_limit hf he).neg

theorem Departure.depart_bound (h : Departure f M L C) (d : DepartureRadius L C K b)
    (hf : Continuous f) (he : M x = L • x) (hx : ‖x‖ ≤ b) :
    ‖depart f L x-x‖ ≤ K*‖x‖^3 := by
  apply le_of_tendsto (((h.depart_limit hf he).sub tendsto_const_nhds).norm)
  refine Eventually.of_forall fun j => ?_
  have hl := zero_lt_one.trans h.expands
  have ha : L^j*‖(L^j)⁻¹ • x‖ = ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_inv_cancel_left₀ (by positivity)]
  have hu := h.iter_error d (le_refl ‖(L^j)⁻¹ • x‖) j (ha.le.trans hx)
  rw [ha,show M^[j] ((L^j)⁻¹ • x) = x from flight_eigen he hl j] at hu
  exact hu

theorem Departure.curve_cont (h : Departure f M L C) (hf : Continuous f)
    (he : M x = L • x) : Continuous (fun s : ℝ => depart f L (s • x)) := by
  have hs (s : ℝ) : M (s • x) = L • s • x := by rw [map_smul,he,smul_comm]
  refine continuous_iff_continuousAt.mpr fun s => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun p : ℕ × ℝ => flight f L p.1 (p.2 • x)) (atTop ×ˢ 𝓝 s)
      (𝓝 (depart f L (s • x))) := by
    apply h.joint hf _ (hs s) (h.depart_limit hf (hs s)) tendsto_fst (tendsto_snd.smul tendsto_const_nhds)
    simp only [flight_eigen (hs s) (zero_lt_one.trans h.expands)]
    exact tendsto_const_nhds
  obtain ⟨p,hp,q,hq,hpq⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp ht _ (half_pos hε))
  filter_upwards [hq] with t hqt
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply le_of_tendsto ((h.depart_limit hf (hs t)).dist tendsto_const_nhds)
  exact hp.mono fun _ hn => (hpq hn hqt).le
end
end GaussianComparison.Attention.Shortcut
