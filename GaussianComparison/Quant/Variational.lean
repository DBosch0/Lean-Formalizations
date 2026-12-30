import GaussianComparison.Quant.Shift

namespace GaussianComparison.Quant.Variational
open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure MetricData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  H : LinearMap.BilinForm ℝ E
  S : Submodule ℝ E
  w : E
  q : E
  a : ℝ
  pos : 0 < a
  sym : ∀ x y, H x y = H y x
  lower : ∀ x, a*‖x‖^2 ≤ H x x

variable (m : MetricData E)
def form (z : ℝ) := m.H + z • innerₗ E

omit [FiniteDimensional ℝ E] in
theorem coercive {z : ℝ} (hz : 0 ≤ z) (x : E) :
    m.a*‖x‖^2 ≤ form m z x x := by
  change _ ≤ m.H x x + z * ⟪x,x⟫
  rw [real_inner_self_eq_norm_sq]
  exact (m.lower x).trans (le_add_of_nonneg_right (by positivity))

omit [FiniteDimensional ℝ E] in
theorem rigid {z : ℝ} (hz : 0 ≤ z) {x : E} (h : form m z x x = 0) : x = 0 := by
  by_contra hx
  exact (mul_pos m.pos (sq_pos_of_pos (norm_pos_iff.mpr hx))).not_ge
    ((coercive m hz x).trans_eq h)

theorem inverse {z : ℝ} (hz : 0 ≤ z) :
    ∃ R : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] E, ∀ l, R l ∈ m.S ∧
      ∀ y ∈ m.S, form m z (R l) y = l y := by
  let A := LinearMap.BilinForm.restrict (form m z) m.S
  have hi : Function.Injective A := by
    intro x y h
    have hh : A (x-y) = 0 := by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp (Subtype.ext (rigid m hz (x:=↑(x-y))
      (show A (x-y) (x-y) = 0 by rw [hh]; rfl)))
  have hd : Module.finrank ℝ m.S = Module.finrank ℝ (m.S →ₗ[ℝ] ℝ) := by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
  let e := LinearEquiv.ofInjectiveOfFinrankEq A hi hd
  let r : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (m.S →ₗ[ℝ] ℝ) := LinearMap.lcomp ℝ ℝ m.S.subtype
  refine ⟨m.S.subtype.comp (e.symm.toLinearMap.comp r),fun l =>
    ⟨(e.symm (r l)).property,fun y hy => ?_⟩⟩
  exact DFunLike.congr_fun (e.apply_symm_apply (r l)) ⟨y,hy⟩

def R (z : ℝ) : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] E :=
  if h : 0 ≤ z then (inverse m h).choose else 0

theorem spec {z : ℝ} (hz : 0 ≤ z) (l : E →ₗ[ℝ] ℝ) :
    R m z l ∈ m.S ∧ ∀ y ∈ m.S, form m z (R m z l) y = l y := by
  rw [R,dite_eq_left hz]
  exact (inverse m hz).choose_spec l

def M (z : ℝ) := (R m z).comp (innerₗ E)
def Q (z : ℝ) := m.q + R m z (m.H m.w - form m z m.q)

def obj (z : ℝ) (x : E) := m.H (x-m.w) (x-m.w) + z * ‖x‖^2

theorem feasible {z : ℝ} (hz : 0 ≤ z) : Q m z - m.q ∈ m.S := by
  rw [Q,add_sub_cancel_left]
  exact (spec m hz _).1

theorem stationary {z : ℝ} (hz : 0 ≤ z) {y : E} (hy : y ∈ m.S) :
    form m z (Q m z) y = m.H m.w y := by
  rw [Q,map_add,LinearMap.add_apply,(spec m hz _).2 y hy,LinearMap.sub_apply]
  ring

omit [FiniteDimensional ℝ E] in
theorem expand (z : ℝ) (x : E) :
    obj m z x = form m z x x - 2*m.H m.w x + m.H m.w m.w := by
  change _ = m.H x x + z*⟪x,x⟫ - _ + _
  simp only [obj,map_sub,LinearMap.sub_apply,real_inner_self_eq_norm_sq]
  rw [m.sym x m.w]
  ring

omit [FiniteDimensional ℝ E] in
theorem symmetric (z : ℝ) (x y : E) : form m z x y = form m z y x := by
  change m.H x y + z * ⟪x,y⟫ = m.H y x + z * ⟪y,x⟫
  rw [m.sym,real_inner_comm]

theorem minimum {z : ℝ} (hz : 0 ≤ z) {x : E} (hx : x-m.q ∈ m.S) :
    obj m z x = obj m z (Q m z) + form m z (x-Q m z) (x-Q m z) ∧
    obj m z (Q m z) ≤ obj m z x ∧ (obj m z x = obj m z (Q m z) ↔ x = Q m z) := by
  have h : x-Q m z ∈ m.S := by simpa using m.S.sub_mem hx (feasible m hz)
  have hs := stationary m hz h
  rw [map_sub,map_sub] at hs
  have he : obj m z x = obj m z (Q m z) + form m z (x-Q m z) (x-Q m z) := by
    simp only [expand,map_sub,LinearMap.sub_apply]
    rw [symmetric m z x (Q m z)]
    linarith
  refine ⟨he,?_,⟨fun hh => sub_eq_zero.mp (rigid m hz (by linarith)),fun hh => by rw [hh]⟩⟩
  exact (le_add_of_nonneg_right ((mul_nonneg m.pos.le (sq_nonneg _)).trans
    (coercive m hz _))).trans_eq he.symm

theorem diff {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    Q m z - Q m t = (t-z) • M m z (Q m t) := by
  let x := Q m z - Q m t - (t-z) • M m z (Q m t)
  have h : x ∈ m.S := m.S.sub_mem (by
    simpa using m.S.sub_mem (feasible m hz) (feasible m ht))
    (m.S.smul_mem _ (spec m hz _).1)
  apply sub_eq_zero.mp
  apply rigid m hz
  change form m z x x = 0
  suffices ∀ y ∈ m.S, form m z x y = 0 from this x h
  intro y hy
  unfold x M
  rw [map_sub,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,stationary m hz hy,
    map_smul,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,(spec m hz _).2 y hy,
    ← stationary m ht hy]
  simp only [form,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem norm_bound {z : ℝ} (hz : 0 ≤ z) (x : E) :
    ‖M m z x‖ ≤ ‖x‖/m.a := by
  let y := M m z x
  have h := spec m hz (innerₗ E x)
  have he : form m z y y = ⟪x,y⟫ := h.2 _ h.1
  have hb := (coercive m hz y).trans (he.le.trans (real_inner_le_norm x y))
  rw [le_div_iff₀ m.pos]
  by_cases h0 : y = 0
  · change ‖y‖*m.a ≤ _
    simp [h0]
  exact le_of_mul_le_mul_right (by change ‖y‖ * m.a * ‖y‖ ≤ _; nlinarith)
    (norm_pos_iff.mpr h0)

theorem continuous : ContinuousOn (Q m) (Ici 0) := by
  intro z hz
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun t => |z-t| *(‖Q m z‖/m.a)) (𝓝[Ici 0] z) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x:=z)).sub
      (continuousWithinAt_id (s:=Ici (0:ℝ)) (x:=z)).tendsto).abs.mul_const
        (‖Q m z‖/m.a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [dist_eq_norm,diff m ht hz,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_bound m ht _) (abs_nonneg _)

theorem derivative {z : ℝ} (hz : 0 ≤ z) :
    HasDerivWithinAt (Q m) (-(M m z (Q m z))) (Ici 0) z := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ht := (((M m z).continuous_of_finiteDimensional.tendsto _).comp
    (continuous m z hz)).neg
  refine (ht.mono_left (nhdsWithin_mono z Set.sdiff_subset)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t-z ≠ 0 := sub_ne_zero.mpr ht.2
  change -(M m z (Q m t)) = _
  rw [slope_def_module,← neg_sub (Q m z),diff m hz ht.1,smul_neg,inv_smul_smul₀ hn]

def energy (p z : ℝ) := obj m z (Q m z)/p

theorem gram (p : ℝ) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    energy m p z - energy m p t = (z-t)*⟪Q m z,Q m t⟫/p := by
  have h : Q m z - Q m t ∈ m.S := by
    simpa using m.S.sub_mem (feasible m hz) (feasible m ht)
  have he := shifted_gram m.H (innerₗ E) (m.H m.w) m.sym
    (fun x y => real_inner_comm _ _) (Q m z) (Q m t) z t (stationary m hz h) (stationary m ht h)
  simp only [energy,obj,← sub_div]
  change _ = (z-t)*innerₗ E (Q m z) (Q m t)/p
  rw [← he]
  simp only [map_sub,LinearMap.sub_apply,show ∀ x : E, innerₗ E x x = ‖x‖^2 from
    fun x => real_inner_self_eq_norm_sq _]
  rw [m.sym (Q m z) m.w,m.sym (Q m t) m.w]
  ring

theorem energy_deriv (p : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivWithinAt (energy m p) (‖Q m z‖^2/p) (Ici 0) z := by
  rw [hasDerivWithinAt_iff_tendsto_slope,← real_inner_self_eq_norm_sq]
  have ht := ((continuous m z hz).inner (continuousWithinAt_const (b:=Q m z))).div_const p
  refine (ht.mono Set.sdiff_subset).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t-z ≠ 0 := sub_ne_zero.mpr ht.2
  rw [slope_def_field,gram m p ht.1 hz,div_right_comm,mul_div_cancel_left₀ _ hn]
theorem pivot {z : ℝ} (hz : 0 ≤ z) {u : E} (hu : u ∈ m.S) (hn : u ≠ 0) :
    0 < ⟪u,M m z u⟫ := by
  have h := spec m hz (innerₗ E u)
  have he : form m z (M m z u) (M m z u) = ⟪u,M m z u⟫ := h.2 _ h.1
  have hp : M m z u ≠ 0 := by
    intro hh
    have hy : form m z (M m z u) u = ⟪u,u⟫ := h.2 u hu
    rw [hh,map_zero,LinearMap.zero_apply,real_inner_self_eq_norm_sq] at hy
    exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne hy
  exact (mul_pos m.pos (sq_pos_of_pos (norm_pos_iff.mpr hp))).trans_le
    ((coercive m hz _).trans_eq he)

def pin (u x : E) : MetricData E :=
  { m with S := m.S ⊓ LinearMap.ker (innerₗ E u), q := x }

theorem eliminate {z : ℝ} (hz : 0 ≤ z) {u : E} (hu : u ∈ m.S) (hn : u ≠ 0)
    (x y : E) :
    M (pin m u x) z y = M m z y - (⟪u,M m z y⟫/⟪u,M m z u⟫) • M m z u := by
  let c := ⟪u,M m z y⟫/⟪u,M m z u⟫
  let v := M m z y - c • M m z u
  let n := pin m u x
  have hy := spec m hz (innerₗ E y)
  have hi := spec m hz (innerₗ E u)
  have h : v ∈ n.S := by
    refine ⟨m.S.sub_mem hy.1 (m.S.smul_mem _ hi.1),?_⟩
    change ⟪u,M m z y - c • M m z u⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ (pivot m hz hu hn).ne',sub_self]
  have hh := spec n hz (innerₗ E y)
  apply sub_eq_zero.mp
  apply rigid n hz
  suffices ∀ t ∈ n.S, form n z (M n z y - v) t = 0 from this _ (n.S.sub_mem hh.1 h)
  intro t ht
  rw [map_sub,LinearMap.sub_apply]
  change form n z (R n z (innerₗ E y)) t - form m z (M m z y - c • M m z u) t = 0
  rw [hh.2 t ht,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply]
  change _ - (form m z (R m z (innerₗ E y)) t - c • form m z (R m z (innerₗ E u)) t) = 0
  rw [hy.2 t ht.1,hi.2 t ht.1,show innerₗ E u t = 0 from ht.2,smul_zero,sub_zero,sub_self]

theorem update {z : ℝ} (hz : 0 ≤ z) {u : E} (hu : u ∈ m.S) (hn : u ≠ 0)
    {x : E} (hx : x-m.q ∈ m.S) :
    let r := ⟪u,x⟫ - ⟪u,Q m z⟫
    let d := ⟪u,M m z u⟫
    Q (pin m u x) z = Q m z + (r/d) • M m z u ∧
    obj m z (Q (pin m u x) z) - obj m z (Q m z) = r^2/d := by
  intro r d
  let n := pin m u x
  let q := Q m z + (r/d) • M m z u
  have hp : d ≠ 0 := (pivot m hz hu hn).ne'
  have hi := spec m hz (innerₗ E u)
  have hq : q - m.q ∈ m.S := by
    rw [show q-m.q = Q m z-m.q + (r/d) • M m z u by unfold q; abel]
    exact m.S.add_mem (feasible m hz) (m.S.smul_mem _ hi.1)
  have h : q - x ∈ n.S := by
    refine ⟨by simpa using m.S.sub_mem hq hx,?_⟩
    change ⟪u,q-x⟫ = 0
    rw [inner_sub_right,show q = Q m z + (r/d) • M m z u from rfl,inner_add_right,real_inner_smul_right]
    change ⟪u,Q m z⟫ + r/d*d - ⟪u,x⟫ = 0
    rw [div_mul_cancel₀ _ hp]
    unfold r; ring
  have he : Q n z = q := by
    apply sub_eq_zero.mp
    apply rigid n hz
    suffices ∀ t ∈ n.S, form n z (Q n z - q) t = 0 from
      this _ (by simpa using n.S.sub_mem (feasible n hz) (show q-n.q ∈ n.S from h))
    intro t ht
    rw [map_sub,LinearMap.sub_apply,stationary n hz ht]
    change m.H m.w t - form m z (Q m z + (r/d) • M m z u) t = 0
    rw [map_add,LinearMap.add_apply,stationary m hz ht.1,map_smul,LinearMap.smul_apply,
      show form m z (M m z u) t = 0 from (hi.2 t ht.1).trans ht.2,smul_zero,add_zero,sub_self]
  refine ⟨he,?_⟩
  change obj m z (Q n z) - _ = _
  rw [he,(minimum m hz hq).1,add_sub_cancel_left,show q - Q m z = (r/d) • M m z u
    from add_sub_cancel_left _ _,map_smul,map_smul,LinearMap.smul_apply,
    show form m z (M m z u) (M m z u) = d from hi.2 _ hi.1,smul_eq_mul,smul_eq_mul]
  field_simp
end
end GaussianComparison.Quant.Variational
