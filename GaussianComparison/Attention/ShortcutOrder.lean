import GaussianComparison.Attention.ShortcutProofs

/-! Paper VII, Theorem 2.2. Propagate the semantic cubic coefficient through a schedule. -/
namespace GaussianComparison.Attention.Shortcut
open Filter Topology
noncomputable section

/-- m and c are linear coefficients, r the leading squared orthogonal norm,
and k the semantic coefficient at third order. -/
structure OrderJet where
  m : ℝ
  c : ℝ
  r : ℝ
  k : ℝ

def advance (A B C : ℝ) (z : OrderJet) (g : Bool) : OrderJet :=
  ⟨(if g then A else B)*z.m, C*z.c, B^2*z.r,
    C*z.k + cubic (if g then 1 else 0) (z.m^2+z.c^2+z.r) z.m z.c⟩

def sameLeading (x y : OrderJet) := x.m = y.m ∧ x.c = y.c ∧ x.r = y.r

def improves (x y : OrderJet) := sameLeading x y ∧ 0 < x.c * (y.k - x.k)

variable {A B C : ℝ}

theorem jet_nonzero (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (s : List Bool) (z : OrderJet) (hm : z.m ≠ 0) (hc : z.c ≠ 0) :
    (s.foldl (advance A B C) z).m ≠ 0 ∧ (s.foldl (advance A B C) z).c ≠ 0 := by
  induction s generalizing z with
  | nil => exact ⟨hm,hc⟩
  | cons g s ih =>
    apply ih
    · exact mul_ne_zero (by split <;> first | exact hA | exact hB) hm
    · exact mul_ne_zero hC hc

theorem jet_swap (hAB : 0 < C*((A^2-1)-8*(B^2-1))) (hC : C ≠ 0)
    (z : OrderJet) (hm : z.m ≠ 0) (hc : z.c ≠ 0) :
    improves (advance A B C (advance A B C z true) false)
      (advance A B C (advance A B C z false) true) := by
  refine ⟨⟨by simp [advance]; ring,rfl,rfl⟩,?_⟩
  have h := div_pos (mul_pos (mul_pos hAB (sq_pos_of_ne_zero hm))
    (sq_pos_of_ne_zero hc)) (by norm_num : (0:ℝ) < 16)
  convert mul_pos (sq_pos_of_ne_zero hC) h using 1
  simp [advance,cubic]
  ring

theorem jet_suffix (hC : C ≠ 0) (s : List Bool) (x y : OrderJet) (h : improves x y) :
    improves (s.foldl (advance A B C) x) (s.foldl (advance A B C) y) := by
  induction s generalizing x y with
  | nil => exact h
  | cons g s ih =>
    obtain ⟨⟨hm,hc,hr⟩,hk⟩ := h
    apply ih
    refine ⟨by simp [sameLeading,advance,← hm,← hc,← hr],?_⟩
    convert mul_pos (sq_pos_of_ne_zero hC) hk using 1
    simp only [advance,← hm,← hc,← hr]
    ring

theorem jet_teacher (A B C : ℝ) (s : List Bool) (z : OrderJet) :
    (s.foldl (advance A B C) z).c = C^s.length*z.c := by
  induction s generalizing z with
  | nil => simp
  | cons g s ih => simp [ih,advance,pow_succ,mul_assoc]

def sortedGates (s : List Bool) :=
  List.replicate (s.count false) false ++ List.replicate (s.count true) true

theorem sorted_length (s : List Bool) : (sortedGates s).length = s.length := by
  simp [sortedGates]

theorem jet_order (hA : A ≠ 0) (hB : B ≠ 0) (hAB : 0 < C*((A^2-1)-8*(B^2-1))) (hC : C ≠ 0)
    (z : OrderJet) (hm : z.m ≠ 0) (hc : z.c ≠ 0) (s : List Bool) (hs : s ≠ sortedGates s) :
    let x := s.foldl (advance A B C) z
    let y := (sortedGates s).foldl (advance A B C) z
    0 < x.c * (y.k-x.k) := by
  let score := fun l : List Bool =>
    let w := l.foldl (advance A B C) z
    w.c * w.k
  have sw (l r : List Bool) (_ : l.length + 2 + r.length = s.length) :
      score (l ++ true :: false :: r) < score (l ++ false :: true :: r) := by
    obtain ⟨hm',hc'⟩ := jet_nonzero hA hB hC l z hm hc
    obtain ⟨⟨_,he,_⟩,hp⟩ := jet_suffix (A := A) (B := B) hC r _ _
      (jet_swap hAB hC _ hm' hc')
    simp only [score,List.foldl_append,List.foldl_cons]
    rwa [← he,← sub_pos,← mul_sub]
  have hh : score s < score (sortedGates s) := optimal_order score s.length sw s rfl hs
  simp only [score,jet_teacher,sorted_length] at hh ⊢
  rwa [mul_sub,sub_pos]


theorem absolute_gain {x y : ℝ → ℝ} {c k l : ℝ}
    (hx : Tendsto (fun ε => x ε / ε) (𝓝[>] (0:ℝ)) (𝓝 c))
    (hy : Tendsto (fun ε => y ε / ε) (𝓝[>] (0:ℝ)) (𝓝 c))
    (hk : Tendsto (fun ε => (x ε - ε*c) / ε^3) (𝓝[>] (0:ℝ)) (𝓝 k))
    (hl : Tendsto (fun ε => (y ε - ε*c) / ε^3) (𝓝[>] (0:ℝ)) (𝓝 l))
    (hp : 0 < c * (l-k)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), |x ε| < |y ε| := by
  have ht := (hx.add hy).mul (hl.sub hk)
  filter_upwards [ht.eventually_const_lt (show 0 < (c+c)*(l-k) by linarith),
    self_mem_nhdsWithin] with ε h he
  change 0 < ε at he
  change 0 < (x ε / ε + y ε / ε)*((y ε - ε*c)/ε^3 - (x ε - ε*c)/ε^3) at h
  rw [← add_div,← sub_div,div_mul_div_comm] at h
  rw [← sq_lt_sq]
  linarith [(div_pos_iff_of_pos_right (by positivity : 0 < ε*ε^3)).mp h]

variable {E : Type*}

/-- R reads the squared orthogonal norm. -/
structure HasJet (M Y R : E → ℝ) (x : ℝ → E) (z : OrderJet) : Prop where
  position : Tendsto (fun ε => M (x ε) / ε) (𝓝[>] (0:ℝ)) (𝓝 z.m)
  teacher : Tendsto (fun ε => Y (x ε) / ε) (𝓝[>] (0:ℝ)) (𝓝 z.c)
  residual : Tendsto (fun ε => R (x ε) / ε^2) (𝓝[>] (0:ℝ)) (𝓝 z.r)
  correction : Tendsto (fun ε => (Y (x ε)-ε*z.c) / ε^3) (𝓝[>] (0:ℝ)) (𝓝 z.k)

def propagates (M Y R : E → ℝ) (D : E → Bool → E) (A B C : ℝ) :=
  ∀ (x : ℝ → E) (z : OrderJet) (g : Bool), HasJet M Y R x z →
    HasJet M Y R (fun ε => D (x ε) g) (advance A B C z g)

variable {M Y R : E → ℝ} {D : E → Bool → E} {x : ℝ → E} {z : OrderJet}

theorem schedule_jet (step : propagates M Y R D A B C) (hx : HasJet M Y R x z)
    (s : List Bool) :
    HasJet M Y R (fun ε => s.foldl D (x ε)) (s.foldl (advance A B C) z) := by
  induction s generalizing x z with
  | nil => exact hx
  | cons g s ih => exact ih (step x z g hx)

theorem fixed_order (step : propagates M Y R D A B C) (hx : HasJet M Y R x z)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : 0 < C*((A^2-1)-8*(B^2-1))) (hC : C ≠ 0)
    (hm : z.m ≠ 0) (hc : z.c ≠ 0) (T : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : List Bool, s.length = T → s ≠ sortedGates s →
      |Y (s.foldl D (x ε))| < |Y ((sortedGates s).foldl D (x ε))| := by
  apply (eventually_all_finite (List.finite_length_eq Bool T)).mpr
  intro s _
  by_cases he : s = sortedGates s
  · exact Eventually.of_forall fun _ h => (h he).elim
  have p := schedule_jet step hx s
  have q := schedule_jet step hx (sortedGates s)
  have eq : ((sortedGates s).foldl (advance A B C) z).c =
      (s.foldl (advance A B C) z).c := by rw [jet_teacher,jet_teacher,sorted_length]
  have q₁ := q.teacher
  have q₂ := q.correction
  rw [eq] at q₁ q₂
  exact (absolute_gain p.teacher q₁ p.correction q₂
    (jet_order hA hB hAB hC z hm hc s he)).mono fun _ h _ => h


variable [NormedAddCommGroup E]

def remainderBounds (M Y R : E → ℝ) (D : E → Bool → E) (A B C : ℝ) :=
  ∃ K : ℝ, ∀ᶠ w in 𝓝 (0:E), ∀ g : Bool,
    |M (D w g) - (if g then A else B)*M w| ≤ K*‖w‖^3 ∧
    |Y (D w g) - C*Y w - cubic (if g then 1 else 0) (‖w‖^2) (M w) (Y w)| ≤ K*‖w‖^5 ∧
    |R (D w g) - B^2*R w| ≤ K*‖w‖^4

theorem scaled_remainder (d : ℕ) {f : ℝ → ℝ} {K L : ℝ}
    (hn : Tendsto (fun ε => ‖x ε‖/ε) (𝓝[>] (0:ℝ)) (𝓝 L))
    (hf : ∀ᶠ ε in 𝓝[>] (0:ℝ), |f ε| ≤ K*‖x ε‖^(d+2)) :
    Tendsto (fun ε => f ε/ε^d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun ε => K*(‖x ε‖/ε)^(d+2)*ε^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((hn.pow (d+2)).const_mul K).mul (ht.pow 2)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hf,self_mem_nhdsWithin] with ε h he
  change 0 < ε at he
  simp only [Function.comp_apply,abs_div,abs_of_pos (pow_pos he d),div_pow]
  rw [div_le_iff₀ (pow_pos he d)]
  convert h using 1
  rw [pow_add ε]
  field_simp

theorem jet_norm (decomp : ∀ w, ‖w‖^2 = M w^2+Y w^2+R w) (hx : HasJet M Y R x z) :
    Tendsto (fun ε => ‖x ε‖/ε) (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt (z.m^2+z.c^2+z.r))) := by
  refine (((hx.position.pow 2).add (hx.teacher.pow 2)).add hx.residual).sqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  simp only [div_pow,← add_div,← decomp]
  rw [← div_pow,Real.sqrt_sq_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) he.le)]


theorem bounds_propagate (decomp : ∀ w, ‖w‖^2 = M w^2+Y w^2+R w)
    (bound : remainderBounds M Y R D A B C) : propagates M Y R D A B C := by
  intro x z g hx
  obtain ⟨K,hK⟩ := bound
  have hn := jet_norm decomp hx
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := hn.mul ht
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact div_mul_cancel₀ _ (ne_of_gt (show 0 < ε from he))
  have hb := hz.eventually hK
  have hm := scaled_remainder 1 (K := K)
    (f := fun ε => M (D (x ε) g) - (if g then A else B)*M (x ε))
    hn (hb.mono fun _ h => (h g).1)
  have hr := scaled_remainder 2 (K := K)
    (f := fun ε => R (D (x ε) g) - B^2*R (x ε))
    hn (hb.mono fun _ h => (h g).2.2)
  let b : ℝ := if g then 1 else 0
  have hy := scaled_remainder 3 (K := K)
    (f := fun ε => Y (D (x ε) g) - C*Y (x ε) -
      cubic b (‖x ε‖^2) (M (x ε)) (Y (x ε)))
    hn (hb.mono fun _ h => (h g).2.1)
  have hq := ((hx.position.pow 2).add (hx.teacher.pow 2)).add hx.residual
  have hcu : Tendsto (fun ε => cubic b (‖x ε‖^2) (M (x ε)) (Y (x ε))/ε^3)
      (𝓝[>] (0:ℝ)) (𝓝 (cubic b (z.m^2+z.c^2+z.r) z.m z.c)) := by
    refine ((hx.teacher.neg.mul (hq.add ((hx.position.pow 2).const_mul (7*b)))).div_const 16).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    simp only [cubic,decomp]
    field_simp
  have hk : Tendsto (fun ε => (Y (D (x ε) g)-ε*(C*z.c))/ε^3)
      (𝓝[>] (0:ℝ)) (𝓝 (advance A B C z g).k) := by
    have h := ((hx.correction.const_mul C).add hcu).add hy
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun ε => ?_)
    dsimp
    ring
  refine ⟨?_,?_,?_,hk⟩
  · have h := (hx.position.const_mul (if g then A else B)).add hm
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun ε => ?_)
    dsimp
    ring
  · have h := (hk.mul (ht.pow 2)).add (tendsto_const_nhds (x := C*z.c))
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    field_simp
    ring
  · have h := (hx.residual.const_mul (B^2)).add hr
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun ε => ?_)
    dsimp
    ring


variable [NormedSpace ℝ E]

theorem initial_jet (m c : E →ₗ[ℝ] ℝ) (w : E)
    (decomp : ∀ x, ‖x‖^2 = m x^2+c x^2+R x) :
    HasJet m c R (fun ε : ℝ => ε • w) ⟨m w,c w,R w,0⟩ := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    simp [mul_div_cancel_left₀ _ he.ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    simp [mul_div_cancel_left₀ _ he.ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    have h := decomp (ε • w)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he,mul_pow,decomp w,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul] at h
    exact (eq_div_iff (pow_ne_zero 2 he.ne')).mpr (by linarith)
  · simp

theorem order_from_bounds (m c : E →ₗ[ℝ] ℝ) (w : E)
    (decomp : ∀ x, ‖x‖^2 = m x^2+c x^2+R x)
    (bound : remainderBounds m c R D A B C)
    (hA : A ≠ 0) (hB : B ≠ 0) (gap : 0 < C*((A^2-1)-8*(B^2-1)))
    (hm : m w ≠ 0) (hc : c w ≠ 0) (T : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : List Bool, s.length = T → s ≠ sortedGates s →
      |c (s.foldl D (ε • w))| < |c ((sortedGates s).foldl D (ε • w))| :=
  fixed_order (bounds_propagate decomp bound) (initial_jet m c w decomp)
    hA hB gap (left_ne_zero_of_mul gap.ne') hm hc T

theorem population_gap {α τ β : ℝ} (ha : 1 ≤ α) (ht : 0.03 ≤ τ) (hb : 0.0075 ≤ β) :
    let ρ := 1-0.02/α
    let b := ρ+τ/4
    let a := b+2*τ
    let c := ρ+β
    a ≠ 0 ∧ b ≠ 0 ∧ 0 < c*((a^2-1)-8*(b^2-1)) := by
  have hα : 0 < α := by linarith
  have h1 : 0.02 / α ≤ 0.02 := (div_le_iff₀ hα).mpr (by linarith)
  have h2 : 0 < 0.02 / α := by positivity
  dsimp
  exact ⟨by linarith,by linarith,mul_pos (by linarith) (by nlinarith)⟩

end
end GaussianComparison.Attention.Shortcut
