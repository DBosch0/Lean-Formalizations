import GaussianComparison.Attention.ShortcutTeacherGap
import GaussianComparison.Attention.ShortcutUniformOff

/-! Paper VII, Theorem 6.4. Uniform control of population escape, gate off. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

def offCharge (κ t : ℝ) := 50/κ^3 * t^2

structure OffRadius (ρ κ r : ℝ) : Prop where
  ridge : 0 ≤ ρ
  low : 2*ρ ≤ 0.01
  frac : 0 < κ
  small : κ ≤ 1/2
  pos : 0 < r
  limit : r^2 ≤ 0.001*κ

variable {ρ κ r : ℝ}

private theorem off_fee {t x y : ℝ} (hk : 0 < κ) (hx : 0 ≤ x) (ht : κ*x ≤ t)
    (hy : 1.01*t ≤ y) :
    3/4*x^2/κ ≤ offCharge κ y - offCharge κ t := by
  have hp := (mul_nonneg hk.le hx).trans ht
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 1.01*t) hy 2
  have h2 := pow_le_pow_left₀ (mul_nonneg hk.le hx) ht 2
  unfold offCharge
  field_simp
  nlinarith only [h1,h2,sq_nonneg t]

private theorem off_log_up {x y C d : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 1 ≤ C)
    (hd : 0 ≤ d) (h : y ≤ (C+d)*x) :
    log y ≤ log x + log C + d := by
  have hC : 0 < C := by linarith
  have he := log_le_sub_one_of_pos (div_pos hy (mul_pos hC hx))
  rw [log_div hy.ne' (mul_pos hC hx).ne',log_mul hC.ne' hx.ne'] at he
  have hf : y/(C*x) ≤ 1+d := by
    rw [div_le_iff₀ (mul_pos hC hx)]
    nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hd hx.le)]
  linarith

private theorem off_log_low {x y C d : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (hc : 1 ≤ C) (hd : 0 ≤ d) (h : (C-d)*x ≤ y) :
    log x + log C - d ≤ log y := by
  have hC : 0 < C := by linarith
  have hp := hx.trans_le hy
  have he := log_le_sub_one_of_pos (div_pos (mul_pos hC hx) hp)
  rw [log_div (mul_pos hC hx).ne' hp.ne',log_mul hC.ne' hx.ne'] at he
  have hf : C*x/y ≤ 1+d := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hy hd]
  linarith

theorem off_increment (h : OffRadius ρ κ r) {x t y z : ℝ}
    (ht : 0 < t) (hx : t ≤ x) (hf : κ*x ≤ t) (hr : x < r) (hy : z ≤ y)
    (hu : y ≤ offGain ρ*x+(teacherGain ρ-offGain ρ)*t+3/4*x^3)
    (he : |z-teacherGain ρ*t| ≤ 3/4*x^3) :
    let fee := offCharge κ z - offCharge κ t
    1.01*t ≤ z ∧ κ*y ≤ z ∧ y ≤ 2*x ∧
    log t + log (teacherGain ρ) - fee ≤ log z ∧
    log z ≤ log t + log (teacherGain ρ) + fee ∧
    log y ≤ log x + log (teacherGain ρ) + fee := by
  intro fee
  obtain ⟨hb,hgap,hc⟩ := off_gain_gap h.low
  have hmax : teacherGain ρ ≤ 1.05125 := by
    unfold teacherGain
    linarith [teacher_upper.2,h.ridge]
  have px := ht.trans_le hx
  have hk := h.frac
  have hk' := h.small
  let d := 3/4*x^2/κ
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d ≤ 0.001 := by
    unfold d
    rw [div_le_iff₀ hk]
    nlinarith [h.limit]
  have heq : d*(κ*x) = 3/4*x^3 := by unfold d; field_simp
  have hl : 3/4*x^3 ≤ d*t := heq.ge.trans (mul_le_mul_of_nonneg_left hf hd)
  obtain ⟨h1,h2⟩ := abs_le.mp he
  have h3 : (teacherGain ρ-d)*t ≤ z := by linarith
  have h4 : 1.01*t ≤ z := by nlinarith
  have h5 : κ*y ≤ z := by
    have h6 : κ*y ≤ offGain ρ*t + κ*((teacherGain ρ-offGain ρ)*t) + κ*(3/4*x^3) := by
      nlinarith only [mul_le_mul_of_nonneg_left hu hk.le,mul_le_mul_of_nonneg_left hf hb.le]
    have h7 : 0 ≤ (teacherGain ρ-offGain ρ)*t := mul_nonneg (by linarith) ht.le
    nlinarith only [h6,h1,hl,mul_le_mul_of_nonneg_right hd' ht.le,
      mul_le_mul_of_nonneg_right hk' h7, mul_le_mul_of_nonneg_right hk'
        (show 0 ≤ 3/4*x^3 by positivity),mul_le_mul_of_nonneg_right hgap.le ht.le,ht]
  have h8 : y ≤ (teacherGain ρ+d)*x := by
    nlinarith only [hl,hu,mul_le_mul_of_nonneg_left hx hd,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ teacherGain ρ-offGain ρ by linarith)]
  have hf' : d ≤ fee := off_fee hk px.le hf h4
  have h9 : t ≤ z := by linarith
  have h10 : 1 ≤ teacherGain ρ := by linarith
  refine ⟨h4,h5,by nlinarith,?_,?_,?_⟩
  · linarith [off_log_low ht h9 h10 hd h3]
  · linarith [off_log_up ht (ht.trans_le h9) h10 hd (by linarith)]
  · linarith [off_log_up px (ht.trans_le (h9.trans hy)) h10 hd h8]


structure OffRun (ρ κ r : ℝ) (x t : ℕ → ℝ) : Prop where
  scale : OffRadius ρ κ r
  start : 0 < t 0
  fraction : κ*x 0 ≤ t 0
  inside : x 0 < r
  bound : ∀ i, t i ≤ x i
  step : ∀ i, 0 < t i → x i < r →
    x (i+1) ≤ offGain ρ*x i + (teacherGain ρ-offGain ρ)*t i + 3/4*(x i)^3 ∧
    |t (i+1)-teacherGain ρ*t i| ≤ 3/4*(x i)^3

variable {x t : ℕ → ℝ}

theorem OffRun.track (h : OffRun ρ κ r x t) (n : ℕ) (hin : ∀ i < n, x i < r) :
    1.01^n*t 0 ≤ t n ∧ κ*x n ≤ t n ∧ x n ≤ 2*r ∧
    |log (t n) - (log (t 0) + n*log (teacherGain ρ))| ≤ offCharge κ (t n) ∧
    log (x n) ≤ log (x 0) + n*log (teacherGain ρ) + offCharge κ (t n) := by
  have hk := h.scale.frac
  have ht := h.start
  induction n with
  | zero =>
    have hp : 0 ≤ offCharge κ (t 0) := by unfold offCharge; positivity
    simpa using (show κ*x 0 ≤ t 0 ∧ x 0 ≤ 2*r ∧ 0 ≤ offCharge κ (t 0) ∧
      0 ≤ offCharge κ (t 0) from ⟨h.fraction,by linarith [h.inside,h.scale.pos],hp,hp⟩)
  | succ n ih =>
    obtain ⟨hg,hf,_,ha,hb⟩ := ih (fun i hi => hin i (by omega))
    have hr := hin n (by omega)
    have hp : 0 < t n := lt_of_lt_of_le (by positivity) hg
    obtain ⟨hu,he⟩ := h.step n hp hr
    obtain ⟨hl,hm,hn,hj,hh,hk'⟩ := off_increment h.scale hp (h.bound n) hf hr (h.bound _) hu he
    rw [abs_le] at ha
    rw [abs_le,pow_succ',mul_assoc,Nat.cast_succ]
    exact ⟨(mul_le_mul_of_nonneg_left hg (by norm_num)).trans hl,hm,by linarith,
      ⟨by linarith,by linarith⟩,by linarith⟩

theorem OffRun.exit (h : OffRun ρ κ r x t) :
    ∃ n : ℕ, (∀ i < n, x i < r) ∧ r ≤ x n ∧
      log r - log (x 0) - offCharge κ (2*r) ≤ n*log (teacherGain ρ) ∧
      n*log (teacherGain ρ) ≤ log r - log (t 0) + log (teacherGain ρ) + offCharge κ r ∧
      |log (t n) - (log (t 0) + n*log (teacherGain ρ))| ≤ offCharge κ (2*r) := by
  classical
  have hk := h.scale.frac
  have ht := h.start
  have hr := h.scale.pos
  have ex : ∃ n, r ≤ x n := by
    by_contra! hn
    obtain ⟨n,hN⟩ := pow_unbounded_of_one_lt (r/t 0) (show (1:ℝ) < 1.01 by norm_num)
    exact (hn n).not_ge (((div_lt_iff₀ ht).mp hN).le.trans
      ((h.track n (fun i _ => hn i)).1.trans (h.bound n)))
  let n := Nat.find ex
  have first : r ≤ x n := Nat.find_spec ex
  have pre : ∀ i < n, x i < r := fun i hi => lt_of_not_ge (Nat.find_min ex hi)
  have charge_le {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) : offCharge κ a ≤ offCharge κ b := by
    unfold offCharge
    gcongr
  obtain ⟨hg,_,hu,hd,hl⟩ := h.track n pre
  have hc := charge_le (le_trans (by positivity) hg) ((h.bound n).trans hu)
  refine ⟨n,pre,first,by linarith [log_le_log hr first],?_,hd.trans hc⟩
  generalize n = j at first pre ⊢
  cases j with
  | zero => exact (h.inside.not_ge first).elim
  | succ j =>
    have hj := pre j (by omega)
    obtain ⟨h1,_,_,h2,_⟩ := h.track j (fun i hi => pre i (by omega))
    have hp : 0 < t j := lt_of_lt_of_le (by positivity) h1
    have he := charge_le hp.le ((h.bound j).trans hj.le)
    rw [Nat.cast_succ]
    linarith [(abs_le.mp h2).1,log_le_log hp ((h.bound j).trans hj.le)]


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v : E}

def offOrbit (u v : E) (ρ : ℝ) (y : E) (i : ℕ) := (logisticMap u v ρ false)^[i] y

theorem off_orbit_run (h : Axes u v) (hr : OffRadius ρ κ r)
    {y : E} (ht : 0 < ⟪v,y⟫_ℝ) (hf : κ*‖y‖ ≤ ⟪v,y⟫_ℝ) (hy : ‖y‖ < r) :
    OffRun ρ κ r (fun i => ‖offOrbit u v ρ y i‖) (fun i => ⟪v,offOrbit u v ρ y i⟫_ℝ) := by
  refine ⟨hr,ht,hf,hy,fun i => ?_,fun i hi _ => ?_⟩
  · exact (real_inner_le_norm _ _).trans (by rw [h.unitV,one_mul])
  · obtain ⟨hb,hc,_⟩ := off_gain_gap hr.low
    simp only [offOrbit,Function.iterate_succ_apply']
    exact off_comparison h hb.le (by linarith) hi.le

theorem scaled_population_exit (h : Axes u v) {b c d K p : ℝ} {y : E}
    (hd : 0 < d) (hb : 0 < b) (hc : 0 < c) (hK : 0 < K)
    (ht : ⟪v,y⟫_ℝ = c) (hy : ‖y‖ ≤ K)
    (hf : κ*K ≤ c) (hr : OffRadius ρ κ (b/√d))
    (hi : d^(-p)*K < b/√d) :
    let w := offOrbit u v ρ (d^(-p) • y)
    let H := log (teacherGain ρ)
    let T := (p-1/2)*log d
    let J := 50*b^2/κ^3
    ∃ n : ℕ, (∀ i < n, ‖w i‖ < b/√d) ∧ b/√d ≤ ‖w n‖ ∧
      T + log b - log K - 4*J/d ≤ n*H ∧
      n*H ≤ T + log b - log c + H + J/d ∧
      |log ⟪v,w n⟫_ℝ - (log c-p*log d+n*H)| ≤ 4*J/d := by
  intro w H T J
  have hk := hr.frac
  have hv : ⟪v,d^(-p) • y⟫_ℝ = d^(-p)*c := by rw [inner_smul_right,ht]
  have hn : ‖d^(-p) • y‖ ≤ d^(-p)*K := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    gcongr
  have hpos : 0 < ⟪v,d^(-p) • y⟫_ℝ := by rw [hv]; positivity
  have hfrac : κ*‖d^(-p) • y‖ ≤ ⟪v,d^(-p) • y⟫_ℝ := by
    rw [hv]
    exact (mul_le_mul_of_nonneg_left hn hk.le).trans (by rw [mul_left_comm]; gcongr)
  obtain ⟨n,h1,h2,h3,h4,h5⟩ := (off_orbit_run h hr hpos hfrac (hn.trans_lt hi)).exit
  have h0 : 0 < ‖d^(-p) • y‖ := lt_of_lt_of_le hpos
    ((real_inner_le_norm _ _).trans (by rw [h.unitV,one_mul]))
  have hu := log_le_log h0 hn
  rw [log_mul (by positivity) hK.ne',log_rpow hd] at hu
  have hq : log (b/√d) = log b-log d/2 := by
    rw [log_div hb.ne' (by positivity),log_sqrt hd.le]
  have hs : log ⟪v,d^(-p) • y⟫_ℝ = log c-p*log d := by
    rw [hv,log_mul (by positivity) hc.ne',log_rpow hd]
    ring
  have he : offCharge κ (b/√d) = J/d := by
    unfold offCharge J
    rw [div_pow,sq_sqrt hd.le]
    ring
  have he' : offCharge κ (2*(b/√d)) = 4*J/d := by
    unfold offCharge J
    rw [mul_pow,div_pow,sq_sqrt hd.le]
    ring
  change log (b/√d) - log ‖d^(-p) • y‖ - _ ≤ (n:ℝ)*H at h3
  change (n:ℝ)*H ≤ log (b/√d) - log ⟪v,d^(-p) • y⟫_ℝ + H + _ at h4
  change |log ⟪v,w n⟫_ℝ - (log ⟪v,d^(-p) • y⟫_ℝ + n*H)| ≤ _ at h5
  rw [hs,he'] at h5
  refine ⟨n,h1,h2,?_,?_,h5⟩
  · unfold T; linarith only [h3,hu,hq,he']
  · unfold T; linarith only [h4,hs,hq,he]


/-- The constants and dimension cutoff are common to all choices of the initial
residual and the ambient space satisfying the displayed hypotheses. -/
theorem population_escape {b c K p : ℝ}
    (hr : 0 ≤ ρ) (hr' : 2*ρ ≤ 0.01) (hp : 1/2 < p)
    (hb : 0 < b) (hc : 0 < c) (hK : c ≤ K) :
    ∃ L J : ℝ, 0 < L ∧ 0 < J ∧ ∀ᶠ d : ℝ in atTop,
      ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
        (u v y : F), Axes u v → ⟪v,y⟫_ℝ = c → ‖y‖ ≤ K →
        let w := offOrbit u v ρ (d^(-p) • y)
        let H := log (teacherGain ρ)
        ∃ n : ℕ, (∀ i < n, ‖w i‖ < b/√d) ∧ b/√d ≤ ‖w n‖ ∧
          |(n:ℝ)-(p-1/2)*log d/H| ≤ L ∧
          |log ⟪v,w n⟫_ℝ - (log c-p*log d+n*H)| ≤ J/d := by
  have hK' := hc.trans_le hK
  let k := c/(2*K)
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hf : k*K ≤ c := by unfold k; field_simp; linarith
  let J := 50*b^2/k^3
  have hj : 0 < J := by unfold J; positivity
  let H := log (teacherGain ρ)
  have hh : 0 < H := log_pos (by linarith [(off_gain_gap hr').2.2])
  let L := |log b| + |log c| + |log K| + H + 1
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L/H,4*J,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*J),eventually_ge_atTop (b^2/(0.001*k)),
    (tendsto_rpow_atTop (sub_pos.mpr hp)).eventually (eventually_gt_atTop (K/b))]
    with d hd hs hi F _ _ _ _ _ u v y hv ht hy
  have hd' : 0 < d := by linarith
  have hs' : OffRadius ρ k (b/√d) := by
    refine ⟨hr,hr',hk,hk',by positivity,?_⟩
    rw [div_pow,sq_sqrt hd'.le,div_le_iff₀ hd']
    rw [div_le_iff₀ (by positivity)] at hs
    linarith
  have hi' : d^(-p)*K < b/√d := by
    change K/b < d^(p-1/2) at hi
    rw [Real.rpow_sub hd',div_lt_div_iff₀ hb (by positivity)] at hi
    rw [sqrt_eq_rpow,rpow_neg hd'.le,inv_mul_eq_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨n,h1,h2,h3,h4,h5⟩ :=
    scaled_population_exit hv hd' hb hc hK' ht hy hf hs' hi'
  refine ⟨n,h1,h2,?_,h5⟩
  have h6 : 4*J/d ≤ 1 := (div_le_iff₀ hd').mpr (by linarith)
  have h7 : J/d ≤ 1 := (div_le_iff₀ hd').mpr (by linarith)
  change |(n:ℝ) - (p-1/2)*log d/H| ≤ L/H
  rw [sub_div' hh.ne',abs_div,abs_of_pos hh,div_le_div_iff_of_pos_right hh,abs_le]
  change (p-1/2)*log d + log b - log K - 4*J/d ≤ (n:ℝ)*H at h3
  change (n:ℝ)*H ≤ (p-1/2)*log d + log b - log c + H + J/d at h4
  unfold L
  constructor <;> linarith [neg_le_abs (log b),le_abs_self (log b),
    le_abs_self (log K),neg_le_abs (log c),abs_nonneg (log K),abs_nonneg (log c)]

end
end GaussianComparison.Attention.Shortcut
