import GaussianComparison.Attention.ShortcutArc

/-! Paper VII, Theorem 7.1. Scale thresholds for short and long suppression. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : E → E} {M : E →L[ℝ] E} {L C q a : ℝ} {e v x w z : E}

theorem Departure.small_projection (h : Departure g M L C)
    (hv : ‖v‖ = 1) {c : ℝ} (hc : 0 < c) (hx : 0 < ‖x‖)
    (hi : ∀ n, c ≤ |⟪v,flight M L n x⟫_ℝ|) {δ : ℝ} (hd : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ε : ℝ), 0 < ε → ∀ k : ℕ, L^k*ε ≤ A →
      let y := g^[k] (ε • x)
      0 < |⟪v,y⟫_ℝ| ∧ |⟪v,y⟫_ℝ| ≤ δ ∧ (c/(4*‖x‖))*‖y‖ ≤ |⟪v,y⟫_ℝ| := by
  obtain ⟨K,b,d⟩ := h.radius
  have hb := d.radius
  have hk := d.pos
  have hl := zero_lt_one.trans h.expands
  have ht : Tendsto (fun r : ℝ => K*r^2*‖x‖^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) (tendsto_id (α := ℝ) (x := 𝓝 0))).pow 2).const_mul K).mul_const (‖x‖^3)
  obtain ⟨A,ha,h₁,h₂,h₃⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((ht.eventually (gt_mem_nhds (half_pos hc))).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity : 0 < b/‖x‖))).and
     (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity : 0 < δ/(2*‖x‖))))))).exists
  refine ⟨A,ha,fun ε he k hA => ?_⟩
  let s := L^k*ε
  have hs : 0 < s := by unfold s; positivity
  have hr : L^k*‖ε • x‖ = s*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he,← mul_assoc]
  have hu : L^k*‖ε • x‖ ≤ b := by rw [hr]; exact (le_div_iff₀ hx).mp (hA.trans h₂.le)
  have hg := h.doubled d (le_refl ‖ε • x‖) k hu
  have herr := h.iter_error d (le_refl ‖ε • x‖) k hu
  rw [hr] at hg herr
  let y := g^[k] (ε • x)
  have hu' : |⟪v,y⟫_ℝ| ≤ 2*(s*‖x‖) :=
    (abs_real_inner_le_norm v y).trans (by rw [hv,one_mul]; exact hg)
  have heq : M^[k] (ε • x) = s • flight M L k x := by
    have heq' := flight_factor M L k ε x
    rw [flight_linear] at heq'
    unfold s
    rw [mul_smul,← heq',smul_inv_smul₀ (by positivity)]
  have hd' := (abs_real_inner_le_norm v (y - M^[k] (ε • x)))
  rw [hv,one_mul] at hd'
  have he' := hd'.trans herr
  rw [inner_sub_right,heq,real_inner_smul_right] at he'
  have hc' : K*s^2*‖x‖^3 ≤ c/2 := by
    apply le_trans _ h₁.le
    change s ≤ A at hA
    gcongr
  have hm : s*(c/2) ≤ |⟪v,y⟫_ℝ| := by
    have hv' := abs_sub_abs_le_abs_sub (s*⟪v,flight M L k x⟫_ℝ) ⟪v,y⟫_ℝ
    rw [abs_mul,abs_of_pos hs,abs_sub_comm] at hv'
    linarith only [hv',he',mul_le_mul_of_nonneg_left hc' hs.le,mul_le_mul_of_nonneg_left (hi k) hs.le]
  refine ⟨lt_of_lt_of_le (by positivity) hm,hu'.trans ?_,le_trans ?_ hm⟩
  · linarith only [(le_div_iff₀ (by positivity : 0 < 2*‖x‖)).mp
      (show s ≤ δ/(2*‖x‖) from hA.trans h₃.le)]
  · apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ c/(4*‖x‖))).trans
    exact le_of_eq (by field_simp; ring)

variable [FiniteDimensional ℝ E]

structure PhaseMap (f : E → E) (L a : ℝ) (e w : E) : Prop where
  continuous : Continuous f
  odd : ∀ y, f (-y) = -f y
  leading : ∃ C q, Departure f (fderiv ℝ f 0) L C ∧ Leading (fderiv ℝ f 0) L q e
  stable : StablePoint f w
  positive : 0 < a
  arc : ∀ s ∈ Icc a (L*a), reaches f (depart f L (s • e)) w

theorem PhaseMap.positional (h : PhaseMap f L a e w) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, 0 < |⟪e,y⟫_ℝ| → |⟪e,y⟫_ℝ| ≤ δ →
      c*‖y‖ ≤ |⟪e,y⟫_ℝ| → wins f w y := by
  obtain ⟨C,q,hd,hl⟩ := h.leading
  obtain ⟨δ,hδ,K,hK⟩ := hd.cone h.continuous h.odd hl h.odd h.stable
    (h.stable.localAttract.mono fun _ hy => Or.inl hy) h.arc h.positive hc
  refine ⟨δ,hδ,fun y hy hs he => ?_⟩
  obtain ⟨j,_,hj⟩ := hK y hy hs he
  exact (wins.shift _ _ _ _).mp (hj _ le_rfl)


theorem PhaseMap.early {A b : ℝ} (hf : PhaseMap f A b v z) (hg : PhaseMap g L a e w)
    (hx : ⟪e,x⟫_ℝ ≠ 0) (he : ⟪v,e⟫_ℝ ≠ 0)
    (hi : ∀ n, ⟪v,(fderiv ℝ g 0)^[n] x⟫_ℝ ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, L^k*ε ≤ R → wins f z (g^[k] (ε • x)) := by
  obtain ⟨_,_,_,hl⟩ := hf.leading
  obtain ⟨_,_,hd,hl'⟩ := hg.leading
  obtain ⟨c,hc,hc'⟩ := hl'.floor hl.unit hx he hi
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simp at hx)
  obtain ⟨δ,hδ,hu⟩ := hf.positional (by positivity : 0 < c/(4*‖x‖))
  obtain ⟨R,hR,hR'⟩ := hd.small_projection hl.unit hc hn hc' hδ
  refine ⟨R,hR,fun ε hε k hk => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hR' ε hε k hk
  exact hu _ h₁ h₂ h₃

theorem PhaseMap.late (hg : PhaseMap g L a e w) (hf : Continuous f)
    (ho : ∀ y, f (-y) = -f y) (hs : StablePoint f z) (hw : reaches f w z)
    (hx : ⟪e,x⟫_ℝ ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : ℕ, R ≤ L^k*ε → wins f z (g^[k] (ε • x)) := by
  obtain ⟨_,_,hd,hl⟩ := hg.leading
  have hp := zero_lt_one.trans hl.expands
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simp at hx)
  have ht := abs_pos.mpr hx
  obtain ⟨δ,hδ,K,hK⟩ := hd.cone hg.continuous hg.odd hl ho hg.stable
    ((hs.open_at hf hw).mono fun _ hy => Or.inl hy) hg.arc hg.positive
    (by positivity : 0 < |⟪e,x⟫_ℝ|/‖x‖)
  have ha := hg.positive
  refine ⟨L^K*(L*a)/|⟪e,x⟫_ℝ|,by positivity,?_⟩
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity : 0 < δ/|⟪e,x⟫_ℝ|))]
      with ε he he'
  have hu : |⟪e,ε • x⟫_ℝ| = ε*|⟪e,x⟫_ℝ| := by rw [real_inner_smul_right,abs_mul,abs_of_pos he]
  obtain ⟨j,hj,hj'⟩ := hK (ε • x) (by rw [hu]; positivity)
    (by rw [hu]; exact ((lt_div_iff₀ ht).mp he').le) (by
      rw [hu,norm_smul,Real.norm_eq_abs,abs_of_pos he]; exact le_of_eq (by field_simp))
  intro k hk
  apply hj'
  by_contra! h
  have hh := pow_lt_pow_right₀ hl.expands h
  rw [hu] at hj
  have hh' := mul_lt_mul_of_pos_right hh (mul_pos he ht)
  rw [pow_add] at hh'
  linarith only [hh',(div_le_iff₀ ht).mp hk,mul_le_mul_of_nonneg_left hj (pow_nonneg hp.le K)]

def phaseClock (L ε : ℝ) := log (1/ε) / log L

theorem phase_scale {A B ε : ℝ} (hl : 1 < L) (hA : 0 < A) (hB : 0 < B) (he : 0 < ε)
    (k : ℕ) :
    let D := max 0 (max (-log A) (log B))/log L
    ((k:ℝ) ≤ phaseClock L ε-D → L^k*ε ≤ A) ∧
    (phaseClock L ε+D ≤ (k:ℝ) → B ≤ L^k*ε) := by
  have hp := zero_lt_one.trans hl
  have hu := log_pos hl
  have ht : log (L^k*ε) = k*log L + log ε := by
    rw [log_mul (by positivity) he.ne',log_pow]
  unfold phaseClock
  rw [one_div,log_inv]
  dsimp only
  have ha := (le_max_left (-log A) (log B)).trans (le_max_right 0 _)
  have hb := (le_max_right (-log A) (log B)).trans (le_max_right 0 _)
  constructor
  · rw [← sub_div,le_div_iff₀ hu,← log_le_log_iff (by positivity) hA,ht]
    intro h
    linarith
  · rw [← add_div,div_le_iff₀ hu,← log_le_log_iff hB (by positivity),ht]
    intro h
    linarith

theorem PhaseMap.selection {A b : ℝ} {y : E}
    (hf : PhaseMap f A b v z) (hg : PhaseMap g L a e w)
    (hs : StablePoint f y) (hw : reaches f w y)
    (hx : ⟪e,x⟫_ℝ ≠ 0) (he : ⟪v,e⟫_ℝ ≠ 0)
    (hi : ∀ n, ⟪v,(fderiv ℝ g 0)^[n] x⟫_ℝ ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : ℕ,
      ((k:ℝ) ≤ phaseClock L ε-D → wins f z (g^[k] (ε • x))) ∧
      (phaseClock L ε+D ≤ (k:ℝ) → wins f y (g^[k] (ε • x))) := by
  obtain ⟨R,hR,hr⟩ := hf.early hg hx he hi
  obtain ⟨S,hS,ht⟩ := hg.late hf.continuous hf.odd hs hw hx
  obtain ⟨_,_,_,hl⟩ := hg.leading
  refine ⟨max 0 (max (-log R) (log S))/log L,div_nonneg (le_max_left _ _) (log_pos hl.expands).le,?_⟩
  filter_upwards [ht,show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin] with ε hε hp
  intro k
  obtain ⟨h₁,h₂⟩ := phase_scale hl.expands hR hS hp k
  exact ⟨fun h => hr ε hp k (h₁ h),fun h => hε k (h₂ h)⟩
end
end GaussianComparison.Attention.Shortcut
