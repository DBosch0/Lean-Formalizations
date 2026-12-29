import GaussianComparison.Attention.ShortcutLeading
import GaussianComparison.Attention.ShortcutBasin

/-! Paper VII, Theorem 7.1. Uniform transfer from a compact arc to a basin. -/
namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] {f g : E → E} {x z w : E}

def wins (f : E → E) (z x : E) := reaches f x z ∨ reaches f x (-z)

structure StablePoint (f : E → E) (z : E) : Prop where
  localAttract : ∀ᶠ x in 𝓝 z, reaches f x z
  stable : ∀ U ∈ 𝓝 z, ∀ᶠ x in 𝓝 z, ∀ n : ℕ, f^[n] x ∈ U

theorem StablePoint.open_at (hs : StablePoint f z) (hf : Continuous f) (hx : reaches f x z) :
    ∀ᶠ y in 𝓝 x, reaches f y z := by
  have ht : ∀ᶠ n : ℕ in atTop, ∀ᶠ y in 𝓝 (f^[n] x), reaches f y z :=
    hx.eventually (eventually_eventually_nhds.mpr hs.localAttract)
  obtain ⟨n,hn⟩ := ht.exists
  exact ((hf.iterate n).continuousAt.eventually hn).mono fun y hy =>
    (shift_reaches f z y n).mp hy

theorem StablePoint.stays (hs : StablePoint g w) (hg : Continuous g) (hx : reaches g x w)
    {P : E → Prop} (hp : ∀ᶠ y in 𝓝 w, P y) :
    ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 x, P (g^[p.1] p.2) := by
  have ht := hs.stable {y | P y} hp
  obtain ⟨n,hn⟩ := (hx.eventually (eventually_eventually_nhds.mpr ht)).exists
  have hu := (hg.iterate n).continuousAt.eventually hn
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop n),tendsto_snd.eventually hu]
    with p h₁ h₂
  have hh := h₂ (p.1-n)
  simpa only [← Function.iterate_add_apply,Nat.sub_add_cancel h₁,Set.mem_ofPred_eq] using hh

theorem iterate_odd (ho : ∀ y, f (-y) = -f y) (n : ℕ) (x : E) :
    f^[n] (-x) = -f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,ho,Function.iterate_succ_apply']

theorem wins.neg (ho : ∀ y, f (-y) = -f y) (hx : wins f z x) : wins f z (-x) := by
  unfold wins reaches at *
  simp only [iterate_odd ho]
  rcases hx with hx|hx
  · exact Or.inr hx.neg
  · exact Or.inl (by simpa using hx.neg)

theorem wins.shift (f : E → E) (z x : E) (n : ℕ) : wins f z (f^[n] x) ↔ wins f z x := by
  simp only [wins,shift_reaches]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : E →L[ℝ] E} {L C q a : ℝ} {e : E}

theorem Departure.compact (h : Departure f M L C) (hf : Continuous f)
    (hl : Leading M L q e) {S : Set E} (hs : IsCompact S) (P : ℕ → E → Prop)
    (ht : ∀ x ∈ S, ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 (depart f L (along e x)), P p.1 p.2) :
    ∃ J K : ℕ, ∀ j ≥ J, ∀ k ≥ K, ∀ x ∈ S, P k (flight f L j x) := by
  let F : Filter (ℕ × ℕ) := atTop ×ˢ atTop
  have ha : ∀ᶠ p : (ℕ × ℕ) × E in F ×ˢ 𝓝ˢ S, P p.1.2 (flight f L p.1.1 p.2) := by
    apply hs.mem_prod_nhdsSet_of_forall
    intro x hx
    have hu : Tendsto (fun p : (ℕ × ℕ) × E => flight f L p.1.1 p.2)
        (F ×ˢ 𝓝 x) (𝓝 (depart f L (along e x))) :=
      h.joint hf (hl.linear x) (hl.projected x) (h.depart_limit hf (hl.projected x))
        (tendsto_fst.comp tendsto_fst) tendsto_snd
    exact ((tendsto_snd.comp tendsto_fst).prodMk hu).eventually (ht x hx)
  obtain ⟨p,hp,s,hs',hps⟩ := eventually_prod_iff.mp ha
  obtain ⟨u,hu,v,hv,huv⟩ := eventually_prod_iff.mp hp
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hu
  obtain ⟨K,hK⟩ := eventually_atTop.mp hv
  exact ⟨J,K,fun j hj k hk x hx => hps (huv (hJ j hj) (hK k hk)) (subset_of_mem_nhdsSet hs' hx)⟩


theorem Departure.arc (h : Departure f M L C) (hf : Continuous f)
    (ho : ∀ y, f (-y) = -f y) (hl : Leading M L q e) (hg : ∀ y, g (-y) = -g y)
    (hw : StablePoint f w) (ht : ∀ᶠ y in 𝓝 w, wins g z y)
    (ha : ∀ s ∈ Icc a (L*a), reaches f (depart f L (s • e)) w) (R : ℝ) :
    ∃ J K : ℕ, ∀ j ≥ J, ∀ k ≥ K, ∀ x : E, ‖x‖ ≤ R → |⟪e,x⟫_ℝ| ∈ Icc a (L*a) →
      wins g z (f^[k] (flight f L j x)) := by
  let S := Metric.closedBall (0:E) R ∩ (fun x => ⟪e,x⟫_ℝ) ⁻¹' Icc a (L*a)
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_Icc.preimage (continuous_const.inner continuous_id))
  obtain ⟨J,K,hjk⟩ := h.compact hf hl hs (fun k y => wins g z (f^[k] y))
    (fun x hx => hw.stays hf (ha _ hx.2) ht)
  refine ⟨J,K,fun j hj k hk x hx hi => ?_⟩
  rcases le_total 0 ⟪e,x⟫_ℝ with hp|hp
  · rw [abs_of_nonneg hp] at hi
    exact hjk j hj k hk x ⟨by simpa using hx,hi⟩
  · rw [abs_of_nonpos hp] at hi
    have hu := hjk j hj k hk (-x) ⟨by simpa using hx,by
      change ⟪e,-x⟫_ℝ ∈ Icc a (L*a)
      rw [inner_neg_right]; exact hi⟩
    simp only [flight,smul_neg,iterate_odd ho] at hu
    simpa only [neg_neg,flight] using wins.neg hg hu

theorem Departure.uniform_on (h : Departure f M L C) (hf : Continuous f)
    (hl : Leading M L q e) {S : Set E} (hs : IsCompact S) :
    TendstoUniformlyOn (flight f L) (fun x => depart f L (along e x)) atTop S := by
  have hc : Continuous (fun x => depart f L (along e x)) :=
    (h.curve_cont hf hl.eigen).comp (continuous_const.inner continuous_id)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have ha : ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝ˢ S,
      dist (depart f L (along e p.2)) (flight f L p.1 p.2) < ε := by
    apply hs.mem_prod_nhdsSet_of_forall
    intro x _
    have hu : Tendsto (fun p : ℕ × E => flight f L p.1 p.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (depart f L (along e x))) :=
      h.joint hf (hl.linear x) (hl.projected x) (h.depart_limit hf (hl.projected x))
        tendsto_fst tendsto_snd
    exact ((hc.continuousAt.tendsto.comp tendsto_snd).dist hu).eventually
      (gt_mem_nhds (by simpa using he))
  obtain ⟨u,hu,v,hv,huv⟩ := eventually_prod_iff.mp ha
  exact hu.mono fun _ hn _ hx => huv hn (subset_of_mem_nhdsSet hv hx)

theorem arc_time {L a s : ℝ} (hl : 1 < L) (hs : 0 < s) (J : ℕ) (hj : L^J*s ≤ a) :
    ∃ j : ℕ, J ≤ j ∧ L^j*s ∈ Icc a (L*a) := by
  have hp := zero_lt_one.trans hl
  have hm : L^J ≤ a/s := (le_div_iff₀ hs).mpr hj
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_pow₀ hl.le).trans hm) hl
  have hn : J < i+1 := by
    by_contra! h
    exact hi'.not_ge ((pow_le_pow_right₀ hl.le h).trans hm)
  refine ⟨i+1,hn.le,((div_lt_iff₀ hs).mp hi').le,?_⟩
  rw [pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mp hi) hp.le

theorem Departure.cone (h : Departure f M L C) (hf : Continuous f)
    (ho : ∀ y, f (-y) = -f y) (hl : Leading M L q e) (hg : ∀ y, g (-y) = -g y)
    (hw : StablePoint f w) (ht : ∀ᶠ y in 𝓝 w, wins g z y)
    (ha : ∀ s ∈ Icc a (L*a), reaches f (depart f L (s • e)) w)
    (ha' : 0 < a) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ, ∀ x : E, 0 < |⟪e,x⟫_ℝ| → |⟪e,x⟫_ℝ| ≤ δ →
      c*‖x‖ ≤ |⟪e,x⟫_ℝ| → ∃ j : ℕ, L^j*|⟪e,x⟫_ℝ| ≤ L*a ∧
        ∀ k ≥ j+K, wins g z (f^[k] x) := by
  have hp := zero_lt_one.trans hl.expands
  obtain ⟨J,K,hjk⟩ := h.arc hf ho hl hg hw ht ha (L*a/c)
  refine ⟨a/L^J,by positivity,K,fun x hx hx' hcx => ?_⟩
  obtain ⟨j,hj,hlo,hhi⟩ := arc_time hl.expands hx J
    ((mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp hx'))
  refine ⟨j,hhi,fun k hk => ?_⟩
  have hr : ‖L^j • x‖ ≤ L*a/c := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),le_div_iff₀ hc]
    linarith only [hhi,mul_le_mul_of_nonneg_left hcx (show 0 ≤ L^j by positivity)]
  have hi : |⟪e,L^j • x⟫_ℝ| ∈ Icc a (L*a) := by
    rw [real_inner_smul_right,abs_mul,abs_of_pos (by positivity)]
    exact ⟨hlo,hhi⟩
  have hu := hjk j hj (k-j) (by omega) _ hr hi
  rwa [flight,inv_smul_smul₀ (by positivity),← Function.iterate_add_apply,
    Nat.sub_add_cancel (by omega : j ≤ k)] at hu
end
end GaussianComparison.Attention.Shortcut
