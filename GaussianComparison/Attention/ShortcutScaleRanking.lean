import GaussianComparison.Attention.ShortcutOrbitShape

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d K t : ℕ}
  {X : Fin n → Example E} {u v h x y : E} {r C m c ε p l L : ℝ}

def RanksAt (u v z : E) (K : ℕ) (κ D : ℝ) :=
  ((K:ℝ) ≤ κ-D → 0.03*‖z‖ ≤ |⟪u,z⟫_ℝ|-|⟪v,z⟫_ℝ|) ∧
  (κ+D ≤ K → 0.03*‖z‖ ≤ |⟪v,z⟫_ℝ|-|⟪u,z⟫_ℝ|)

def Centre (Z : ℕ → ℝ) (l L p d κ : ℝ) :=
  ScoreRoot (scoreQ Z (log L) (scoreTime p d l) (p*log d)) (scoreTime p d l) κ

variable {τ δ δ₀ a κ : ℝ}

theorem ExitInputs.at_scale {z : E}
    (H : ExitInputs X u v h r C m c ε p d l L x y)
    (ha : 0 < a) (hm : 0 < m) (hC : 2 ≤ C) (hc : 0 < c)
    (he : ε = exitTolerance (exitBudget C) c)
    (hr : log a = -(p*log d)) (hκ : Centre (tracePower (linearStep X r 0)) l L p d κ)
    (ht : t ≤ logWindow d) (hd : decayReady C m ε τ δ) (h₀ : decayReady C (m+1) ε τ δ₀)
    (ha' : a < δ₀)
    (hs : τ ≤ a*exitScale (tracePower (linearStep X r 0)) l L m K t)
    (hs' : a*exitScale (tracePower (linearStep X r 0)) l L m K t ≤ 1)
    (hz : ‖z-a • switchLinear (linearStep X r 0) (linearStep X r u) h K t‖ ≤
      ε/2*(a*exitScale (tracePower (linearStep X r 0)) l L m K t)) :
    a*exitScale (tracePower (linearStep X r 0)) l L m K t ≤ exitFactor (exitBudget C) c*‖z‖ ∧
      RanksAt u v z K κ (scoreWidth m δ) := by
  have hl := H.off.leading.expands
  have hL := H.onMode.leading.expands
  have hti := decay_teacher h₀ H.trace hl hL H.onMode.upper H.off.upper hm hs ha'
  have shape := H.orbit_shape ha hm hC hc he ht hti hz
  have hB := (budget_bounds hC).1
  obtain ⟨_,_,hpos,he',_⟩ := exit_constants hB hc
  have he1 := he.le.trans he'
  have he2 : 0 < ε := he.symm ▸ hpos
  have h := shape.ranking hB hc H.axes.unitU H.axes.unitV H.teacher.le
    (by linarith [H.position]) (H.ux.le.trans he1) (H.vy.le.trans he1)
  have hq := score_compare H.trace H.off.lower H.off.upper H.onMode.lower
    (by linarith [H.cubic]) ha hm hr hκ hd.1 hs'
  rw [exitScale,mul_add]
  refine ⟨shape.covers hB hc,?_,?_⟩
  · intro hk
    obtain ⟨h1,h2⟩ := decay_window hd H.trace hl hL H.onMode.upper H.onMode.lower hm ha hs (hq.1 hk)
    rw [exitScale,mul_add] at h1
    apply h.2 (by rw [← he]; exact h1)
    rw [← he]
    apply (H.scaled_correction ha hm hC K ht).2.2.trans
    exact mul_le_mul h2 (le_add_of_nonneg_left (by have := zero_lt_one.trans hl; positivity))
      shape.b0 he2.le
  · intro hk
    apply h.1
    rw [← he]
    rw [exitScale,mul_add] at hs
    exact (hq.2 hk).le.trans (hd.2.1.trans (mul_le_mul_of_nonneg_left hs he2.le))


def Selected (X : Fin n → Example E) (u v h : E) (r b κ D : ℝ) (T J : ℕ) :=
  ∀ K : ℕ, let f := switchRun X r u h K; ∃ t ≤ T, ReachesRadius (fun i => ‖f i‖) b t ∧
             ∀ i, t ≤ i → i ≤ t+J → RanksAt u v (f i) K κ D

theorem ExitInputs.select {Y : TrainingPairs E n} {D b : ℝ} {T J : ℕ}
    (H : ExitInputs (sampleDesign v d Y) u v h r C m c ε p d l L x y)
    (ha : 0 < a) (hm : 0 < m) (hC : 2 ≤ C) (hc : 0 < c)
    (he : ε = exitTolerance (exitBudget C) c) (hD : D = exitFactor (exitBudget C) c)
    (hn : 0 < n) (hg : signGood d Y)
    (hr : log a = -(p*log d))
    (hκ : Centre (tracePower (linearStep (sampleDesign v d Y) r 0)) l L p d κ)
    (hT : T+J ≤ logWindow d) (ht : 1 ≤ a*l^T)
    (hd : decayReady C m ε (b/D) δ) (h₀ : decayReady C (m+1) ε (b/D) δ₀)
    (ha' : a < δ₀) (hi : a < D*b)
    (hb : passageSmall C ε ((2+2*m)^(J+1)*(D*b))) :
    Selected (sampleDesign v d Y) u v (a • h) r b κ (scoreWidth m δ) T J := by
  intro K f
  let X := sampleDesign v d Y
  let M := linearStep X r 0
  let N := linearStep X r u
  let s := fun i => a*exitScale (tracePower M) l L m K i
  let G := 2+2*m
  let R := G^(J+1)*(D*b)
  have hG : 1 ≤ G := by unfold G; linarith
  have hB := (budget_bounds hC).1
  obtain ⟨hBD,hD1,_,he',_⟩ := exit_constants hB hc
  rw [← hD] at hBD hD1
  have he1 : ε ≤ 1 := by linarith
  have h0 : s 0 < D*b := by simpa [s,exitScale,restoredScale] using hi
  have hp (i) : 0 < s i := mul_pos ha ((pow_pos
    (zero_lt_one.trans H.off.leading.expands) i).trans_le (H.scale hm K i).1)
  have hs (i) : s i ≤ s (i+1) ∧ s (i+1) ≤ G*s i := by
    obtain ⟨_,hu,hv⟩ := H.scale hm K i
    have h1 : l*s i ≤ s (i+1) := by
      unfold s; rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hu ha.le
    refine ⟨(le_mul_of_one_le_left (hp i).le H.off.leading.expands.le).trans h1,?_⟩
    unfold s
    rw [mul_left_comm G]
    exact mul_le_mul_of_nonneg_left hv ha.le
  have hR : G*(D*b) ≤ R := mul_le_mul_of_nonneg_right
    (le_self_pow₀ hG (by omega : J+1 ≠ 0)) (ha.trans hi).le
  have hT' : D*b ≤ s T := by
    have h1 := le_mul_of_one_le_left (ha.trans hi).le hG
    exact h1.trans (hR.trans (hb.2.1.trans (ht.trans
      (mul_le_mul_of_nonneg_left (H.scale hm K T).1 ha.le))))
  have htrack (i) (ht' : i ≤ logWindow d) (hi' : s i ≤ R) :
      ‖f i-a • switchLinear M N h K i‖ ≤ ε/2*s i :=
    (H.tracking hm hC hn hg ha hb.1 K ht' hi').trans (hb.error (hp i).le hi')
  have hrank (i) (ht' : i ≤ logWindow d) (hl : b/D ≤ s i) (hu : s i ≤ R) :
      s i ≤ D*‖f i‖ ∧ RanksAt u v (f i) K κ (scoreWidth m δ) := by
    have hj := H.at_scale ha hm hC hc he hr hκ ht' hd h₀ ha' hl (hu.trans hb.2.1) (htrack i ht' hu)
    rwa [← hD] at hj
  have htop (i) (hit : i ≤ T) (hh : s i ≤ G*(D*b)) : ‖f i‖ ≤ D*s i :=
    (H.orbit_upper ha hm hC he1 (by omega : i ≤ logWindow d)
      (htrack i (by omega) (hh.trans hR))).trans (mul_le_mul_of_nonneg_right hBD (hp i).le)
  have hbot (i) (hit : i ≤ T) (hl : D*b ≤ s i) (hu : s i ≤ G*(D*b)) : s i ≤ D*‖f i‖ := by
    have hbp : 0 ≤ b := nonneg_of_mul_nonneg_right (ha.trans hi).le (zero_lt_one.trans_le hD1)
    have hh := (div_le_self hbp hD1).trans (le_mul_of_one_le_left hbp hD1)
    exact (hrank i (by omega) (hh.trans hl) (hu.trans hR)).1
  obtain ⟨t,ht',hf,hwin⟩ := envelope_passage (J := J) hD1 hG h0 hT'
    (monotone_nat_of_le_succ fun i => (hs i).1) (fun i => (hs i).2) htop hbot
  exact ⟨t,ht',hf,fun i h1 h2 => (hrank i (by omega) (hwin i h1 h2).1 (hwin i h1 h2).2).2⟩

end
end GaussianComparison.Attention.Shortcut
