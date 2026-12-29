import GaussianComparison.Attention.ShortcutSwitchFields

namespace GaussianComparison.Attention.Shortcut
open Real Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d K t : ℕ}
  {X : Fin n → Example E} {u v h x y w : E} {r C m c ε p l L : ℝ}

def switchRun (X : Fin n → Example E) (r : ℝ) (u h : E) (K : ℕ) : ℕ → E
  | 0 => h
  | i+1 => update X r (switchGate u K i) (switchRun X r u h K i)

def trackingCost (C : ℝ) := 12*144000^2*√(momentFactor ((16*pathConstant C)^2) 3)

def trackSmall (C b : ℝ) :=
  let R := 400*trackingCost C*b^3 + b*(16*pathConstant C)
  smallColumn (pathConstant C) R ∧ 440*(columnCost (pathConstant C)*√R) ≤ 0.001

theorem trackSmall_eventually (C : ℝ) : ∀ᶠ b in 𝓝 (0:ℝ), trackSmall C b := by
  let R := fun b : ℝ => 400*trackingCost C*b^3 + b*(16*pathConstant C)
  have ht : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa [R] using (show Continuous R by unfold R; fun_prop).tendsto 0
  have hc : Continuous (fun z => 440*(columnCost (pathConstant C)*√z)) := by fun_prop
  exact (ht.eventually (smallColumn_eventually _)).and ((hc.continuousAt.tendsto.comp ht).eventually
    (ge_mem_nhds (by simp; norm_num)))

omit [InnerProductSpace ℝ E] in
theorem trackSmall_apply {a b : ℝ} (hs : trackSmall C b) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 2 ≤ C) (hw : ‖w - h‖ ≤ 400*trackingCost C*a^3) (hh : ‖h‖ ≤ a*(16*pathConstant C)) :
    smallColumn (pathConstant C) ‖w‖ ∧ 440*(columnCost (pathConstant C)*√‖w‖) ≤ 0.001 := by
  have hp : 0 < pathConstant C := by linarith [(path_seed_bound hc).1]
  have hd : 0 ≤ trackingCost C := by unfold trackingCost; positivity
  have hi : ‖w‖ ≤ 400*trackingCost C*b^3 + b*(16*pathConstant C) := by
    apply (sub_le_iff_le_add.mp (norm_sub_norm_le w h)).trans
    exact add_le_add (hw.trans (by gcongr)) (hh.trans (by gcongr))
  have hj := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hi)
    (show 0 ≤ columnCost (pathConstant C) by unfold columnCost; positivity)
  exact ⟨⟨hi.trans hs.1.1,hj.trans hs.1.2⟩,
    (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 440)).trans hs.2⟩

theorem ExitInputs.local_op (H : ExitInputs X u v h r C m c ε p d l L x y)
    (hw : smallColumn (pathConstant C) ‖w‖)
    (hc : 440*(columnCost (pathConstant C)*√‖w‖) ≤ 0.001) (K t : ℕ) :
    ‖localStep X r (switchGate u K t) w‖ ≤ L+0.001 := by
  obtain ⟨h1,h2⟩ := H.localBound _ hw
  unfold switchGate
  split <;> linarith [H.onMode.lower,H.off.upper]

theorem ExitInputs.tracking {Y : TrainingPairs E n} {a b : ℝ}
    (H : ExitInputs (sampleDesign v d Y) u v h r C m c ε p d l L x y)
    (hm : 0 < m) (hC : 2 ≤ C) (hn : 0 < n) (hg : signGood d Y)
    (ha : 0 < a) (hb : trackSmall C b) (K : ℕ) (ht : t ≤ logWindow d)
    (hs : a*exitScale (tracePower (linearStep (sampleDesign v d Y) r 0)) l L m K t ≤ b) :
    let X := sampleDesign v d Y
    let M := linearStep X r 0
    let N := linearStep X r u
    ‖switchRun X r u (a • h) K t-a • switchLinear M N h K t‖ ≤
      400*trackingCost C*(a*exitScale (tracePower M) l L m K t)^3 := by
  intro X M N
  let s := fun i => a*exitScale (tracePower M) l L m K i
  have hl := H.off.leading.expands
  have hL := H.onMode.leading.expands
  have hp (i) : 0 < s i := mul_pos ha ((pow_pos (zero_lt_one.trans hl) i).trans_le (H.scale hm K i).1)
  have hd : 0 ≤ trackingCost C := by unfold trackingCost; positivity
  change s t ≤ b at hs
  change _ ≤ 400*trackingCost C*(s t)^3
  induction t with
  | zero =>
    simp only [switchRun,switchLinear,Nat.zero_sub,Nat.min_zero,Function.iterate_zero_apply,
      sub_self,norm_zero]
    have := hp 0
    positivity
  | succ i ih =>
    have hi := hp i
    have hstep : l*s i ≤ s (i+1) := by
      unfold s
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (H.scale hm K i).2.1 ha.le
    have hsi : s i ≤ b := by nlinarith
    have hi' : i ≤ logWindow d := by omega
    have herr := ih hi' hsi
    let w := switchRun X r u (a • h) K i
    let z := a • switchLinear M N h K i
    let g := switchGate u K i
    have hz : FieldMoments X z (s i*(16*pathConstant C)) := by
      have hh := (H.linear_fields hm hC K hi').smul a
      rw [abs_of_pos ha,← mul_assoc] at hh
      exact hh
    obtain ⟨hw,hc⟩ := trackSmall_apply hb hi.le hsi hC herr hz.1
    have hu : ‖g‖ ≤ 1 := by unfold g switchGate; split <;> simp [H.axes.unitU]
    have hx := local_track (v := v) (r := r) (w := w) (by norm_num : (4:ℝ) ≤ 144000)
      (by have := hi; positivity : 0 ≤ √(momentFactor ((16*pathConstant C)^2) 3)*(s i)^3)
      hn hu hg.1 hg.2 (hz.six hu) (H.local_op hw hc K i)
    change ‖update X r g w-a • switchLinear (linearStep X r 0) (linearStep X r u) h K (i+1)‖ ≤ _
    rw [switchLinear_next,← map_smul]
    change ‖update X r g w-linearStep X r g z‖ ≤ _
    apply hx.trans
    have hj := mul_le_mul_of_nonneg_left herr (show 0 ≤ L+0.001+144/144000 by linarith)
    have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ l*s i by positivity) hstep 3)
      (show 0 ≤ 400*trackingCost C by positivity)
    have hg' := mul_le_mul_of_nonneg_right H.cubic.le
      (show 0 ≤ trackingCost C*(s i)^3 by positivity)
    have hpos : 0 ≤ trackingCost C*(s i)^3 := by positivity
    change ‖w-z‖ ≤ _ at herr
    change (L+0.001+144/144000)*‖w-z‖ ≤ _ at hj
    unfold trackingCost at hj hk hg' hpos ⊢
    linarith only [hj,hk,hg',hpos]

end
end GaussianComparison.Attention.Shortcut
