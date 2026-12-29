import GaussianComparison.Attention.ShortcutDeletionEvent

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def FieldMoments (X : Fin n → Example E) (w : E) (B : ℝ) :=
  ‖w‖ ≤ B ∧ ∀ g : E, ‖g‖ ≤ 1 →
    SubsetTail (fun i => pairFieldsSq (X i) g w) (B^2)

theorem FieldMoments.sum {X : Fin n → Example E} {w : E} {B : ℝ} (h : FieldMoments X w B)
    {g : E} (hg : ‖g‖ ≤ 1) (p : ℕ) :
    ∑ i, fieldSize (X i) g w ^ (2*p) ≤ n * momentFactor (B^2) p := by
  simp only [pow_mul,field_sq]
  exact (h.2 g hg).all_moments (sq_nonneg _) (fun i => by unfold pairFieldsSq; positivity) p

def pathConstant (C : ℝ) := C + 20*deleteConstant 36 3 C

def PowerFields (X : Fin n → Example E) (M : E →L[ℝ] E) (L : ℝ) (x : E) (C : ℝ) :=
  ∀ i, FieldMoments X (flight M L i x) (pathConstant C)

theorem path_seed_bound {C : ℝ} (hc : 2 ≤ C) : C ≤ pathConstant C ∧
    20*deleteConstant 36 3 C ≤ pathConstant C := by
  have hp := delete_constant_pos (show (0:ℝ) < 36 by norm_num)
    (show (0:ℝ) ≤ 3 by norm_num) (show 0 < C by linarith)
  unfold pathConstant
  constructor <;> linarith

theorem Leading.flight_bound {M : E →L[ℝ] E} {L q : ℝ} {e : E} (h : Leading M L q e)
    (i : ℕ) (w : E) : ‖flight M L i w‖ ≤ ‖w‖ := by
  have hp := zero_lt_one.trans h.expands
  induction i with
  | zero => simp [flight]
  | succ i ih =>
    rw [flight_next,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      ← div_eq_inv_mul,div_le_iff₀ hp,mul_comm]
    exact (h.bound _).trans (mul_le_mul_of_nonneg_left ih hp.le)

theorem query_power_fields (v u : E) (d r : ℝ) {X : TrainingPairs E n} {C L q : ℝ}
    {f : TrainingPairs E n → E} (hc : DeleteSeed f X C) (hu : ‖u‖ ≤ 1)
    (h : FieldBound X 1.14) (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2)
    (ht : ReadPrefix (powerQuery v u d r f) X) {e : E}
    (hm : Leading (linearStep (sampleDesign v d X) r u) L q e) (hq : q ≤ 0.999) :
    PowerFields (sampleDesign v d X) (linearStep (sampleDesign v d X) r u) L (f X) C ∧
    (0.05 ≤ |⟪f X,e⟫_ℝ| → FieldMoments (sampleDesign v d X) e (pathConstant C)) := by
  obtain ⟨ha,hb⟩ := path_seed_bound hc.size
  have hp := delete_constant_pos (show (0:ℝ) < 36 by norm_num)
    (show (0:ℝ) ≤ 3 by norm_num) (show 0 < C by linarith [hc.size])
  have hs (s : Finset (Fin n)) (hh : s.Nonempty) :
      let δ := (s.card:ℝ)/n
      0 ≤ fieldTail δ ∧
      deleteCost (deletePrefix δ) (36*deleteRadius δ) 3 C + 2*3*(q^deletePrefix δ*C)
        ≤ deleteConstant 36 3 C * fieldTail δ := by
    have hn := Finset.card_pos.mpr hh
    have hi := card_finset_fin_le s
    have hn' := hn.trans_le hi
    have hd : 0 < (s.card:ℝ)/n := by positivity
    have hl : (s.card:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hi)
    exact ⟨mul_nonneg (sqrt_nonneg _) (by linarith [delete_log_ge hd hl]),
      delete_cost_bound hd hl (by norm_num) (by norm_num) (by linarith [hc.size]) hm.lo hq⟩
  constructor
  · intro i
    refine ⟨(hm.flight_bound i _).trans (hc.full.trans ha),fun g hgg => tail_to_subset ?_⟩
    intro s hh
    have hi := sample_deleted_path v u g d r L hc hu hgg h hg ht hh
    exact ((hi.all_times hm i).trans (hs s hh).2).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hs s hh).1)
  · intro he
    refine ⟨by rw [hm.unit]; linarith [hc.size],fun g hgg => tail_to_subset ?_⟩
    intro s hh
    have hi := sample_deleted_path v u g d r L hc hu hgg h hg ht hh
    have hm' := hi.mode hm (selected_scale _ _ _) (sqrt_nonneg _) (by norm_num) he
    apply hm'.trans
    rw [div_le_iff₀ (by norm_num)]
    have hh' := mul_le_mul_of_nonneg_right hb (hs s hh).1
    have hn : 0 ≤ q^deletePrefix ((s.card:ℝ)/n)*C :=
      mul_nonneg (pow_nonneg hm.lo _) (by linarith [hc.size])
    linarith only [hh',hn,(hs s hh).2]

end
end GaussianComparison.Attention.Shortcut
