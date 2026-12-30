import GaussianComparison.Quant.HaarSpace
import GaussianComparison.Quant.Crossing

/-! Maximal control from one-step spherical integrals. The bounds are required
only for orthogonal matrices and before threshold crossing. -/
namespace GaussianComparison.Quant.HaarMaximal
open HaarSpace HaarPath FreshDirection MeasureTheory ProbabilityTheory Crossing
open scoped RealInnerProductSpace Classical
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n k : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)
    {η : Measure (Matrix (Fin n) (Fin n) ℝ)}

def reveal (v : ℕ → E) (j : ℕ) (x : E) (i : ℕ) := if i < j then v i else x

def freshCol (hk : k < n) (O : Matrix (Fin n) (Fin n) ℝ) (x : space e hk.le) :=
  act e O ↑(DirectionLaw.direction x)

theorem law (h : Limit.IsHaarO n η) (hk : k < n) (F : (ℕ → E) → ℝ)
    (hm : Measurable F) (hp : ∀ v w, (∀ i ≤ k, v i = w i) → F v = F w) :
    IdentDistrib (fun O => F (dirs e O))
      (fun t : Matrix (Fin n) (Fin n) ℝ × space e hk.le =>
        F (reveal (dirs e t.1) k (freshCol e hk t.1 t.2))) η
      (η.prod (stdGaussian (space e hk.le))) := by
  have := h.prob
  let v := fun i : Fin k => e (i.castLE hk.le)
  have hv (i : Fin k) : ⟪v i,e ⟨k,hk⟩⟫ = 0 :=
    e.orthonormal.2 (fun he => i.isLt.ne (congrArg Fin.val he))
  let f := fun (x : Fin k → E) (u : E) => F (reveal (pastVec x) k u)
  have hf : Measurable (Function.uncurry f) := by
    apply hm.comp
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i < k <;> simp [reveal,pastVec,hi] <;> fun_prop
  have hh (A : Matrix (Fin n) (Fin n) ℝ) (x : E) :
      f (history (act e) v A) x = F (reveal (dirs e A) k x) := by
    apply hp
    intro i _
    by_cases hi : i < k
    · simp [reveal,pastVec,history,v,dirs,hi,hi.trans hk]
    simp [reveal,hi]
  have he (A : Matrix (Fin n) (Fin n) ℝ) :
      F (reveal (dirs e A) k (act e A (e ⟨k,hk⟩))) = F (dirs e A) := by
    apply hp
    intro i hi
    rcases hi.eq_or_lt with rfl|hlt
    · simp [reveal,dirs,hk]
    simp [reveal,hlt]
  have hd := fresh (haar e h) v (e.orthonormal.1 ⟨k,hk⟩) hv _ (fun x => (mem e hk.le x).mp)
    (basis e hk.le) (Nat.sub_pos_of_lt hk) f hf (act_meas e)
  simp only [hh,he] at hd
  exact hd

variable (S : ℕ → (ℕ → E) → ℝ)
def inc (hk : k < n) (O : Matrix (Fin n) (Fin n) ℝ) (x : space e hk.le) :=
  S (k+1) (reveal (dirs e O) k (freshCol e hk O x)) - S k (dirs e O)

theorem withBias (h : Limit.IsHaarO n η) {p : ℕ} (hn : p ≤ n)
    (hs : ∀ i, Measurable (S i))
    (hp : ∀ i v w, (∀ j < i, v j = w j) → S i v = S i w)
    (h0 : ∀ v, S 0 v = 0)
    (hi : ∀ i ≤ p, MemLp (fun O => S i (dirs e O)) 2 η)
    {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (hm : ∀ j (hj : j < p), ∀ O ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      dirs e O ∈ alive S a j →
      let ξ := inc e S (hj.trans_le hn) O
      let ν := stdGaussian (space e (hj.trans_le hn).le)
      MemLp ξ 2 ν ∧ 2*a*|∫ x, ξ x ∂ν| + (∫ x, ξ x ^ 2 ∂ν) ≤ C) :
    η.real {O | ∃ i ≤ p, a < |S i (dirs e O)|} ≤ p*C/a^2 := by
  have := h.prob
  let A := fun i O => S i (dirs e O)
  have hd : Measurable (dirs e) := measurable_pi_iff.mpr (measurable_dirs e)
  have hi' (j : ℕ) (hj : j < p) : Integrable (change A a j) η :=
    ((hi _ hj).integrable_sq.sub (hi j hj.le).integrable_sq).indicator
      (Crossing.measurable A (fun i => (hs i).comp hd) a j)
  refine Crossing.maximal A (fun i => (hs i).comp hd) (fun O => h0 _) ha hi' ?_
  intro j hj
  have hAlive (v w : ℕ → E) (hv : ∀ i < j, v i = w i) :
      v ∈ alive S a j ↔ w ∈ alive S a j := by
    simp only [alive,Set.mem_ofPred_eq]
    exact forall_congr' fun i => forall_congr' fun hij => by
      rw [hp i v w (fun l hl => hv l (hl.trans_le hij))]
  have hl := law e h (hj.trans_le hn) (change S a j)
    ((((hs _).pow_const 2).sub ((hs _).pow_const 2)).indicator (Crossing.measurable S hs a j))
    (by
      intro v w hv
      have hv' := fun i (hi : i < j) => hv i hi.le
      simp only [change,Set.indicator, hAlive v w hv',hp j v w hv',
        hp (j+1) v w (fun i hi => hv i (Nat.le_of_lt_succ hi))])
  have hi'' := hl.integrable_iff.mp (hi' j hj)
  change (∫ O, change S a j (dirs e O) ∂η) ≤ C
  rw [hl.integral_eq,integral_prod _ hi'']
  refine le_trans (integral_mono_ae hi''.integral_prod_left (integrable_const C) ?_) (by simp)
  filter_upwards [h.supp] with O hO
  let ξ := inc e S (hj.trans_le hn) O
  have he (x : space e (hj.trans_le hn).le) :
      change S a j (reveal (dirs e O) j (freshCol e (hj.trans_le hn) O x)) =
      if dirs e O ∈ alive S a j then 2*S j (dirs e O)*ξ x + ξ x^2 else 0 := by
    let v := reveal (dirs e O) j (freshCol e (hj.trans_le hn) O x)
    have hv (i : ℕ) (hi : i < j) : v i = dirs e O i := by simp [v,reveal,hi]
    change change S a j v = _
    simp only [change,Set.indicator,hAlive v _ hv,hp j v _ hv]
    split
    · change _ = 2*_*(S (j+1) v - S j (dirs e O)) + (S (j+1) v - S j (dirs e O))^2
      ring
    rfl
  simp only [he]
  by_cases hu : dirs e O ∈ alive S a j
  · obtain ⟨hx,hb⟩ := hm j hj O hO hu
    simp only [hu,↓reduceIte]
    rw [integral_add ((hx.integrable (by norm_num)).const_mul _) hx.integrable_sq,
      integral_const_mul]
    refine le_trans (add_le_add ?_ le_rfl) hb
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu j le_rfl)
      (by norm_num)) (abs_nonneg _)
  simp [hu,hc]

theorem maximal (h : Limit.IsHaarO n η) {p : ℕ} (hn : p ≤ n)
    (hs : ∀ i, Measurable (S i))
    (hp : ∀ i v w, (∀ j < i, v j = w j) → S i v = S i w)
    (h0 : ∀ v, S 0 v = 0)
    (hi : ∀ i ≤ p, MemLp (fun O => S i (dirs e O)) 2 η)
    {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (hm : ∀ j (hj : j < p), ∀ O ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      dirs e O ∈ alive S a j →
      let ξ := inc e S (hj.trans_le hn) O
      let ν := stdGaussian (space e (hj.trans_le hn).le)
      MemLp ξ 2 ν ∧ (∫ x, ξ x ∂ν) = 0 ∧ (∫ x, ξ x ^ 2 ∂ν) ≤ C) :
    η.real {O | ∃ i ≤ p, a < |S i (dirs e O)|} ≤ p*C/a^2 := by
  refine withBias e S h hn hs hp h0 hi ha hc ?_
  intro j hj O hO hu
  obtain ⟨hx,hz,hb⟩ := hm j hj O hO hu
  exact ⟨hx,by rw [hz,abs_zero,mul_zero,zero_add]; exact hb⟩

end
end GaussianComparison.Quant.HaarMaximal
