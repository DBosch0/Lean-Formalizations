import GaussianComparison.Attention.ShortcutInterlacing

namespace GaussianComparison.Attention.Shortcut
open Real Module Finset
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M N : E →ₗ[ℝ] E}

def cutPower (k : ℕ) (a : ℝ) := (min 1.071 (max 0.4 a))^k

theorem cut_range (k : ℕ) (a : ℝ) : 0 ≤ cutPower k a ∧ cutPower k a ≤ 1.071^k := by
  unfold cutPower
  have h : 0 ≤ min (1.071:ℝ) (max 0.4 a) := le_min (by norm_num) (le_max_of_le_left (by norm_num))
  exact ⟨pow_nonneg h _,pow_le_pow_left₀ h (min_le_left _ _) _⟩

theorem cut_mono (k : ℕ) : Monotone (cutPower k) := by
  intro a b hab
  exact pow_le_pow_left₀ (le_min (by norm_num) (le_max_of_le_left (by norm_num)))
    (min_le_min le_rfl (max_le_max le_rfl hab)) _

def cutSum (hm : M.IsSymmetric) (k : ℕ) := ∑ i, cutPower k (hm.eigenvalues rfl i)

theorem shifted_sum_le {n : ℕ} {a b : Fin n → ℝ} {C : ℝ} (hp : 0 ≤ C)
    (ha : ∀ i, a i ≤ C) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i j : Fin n, i.val+1 ≤ j.val → a j ≤ b i) :
    ∑ i, a i ≤ ∑ i, b i + C := by
  cases n with
  | zero => simpa using hp
  | succ n =>
    rw [Fin.sum_univ_succ a,Fin.sum_univ_castSucc b]
    have ht : ∑ i : Fin n, a i.succ ≤ ∑ i : Fin n, b i.castSucc :=
      sum_le_sum fun i _ => h _ _ le_rfl
    linarith only [ht,ha 0,hb (Fin.last n)]

theorem cut_interlace (hm : M.IsSymmetric) (hn : N.IsSymmetric)
    (a : E) (h : ∀ x, ⟪a,x⟫_ℝ = 0 → ⟪M x,x⟫_ℝ = ⟪N x,x⟫_ℝ) (k : ℕ) :
    cutSum hm k ≤ cutSum hn k+1.071^k := by
  classical
  refine shifted_sum_le (by positivity) (fun _ => (cut_range _ _).2)
    (fun _ => (cut_range _ _).1) fun i j hij => cut_mono k ?_
  have hh := ordered_comparison hm hn i j {a} (by simpa using hij)
    (δ := 0) (fun x hx => by rw [h x (hx a (by simp)),zero_mul,add_zero])
  simpa using hh

variable {n : ℕ}

theorem design_step_cont (v : E) (d r : ℝ) (u : E) :
    Continuous (fun X : TrainingPairs E n => linearStep (sampleDesign v d X) r u) :=
  continuous_clm_apply.mpr fun _ => linear_design_cont _ _ _ _ continuous_const

def clippedTrace (v : E) (d r : ℝ) (k : ℕ) (X : TrainingPairs E n) :=
  cutSum (off_symmetric v d r X) k / finrank ℝ E

theorem clipped_cont (v : E) (d r : ℝ) (k : ℕ) :
    Continuous (clippedTrace (n := n) v d r k) := by
  unfold clippedTrace cutSum
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  have hi : Continuous (fun X : TrainingPairs E n => (off_symmetric v d r X).eigenvalues rfl i) :=
    ordered_continuous (fun X => off_symmetric v d r X) (design_step_cont v d r 0) i
  unfold cutPower
  fun_prop

theorem clipped_range (v : E) (d r : ℝ) (k : ℕ) (X : TrainingPairs E n) :
    |clippedTrace v d r k X| ≤ 1.071^k := by
  unfold clippedTrace cutSum
  rw [abs_of_nonneg (div_nonneg (sum_nonneg fun i _ => (cut_range _ _).1) (Nat.cast_nonneg _))]
  by_cases h : finrank ℝ E = 0
  · rw [show (finrank ℝ E:ℝ) = 0 by exact_mod_cast h,div_zero]; positivity
  rw [div_le_iff₀ (by positivity)]
  apply (sum_le_sum (fun i _ => (cut_range _ _).2)).trans
  simp [mul_comm]


theorem clip_delete (v : E) (d r : ℝ) (k : ℕ) (X : TrainingPairs E n) (i : Fin n) :
    |clippedTrace v d r k X-clippedTrace v d r k (Function.update X i 0)| ≤
      1.071^k / finrank ℝ E := by
  let Y := Function.update X i 0
  let a := (gaussianExample v d (X i)).p
  have he (x : E) (hx : ⟪a,x⟫_ℝ = 0) : ⟪offOperator v d r X x,x⟫_ℝ =
      ⟪offOperator v d r Y x,x⟫_ℝ := by
    have hh (j : Fin n) : ⟪offRow v d (X j) x,x⟫_ℝ = ⟪offRow v d (Y j) x,x⟫_ℝ := by
      by_cases h : j = i
      · subst j
        rw [show Y i = 0 by simp [Y]]
        change ⟪(gaussianExample v d (X i)).p,x⟫_ℝ = 0 at hx
        simp only [offRow,real_inner_smul_left,inner_add_left,hx]
        simp [gaussianExample]
      · rw [show Y j = X j by simp [Y,h]]
    simp only [off_apply,inner_sub_left,real_inner_smul_left,sum_inner,hh]
  have h1 := cut_interlace (off_symmetric v d r X) (off_symmetric v d r Y) a he k
  have h2 := cut_interlace (off_symmetric v d r Y) (off_symmetric v d r X) a
    (fun x hx => (he x hx).symm) k
  rw [clippedTrace,clippedTrace,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change |cutSum (off_symmetric v d r X) k-cutSum (off_symmetric v d r Y) k| ≤ _
  rw [abs_le]
  constructor <;> linarith

theorem clip_replace (v : E) (d r : ℝ) (k : ℕ) (X : TrainingPairs E n) (i : Fin n) (p : E × E) :
    |clippedTrace v d r k X-clippedTrace v d r k (Function.update X i p)| ≤
      2*1.071^k / finrank ℝ E := by
  have h := clip_delete v d r k (Function.update X i p) i
  rw [Function.update_idem,abs_sub_comm] at h
  apply (abs_sub_le _ (clippedTrace v d r k (Function.update X i 0)) _).trans
  exact (add_le_add (clip_delete v d r k X i) h).trans (le_of_eq (by ring))


theorem clip_exact {v u x : E} {X : TrainingPairs E n} {d r l : ℝ} {A : E →L[ℝ] E}
    (h : MarginInputs (linearStep (sampleDesign v d X) r 0) A v u)
    (hx : SeparatedMode (linearStep (sampleDesign v d X) r 0) v 1.05375 1.070 1.0525 0.05 l x)
    (k : ℕ) : clippedTrace v d r k X = tracePower (linearStep (sampleDesign v d X) r 0) k := by
  let M := linearStep (sampleDesign v d X) r 0
  let hs := h.off.symm
  rw [trace_power_sum hs]
  change (∑ i, cutPower k (hs.eigenvalues rfl i)) / _ = _
  congr 1
  refine sum_congr rfl fun i _ => ?_
  let y := hs.eigenvectorBasis rfl i
  have hy : ‖y‖ = 1 := (hs.eigenvectorBasis rfl).orthonormal.norm_eq_one _
  have he : M y = (hs.eigenvalues rfl i) • y := hs.apply_eigenvectorBasis rfl i
  have ha := h.lower y
  have hb := hx.leading.bound y
  change 0.4*‖y‖^2 ≤ ⟪M y,y⟫_ℝ at ha
  change ‖M y‖ ≤ _ at hb
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hy] at ha
  rw [he,norm_smul,Real.norm_eq_abs,hy] at hb
  rw [cutPower,max_eq_right (by linarith),min_eq_right
    (by linarith [hx.upper,le_abs_self (hs.eigenvalues rfl i)])]

end
end GaussianComparison.Attention.Shortcut
