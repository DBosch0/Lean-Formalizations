import GaussianComparison.Quant.SpreadPath

namespace GaussianComparison.Quant.SpreadTransfer
open HaarCompression HaarSpace HaarPath FreeTrace SpreadScale Variational CompressedMetric
open MeasureTheory LinearMap
open scoped RealInnerProductSpace
noncomputable section

theorem compare {d n x y B ε : ℝ} (hd : 2 ≤ d) (hn : d ≤ n) (hx : |x| ≤ B)
    (he : |y/scale d-x/scale n| ≤ ε/(n+1)) :
    |y-d/n*x| ≤ ε+B/n := by
  obtain ⟨hd1,hd2⟩ := bounds hd
  obtain ⟨hn1,hn2⟩ := bounds (hd.trans hn)
  have hp : 0 < n := by linarith
  have hu : 0 < scale d := by linarith
  have hv : 0 < scale n := by linarith
  have hr : |scale d/scale n-d/n| ≤ 1/n := by
    rw [div_sub_div _ _ hv.ne' hp.ne',abs_div,abs_of_pos (mul_pos hv hp),
      div_le_div_iff₀ (mul_pos hv hp) hp]
    rw [one_mul]
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [abs_le]
    constructor <;> nlinarith
  rw [show y-d/n*x = (y/scale d-x/scale n)*scale d + x*(scale d/scale n-d/n)
    by field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_left (show scale d ≤ n+1 by linarith) (abs_nonneg _)).trans
      ((le_div_iff₀ (by positivity)).mp he)
  rw [abs_mul,div_eq_mul_one_div B n]
  exact mul_le_mul hx hr (abs_nonneg _) ((abs_nonneg _).trans hx)

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (U : G →ₗᵢ[ℝ] E) (m : MetricData E) {H : ℝ}

def full := op (LinearIsometry.id (R:=ℝ) (E:=E)) m

theorem compress : pull U (full m) = op U m := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [pull,comp_apply,adjoint_inner_left,comp_apply,full,CompressedMetric.form,
    CompressedMetric.form]
  rfl

theorem bounded (hh : 0 < H) (hb : ∀ x, ‖x‖ = 1 → m.H x x ≤ H) (x : E) :
    ‖full m x‖ ≤ H*‖x‖ := by
  obtain ⟨b,c,hc,he⟩ := spectral (LinearIsometry.id (R:=ℝ) (E:=E)) m rfl hb
  have hs : (full m).IsSymmetric := symmetric _ _
  change ∀ i, full m (b i) = _ at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← b.sum_inner_mul_inner,← b.sum_inner_mul_inner x,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_comm (full m x) (b i),hs,he,real_inner_smul_right,real_inner_comm x (b i)]
  have h := pow_le_pow_left₀ (m.pos.le.trans (hc i).1) (hc i).2 2
  convert mul_le_mul_of_nonneg_right h (sq_nonneg ⟪x,b i⟫) using 1 <;> ring


variable {n p : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] {η : Measure (Matrix (Fin n) (Fin n) ℝ)}

theorem maximal (h : Limit.IsHaarO n η) (hp : p+2 ≤ n)
    (hh : 0 < H) (hb : ∀ x, ‖x‖ = 1 → m.H x x ≤ H) {ε : ℝ} (he : 0 < ε) :
    η.real {O | ∃ hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ i, ∃ hi : i ≤ p,
      ε + 2*H^2/n < |SpreadBound.spread (op (embed e (hi.trans (by omega)) hO) m) (n-i) -
        ((n-i:ℕ):ℝ)/n*SpreadBound.spread (full m) n|} ≤
      p*(14*H^2/((n-p:ℕ):ℝ)^2)^2/(ε/(n+1))^2 := by
  have hs : (full m).IsSymmetric := symmetric _ _
  have hd : Module.finrank ℝ E = n := by
    rw [Module.finrank_eq_card_basis e.toBasis,Fintype.card_fin]
  refine le_trans (measureReal_mono (μ:=η) ?_ (by have := h.prob; exact measure_ne_top _ _))
    (SpreadPath.maximal e h hp hh (bounded m hh hb) hs (by positivity))
  rintro O ⟨hO,i,hi,hbad⟩
  refine ⟨i,hi,lt_of_not_ge fun ht => hbad.not_ge ?_⟩
  rw [statistic,factor e (hi.trans (by omega)) hO _ hs,spread_eq,compress] at ht
  exact compare (by exact_mod_cast (show 2 ≤ n-i by omega))
    (by exact_mod_cast Nat.sub_le n i) (size hd (by omega) hh (bounded m hh hb)) ht

end
end GaussianComparison.Quant.SpreadTransfer
