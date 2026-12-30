import GaussianComparison.Quant.HaarCompression

namespace GaussianComparison.Quant.SpreadPath
open HaarCompression HaarMaximal HaarSpace HaarPath Compression FreeTrace SpreadScale
open MeasureTheory ProbabilityTheory LinearMap
open scoped RealInnerProductSpace
noncomputable section
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {F : G →ₗ[ℝ] G} {m : ℕ} {H : ℝ}

def jump (A : G →ₗ[ℝ] G) (d : ℝ) (x : G) :=
  spread (shrink x A) (d-1)/scale (d-1) - spread A d/scale d

theorem moments (b : OrthonormalBasis (Fin m) ℝ G) (hd : Module.finrank ℝ G = m)
    (hm : 3 ≤ m) (hh : 0 < H) (hf : ∀ x, ‖F x‖ ≤ H*‖x‖) (hs : F.IsSymmetric) :
    let ξ := fun x => jump F m (DirectionLaw.direction x)
    MemLp ξ 2 (stdGaussian G) ∧ (∫ x, ξ x ∂stdGaussian G) = 0 ∧
      (∫ x, ξ x ^ 2 ∂stdGaussian G) ≤ (14*H^2/((m:ℝ)-1)^2)^2 := by
  let ξ := fun x => jump F m (DirectionLaw.direction x)
  have hd' : Measurable (DirectionLaw.direction (E:=G)) := by unfold DirectionLaw.direction; fun_prop
  have hu := DirectionLaw.uniform b (by omega)
  have hu' := hu.unit
  rw [ae_map_iff hd'.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)] at hu'
  have hc : Continuous (fun x => spread (shrink x F) ((m:ℝ)-1)/scale ((m:ℝ)-1)) := by
    have hp : Continuous (fun x : G => fun _ : ℕ => x) := by fun_prop
    have ht := (cont F m 1).comp hp
    have hm1 : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    simp only [Function.comp_def,statistic,process,hm1] at ht
    simpa only [Pi.add_def,sub_add_cancel] using ht.add (continuous_const (y:=spread F m/scale m))
  have hb : ∀ᵐ x ∂stdGaussian G, |ξ x| ≤ 14*H^2/((m:ℝ)-1)^2 := by
    filter_upwards [hu'] with x hx
    exact increment hd hm hh hf hs _ hx
  have hi : MemLp ξ 2 (stdGaussian G) := MemLp.of_bound
    ((hc.measurable.comp hd').sub measurable_const).aestronglyMeasurable _
    (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hi,?_,?_⟩
  · have he := centered (F:=F) hu hd hm hs
    rw [integral_map hd'.aemeasurable hc.aestronglyMeasurable] at he
    have hv := (hi.integrable one_le_two).add (integrable_const (spread F m/scale m))
    simp only [ξ,jump,Pi.add_def,sub_add_cancel] at hv
    simp only [jump,integral_sub hv (integrable_const _),he,integral_const,
      probReal_univ,one_smul,sub_self]
  exact (integral_mono_ae hi.integrable_sq (integrable_const ((14*H^2/((m:ℝ)-1)^2)^2))
    (by filter_upwards [hb] with x hx; exact sq_le_sq.mpr (hx.trans (le_abs_self _)))).trans_eq
    (by simp)


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n k p : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)
    {A : E →ₗ[ℝ] E} {O : Matrix (Fin n) (Fin n) ℝ}

theorem identify (hk : k < n) (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hs : A.IsSymmetric) :
    inc e (statistic A n) hk O = fun x =>
      jump (pull (embed e hk.le hO) A) (n-k:ℕ) (DirectionLaw.direction x) := by
  funext x
  have hr := history A k (reveal (dirs e O) k (freshCol e hk O x)) (dirs e O)
    (fun j hj => by simp [reveal,hj])
  have hc : freshCol e hk O x = embed e hk.le hO (DirectionLaw.direction x) :=
    (image e hO _).symm
  have hd : ((n-(k+1):ℕ):ℝ) = ((n-k:ℕ):ℝ)-1 := by
    rw [← Nat.sub_sub,Nat.cast_sub (by omega),Nat.cast_one]
  unfold inc statistic jump
  rw [sub_sub_sub_cancel_right,process,hr,reveal,ite_eq_right (lt_irrefl k),hc,
    factor e hk.le hO _ hs,HaarCompression.delete,spread_eq,hd]

variable [MeasurableSpace E] [BorelSpace E] {η : Measure (Matrix (Fin n) (Fin n) ℝ)}

theorem maximal (h : Limit.IsHaarO n η) (hp : p+2 ≤ n)
    (hh : 0 < H) (hf : ∀ x, ‖A x‖ ≤ H*‖x‖) (hs : A.IsSymmetric) {a : ℝ} (ha : 0 < a) :
    η.real {O | ∃ i ≤ p, a < |statistic A n i (dirs e O)|} ≤
      p*(14*H^2/((n-p:ℕ):ℝ)^2)^2/a^2 := by
  have := h.prob
  have hm (i : ℕ) : Measurable (statistic A n i) := (cont A n i).measurable
  refine HaarMaximal.maximal e _ h (by omega) hm
    (fun i v w hv => by unfold statistic; rw [history A i v w hv])
    (fun v => by simp [statistic,process]) ?_ ha (sq_nonneg _) ?_
  · intro i hi
    have hd : Measurable (dirs e) := measurable_pi_iff.mpr (measurable_dirs e)
    refine MemLp.of_bound ((hm i).comp hd).aestronglyMeasurable
      (2*H^2/|scale (n-i:ℕ)| + |spread A n/scale n|) ?_
    filter_upwards [h.supp] with O hO
    rw [Real.norm_eq_abs,statistic,factor e (show i ≤ n by omega) hO A hs,spread_eq]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_div]
    exact div_le_div_of_nonneg_right (size (dim e _) (by omega) hh (norm_pull _ hf)) (abs_nonneg _)
  intro j hj O hO _
  dsimp only
  have hjn : j < n := by omega
  rw [identify e hjn hO hs]
  obtain ⟨hl,hz,hb⟩ := moments (basis e hjn.le) (dim e _) (by omega) hh
    (norm_pull (embed e hjn.le hO) hf) (symm_pull _ hs)
  refine ⟨hl,hz,hb.trans ?_⟩
  have h1 : 0 < ((n-p:ℕ):ℝ) := by exact_mod_cast (show 0 < n-p by omega)
  have h2 : ((n-p:ℕ):ℝ) ≤ ((n-j:ℕ):ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show n-p+1 ≤ n-j by omega)
  gcongr

end
end GaussianComparison.Quant.SpreadPath
