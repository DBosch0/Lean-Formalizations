import GaussianComparison.Attention.ShortcutRegression

/-! Paper VII, Section 6. Exact scalar reduction of the reused quadratic contraction. -/
namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def mixedRows (z u : Fin n → ℝ × ℝ) : Fin n → Quad := fun i => (z i,u i)
def noiseDot (p : Quad) := pairDot (blockMul p.1 p.1) p.2
def noiseForm (p : Quad) := blockForm p.1 p.2
def crossForm (p : Quad) := pairDot (blockMul p.1 p.2) (blockMul p.1 p.1)
def thirdForm (z : ℝ × ℝ) := blockForm z (blockMul z z)

def returnCoeff (z u : Fin n → ℝ × ℝ) (R H : ℝ) :=
  H - R * average noiseDot (mixedRows z u) / average blockEnergy z

def returnForm (z u : Fin n → ℝ × ℝ) (R H : ℝ) :=
  let c := returnCoeff z u R H
  R^2*average noiseForm (mixedRows z u) + 2*R*c*average crossForm (mixedRows z u) +
    c^2*average thirdForm z

def noiseDirection (v y : E) := ‖transversePart v y‖⁻¹ • transversePart v y
def noiseRadius (z : Fin n → ℝ × ℝ) (v y : E) := residualScale z * ‖transversePart v y‖
def noiseRatio (m : ℕ) (v y : E) := ‖transversePart v y‖^2 / (4*m)

theorem noise_unit {v y : E} (hy : 0 < ‖transversePart v y‖) :
    ‖noiseDirection v y‖ = 1 := by
  rw [noiseDirection,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hy.ne']

theorem noise_vector {v y : E} (hy : 0 < ‖transversePart v y‖) (z : Fin n → ℝ × ℝ) :
    transversePart v (residualScale z • y) = noiseRadius z v y • noiseDirection v y := by
  rw [transverse_scale,noiseRadius,noiseDirection,← mul_smul,mul_assoc,mul_inv_cancel₀ hy.ne',mul_one]

theorem noise_axis {v y : E} (hv : ‖v‖ = 1) (hy : 0 < ‖transversePart v y‖)
    {z : Fin n → ℝ × ℝ} (hz : 0 < energySum z) :
    noiseRadius z v y * (√(energySum z))⁻¹ * field (noiseDirection v y) y =
      noiseRatio n v y := by
  have h : ⟪transversePart v y,y⟫_ℝ = ‖transversePart v y‖^2 := by
    rw [transverse_norm_sq hv,transversePart,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,sq ⟪v,y⟫_ℝ]
  have hs : 0 < √(energySum z) := by positivity
  rw [field,innerSL_apply_apply,real_inner_smul_left,noiseDirection,real_inner_smul_left,h,
    noiseRadius,noiseRatio]
  change ((2*(n:ℝ))⁻¹ * √(energySum z) * _) * _ * _ = _
  by_cases hn : (n:ℝ) = 0
  · simp [hn]
  field_simp
  ring

theorem read_along (z : Fin n → ℝ × ℝ) (w : E) (X : TrainingPairs E n) :
    field w (alongRows (unitRows z) X) =
      (√(energySum z))⁻¹ * ∑ i, noiseDot (z i,readPair w (X i)) := by
  simp only [alongRows,map_sum,unitRows,map_add,map_smul,smul_eq_mul,noiseDot,
    readPair,pairDot,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem noise_correction {v y : E} (hv : ‖v‖ = 1) (hy : 0 < ‖transversePart v y‖)
    {z : Fin n → ℝ × ℝ} (hz : 0 < energySum z) (X : TrainingPairs E n) :
    let w := noiseDirection v y
    let R := noiseRadius z v y
    R * (√(energySum z))⁻¹ * field w (y-alongRows (unitRows z) X) =
      returnCoeff z (readPair w ∘ X) R (noiseRatio n v y) := by
  intro w R
  have hn : (n:ℝ) ≠ 0 := by
    intro h
    have h₀ : n = 0 := by exact_mod_cast h
    subst n
    simp [energySum] at hz
  rw [map_sub,read_along,mul_sub,noise_axis hv hy hz,returnCoeff]
  congr 1
  simp only [average,mixedRows,Function.comp_apply,← energySum.eq_def]
  rw [← mul_assoc,mul_assoc R,← sq,inv_pow,sq_sqrt hz.le]
  field_simp


theorem refreshed_read {v y : E} (hv : ‖v‖ = 1) (hy : 0 < ‖transversePart v y‖)
    {z : Fin n → ℝ × ℝ} (hz : 0 < energySum z) (X : TrainingPairs E n) (i : Fin n) :
    let w := noiseDirection v y
    let R := noiseRadius z v y
    let u := readPair w ∘ X
    let c := returnCoeff z u R (noiseRatio n v y)
    readPair (R • w) (refreshRows (unitRows z) y X i) =
      R • u i + c • blockMul (z i) (z i) := by
  intro w R u c
  have hc : c = R * (√(energySum z))⁻¹ * field w (y-alongRows (unitRows z) X) :=
    (noise_correction hv hy hz X).symm
  rw [hc]
  have hs (x : E) : field (R • w) x = R * field w x := by
    simp only [field,innerSL_apply_apply,real_inner_smul_left]
    ring
  simp only [u,readPair,refreshRows,liftRows,Pi.add_apply,Prod.fst_add,Prod.snd_add,
    hs,map_add,map_smul,smul_eq_mul,Function.comp_apply]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    unitRows] <;> ring

theorem expand_block (z u : ℝ × ℝ) (R c : ℝ) :
    blockForm z (R • u + c • blockMul z z) =
      R^2*noiseForm (z,u) + 2*R*c*crossForm (z,u) + c^2*thirdForm z := by
  simp only [noiseForm,crossForm,thirdForm]
  generalize blockMul z z = a
  simp only [blockForm,pairDot,blockMul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

theorem return_stats {v y : E} (hv : ‖v‖ = 1) (hy : 0 < ‖transversePart v y‖)
    {z : Fin n → ℝ × ℝ} (hz : 0 < energySum z) (X : TrainingPairs E n) (ρ : ℝ) :
    let R := noiseRadius z v y
    let u := readPair (noiseDirection v y) ∘ X
    (residualStats v ρ z (refreshRows (unitRows z) y X)).2 =
      (1-2*ρ)*R^2 + returnForm z u R (noiseRatio n v y) := by
  intro R u
  simp only [residualStats,residual_refresh hz,noise_vector hy,refreshed_read hv hy hz,
    expand_block,norm_smul,noise_unit hy,Real.norm_eq_abs,sq_abs,mul_one]
  unfold R u
  unfold returnForm average mixedRows
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Function.comp_apply]
  ring


theorem noise_radius_eq (v y : E) (z : Fin n → ℝ × ℝ) :
    noiseRadius z v y = √(average blockEnergy z * noiseRatio n v y) := by
  have hh : 0 ≤ noiseRadius z v y := by unfold noiseRadius residualScale; positivity
  have he : noiseRadius z v y^2 = average blockEnergy z * noiseRatio n v y := by
    rw [noiseRadius,mul_pow,residualScale_sq,noiseRatio]
    ring
  rw [← he,sqrt_sq hh]

def scalarReturn (b H A L U V W : ℝ) :=
  let R := √(A * H)
  let c := H - R * L / A
  b * R^2 + (R^2*U + 2*R*c*V + c^2*W)

theorem scalar_return_identity {v y : E} (hv : ‖v‖ = 1) (hy : 0 < ‖transversePart v y‖)
    {z : Fin n → ℝ × ℝ} (hz : 0 < energySum z) (X : TrainingPairs E n) (ρ : ℝ) :
    let q := mixedRows z (readPair (noiseDirection v y) ∘ X)
    (residualStats v ρ z (refreshRows (unitRows z) y X)).2 =
      scalarReturn (1-2*ρ) (noiseRatio n v y) (average blockEnergy z) (average noiseDot q)
        (average noiseForm q) (average crossForm q) (average thirdForm z) := by
  simp only [return_stats hv hy hz,noise_radius_eq,scalarReturn,returnForm,returnCoeff]

theorem scalar_return_target (b t j : ℝ) {A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α) :
    scalarReturn b (1/(4*α)) A 0 (t/4) 0 j =
      (b+t/4)*(A/(4*α))+j/(4*α)^2 := by
  simp only [scalarReturn,mul_zero,zero_div,sub_zero,add_zero,
    sq_sqrt (by positivity : 0 ≤ A*(1/(4*α)))]
  ring

end
end GaussianComparison.Attention.Shortcut
