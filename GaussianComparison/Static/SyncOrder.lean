import GaussianComparison.Static.Ultra
import GaussianComparison.Static.ScalarGG

/-! Synchronization: jointly sampled scalar overlaps cannot cross.
The two-coordinate sums are Gram arrays too, so their ultrametricity
rules out the triangle that a crossing would produce. -/
open MeasureTheory Matrix Finset Filter Topology
noncomputable section
namespace GaussianComparison.Static.Sync

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {r : ℕ} {Λ : Fin r → ℕ → ℕ → Ω → ℝ}

def vec (Λ : Fin r → ℕ → ℕ → Ω → ℝ) (i j : ℕ) (ω : Ω) : Fin r → ℝ := fun k => Λ k i j ω

lemma mvec (h : ScalarGG P Λ) (i j : ℕ) : Measurable (vec Λ i j) :=
  Measurable.of_eval fun _ => h.meas _ _ _

private lemma project (h : ScalarGG P Λ) {f : (Fin r → ℝ) → ℝ} (hf : Measurable f) (hf0 : f 0 = 0) :
    GGArray P (fun i j ω => f (vec Λ i j ω)) := by
  refine ⟨fun i j => hf.comp (mvec h i j), fun i j ω => congrArg f (funext fun k => h.symm k i j ω), ?_, ?_⟩
  · intro a b
    let F := fun (w : Fin r → ℕ → ℕ → ℝ) (i j : ℕ) => f (fun k => w k i j)
    have hF : Measurable F := Measurable.of_eval fun i => Measurable.of_eval fun j =>
      hf.comp (show Measurable fun w : Fin r → ℕ → ℕ → ℝ => fun k => w k i j by fun_prop)
    have hm : ∀ σ : ℕ → ℕ, Measurable fun ω k i l => Λ k (σ i) (σ l) ω :=
      fun σ => Measurable.of_eval fun k => Measurable.of_eval fun i =>
        Measurable.of_eval fun l => h.meas _ _ _
    have e := congrArg (fun μ : Measure (Fin r → ℕ → ℕ → ℝ) => μ.map F) (h.exch a b)
    rw [Measure.map_map hF (hm (Equiv.swap a b)),
      Measure.map_map hF (show Measurable (fun ω k i l => Λ k i l ω) from hm id)] at e
    exact e
  · rintro s hs φ hφ ⟨C,hC⟩ ψ hψ ⟨D,hD⟩
    let F := fun (w : Fin r → Fin s → Fin s → ℝ) (i j : Fin s) => f (fun k => w k i j)
    have hF : Measurable F := Measurable.of_eval fun i => Measurable.of_eval fun j =>
      hf.comp (show Measurable fun w : Fin r → Fin s → Fin s → ℝ => fun k => w k i j by fun_prop)
    have e := h.gg s hs (fun w => φ (F w)) (hφ.comp hF) ⟨C, fun _ => hC _⟩
      (fun x => ψ (f x)) (hψ.comp hf) ⟨D, fun _ => hD _⟩
    have eq : ∀ ω, F (resArrs Λ s ω) = resArr (fun i j ω => f (vec Λ i j ω)) s ω := by
      intro ω; funext i j
      by_cases hij : i = j
      · simpa [F, resArrs, resArr, hij] using (show f (fun _ => 0) = 0 from hf0)
      · simp [F, resArrs, resArr, hij]; rfl
    simp only [eq] at e
    exact e

variable [IsProbabilityMeasure P]

private lemma tri {z : ℕ → ℕ → Ω → ℝ} (h : GGArray P z)
    (diag : ∃ c, 0 < c ∧ ∀ i ω, z i i ω = c)
    (ps : ∀ n ω, (Matrix.of fun i j : Fin n => z i j ω).PosSemidef) :
    ∀ᵐ ω ∂P, (z 0 2 ω < z 0 1 ω → z 1 2 ω = z 0 2 ω) ∧
      (z 0 1 ω < z 0 2 ω → z 1 2 ω = z 0 1 ω) ∧
      (z 1 2 ω < z 0 1 ω → z 0 2 ω = z 1 2 ω) := by
  obtain ⟨c,hc,hd⟩ := diag
  have ha : ∀ᵐ ω ∂P, Dup.arr z ω ∈ (Dup.law P z).support :=
    ae_of_ae_map (show AEMeasurable (Dup.arr z) P from (measurable_arr h).aemeasurable)
      (show ∀ᵐ w ∂Dup.law P z, w ∈ (Dup.law P z).support from Measure.support_mem_ae)
  filter_upwards [ha] with ω hw
  have sym : ∀ i j, Dup.arr z ω i j = Dup.arr z ω j i := fun i j => h.symm i j ω
  refine ⟨Dup.ultra_support h hc hd ps hw sym, ?_, ?_⟩
  · have u := Dup.ultra_support h hc hd ps (Dup.swap_support h hw 1 2) (fun _ _ => sym _ _)
    simpa [Dup.sw, Dup.arr, Equiv.swap_apply_def, h.symm 2 1] using u
  · have u := Dup.ultra_support h hc hd ps (Dup.swap_support h hw 0 1) (fun _ _ => sym _ _)
    simpa [Dup.sw, Dup.arr, Equiv.swap_apply_def, h.symm 1 0] using u

private lemma no_cross (h : ScalarGG P Λ) (j k : Fin r) :
    ∀ᵐ ω ∂P, Λ j 0 2 ω < Λ j 0 1 ω → Λ k 0 1 ω < Λ k 0 2 ω → False := by
  have uj := tri (project h (measurable_pi_apply j) rfl) (h.diag j) (h.psd j)
  have uk := tri (project h (measurable_pi_apply k) rfl) (h.diag k) (h.psd k)
  obtain ⟨a,ha,da⟩ := h.diag j
  obtain ⟨b,hb,db⟩ := h.diag k
  have us := tri (project h ((measurable_pi_apply j).add (measurable_pi_apply k)) (zero_add _))
    ⟨a+b, add_pos ha hb, fun i ω => congrArg₂ (· + ·) (da i ω) (db i ω)⟩
    (fun n ω => (h.psd j n ω).add (h.psd k n ω))
  filter_upwards [uj,uk,us] with ω hj hk hs
  simp only [Pi.add_apply, vec] at hj hk hs
  intro ej ek
  have h1 := hj.1 ej
  have h2 := hk.2.1 ek
  linarith [hs.2.2 (by linarith)]

-- GG at s = 2 gives at least half the product mass to each rectangle.
private lemma rectangle (h : ScalarGG P Λ) {A B : Set (Fin r → ℝ)}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (pa : 0 < P.real (vec Λ 0 1 ⁻¹' A)) (pb : 0 < P.real (vec Λ 0 1 ⁻¹' B)) :
    0 < P.real ((vec Λ 0 1 ⁻¹' A) ∩ (vec Λ 0 2 ⁻¹' B)) := by
  let F := fun (w : Fin r → Fin 2 → Fin 2 → ℝ) (j : Fin r) => w j 0 1
  have hF : Measurable F := by unfold F; fun_prop
  have hg := h.gg 2 le_rfl ((F ⁻¹' A).indicator 1) (measurable_one.indicator (ha.preimage hF))
    ⟨1, fun w => by unfold Set.indicator; split_ifs <;> simp⟩
    (B.indicator 1) (measurable_one.indicator hb)
    ⟨1, fun x => by unfold Set.indicator; split_ifs <;> simp⟩
  have e : ∀ ω, (F ⁻¹' A).indicator (1 : (Fin r → Fin 2 → Fin 2 → ℝ) → ℝ) (resArrs Λ 2 ω) =
      (vec Λ 0 1 ⁻¹' A).indicator 1 ω := by
    intro ω
    have ef : F (resArrs Λ 2 ω) = vec Λ 0 1 ω := by funext j; simp [F, resArrs, vec]
    by_cases hw : vec Λ 0 1 ω ∈ A
    · rw [Set.indicator_of_mem (show resArrs Λ 2 ω ∈ F ⁻¹' A from (show F (resArrs Λ 2 ω) ∈ A by rw [ef]; exact hw)),
        Set.indicator_of_mem (show ω ∈ vec Λ 0 1 ⁻¹' A from hw)]; rfl
    · rw [Set.indicator_of_notMem (show resArrs Λ 2 ω ∉ F ⁻¹' A from fun e => hw (ef ▸ (show F (resArrs Λ 2 ω) ∈ A from e))),
        Set.indicator_of_notMem (show ω ∉ vec Λ 0 1 ⁻¹' A from hw)]
  have e' : ∀ (i : ℕ) ω, B.indicator (1 : (Fin r → ℝ) → ℝ) (fun j => Λ j 0 i ω) =
      (vec Λ 0 i ⁻¹' B).indicator 1 ω := by
    intro i ω; rfl
  have hA := ha.preimage (mvec h 0 1)
  simp only [e,e',integral_ind_mul hA (hb.preimage (mvec h 0 _)), integral_indicator_one hA,
    integral_indicator_one (hb.preimage (mvec h 0 1))] at hg
  rw [hg]
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => measureReal_nonneg))

/-- The support of the vector overlap law is totally ordered coordinatewise. -/
theorem ordered (h : ScalarGG P Λ) {x y : Fin r → ℝ}
    (hx : x ∈ (P.map (vec Λ 0 1)).support) (hy : y ∈ (P.map (vec Λ 0 1)).support)
    (j k : Fin r) (hj : y j < x j) : y k ≤ x k := by
  by_contra! hk
  obtain ⟨a,hya,hxa⟩ := exists_between hj
  obtain ⟨b,hxb,hyb⟩ := exists_between hk
  let A := {w : Fin r → ℝ | a < w j ∧ w k < b}
  let B := {w : Fin r → ℝ | w j < a ∧ b < w k}
  have ha : IsOpen A := (isOpen_lt continuous_const (continuous_apply j)).inter
    (isOpen_lt (continuous_apply k) continuous_const)
  have hb : IsOpen B := (isOpen_lt (continuous_apply j) continuous_const).inter
    (isOpen_lt continuous_const (continuous_apply k))
  have pa := (Measure.mem_support_iff_forall _).mp hx A (ha.mem_nhds ⟨hxa,hxb⟩)
  have pb := (Measure.mem_support_iff_forall _).mp hy B (hb.mem_nhds ⟨hya,hyb⟩)
  rw [Measure.map_apply (mvec h _ _) ha.measurableSet] at pa
  rw [Measure.map_apply (mvec h _ _) hb.measurableSet] at pb
  have pos := rectangle h ha.measurableSet hb.measurableSet (ENNReal.toReal_pos pa.ne' (measure_ne_top _ _))
    (ENNReal.toReal_pos pb.ne' (measure_ne_top _ _))
  have bad := no_cross h j k
  rw [ae_iff] at bad
  have hz : P ((vec Λ 0 1 ⁻¹' A) ∩ (vec Λ 0 2 ⁻¹' B)) = 0 := by
    refine measure_mono_null ?_ bad
    intro ω hw hω
    exact hω (lt_trans hw.2.1 hw.1.1) (lt_trans hw.1.2 hw.2.2)
  simp [measureReal_def, hz] at pos

end GaussianComparison.Static.Sync
