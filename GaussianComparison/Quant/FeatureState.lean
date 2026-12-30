import GaussianComparison.Quant.PathBounds
import GaussianComparison.Quant.FieldDiscs

namespace GaussianComparison.Quant.FeatureState
open Variational PathBounds ShiftSpectrum ShiftFeature FeatureLimit FieldDiscs
open Filter Topology Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : MetricData E} {p d : ℕ} {H W A a : ℝ}

abbrev Values := Tag → ℝ → ℝ → ℝ

def observe (m : MetricData E) (p d : ℕ) (T : E →ₗ[ℝ] E) : Values
  | .R,z,_ => TraceStep.total m LinearMap.id z/d
  | .J,z,_ => TraceStep.total m T z/d
  | .L,z,_ => energy m p z
  | .B,_,_ => ‖m.q‖^2/p
  | .K,z,y => TestKernel.K m T p z y

def Represents (a A : ℝ) (X : Values) :=
  ∀ j, ∃ L : FeatureLimit.Form a, Bounded L A ∧
    ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), field L z y = X j z y

def C (a H W A : ℝ) :=
  max (A*(1/a*max 1 H)) (max (4*H*W + cap a H W)
    (max W (8*H*(cap a H W + W))))

theorem enlarge {c : ℝ} {L : FeatureLimit.Form a} (h : Bounded L c) (hc : c ≤ A) :
    Bounded L A := fun x y => (h x y).trans (by gcongr)

theorem finite (h : Budget m p H W) (hd : Module.finrank ℝ E = p)
    (T : E →ₗ[ℝ] E) (ht : ∀ x, ‖T x‖ ≤ H*‖x‖) (ha : (p:ℝ)/d ≤ A) :
    Represents m.a (C m.a H W A) (observe m p d T) := by
  let D := make m hd
  have hp : 0 < (p:ℝ) := by exact_mod_cast h.hp
  have hh := h.hh
  have h0 := m.pos
  have hw : 0 ≤ W := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h.weight) hp
  obtain ⟨h1,h2⟩ := bounds h
  have h3 : ‖Q m 0‖^2/p ≤ cap m.a H W := (div_le_iff₀ hp).mpr h2
  have h4 : ‖m.w‖^2/p ≤ W := (div_le_iff₀ hp).mpr h.weight
  have aux (F : E →ₗ[ℝ] E) (hf : ∀ x, ‖F x‖ ≤ max 1 H*‖x‖) :
      ∃ L : FeatureLimit.Form m.a, Bounded L (C m.a H W A) ∧
      ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), field L z y = ((TraceStep.total m F z/d):ℝ) := by
    obtain ⟨L,hL,hv⟩ := FeatureLinear.trace D F hf d
    refine ⟨L,enlarge hL (le_trans ?_ (le_max_left ..)),fun z hz y _ => hv z hz y⟩
    rw [show (p:ℝ)*(1/m.a*max 1 H/d) = (p:ℝ)/d*(1/m.a*max 1 H) by ring]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  intro j
  cases j
  · exact aux LinearMap.id (fun x => le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
  · exact aux T (fun x => (ht x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  · obtain ⟨L,hL,hv⟩ := FeatureLinear.loss D
    exact ⟨L,enlarge hL (le_trans ((add_le_add h1 h3).trans (le_max_left ..)) (le_max_right ..)),
      fun z hz y _ => hv z hz y⟩
  · let c := ‖m.q‖^2/(p:ℝ)
    have hc : c ≤ W := (div_le_iff₀ hp).mpr h.fixed
    refine ⟨FeatureLinear.linForm D c 0 0,FeatureLinear.bound D c 0 0 ?_,fun z hz y _ => ?_⟩
    · simp only [Pi.zero_apply,abs_zero,add_zero,Finset.sum_const_zero,
        abs_of_nonneg (show 0 ≤ c by unfold c; positivity)]
      exact ((hc.trans (le_max_left ..)).trans (le_max_right ..)).trans (le_max_right ..)
    rw [FeatureLinear.evaluate D _ _ _ hz]
    simp [observe,c]
  obtain ⟨L,hL,hv⟩ := FeatureTest.kernel D T hh.le ht
  refine ⟨L,enlarge hL ?_,hv⟩
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  have he : (‖Q m 0‖+‖m.w‖)^2/p ≤ 2*(cap m.a H W + W) := by
    refine (div_le_div_of_nonneg_right (show (‖Q m 0‖+‖m.w‖)^2 ≤
      2*(‖Q m 0‖^2+‖m.w‖^2) by nlinarith [sq_nonneg (‖Q m 0‖-‖m.w‖)]) hp.le).trans ?_
    rw [mul_div_assoc,add_div]
    gcongr
  rw [mul_div_assoc H]
  linarith [mul_le_mul_of_nonneg_left he hh.le]

def xArg {α : Type*} [Zero α] (j : Tag) (z : α) : α :=
  match j with | .B => 0 | _ => z
def yArg {α : Type*} [Zero α] (j : Tag) (y : α) : α :=
  match j with | .K => y | _ => 0
def Proper (X : Values) :=
  ∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), X j (xArg j z) (yArg j y) = X j z y

theorem observed (m : MetricData E) (p d : ℕ) (T : E →ₗ[ℝ] E) :
    Proper (observe m p d T) := by
  intro j z hz y hy
  cases j <;> rfl

theorem limit {X : ℕ → Values} {Y : Values}
    (h : ∀ n, Represents a A (X n)) (hp : ∀ n, Proper (X n))
    (ht : ∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), Tendsto (fun n => X n j z y) atTop (𝓝 (Y j z y))) :
    Represents a A Y ∧ Proper Y := by
  constructor
  · intro j
    choose L hl he using fun n => h n j
    refine FeatureLimit.extension (X:=fun z y => Y j z y) hl ?_
    intro z hz y hy
    exact ((Complex.continuous_ofReal.tendsto _).comp (ht j z hz y hy)).congr'
      (Eventually.of_forall fun n => (he n z hz y hy).symm)
  intro j z hz y hy
  have h1 : 0 ≤ xArg j z := by cases j <;> simp [xArg,hz]
  have h2 : 0 ≤ yArg j y := by cases j <;> simp [yArg,hy]
  exact tendsto_nhds_unique ((ht j _ h1 _ h2).congr'
    (Eventually.of_forall fun n => hp n j z hz y hy)) (ht j z hz y hy)

def extend (L : Tag → FeatureLimit.Form a) : DriftFields.State :=
  ⟨fun z => field (L .R) z 0,fun z => field (L .J) z 0,fun z => field (L .L) z 0,
    field (L .B) 0 0,field (L .K)⟩

theorem eval (L : Tag → FeatureLimit.Form a) (j : Tag) (z y : ℂ) :
    read (extend L) (j,z,y) = field (L j) (xArg j z) (yArg j y) := by cases j <;> rfl

theorem realise {X : Values} (h : Represents a A X) (hp : Proper X) :
    ∃ L : Tag → FeatureLimit.Form a, (∀ j, Bounded (L j) A) ∧
      ∀ j, ∀ z ≥ (0:ℝ), ∀ y ≥ (0:ℝ), read (extend L) (j,z,y) = X j z y := by
  choose L hl hv using h
  refine ⟨L,hl,fun j z hz y hy => ?_⟩
  have h1 : 0 ≤ xArg j z := by cases j <;> simp [xArg,hz]
  have h2 : 0 ≤ yArg j y := by cases j <;> simp [yArg,hy]
  rw [← hp j z hz y hy,← hv j _ h1 _ h2,eval]
  cases j <;> simp [xArg,yArg]
end
end GaussianComparison.Quant.FeatureState
