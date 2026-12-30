import GaussianComparison.Quant.PrefixMatch
import GaussianComparison.Quant.HaarError

namespace GaussianComparison.Quant.PrefixError
open Trajectory Variational PrefixValues PrefixMatch FieldDiscs HaarPath HaarSpace HaarMaximal
open MeasureTheory ProbabilityTheory StepGeometry
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : MetricData E) (T : E →ₗ[ℝ] E) (p : ℕ) (f : ℝ → ℝ) (j : Tag) (z t : ℝ)

def observation (i : ℕ) (v : ℕ → E) := value m T (path m f v i) p (p-i) j z t
def prediction (i : ℕ) (v : ℕ → E) := predict m T (path m f v i) p (p-i) f j z t
def error (i : ℕ) (v : ℕ → E) :=
  observation m T p f j z t i v - observation m T p f j z t 0 v -
    ∑ k ∈ Finset.range i, prediction m T p f j z t k v / clock (p-k) j

theorem history (i : ℕ) (v w : ℕ → E) (h : ∀ k < i, v k = w k) :
    error m T p f j z t i v = error m T p f j z t i w := by
  simp only [error,observation,path,history_eq m f v i h]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [prediction,prediction,history_eq m f v k (v:=w)
    (fun l hl => h l (hl.trans (Finset.mem_range.mp hk)))]

theorem measurable [MeasurableSpace E] [BorelSpace E] (hf : Measurable f) (i : ℕ) :
    Measurable (error m T p f j z t i) := by
  have h (k) := PrefixValues.measurable m T p (p-k) f hf k j z t
  exact ((h i).1.sub (h 0).1).sub (Finset.measurable_fun_sum _
    (fun k _ => (h k).2.div_const _))

theorem revealStep (v : ℕ → E) (i : ℕ) (x : E) :
    error m T p f j z t (i+1) (reveal v i x) - error m T p f j z t i v =
      observation m T p f j z t (i+1) (reveal v i x) - observation m T p f j z t i v -
        prediction m T p f j z t i v / clock (p-i) j := by
  have hh (k) (hk : k ≤ i) : prediction m T p f j z t k (reveal v i x) =
      prediction m T p f j z t k v := by
    rw [prediction,prediction,history_eq m f _ k (v:=v) (fun l hl => by simp [reveal,hl.trans_le hk])]
  have he := Finset.sum_congr (s₁:=Finset.range i) (s₂:=Finset.range i) rfl (fun k hk =>
    congrArg (fun y => y / clock (p-k) j) (hh k (Finset.mem_range.mp hk).le))
  unfold error
  rw [Finset.sum_range_succ,hh i le_rfl,he]
  have h0 : observation m T p f j z t 0 (reveal v i x) = observation m T p f j z t 0 v := rfl
  rw [h0]
  ring

variable {p z t} {i : ℕ} {v : ℕ → E}

theorem atFrame (p : ℕ) (hf : Frame m v i) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    observation m T p f j z t i v =
      FeatureState.observe (constraints m f v i) p (p-i) T j z t := by
  obtain ⟨hH,_,hw⟩ := PathBounds.constant m f v i
  have h := current m f v hf
  exact PrefixMatch.observe T p _ ⟨h.1,h.2⟩ m hH.symm hw.symm hz ht j

theorem constraints_eq {w : ℕ → E} (hv : ∀ k < i, w k = v k) :
    constraints m f w i = constraints m f v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [constraints,constraints,history_eq m f w (i+1) hv,hv i (by omega),
      ih (fun k hk => hv k (by omega))]

theorem after (p : ℕ) (hf : Frame m v i) (hq : m.q = 0) (hz : 0 ≤ z) (ht : 0 ≤ t)
    {x : E} (hx : x ∈ (constraints m f v i).S) (hn : ‖x‖ = 1) :
    observation m T p f j z t (i+1) (reveal v i x) =
      FeatureState.observe (pin (constraints m f v i) x
        ((constraints m f v i).q + f ⟪x,Q (constraints m f v i) 0⟫ • x))
        p (p-i-1) T j z t := by
  let w := reveal v i x
  have hv (k) (hk : k < i) : w k = v k := by simp [w,reveal,hk]
  have hw : w i = x := by simp [w,reveal]
  have h : Frame m w (i+1) := by
    intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|hl
    · rw [hw,hq]
      have hr := (active m f v _ _).mp hx
      exact ⟨hr.1,inner_zero_right _,hn,fun l hl => by rw [hv _ hl]; exact hr.2 _ hl⟩
    rw [hv k hl]
    have hr := hf k hl
    exact ⟨hr.1,hr.2.1,hr.2.2.1,fun l h' => by rw [hv _ (h'.trans hl)]; exact hr.2.2.2 _ h'⟩
  have hc := constraints_eq m f hv
  have hs := current m f v hf
  rw [atFrame m T f j p h hz ht,constraints,hc,hw,path,history_eq m f w i hv,hw,
    ← Nat.sub_sub]
  simp only [Trajectory.next,choose,hs.1,(hs.2 0 le_rfl).1]


structure Data (m : MetricData E) (T : E →ₗ[ℝ] E) (p : ℕ) (f : ℝ → ℝ)
    (grid : Finset ℝ) (H W B : ℝ) : Prop where
  top : m.S = ⊤
  init : m.q = 0
  large : 1 ≤ H
  upper : ∀ x, m.H x x ≤ H*‖x‖^2
  weight : ‖m.w‖^2 ≤ W*p
  sym : T.IsSymmetric
  op : ∀ x, ‖T x‖ ≤ H*‖x‖
  mono : Monotone f
  grid_mem : ∀ x, f x ∈ grid
  bound : ∀ x, |f x| ≤ B

def cost (a H W B A : ℝ) :=
  StepDrift.cost a H B (StepBounds.limit a H (max W (B^2)) A)

variable {m T f} [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis (Fin p) ℝ E) {O : Matrix (Fin p) (Fin p) ℝ}
    {grid : Finset ℝ} {H W B A u : ℝ}
    (h : Data m T p f grid H W B)

include h in
theorem sample (hi : i < p) (hd : 2 ≤ p-i) (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (ha : (p:ℝ)/(p-i:ℕ) ≤ A) (hu : 0 < u) (hu' : u < 1) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    StepCost.Fits (stdGaussian (space e hi.le)) (fun x => clock (p-i) j *
      (observation m T p f j z t (i+1) (reveal (dirs e O) i (freshCol e hi O x)) -
        observation m T p f j z t i (dirs e O)))
      (prediction m T p f j z t i (dirs e O)) (cost m.a H W B A j z t)
      (StepCost.args (p-i) grid.card u) := by
  let v := dirs e O
  let U := FreeTrace.embed e hi.le hO
  let r := constraints m f v i
  have hf := frame e m hO h.top h.init hi.le
  have hb := PathBounds.budget (Nat.zero_lt_of_lt hi) (zero_lt_one.trans_le h.large)
    h.upper h.weight h.init h.bound hf hi.le
  have hr : LinearMap.range U.toLinearMap = r.S := FreeTrace.embed_range m e hO f h.top hi.le
  have hc := current m f v hf
  have hq : ∀ y ∈ r.S, ⟪r.q,y⟫ = 0 := by
    intro y hy
    change ⟪(constraints m f v i).q,y⟫ = 0
    rw [← hc.1]
    exact PathGram.perp m f h.init hy
  have he := StepBounds.allFields U (basis e hi.le) hb h.large hd (Nat.sub_le p i)
    ha hr (fun x hx => (real_inner_comm _ _).trans (hq x hx)) h.sym h.op h.mono grid
    h.grid_mem h.bound hu hu' hz ht j
  have he' := HaarError.transfer he
  have hd' := PathBounds.constant m f v i
  have hp : prediction m T p f j z t i (dirs e O) = StepDrift.mean U r T f p (p-i) j z t :=
    PrefixMatch.mean T p _ f ⟨hc.1,hc.2⟩ hr hq _ hd'.2.2.symm hz ht j
  rw [hp,atFrame m T f j _ hf hz ht]
  have ha' (x : space e hi.le) (hx : ‖DirectionLaw.direction x‖ = 1) :
      observation m T p f j z t (i+1) (reveal (dirs e O) i (freshCol e hi O x)) =
      FeatureState.observe (post U r f (DirectionLaw.direction x)) p (p-i-1) T j z t := by
    have hh : U (DirectionLaw.direction x) ∈ r.S := hr ▸
      show U (DirectionLaw.direction x) ∈ LinearMap.range U.toLinearMap from ⟨_,rfl⟩
    rw [show freshCol e hi O x = U (DirectionLaw.direction x) from
      (FreeTrace.embed_apply e hi.le hO _).symm]
    exact after m T f j _ hf h.init hz ht hh ((U.norm_map _).trans hx)
  have hv := (DirectionLaw.uniform (basis e hi.le) (Nat.sub_pos_of_lt hi)).unit
  rw [ae_map_iff (by unfold DirectionLaw.direction; fun_prop)
    (measurableSet_eq_fun measurable_norm measurable_const)] at hv
  have heq : (fun x => clock (p-i) j *
      (FeatureState.observe (post U r f (DirectionLaw.direction x)) p (p-i-1) T j z t -
        FeatureState.observe r p (p-i) T j z t)) =ᵐ[stdGaussian (space e hi.le)]
      (fun x => clock (p-i) j *
      (observation m T p f j z t (i+1) (reveal (dirs e O) i (freshCol e hi O x)) -
        FeatureState.observe r p (p-i) T j z t)) := by
    filter_upwards [hv] with x hx
    rw [ha' x hx]
  unfold StepCost.Fits cost
  rw [← hd'.2.1]
  exact ⟨he'.lp.ae_eq heq,by rw [← integral_congr_ae heq]; exact he'.bias,
    le_trans (le_of_eq (integral_congr_ae (by filter_upwards [heq] with x hxx; rw [hxx])))
      he'.second⟩

end
end GaussianComparison.Quant.PrefixError
