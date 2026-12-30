import GaussianComparison.Quant.Variational
import GaussianComparison.Quant.FreshDirection

/-! A measurable realisation of the shifted targets along a revealed prefix. -/
namespace GaussianComparison.Quant.Trajectory
open Variational MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure State (E : Type*) where
  target : ℝ → E
  inv : ℝ → E → E
  fixed : E

def initial (m : MetricData E) : State E := ⟨Q m,fun z => M m z,m.q⟩

def choose (rd : ℝ → ℝ) (s : State E) (u : E) := rd ⟪u,s.target 0⟫

def next (rd : ℝ → ℝ) (s : State E) (u : E) : State E where
  target z := s.target z +
    ((choose rd s u - ⟪u,s.target z⟫)/⟪u,s.inv z u⟫) • s.inv z u
  inv z y := s.inv z y - (⟪u,s.inv z y⟫/⟪u,s.inv z u⟫) • s.inv z u
  fixed := s.fixed + choose rd s u • u

def path (m : MetricData E) (rd : ℝ → ℝ) (u : ℕ → E) : ℕ → State E
  | 0 => initial m
  | i+1 => next rd (path m rd u i) (u i)

def constraints (m : MetricData E) (rd : ℝ → ℝ) (u : ℕ → E) : ℕ → MetricData E
  | 0 => m
  | i+1 => pin (constraints m rd u i) (u i) (path m rd u (i+1)).fixed

variable (m : MetricData E) (rd : ℝ → ℝ) (u : ℕ → E)

theorem history_eq (i : ℕ) {v : ℕ → E} (h : ∀ j < i, u j = v j) :
    path m rd u i = path m rd v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [path,path,ih (fun j hj => h j (by omega)),h i (by omega)]

theorem active (i : ℕ) (y : E) : y ∈ (constraints m rd u i).S ↔
    y ∈ m.S ∧ ∀ j < i, ⟪u j,y⟫ = 0 := by
  induction i with
  | zero => simp [constraints]
  | succ i ih =>
    change (y ∈ (constraints m rd u i).S ∧ ⟪u i,y⟫ = 0) ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨hy,hh⟩,hi⟩
      refine ⟨hy,fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
      · exact hi
      exact hh j hlt
    · exact fun h => ⟨⟨h.1,fun j hj => h.2 j (by omega)⟩,h.2 i (by omega)⟩

theorem sum_fixed (i : ℕ) : (path m rd u i).fixed =
    m.q + ∑ j ∈ Finset.range i, choose rd (path m rd u j) (u j) • u j := by
  induction i with
  | zero => simp [path,initial]
  | succ i ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih]
    rfl

def Frame (m : MetricData E) (u : ℕ → E) (i : ℕ) :=
  ∀ j < i, u j ∈ m.S ∧ ⟪u j,m.q⟫ = 0 ∧ ‖u j‖ = 1 ∧
    ∀ k < j, ⟪u k,u j⟫ = 0

theorem orthogonal {i : ℕ} (h : Frame m u (i+1)) :
    ⟪u i,(path m rd u i).fixed⟫ = 0 := by
  have hi := h i (by omega)
  rw [sum_fixed,inner_add_right,hi.2.1,zero_add,inner_sum]
  exact Finset.sum_eq_zero fun j hj => by
    rw [real_inner_smul_right,real_inner_comm,hi.2.2.2 j (Finset.mem_range.mp hj),mul_zero]

theorem current {i : ℕ} (h : Frame m u i) :
    (path m rd u i).fixed = (constraints m rd u i).q ∧
    ∀ z ≥ 0, (path m rd u i).target z = Q (constraints m rd u i) z ∧
      ∀ y, (path m rd u i).inv z y = M (constraints m rd u i) z y := by
  induction i with
  | zero => exact ⟨rfl,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩
  | succ i ih =>
    obtain ⟨hq,he⟩ := ih (fun j hj => h j (by omega))
    have hi := h i (by omega)
    have hu := (active m rd u i (u i)).mpr ⟨hi.1,hi.2.2.2⟩
    have hn : u i ≠ 0 := norm_ne_zero_iff.mp (hi.2.2.1.trans_ne one_ne_zero)
    let s := path m rd u i
    let x := s.fixed + choose rd s (u i) • u i
    have hx : x - (constraints m rd u i).q ∈ (constraints m rd u i).S := by
      rw [← hq,show x - s.fixed = _ from add_sub_cancel_left _ _]
      exact Submodule.smul_mem _ _ hu
    have hc : ⟪u i,x⟫ = choose rd s (u i) := by
      unfold x s
      rw [inner_add_right,orthogonal m rd u h,real_inner_smul_right,real_inner_self_eq_norm_sq,
        hi.2.2.1,one_pow,mul_one,zero_add]
    refine ⟨rfl,fun z hz => ⟨?_,fun y => ?_⟩⟩
    · have hh := (update _ hz hu hn hx).1
      rw [hc] at hh
      simp only [path,next,(he z hz).1,(he z hz).2]
      exact hh.symm
    · simp only [path,next,(he z hz).2]
      exact (Variational.eliminate _ hz hu hn x y).symm

theorem fixed_norm {i : ℕ} (h : Frame m u i) :
    ‖(path m rd u i).fixed‖^2 = ‖m.q‖^2 +
      ∑ j ∈ Finset.range i, (choose rd (path m rd u j) (u j))^2 := by
  induction i with
  | zero => simp [path,initial]
  | succ i ih =>
    have hi := h i (by omega)
    have hh := ih (fun j hj => h j (by omega))
    simp only [path,next,Finset.sum_range_succ,norm_add_sq_real,hh,real_inner_smul_right,
      real_inner_comm (u i) (path m rd u i).fixed,orthogonal m rd u h,
      norm_smul,Real.norm_eq_abs,hi.2.2.1,mul_one,sq_abs]
    ring

theorem constraint {i : ℕ} (h : Frame m u i) {j : ℕ} (hj : j < i) :
    ⟪u j,(path m rd u i).fixed⟫ = choose rd (path m rd u j) (u j) := by
  have h1 := h j hj
  rw [sum_fixed,inner_add_right,h1.2.1,zero_add,inner_sum,Finset.sum_eq_single_of_mem j
    (Finset.mem_range.mpr hj)]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,h1.2.2.1,one_pow,mul_one]
  intro k hk hne
  rw [real_inner_smul_right]
  rcases lt_or_gt_of_ne hne with h'|h'
  · rw [real_inner_comm,h1.2.2.2 _ h',mul_zero]
  rw [(h k (Finset.mem_range.mp hk)).2.2.2 _ h',mul_zero]

theorem decisions {i : ℕ} (h : Frame m u i) {j : ℕ} (hj : j < i)
    {z : ℝ} (hz : 0 ≤ z) :
    ⟪u j,(path m rd u i).target z⟫ = choose rd (path m rd u j) (u j) := by
  obtain ⟨hq,ht⟩ := current m rd u h
  have h1 := ((active m rd u i _).mp (feasible (constraints m rd u i) hz)).2 j hj
  rw [inner_sub_right,← hq,constraint m rd u h hj] at h1
  rw [(ht z hz).1]
  exact sub_eq_zero.mp h1

variable [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]

theorem measurable (hr : Measurable rd) (b : Ω → ℕ → E) (i : ℕ)
    (hb : ∀ j < i, Measurable (fun ω => b ω j)) :
    Measurable (fun ω => (path m rd (b ω) i).fixed) ∧
    ∀ z, Measurable (fun ω => (path m rd (b ω) i).target z) ∧
      ∀ y : Ω → E, Measurable y → Measurable (fun ω => (path m rd (b ω) i).inv z (y ω)) := by
  induction i with
  | zero =>
    exact ⟨measurable_const,fun z => ⟨measurable_const,fun _ hy =>
      (M m z).continuous_of_finiteDimensional.measurable.comp hy⟩⟩
  | succ i ih =>
    obtain ⟨h1,h2⟩ := ih (fun j hj => hb j (by omega))
    have hu := hb i (by omega)
    have hc : Measurable (fun ω => choose rd (path m rd (b ω) i) (b ω i)) :=
      hr.comp (hu.inner (h2 0).1)
    refine ⟨h1.add (hc.smul hu),fun z => ?_⟩
    have hv := (h2 z).2 _ hu
    have hd : Measurable (fun ω => ⟪b ω i,(path m rd (b ω) i).inv z (b ω i)⟫) := hu.inner hv
    exact ⟨(h2 z).1.add (((hc.sub (hu.inner (h2 z).1)).div hd).smul hv),
      fun y hy => ((h2 z).2 _ hy).sub (((hu.inner ((h2 z).2 y hy)).div hd).smul hv)⟩

end
end GaussianComparison.Quant.Trajectory
