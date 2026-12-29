import GaussianComparison.Attention.ShortcutInsertion

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory Module Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def powerQuery (v u : E) (d r : ℝ) (f : TrainingPairs E n → E)
    (s : Finset (Fin n)) (i : ℕ) (X : TrainingPairs E n) :=
  let Y := omitRows s X
  (linearStep (sampleDesign v d Y) r u)^[i] (f Y)

theorem linear_design_cont (v u : E) (d r : ℝ) {w : TrainingPairs E n → E} (h : Continuous w) :
    Continuous (fun X => linearStep (sampleDesign v d X) r u (w X)) := by
  have ht := target_cont v
  open ContinuousLinearMap in
    simp only [linearStep,empHess,sub_apply,smul_apply,add_apply,sum_apply,id_apply,
      Example.hess,sym_apply,Example.p,Example.total,Example.weighted,sampleDesign,gaussianExample]
  fun_prop

theorem sign_design_cont (v : E) (d : ℝ) :
    Continuous (fun X : TrainingPairs E n => signColumn (sampleDesign v d X)) := by
  have ht := target_cont v
  simp only [signColumn,signRow,Example.cross,Example.p,Example.total,Example.weighted,
    sampleDesign,gaussianExample]
  fun_prop

theorem query_cont (v u : E) (d r : ℝ) {f : TrainingPairs E n → E} (hf : Continuous f)
    (s : Finset (Fin n)) (i : ℕ) : Continuous (powerQuery v u d r f s i) := by
  have hi (k : ℕ) : Continuous (fun X => (linearStep (sampleDesign v d X) r u)^[k] (f X)) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact linear_design_cont v u d r ih
  have ho : Continuous (omitRows (E := E) s) := by
    apply continuous_pi
    intro j
    by_cases hj : j ∈ s <;> simp only [omitRows,hj,↓reduceIte] <;> fun_prop
  exact (hi i).comp ho

theorem query_probability [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v u : E) (d r : ℝ) {f : TrainingPairs E n → E} (hf : Continuous f) (hn : 0 < n) :
    (sampleLaw (tokenLaw E) n).real {X | ¬ ReadPrefix (powerQuery v u d r f) X} ≤
      2004/(n:ℝ)^4 :=
  deleted_prefix_probability hn _ (fun s i => (query_cont v u d r hf s i).measurable)
    (fun s i X Y => by simp only [powerQuery,omit_splice])


structure DeleteSeed (f : TrainingPairs E n → E) (X : TrainingPairs E n) (C : ℝ) : Prop where
  size : 2 ≤ C
  full : ‖f X‖ ≤ C
  reduced : ∀ s, ‖f (omitRows s X)‖ ≤ C
  small : ∀ s, ‖f X-f (omitRows s X)‖ ≤ √((s.card:ℝ)/n)

omit [InnerProductSpace ℝ E] in
theorem fixed_delete_seed {x : E} {C : ℝ} (hc : 2 ≤ C) (hx : ‖x‖ ≤ C) (X : TrainingPairs E n) :
    DeleteSeed (fun _ => x) X C :=
  ⟨hc,hx,fun _ => hx,fun _ => by simp; positivity⟩

theorem signed_delete_seed (v : E) (d : ℝ) {X : TrainingPairs E n} {C : ℝ}
    (hc : 2 ≤ C) (hn : 0 < n) (h : FieldBound X 1.14)
    (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2) :
    DeleteSeed (fun Y => signColumn (sampleDesign v d Y)) X C := by
  have hi := (sign_bounds v h hn hg).1
  have ht : ‖signColumn (sampleDesign v d X)‖ ≤ 1 := by nlinarith
  refine ⟨hc,by linarith,?_,fun s => sign_removed v d s hn h hg⟩
  intro s
  have hu : √((s.card:ℝ)/n) ≤ 1 := by
    rw [sqrt_le_iff]
    rw [one_pow]
    exact ⟨by norm_num,(div_le_one (by positivity)).mpr (by exact_mod_cast card_finset_fin_le s)⟩
  have he := sign_removed v d s hn h hg
  rw [norm_sub_rev] at he
  linarith only [hc,ht,hu,he,norm_sub_norm_le (signColumn (sampleDesign v d (omitRows s X)))
    (signColumn (sampleDesign v d X))]


theorem sample_deleted_path (v u g : E) (d r L : ℝ) {X : TrainingPairs E n} {C : ℝ}
    {f : TrainingPairs E n → E} (hc : DeleteSeed f X C) (hu : ‖u‖ ≤ 1) (hg' : ‖g‖ ≤ 1)
    (h : FieldBound X 1.14) (hg : ∀ i, |gramWeight d (X i)-1/2| ≤ 0.001/2)
    (ht : ReadPrefix (powerQuery v u d r f) X) {s : Finset (Fin n)} (hs : s.Nonempty) :
    DeletedPath (linearStep (sampleDesign v d X) r u)
      (linearStep (sampleDesign v d (omitRows s X)) r u) L
      (f X) (f (omitRows s X)) (selectedNorm (sampleDesign v d X) s g)
      (deletePrefix ((s.card:ℝ)/n)) (36*deleteRadius ((s.card:ℝ)/n)) 3 C := by
  have hp := Finset.card_pos.mpr hs
  have hl := card_finset_fin_le s
  have hn := hp.trans_le hl
  have hd := delete_log_ge (show 0 < (s.card:ℝ)/n by positivity)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hl))
  have hr : 0 ≤ deleteRadius ((s.card:ℝ)/n) := sqrt_nonneg _
  let D := linearStep (sampleDesign v d (omitRows s X)) r u
  let y := f (omitRows s X)
  have hi (z : E) (hz : ‖z‖ ≤ 1) (i : ℕ) (hk : i ≤ deletePrefix ((s.card:ℝ)/n)) :
      selectedNorm (sampleDesign v d X) s z (flight D L i y) ≤
        6*deleteRadius ((s.card:ℝ)/n)*‖flight D L i y‖ := by
    rw [flight_linear,selected_scale,norm_smul,Real.norm_eq_abs,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (shifted_read_prefix v z d hz ht hs hk) (abs_nonneg _)
  refine ⟨by positivity,by linarith [hc.size],by norm_num,hc.full,hc.reduced s,?_,
    selected_lip (by norm_num) (shifted_stack_three v g d hg' h) s,?_,?_⟩
  · apply (hc.small s).trans
    have hh : √((s.card:ℝ)/n) ≤ deleteRadius ((s.card:ℝ)/n) :=
      sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hd)
    linarith only [hh,hr,mul_le_mul_of_nonneg_left hc.size hr]
  · intro i hk
    exact (hi g hg' i hk).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · intro i hk
    refine (insertion_bound v u _ d r s hn hu h hg).trans ?_
    linarith only [hi u hu i hk.le]

end
end GaussianComparison.Attention.Shortcut
