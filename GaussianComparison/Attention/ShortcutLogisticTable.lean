import GaussianComparison.Attention.ShortcutAxisMLeft
import GaussianComparison.Attention.ShortcutMeshInputs
import GaussianComparison.Attention.ShortcutAxisCover
import GaussianComparison.Attention.ShortcutTransverse

/-! External interval interface for Paper VII, Appendix B. -/
namespace GaussianComparison.Attention.Shortcut
noncomputable section

/-- The remaining entries used from paper7_data/logistic.txt.
The first lower endpoint is discharged separately in the kernel. -/
structure LogisticTable : Prop where
  pos : AxisRange (shiftedAxis 1) meanTarget 0 (1/4) (-2.019) (-0.630) 0.399 1.155
  off : AxisRange (shiftedAxis 0) meanTarget 0 (1/4) (-0.064) (-0.054) 0.964 1.013
  sem : AxisRange teacherLogit trueTarget 0 (3/4) (-0.069) (-0.035) 0.936 1.040
  posRight : axialGain (shiftedAxis 1) meanTarget 0.080550 < 0.005
  offLeft : 0.01 < axialGain (shiftedAxis 0) meanTarget 0.119890
  offRight : axialGain (shiftedAxis 0) meanTarget 0.203784 < 0.005
  semLeft : 0.01 < axialGain teacherLogit trueTarget 0.575786
  semRight : axialGain teacherLogit trueTarget 0.693856 < 0.005
  transverse : TransverseNumerics

theorem positional_left : 0.01 < axialGain (shiftedAxis 1) meanTarget 0.077687 := by
  rw [show (0.077687:ℝ) = 77687/1000000 by norm_num]
  exact lt_of_lt_of_le (by norm_num : (0.01:ℝ) < 1002727277/100000000000)
    ((mesh_M_left verified_inputs).gain _ ⟨le_rfl,le_rfl⟩).1

theorem LogisticTable.checks (t : LogisticTable) : LogisticChecks := by
  have hd : (0.01:ℝ) ∈ Set.Icc (0.005:ℝ) 0.01 := ⟨by norm_num,le_rfl⟩
  exact ⟨⟨fun q h => (t.pos.slope q h).2,fun q h =>
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.399) (t.pos.step q h _ hd).1,
    positional_left,t.posRight⟩,
    ⟨fun q h => (t.off.slope q h).2,fun q h =>
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.964) (t.off.step q h _ hd).1,
    t.offLeft,t.offRight⟩,
    ⟨fun q h => (t.sem.slope q h).2,fun q h =>
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.936) (t.sem.step q h _ hd).1,
    t.semLeft,t.semRight⟩⟩

theorem LogisticTable.basins (t : LogisticTable)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v : E}
    (h : Axes u v) {α : ℝ} (ha : α ∈ Set.Icc (2:ℝ) 4) :
    ∃ M N S : ℝ, BasinData u v (0.01/α) M N S ∧ SpectrumBounds u v (0.01/α) M S :=
  logistic_of_integrals h ha t.checks t.transverse
end
end GaussianComparison.Attention.Shortcut
