import GaussianComparison.Quant.Profile
import GaussianComparison.Quant.Consistency

/-! A compact metrisable closure of the bounded finite profiles. -/
namespace GaussianComparison.Quant.ProfileSpace
open Profile BlockData Finset Set Filter Topology
noncomputable section
variable {a h v : ℝ}
abbrev Index := ℕ ⊕ ℚ ⊕ ℚ ⊕ (ℚ × ℚ)

def coord (A : Data a h v) : Index → ℝ
  | .inl j => spec A.l (fun x => x^j)
  | .inr (.inl q) => J A.l A.T |(q:ℝ)|
  | .inr (.inr (.inl q)) => L A.l A.w |(q:ℝ)|
  | .inr (.inr (.inr (q,r))) => K A.l A.T A.w |(q:ℝ)| |(r:ℝ)|

def cap (a h : ℝ) : Index → ℝ
  | .inl j => h^j
  | .inr (.inl _) => h/a
  | .inr (.inr _) => h

theorem bounded (A : Data a h v) (i : Index) : |coord A i| ≤ cap a h i := by
  rcases i with j|q|q|⟨q,r⟩
  · have hp : (0:ℝ) < Fintype.card A.P := by positivity
    have hl (i) := (A.pos.trans_le (A.low i)).le
    simp only [coord,spec,avg,cap]
    rw [abs_of_nonneg (div_nonneg (sum_nonneg fun i _ => pow_nonneg (hl i) _) hp.le),
      div_le_iff₀ hp]
    exact (sum_le_sum (s:=univ) fun i _ => pow_le_pow_left₀ (hl i) (A.high i) j).trans_eq
      (by simp [mul_comm])
  · have he := trace_bound A (abs_nonneg (q:ℝ))
    rw [coord,abs_of_nonneg he.1]; exact he.2
  · have he := fit_bound A (abs_nonneg (q:ℝ))
    rw [coord,abs_of_nonneg he.1]; exact he.2
  exact kernel_bound A (abs_nonneg _) (abs_nonneg _)

def space (a h v : ℝ) := closure (Set.range (coord (a:=a) (h:=h) (v:=v)))

theorem compact (a h v : ℝ) : IsCompact (space a h v) := by
  have hc := isCompact_univ_pi (fun i => isCompact_Icc (a:= -cap a h i) (b:=cap a h i))
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨A,rfl⟩ i _
  exact abs_le.mp (bounded A i)

instance (a h v : ℝ) : CompactSpace (space a h v) := isCompact_iff_compactSpace.mp (compact a h v)

def point (A : Data a h v) : space a h v := ⟨coord A,subset_closure (Set.mem_range_self A)⟩

theorem dense (a h v : ℝ) : DenseRange (point (a:=a) (h:=h) (v:=v)) := by
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

theorem repeatable (A : Data a h v) (n : ℕ) :
    ∃ B : Data a h v, n ≤ dim B ∧ point B = point A := by
  refine ⟨_,large A n,Subtype.ext ?_⟩
  change coord (copies A (Fin (n+1))) = coord A
  ext i
  rcases i with j|q|q|⟨q,r⟩
  · exact (copy_eq A _ 0 0).1 _
  · exact (copy_eq A _ |(q:ℝ)| 0).2.1
  · exact (copy_eq A _ |(q:ℝ)| 0).2.2.1
  exact (copy_eq A _ |(q:ℝ)| |(r:ℝ)|).2.2.2

theorem realise (x : space a h v) :
    ∃ A : ℕ → Data a h v, Tendsto (dim ∘ A) atTop atTop ∧
      Tendsto (point ∘ A) atTop (𝓝 x) := by
  obtain ⟨y,hy,hu⟩ := mem_closure_iff_seq_limit.mp (dense a h v x)
  choose u hu' using hy
  choose A ha he using fun n => repeatable (u n) n
  refine ⟨A,tendsto_atTop_mono ha tendsto_id,?_⟩
  simpa only [Function.comp_def,he,hu'] using hu

end
end GaussianComparison.Quant.ProfileSpace
