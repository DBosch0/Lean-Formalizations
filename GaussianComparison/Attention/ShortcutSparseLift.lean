import GaussianComparison.Attention.ShortcutSparseNet
namespace GaussianComparison.Attention.Shortcut
open Real Finset Module Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {X : Fin n → Example E} {s : Finset (Fin n)} {u : E}

structure SparseDesign (X : Fin n → Example E) (u : E) : Prop extends RoughDesign X u where
  many : (20000000000:ℝ) ≤ n
  lower : ∀ s : Finset (Fin n), s.Nonempty → (s.card:ℝ) ≤ 0.0000000001*n → SparseLower X s u

theorem SparseDesign.isolate (h : SparseDesign X u) {i : Fin n} (hi : i ∈ s)
    (hs : (s.card:ℝ) ≤ 0.0000000001*n) (a b : ℝ) :
    ∃ z, ⟪(X i).x+u,z⟫_ℝ = a ∧ ⟪(X i).y-u,z⟫_ℝ = b ∧
      (n:ℝ)*‖z‖^2 ≤ 400*(a^2+b^2) ∧
      ∀ j ∈ s, j ≠ i → ⟪(X j).x+u,z⟫_ℝ = 0 ∧ ⟪(X j).y-u,z⟫_ℝ = 0 := by
  let y : SparseVec s := WithLp.toLp 2 fun j => if j.1.val = i then ![a,b] j.2 else 0
  have hn : 0 < (n:ℝ) := by linarith [h.many]
  obtain ⟨z,hz,hz'⟩ := lift_adjoint (A := readMap X s u)
    (by positivity : 0 < √(n:ℝ)/20) (h.lower s ⟨i,hi⟩ hs) y
  have hr (j : Fin n) (hj : j ∈ s) : ⟪(X j).x+u,z⟫_ℝ = (if j = i then a else 0) ∧
      ⟪(X j).y-u,z⟫_ℝ = (if j = i then b else 0) := by
    change selectedFields X s u z = y at hz
    constructor
    · simpa [y,selectedFields] using congrArg (fun q : SparseVec s => q (⟨j,hj⟩,0)) hz
    · simpa [y,selectedFields] using congrArg (fun q : SparseVec s => q (⟨j,hj⟩,1)) hz
  have hy : ‖y‖^2 = a^2+b^2 := by
    rw [EuclideanSpace.norm_eq,sq_sqrt (by positivity),Fintype.sum_prod_type,
      sum_eq_single_of_mem (⟨i,hi⟩ : ↥s) (mem_univ _)]
    · simp [y,Fin.sum_univ_two,Real.norm_eq_abs]
    intro j _ hj
    have he : j.val ≠ i := fun e => hj (Subtype.ext e)
    simp [y,he]
  have hq := pow_le_pow_left₀ (by positivity) hz' 2
  rw [mul_pow,div_pow,sq_sqrt hn.le,hy] at hq
  exact ⟨z,by simpa using (hr i hi).1,by simpa using (hr i hi).2,by linarith,
    fun j hj he => by simpa [he] using hr j hj⟩

variable {F : ℕ → Type} [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace ℝ (F d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, MeasurableSpace (F d)] [∀ d, BorelSpace (F d)]
  {N : ℕ → ℕ} {α : ℝ}

theorem gaussian_sparse (hd : ∀ᶠ d in atTop, finrank ℝ (F d) = d) (ha : 3.9 ≤ α)
    (hu : α ≤ 4) (hN : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 α)) (v : ∀ d, F d) :
    ∀ᶠ s in trainingFilter F N, ∀ u : F s.1, ‖u‖ ≤ 1 →
      SparseDesign (sampleDesign (v s.1) s.1 s.2) u := by
  have hn := positive_sample_limit (by linarith : 0 < α) hN
  have hh : ∀ᶠ s in trainingFilter F N, ∀ I : Finset (Fin (N s.1)), I.Nonempty →
      s.2 ∉ sparseBad (v s.1) s.1 I := by
    have h := (tendsto_const_nhds (x := (2004:ℝ))).div_atTop
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hn))
    rw [probable_event]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [hd,hn.eventually (eventually_gt_atTop 0),ratio_five hN hu] with d hf hp hn'
    exact sparse_union ((stdOrthonormalBasis ℝ (F d)).reindex (finCongr hf)) hn' hp _
  filter_upwards [hh,gaussian_clean hd ha hu hN] with s hs hc
  intro u hu'
  refine ⟨hc.rough _ hu',by linarith [hc.large,hc.lower],?_⟩
  intro I hi hm
  by_contra he
  exact hs I hi ⟨hm,readMap_norm I (hc.rough _ (by simp : ‖(0:F s.1)‖ ≤ 1)).stack,u,hu',he⟩

end
end GaussianComparison.Attention.Shortcut
