import GaussianComparison.Attention.ShortcutBulkMean
import GaussianComparison.Attention.ShortcutResidual

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory ProbabilityTheory GaussianComparison.Gauss Module
open scoped InnerProductSpace
noncomputable section

variable {n p : ℕ} {E : Type*} [MeasurableSpace E]

theorem row_extract {ι : Type} [Fintype ι] (μ : Measure E) [IsProbabilityMeasure μ]
    (f : ι → Fin n) (hf : Function.Injective f) :
    MeasurePreserving (fun x : Fin n → E => fun i => x (f i))
      (sampleLaw μ n) (Measure.pi fun _ : ι => μ) := by
  have hi := iIndepFun_pi (μ := fun _ : Fin n => μ)
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have he := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply (f i)).aemeasurable)).mp
    (hi.precomp hf)
  refine ⟨by fun_prop,he.trans ?_⟩
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ => μ) (f i)).map_eq

def pairRows (x : Fin (n+n) → E) (i : Fin n) := (x (Fin.castAdd n i),x (Fin.natAdd n i))

theorem pair_rows_law (μ : Measure E) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving pairRows (sampleLaw μ (m+m)) (sampleLaw (μ.prod μ) m) := by
  have h := row_extract μ (finSumFinEquiv (m := m) (n := m)) (Equiv.injective _)
  have he := (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => μ)).comp h
  exact (zip_samples μ μ m).comp he

theorem aux_fields_law (n p : ℕ) :
    MeasurePreserving (auxFields (n := n) (p := p))
      (gaussPi ((n+n)*p+p+(n+n)+1)) (sampleLaw (pairLaw 1) n) := by
  have hi : Function.Injective (ih (n := n+n) p) := by
    intro i j h
    apply Fin.ext
    simpa [ih] using congrArg Fin.val h
  exact (pair_rows_law (gaussianReal 0 1) n).comp (row_extract _ _ hi)

theorem aux_vector_law (n p : ℕ) :
    MeasurePreserving (fun x : GordonNoise (n+n) p => fun j : Fin p => x (ig (n+n) j))
      (gaussPi ((n+n)*p+p+(n+n)+1)) (gaussPi p) := by
  apply row_extract
  intro i j h
  apply Fin.ext
  simpa [ig] using congrArg Fin.val h

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

theorem primary_law (b : OrthonormalBasis (Fin p) ℝ E) (n : ℕ) :
    MeasurePreserving (fun x : GordonNoise (n+n) p => pairRows (decodeRows b x))
      (gaussPi ((n+n)*p+p+(n+n)+1)) (sampleLaw (tokenLaw E) n) :=
  (pair_rows_law (stdGaussian E) n).comp (decode_law b _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem primary_read (b : OrthonormalBasis (Fin p) ℝ E) (x : GordonNoise (n+n) p)
    (w : E) (i : Fin n) :
    readPair w (pairRows (decodeRows b x) i) =
      primaryFields x (fun j => ⟪b j,w⟫_ℝ) i := by
  simp only [readPair,pairRows,field,innerSL_apply_apply,real_inner_smul_left,
    primaryFields,splitFields,← decode_test]
  apply Prod.ext <;> dsimp only <;> rw [real_inner_comm w] <;> ring

end
end GaussianComparison.Attention.Shortcut
