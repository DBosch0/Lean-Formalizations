import GaussianComparison.Quant.Projection

namespace GaussianComparison.Quant.Schur
open MeasureTheory ProbabilityTheory Matrix GaussianComparison.Gauss
open GaussianComparison.Cascade GaussianComparison.Limit GaussianComparison.Static
open GaussianComparison.Quant.Projection
noncomputable section
variable {n k r : ℕ}

def rest (x : Design n (k+1)) : Design n k := fun p => x (p.1,p.2.succ)
def first (x : Design n (k+1)) := fun i => x (i,0)

theorem split :
    MeasurePreserving (fun x => (rest x, first x)) (design n (k+1))
      ((design n k).prod (gaussPi n)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => gaussPi n) 0).comp
    (mp_cols (p:=n) (k:=k+1))
  have ht := (mp_relabel' (A:=Fin k × Fin n) (Equiv.prodComm (Fin n) (Fin k))).comp
    (mp_uncurry' (A:=Fin k) (B:=Fin n))
  have mp := (ht.prod (MeasurePreserving.id (gaussPi n))).comp (Measure.measurePreserving_swap.comp h)
  convert mp using 1
  funext x
  apply Prod.ext
  · funext p
    change x (p.1,p.2.succ) = x (p.1,Fin.succAbove 0 p.2)
    rw [Fin.succAbove_zero]
  · rfl

private theorem normal (x : Design n k) (z : Fin n → ℝ)
    (hx : ((Xof x)ᵀ * Xof x).PosDef) :
    (Xof x)ᵀ *ᵥ (z - Xof x *ᵥ beta x z) = 0 := by
  rw [mulVec_sub,mulVec_mulVec,Projection.beta,mulVec_mulVec ((Xof x)ᵀ *ᵥ z),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne'), one_mulVec,sub_self]

theorem entry (x : Design n (k+1)) (hx : ((Xof x)ᵀ * Xof x).PosDef)
    (hr : ((Xof (rest x))ᵀ * Xof (rest x)).PosDef) :
    ((Xof x)ᵀ * Xof x)⁻¹ 0 0 = (rss (rest x) (first x))⁻¹ := by
  let z := first x
  let W := Xof (rest x)
  let b := beta (rest x) z
  let v := z - W *ᵥ b
  let w := Matrix.vecCons (1:ℝ) (-b)
  have hv : Wᵀ *ᵥ v = 0 := normal _ _ hr
  have hw : Xof x *ᵥ w = v := by
    unfold Xof w
    rw [Matrix.mulVec_cons, one_smul, mulVec_neg]
    rfl
  have hd : z ⬝ᵥ v = rss (rest x) (first x) := by
    have e : v ⬝ᵥ v = rss (rest x) (first x) := by
      simp [v,z,W,b,rss,dotProduct,Chi.stat,pow_two]
    rw [← e, show v = z - W *ᵥ b by rfl, sub_dotProduct]
    have he : W *ᵥ b ⬝ᵥ v = 0 := by
      rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,hv,zero_dotProduct]
    exact (sub_eq_self.mpr he).symm
  have hg : ((Xof x)ᵀ * Xof x) *ᵥ w =
      Pi.single (0 : Fin (k+1)) (rss (rest x) (first x)) := by
    rw [← mulVec_mulVec,hw]
    funext i
    cases i using Fin.cases with
    | zero => rw [Pi.single_eq_same]; exact hd
    | succ j => rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]; exact congrFun hv j
  have e := congrArg (fun a => ((Xof x)ᵀ * Xof x)⁻¹ *ᵥ a) hg
  simp only [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne'),one_mulVec] at e
  have a := congrFun e 0
  simp [w,mulVec,dotProduct,Pi.single_apply] at a
  exact eq_inv_of_mul_eq_one_left a.symm

theorem rotate (g : Fin (k+1) → ℝ) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin (k+1)) ℝ,
      O *ᵥ Pi.single 0 (Real.sqrt (Chi.stat g)) = g := by
  let v : Fin (k+1) → ℝ := Pi.single 0 (Real.sqrt (Chi.stat g))
  let A := Matrix.of (fun i (_ : Fin 1) => v i)
  let B := Matrix.of (fun i (_ : Fin 1) => g i)
  have hp : 0 ≤ Chi.stat g := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hg : Aᵀ * A = Bᵀ * B := by
    ext i j
    simp [A,B,v,Matrix.mul_apply,Pi.single_apply,← pow_two,Real.sq_sqrt hp]
    rfl
  obtain ⟨O,ho,he⟩ := exists_orth_of_gram hg
  exact ⟨O,ho,funext fun i => congrFun (congrFun he i) 0⟩

private theorem rotated (x : Design n (k+1)) (g : Fin (k+1) → ℝ)
    (O : KM (k+1)) (ho : O ∈ Matrix.orthogonalGroup (Fin (k+1)) ℝ)
    (he : O *ᵥ Pi.single 0 (Real.sqrt (Chi.stat g)) = g) :
    form x g = Chi.stat g * (((Xof x * O)ᵀ * (Xof x * O))⁻¹ 0 0) := by
  have h1 := (mem_orthogonalGroup_iff _ _).mp ho
  have h2 := (mem_orthogonalGroup_iff' _ _).mp ho
  let G := ((Xof x)ᵀ * Xof x)⁻¹
  have hp : 0 ≤ Chi.stat g := Finset.sum_nonneg fun i _ => sq_nonneg _
  have eq : ((Xof x * O)ᵀ * (Xof x * O))⁻¹ = Oᵀ * G * O := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Oᵀ, Matrix.mul_inv_rev,
      Matrix.mul_inv_rev Oᵀ, Matrix.inv_eq_right_inv h1, Matrix.inv_eq_right_inv h2,Matrix.mul_assoc]
  rw [eq]
  change g ⬝ᵥ (G *ᵥ g) = _
  conv_lhs => rw [← he, dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,
    mulVec_mulVec,mulVec_mulVec]
  simp [mulVec,dotProduct,Pi.single_apply]
  rw [mul_assoc,← pow_two,Real.sq_sqrt hp,mul_comm]

private theorem pull {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} {ν : Measure B} {f : A → B}
    (mp : MeasurePreserving f μ ν) {g : B → C} (hg : Measurable g) :
    IdentDistrib (g ∘ f) g μ ν :=
  ⟨(hg.comp mp.measurable).aemeasurable,hg.aemeasurable,
    by rw [← Measure.map_map hg mp.measurable,mp.map_eq]⟩

theorem direction (hn : k+r = n) (g : Fin k → ℝ) :
    IdentDistrib (fun x => form x g) (fun v => Chi.stat g / Chi.stat v)
      (design n k) (gaussPi (r+1)) := by
  have hm : Measurable ((fun w : Design n k × (Fin k → ℝ) => form w.1 w.2) ∘ fun x => (x,g)) :=
    measurable_form.comp (measurable_id.prodMk measurable_const)
  simp only [Function.comp_def] at hm
  cases k with
  | zero =>
    simp [form,Chi.stat,dotProduct]
    exact ⟨measurable_const.aemeasurable,measurable_const.aemeasurable,by simp⟩
  | succ k =>
    obtain ⟨O,ho,he⟩ := rotate g
    have mp := measurePreserving_lin (rmulT (p:=n) O)
      (rmulT_orth ((mem_orthogonalGroup_iff' _ _).mp ho))
    have s := (split (n:=n) (k:=k)).comp mp
    have h := (pull s measurable_rss).trans (residual (by omega : k+(r+1) = n))
    have h' := h.comp (u := fun a => Chi.stat g / a) (by fun_prop)
    refine (IdentDistrib.of_ae_eq hm.aemeasurable ?_).trans h'
    filter_upwards [mp.quasiMeasurePreserving.ae (ae_gram_posDef (by omega : k+1 ≤ n)),
      (measurePreserving_fst.comp s).quasiMeasurePreserving.ae
        (ae_gram_posDef (by omega : k ≤ n))] with x hx hr
    rw [rotated x g O ho he, ← Xof_rmulT O x, entry _ hx hr]
    rfl

/-- Integrate over the direction. No measurable choice of rotations is needed. -/
theorem pivot (hn : k+r = n) :
    IdentDistrib (fun w => Chi.stat (Projection.beta w.1 w.2)) Pivots.ratio
      ((design n k).prod (gaussPi n)) (Pivots.law k (r+1)) := by
  have hs : MeasurePreserving Prod.swap ((gaussPi k).prod (design n k))
      ((design n k).prod (gaussPi k)) := Measure.measurePreserving_swap
  have hf := measurable_form (n:=n) (k:=k)
  have hg : Measurable (Pivots.ratio (k:=k) (l:=r+1)) := by
    unfold Pivots.ratio Chi.stat; fun_prop
  refine ((coefficient (by omega : k ≤ n)).trans (pull hs hf).symm).trans
    ⟨(hf.comp hs.measurable).aemeasurable,hg.aemeasurable,?_⟩
  ext S hS
  rw [Measure.map_apply (hf.comp hs.measurable) hS, Measure.map_apply hg hS,
    Measure.prod_apply ((hf.comp hs.measurable) hS), Measure.prod_apply (hg hS)]
  exact lintegral_congr_ae (ae_of_all _ fun g => (direction hn g).measure_mem_eq hS)

/-- The two marginal laws on the same design and noise sample. -/
theorem least_squares (hn : k+r = n) :
    IdentDistrib (fun w => rss w.1 w.2) Chi.stat ((design n k).prod (gaussPi n)) (gaussPi r) ∧
    IdentDistrib (fun w => Chi.stat (Projection.beta w.1 w.2)) Pivots.ratio
      ((design n k).prod (gaussPi n)) (Pivots.law k (r+1)) :=
  ⟨residual hn,pivot hn⟩

end
end GaussianComparison.Quant.Schur
