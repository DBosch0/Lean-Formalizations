import GaussianComparison.Quant.Schur

/-! Reverse Gaussian triangular factorisation. Append a last column at each step. -/
namespace GaussianComparison.Quant.Bartlett
open MeasureTheory ProbabilityTheory Matrix GaussianComparison.Gauss
open GaussianComparison.Cascade GaussianComparison.Static GaussianComparison.Limit
open GaussianComparison.Quant.Projection
noncomputable section
variable {n p : ℕ}

def append (R : KM p) (z : Fin p → ℝ) (a : ℝ) : KM (p+1) :=
  Matrix.of (Fin.lastCases (Fin.lastCases a (fun _ => 0))
    (fun i => Fin.lastCases (z i) (R i)))

def gram (x : Design n p) := (Xof x)ᵀ * Xof x

def extend (H : KM p) (z : Fin p → ℝ) (a : ℝ) : KM (p+1) :=
  Matrix.of (Fin.lastCases (Fin.lastCases (a*a) (fun i => z i*a))
    (fun i => Fin.lastCases (z i*a) (fun j => H i j + z i*z j)))

theorem append_gram (R : KM p) (z : Fin p → ℝ) (a : ℝ) :
    append R z a * (append R z a)ᵀ = extend (R * Rᵀ) z a := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.mul_apply,Function.swap,append,extend,Fin.sum_univ_castSucc,mul_comm]

def join (v : Fin n → ℝ) (x : Design n p) : Design n (p+1) :=
  fun ij => Fin.lastCases (v ij.1) (fun j => x (ij.1,j)) ij.2

def stack (z : Fin p → ℝ) (x : Design n p) : Design (n+1) p :=
  fun ij => Fin.cons (α := fun _ => ℝ) (z ij.2) (fun i => x (i,ij.2)) ij.1

theorem stack_gram (a : ℝ) (z : Fin p → ℝ) (x : Design n p) :
    gram (join (Pi.single 0 a) (stack z x)) = extend (gram x) z a := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Function.swap,gram,join,stack,extend,Xof,Matrix.mul_apply,Fin.sum_univ_succ,Pi.single_apply,
      mul_comm,add_comm]

theorem join_mp :
    MeasurePreserving (fun w => join w.1 w.2) ((gaussPi n).prod (design n p))
      (design n (p+1)) := by
  have m := (MeasurePreserving.id (gaussPi n)).prod (mp_cols (p:=n) (k:=p))
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (p+1) => gaussPi n)
    (Fin.last p)).symm
  have t := (mp_relabel' (A:=Fin (p+1) × Fin n) (Equiv.prodComm (Fin n) (Fin (p+1)))).comp
    (mp_uncurry' (A:=Fin (p+1)) (B:=Fin n))
  convert t.comp (h.comp m) using 1
  funext w ij
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p+1) => Fin n → ℝ) (Fin.last p)
  let u := (w.1, fun j i => w.2 (i,j))
  have h1 : e.symm u (Fin.last p) = w.1 := congrArg Prod.fst (e.apply_symm_apply u)
  have h2 (j : Fin p) : e.symm u j.castSucc = u.2 j := by
    have he := congrFun (congrArg Prod.snd (e.apply_symm_apply u)) j
    change e.symm u ((Fin.last p).succAbove j) = _ at he
    rwa [Fin.succAbove_last] at he
  change Fin.lastCases (w.1 ij.1) (fun j => w.2 (ij.1,j)) ij.2 = e.symm u ij.2 ij.1
  cases ij with
  | mk i j =>
    cases j using Fin.lastCases <;> simp [h1,h2,u]

theorem stack_mp :
    MeasurePreserving (fun w => stack w.1 w.2) ((gaussPi p).prod (design n p))
      (design (n+1) p) := by
  have m := (MeasurePreserving.id (gaussPi p)).prod (mp_curry' (A:=Fin n) (B:=Fin p))
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussPi p) 0).symm
  convert (mp_uncurry' (A:=Fin (n+1)) (B:=Fin p)).comp (h.comp m) using 1
  funext w ij
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Fin p → ℝ) 0
  let u := (w.1, fun i j => w.2 (i,j))
  have h1 : e.symm u 0 = w.1 := by have H := congrArg Prod.fst (e.apply_symm_apply u); exact H
  have h2 (i : Fin n) : e.symm u i.succ = u.2 i := by
    have he := congrFun (congrArg Prod.snd (e.apply_symm_apply u)) i
    change e.symm u (Fin.succAbove 0 i) = _ at he
    rwa [Fin.succAbove_zero] at he
  change stack w.1 w.2 ij = e.symm u ij.1 ij.2
  cases ij with
  | mk i j =>
    cases i using Fin.cases <;> simp [stack,h1,h2,u]

theorem gram_meas : Measurable (gram (n:=n) (p:=p)) := by
  have hx : Continuous (Xof : Design n p → Mat n p) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (i,j)
  exact (hx.matrix_transpose.matrix_mul hx).measurable

private theorem join_meas (v : Fin n → ℝ) : Measurable (join (p:=p) v) :=
  (join_mp (n:=n) (p:=p)).measurable.comp (measurable_const.prodMk measurable_id)

theorem axis (v : Fin (n+1) → ℝ) :
    IdentDistrib (fun x => gram (join v x))
      (fun w => extend (gram w.2) w.1 (Real.sqrt (Chi.stat v)))
      (design (n+1) p) ((gaussPi p).prod (design n p)) := by
  obtain ⟨O,ho,he⟩ := Schur.rotate v
  have hp := (mem_orthogonalGroup_iff _ _).mp ho
  have hq := (mem_orthogonalGroup_iff' _ _).mp ho
  have mp := (measurePreserving_lin (lmulT (k:=p) O) (lmulT_orth hp)).comp
    (stack_mp (n:=n) (p:=p))
  have hm : Measurable (fun x : Design (n+1) p => gram (join v x)) := gram_meas.comp (join_meas v)
  let a := Real.sqrt (Chi.stat v)
  have eq (x : Design (n+1) p) :
      Xof (join v (lmulT O *ᵥ x)) = O * Xof (join (Pi.single 0 a) x) := by
    ext i j
    cases j using Fin.lastCases with
    | last =>
      simp [Xof,join,Matrix.mul_apply]
      simpa [mulVec,dotProduct,a] using (congrFun he i).symm
    | cast j =>
      simpa [Xof,join,Matrix.mul_apply] using congrFun (congrFun (Xof_lmulT O x) i) j
  have heq : (fun w : (Fin p → ℝ) × Design n p => extend (gram w.2) w.1 a) =
      (fun x => gram (join v x)) ∘ ((fun x => lmulT O *ᵥ x) ∘ (fun w => stack w.1 w.2)) := by
    funext w
    rw [← stack_gram]
    simp only [Function.comp_apply,gram,eq,transpose_mul]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Oᵀ,hq,Matrix.mul_one]
  rw [heq]
  exact ⟨hm.aemeasurable,(hm.comp mp.measurable).aemeasurable,
    by rw [← Measure.map_map hm mp.measurable,mp.map_eq]⟩

def draw (v : (Fin (n+1) → ℝ) × (Fin p → ℝ) × KM p) :=
  append v.2.2 v.2.1 (Real.sqrt (Chi.stat v.1))

theorem draw_meas : Measurable (draw (n:=n) (p:=p)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [draw,append,Chi.stat] <;> fun_prop

/-- The offset d = n − p stays fixed. The last diagonal square has d+p degrees of freedom. -/
def law (d : ℕ) : (p : ℕ) → Measure (KM p)
  | 0 => Measure.dirac 0
  | p+1 => ((gaussPi (d+p+1)).prod ((gaussPi p).prod (law d p))).map draw

instance prob (d p : ℕ) : IsProbabilityMeasure (law d p) := by
  induction p with
  | zero => rw [law]; infer_instance
  | succ p ih =>
    rw [law]; constructor; rw [Measure.map_apply draw_meas MeasurableSet.univ]; simp

private theorem compare {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure A} {ν : Measure B}
    {ρ : Measure C} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {f : A × B → D} {g : A × C → D} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, IdentDistrib (fun z => f (x,z)) (fun z => g (x,z)) ν ρ) :
    IdentDistrib f g (μ.prod ν) (μ.prod ρ) := by
  refine ⟨hf.aemeasurable,hg.aemeasurable,?_⟩
  ext S hs
  rw [Measure.map_apply hf hs,Measure.map_apply hg hs,Measure.prod_apply (hf hs),
    Measure.prod_apply (hg hs)]
  exact lintegral_congr_ae (ae_of_all _ fun x => (h x).measure_mem_eq hs)

def square (R : KM p) := R * Rᵀ

theorem square_meas : Measurable (square (p:=p)) :=
  (continuous_id.matrix_mul continuous_id.matrix_transpose).measurable

private theorem extend_meas (z : Fin p → ℝ) (a : ℝ) :
    Measurable (fun H => extend H z a) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [extend]; fun_prop

theorem bartlett (d p : ℕ) :
    IdentDistrib gram square (design (d+p) p) (law d p) := by
  induction p with
  | zero =>
    have hi : (gram (n:=d+0) (p:=0)) = fun _ => (0 : KM 0) :=
      funext fun _ => Subsingleton.elim _ _
    have hj : (square (p:=0)) = fun _ => (0 : KM 0) :=
      funext fun _ => Subsingleton.elim _ _
    rw [hi,hj]
    exact ⟨measurable_const.aemeasurable,measurable_const.aemeasurable,by simp⟩
  | succ p ih =>
    let m := (gaussPi (d+p+1)).prod ((gaussPi p).prod (law d p))
    have mj : MeasurePreserving (fun w => join w.1 w.2)
        ((gaussPi (d+p+1)).prod (design (d+p+1) p)) (design (d+p+1) (p+1)) := join_mp
    have md : MeasurePreserving draw m (law d (p+1)) := ⟨draw_meas,by rw [law]⟩
    have h1 : IdentDistrib (gram ∘ (fun w => join w.1 w.2)) gram
        ((gaussPi (d+p+1)).prod (design (d+p+1) p)) (design (d+p+1) (p+1)) :=
      ⟨(gram_meas.comp mj.measurable).aemeasurable,gram_meas.aemeasurable,
        by rw [← Measure.map_map gram_meas mj.measurable,mj.map_eq]⟩
    have h2 : IdentDistrib (square ∘ draw) square m (law d (p+1)) :=
      ⟨(square_meas.comp md.measurable).aemeasurable,square_meas.aemeasurable,
        by rw [← Measure.map_map square_meas md.measurable,md.map_eq]⟩
    refine h1.symm.trans (IdentDistrib.trans ?_ h2)
    refine compare (gram_meas.comp mj.measurable) (square_meas.comp md.measurable) fun v => ?_
    refine (axis v).trans ?_
    simp only [Function.comp_apply,square,draw,append_gram]
    refine compare ?_ ?_ (fun z => ih.comp (extend_meas z (Real.sqrt (Chi.stat v))))
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp [extend,gram,Xof,Matrix.mul_apply,Function.swap] <;> fun_prop
    · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp [extend,Matrix.mul_apply] <;> fun_prop

def triangular (R : KM p) := (∀ i, 0 < R i i) ∧ ∀ i j, j < i → R i j = 0

theorem triangular_ae (d p : ℕ) : ∀ᵐ R ∂law d p, triangular R := by
  induction p with
  | zero => exact ae_of_all _ fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ p ih =>
    rw [law,ae_map_iff draw_meas.aemeasurable]
    · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
        (Pivots.positive (Nat.succ_pos (d+p))),
        (measurePreserving_snd.comp measurePreserving_snd).quasiMeasurePreserving.ae ih]
        with w hv ht
      constructor
      · intro i
        cases i using Fin.lastCases with
        | last => simpa [draw,append] using Real.sqrt_pos.mpr hv
        | cast i => simpa [draw,append] using ht.1 i
      · intro i j hj
        cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
          simp [draw,append] at hj ⊢
        · exact ((Fin.le_last _).not_gt hj).elim
        exact ht.2 _ _ hj
    · simp only [triangular,Set.ofPred_and,Set.ofPred_forall]
      exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          MeasurableSet.iInter fun _ => measurableSet_eq_fun (by fun_prop) measurable_const)

end
end GaussianComparison.Quant.Bartlett
