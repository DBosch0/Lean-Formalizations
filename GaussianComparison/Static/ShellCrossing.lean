import GaussianComparison.Static.RankFree
open Finset Real MeasureTheory Matrix Filter Topology ProbabilityTheory
open GaussianComparison.Gauss
noncomputable section
namespace GaussianComparison.Static
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {IL IR : Type} [Fintype IL] [Fintype IR] [DecidableEq IL] [DecidableEq IR]
  [Nonempty IL] [Nontrivial IR] {N m : ℕ}
local notation "γ" => gaussPi (N + 1)
variable {A B : Matrix (IL × IR) (Fin (N+1)) ℝ}
variable {μ : Measure (IL × IR → ℝ)} [IsProbabilityMeasure μ]
local notation "X" => IL × IR
local notation "S" => Fin (N+1) ⊕ ((IL × IR) ⊕ (IL × IR))

private lemma pad_integral (e : Fin (m+1) ≃ S) (F : (Fin (N+1) → ℝ) → ℝ) :
    (∫ g, F ((g ∘ e.symm) ∘ Sum.inl) ∂gaussPi (m+1)) = ∫ g, F g ∂γ := by
  let G := fun _ : S => gaussianReal (0:ℝ) 1
  let ν := Measure.pi fun _ : (IL × IR) ⊕ (IL × IR) => gaussianReal (0:ℝ) 1
  let E := (MeasurableEquiv.piCongrLeft (fun _ : S => ℝ) e).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : S => ℝ))
  have hm : MeasurePreserving E (gaussPi (m+1)) ((gaussPi (N+1)).prod ν) :=
    (measurePreserving_sumPiEquivProdPi G).comp (measurePreserving_piCongrLeft G e)
  have he (g : Fin (m+1) → ℝ) : (E g).1 = (g ∘ e.symm) ∘ Sum.inl := by
    funext j
    change (MeasurableEquiv.piCongrLeft (fun _ : S => ℝ) e) g (Sum.inl j) = g (e.symm (Sum.inl j))
    exact (by simpa using MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : S => ℝ) g (e.symm (Sum.inl j)))
  simp_rw [← he]
  rw [hm.integral_comp' (fun z => F z.1), MeasureTheory.integral_fun_fst]
  simp [ν]

private lemma pad_fields (e : Fin (m+1) ≃ S) (A B : Matrix (IL × IR) (Fin (N+1)) ℝ) :
    ∃ A' B' C D : Matrix (IL × IR) (Fin (m+1)) ℝ,
      A'*B'ᵀ = A*Bᵀ ∧ A'*A'ᵀ = A*Aᵀ ∧ B'*B'ᵀ = B*Bᵀ ∧
      C*Cᵀ = 1 ∧ D*Dᵀ = 1 ∧ C*Dᵀ = 0 ∧ A'*Cᵀ = 0 ∧ B'*Cᵀ = 0 ∧ A'*Dᵀ = 0 ∧ B'*Dᵀ = 0 ∧
      ∀ g, A' *ᵥ g = A *ᵥ ((g ∘ e.symm) ∘ Sum.inl) ∧ B' *ᵥ g = B *ᵥ ((g ∘ e.symm) ∘ Sum.inl) := by
  let pad := fun (M : Matrix (IL × IR) (Fin (N+1)) ℝ) (U V : Matrix (IL × IR) (IL × IR) ℝ) =>
    (M.fromCols (U.fromCols V)).submatrix id e
  refine ⟨pad A 0 0,pad B 0 0,pad 0 1 0,pad 0 0 1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [pad,transpose_submatrix,transpose_fromCols,submatrix_mul_equiv,fromCols_mul_fromRows,
    submatrix_mulVec_equiv,fromCols_mulVec]

private lemma reg_cov {A' B' : Matrix (IL × IR) (Fin (m+1)) ℝ}
    (hAB : A*Bᵀ = 0) (hAB' : A'*B'ᵀ = A*Bᵀ) (hA : A'*A'ᵀ = A*Aᵀ) (hB : B'*B'ᵀ = B*Bᵀ)
    (hi : Function.Injective B) (ha : ∀ a b, (A*Aᵀ) a a = (A*Aᵀ) b b)
    (hb : ∀ a b, (B*Bᵀ) a a = (B*Bᵀ) b b)
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    let M := √t • A' + √(1-t) • B'
    Function.Injective M ∧ ∀ a b, M a ⬝ᵥ M a = M b ⬝ᵥ M b := by
  intro M
  have he : M*Mᵀ = t • (A*Aᵀ) + (1-t) • (B*Bᵀ) := by
    have e : B'*A'ᵀ = 0 := by simpa using congrArg Matrix.transpose (hAB'.trans hAB)
    simp only [M,transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      hAB',hAB,e,hA,hB,smul_zero,zero_add,add_zero,smul_smul,mul_self_sqrt ht.1.le,
      mul_self_sqrt (sub_nonneg.mpr ht.2.le)]
  constructor
  · intro x y heq
    have hz : (M*Mᵀ) x x + (M*Mᵀ) y y - 2*(M*Mᵀ) x y = 0 := by
      simp only [Matrix.mul_apply,transpose_apply,heq]; ring
    have hd (C : Matrix (IL × IR) (Fin (N+1)) ℝ) :
        (C*Cᵀ) x x + (C*Cᵀ) y y - 2*(C*Cᵀ) x y = ∑ j, (C x j - C y j)^2 := by
      simp only [Matrix.mul_apply,transpose_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    apply hi
    by_contra h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hpos : 0 < ∑ j, (B x j - B y j)^2 := sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
    rw [← hd] at hpos
    have hnn : 0 ≤ ∑ j, (A x j - A y j)^2 := by positivity
    rw [← hd] at hnn
    rw [he] at hz
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hz
    linarith [mul_nonneg ht.1.le hnn,mul_pos (sub_pos.mpr ht.2) hpos]
  · intro a b
    change (M*Mᵀ) a a = (M*Mᵀ) b b
    simp only [he,Matrix.add_apply,Matrix.smul_apply,ha a b,hb a b]


private lemma frob_pd {k ι : Type*} [Fintype k] [Fintype ι] {Q : Matrix k k ℝ}
    (hQ : Q.PosDef) (Z : Matrix ι k ℝ) :
    0 ≤ frob Q (Zᵀ*Z) ∧ (frob Q (Zᵀ*Z) = 0 → Z = 0) := by
  have he : frob Q (Zᵀ*Z) = ∑ i, Z i ⬝ᵥ (Q *ᵥ Z i) := by
    simp only [frob,Matrix.mul_apply,transpose_apply,mulVec,dotProduct,mul_sum]
    rw [sum_comm (f := fun i a => ∑ b, Z i a * (Q a b * Z i b))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
  have hh (i : ι) : 0 ≤ Z i ⬝ᵥ (Q *ᵥ Z i) := by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (Z i)
  rw [he]
  refine ⟨sum_nonneg fun i _ => hh i,fun hz => ?_⟩
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => hh i)).mp hz i (mem_univ i)
  have he' : Z i = 0 := by
    by_contra hn
    have := (posDef_iff_dotProduct_mulVec.mp hQ).2 hn
    simp [hi] at this
  exact congrFun he' j

/-- Both level crossing and the spacing bound on the original Gaussian space. -/
theorem shell_crossing {k ι κ : Type*} [Fintype k] [Fintype ι] [Fintype κ]
    {n p : ℝ} (hn : 0 < n) (hp : 0 < p) {QL QR : Matrix k k ℝ}
    (hQL : QL.PosDef) (hQR : QR.PosDef)
    {Lc : IL → Matrix ι k ℝ} {Rc : IR → Matrix κ k ℝ}
    (hiL : Function.Injective Lc) (hiR : Function.Injective Rc)
    (hL : ∀ L, OnShell n QL (Lc L)) (hR : ∀ R, OnShell p QR (Rc R))
    (h : GaussRep A B n p QL QR Lc Rc) (hf : Integrable id μ) :
    let P := Pi2 n p QL QR Lc Rc
    let V := (∫ f, ∫ g, Vmm (A *ᵥ g + f) ∂γ ∂μ) - (∫ f, ∫ g, Vmm (B *ᵥ g + f) ∂γ ∂μ)
    (∀ W : X → X → ℝ, ∀ t ∈ Set.Ioo (0:ℝ) 1, Tendsto (fun u => ∫ f, tieRatio f W A B t u ∂μ)
      (𝓝[>] 0) (𝓝 (thinDensity μ W A B t))) ∧
    V = n/2 * ∫ t in Set.Ioo (0:ℝ) 1, thinDensity μ P A B t ∧
    ∀ K : ℝ, (∀ x y, |P x y| ≤ K) →
      |V/n| ≤ K/2 * ∫ t in Set.Ioo (0:ℝ) 1, thinDensity μ (fun _ _ => 1) A B t := by
  intro P V
  have hi : Function.Injective B := by
    intro x y he
    have hz : (B*Bᵀ) x x - (B*Bᵀ) x y - (B*Bᵀ) y x + (B*Bᵀ) y y = 0 := by
      simp only [Matrix.mul_apply,transpose_apply,he]; ring
    simp_rw [h.covPsi] at hz
    have eq : n / p * frob QL ((Rc x.2 - Rc y.2)ᵀ * (Rc x.2 - Rc y.2)) +
        frob QR ((Lc x.1 - Lc y.1)ᵀ * (Lc x.1 - Lc y.1)) = 0 := by
      simp only [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,frob_sub_right]
      linarith
    have l := frob_pd hQR (Lc x.1 - Lc y.1)
    have r := frob_pd hQL (Rc x.2 - Rc y.2)
    have hr := mul_nonneg (div_pos hn hp).le r.1
    refine Prod.ext (hiL (sub_eq_zero.mp (l.2 (by linarith [l.1])))) (hiR (sub_eq_zero.mp (r.2 ?_)))
    exact (mul_eq_zero.mp (show n / p * frob QL ((Rc x.2 - Rc y.2)ᵀ * (Rc x.2 - Rc y.2)) = 0 by
      linarith [l.1])).resolve_left (div_pos hn hp).ne'
  unfold OnShell at hL hR
  have ha (a b : X) : (A*Aᵀ) a a = (A*Aᵀ) b b := by simp only [h.covZ,hL,hR]
  have hb (a b : X) : (B*Bᵀ) a a = (B*Bᵀ) b b := by simp only [h.covPsi,hL,hR]
  constructor
  · intro W t ht
    have hr := reg_cov h.indep rfl rfl rfl hi ha hb t ht
    exact thin_tie_limit μ W _ _ _ hr.1 hr.2
  let m := N + Fintype.card ((IL × IR) ⊕ (IL × IR))
  let e : Fin (m+1) ≃ S := (Fintype.equivFinOfCardEq (by simp [m]; ring)).symm
  obtain ⟨A',B',C,D,hab,hA,hB,hC,hD,hCD,hAC,hBC,hAD,hBD,hg⟩ := pad_fields e A B
  have hr := reg_cov h.indep hab hA hB hi ha hb
  have hΔ : ∀ x y, (A'*A'ᵀ - B'*B'ᵀ) x y = n * P x y - n * frob QL QR := by
    rw [hA,hB]; exact shell_D hn.ne' hp.ne' h
  have hP := Pi2_shared (n := n) (QL := QL) (Lc := Lc) hp.ne' hR
  have hV : V = (∫ f, ∫ g, Vmm (A' *ᵥ g + f) ∂gaussPi (m+1) ∂μ) -
      (∫ f, ∫ g, Vmm (B' *ᵥ g + f) ∂gaussPi (m+1) ∂μ) := by
    unfold V
    simp_rw [fun g => (hg g).1,fun g => (hg g).2]
    congr 1 <;> refine integral_congr_ae (ae_of_all _ fun f => ?_)
    · exact (pad_integral e (fun g => Vmm (A *ᵥ g + f))).symm
    · exact (pad_integral e (fun g => Vmm (B *ᵥ g + f))).symm
  have hd (W : X → X → ℝ) : thinDensity μ W A' B' = thinDensity μ W A B := by
    funext t
    unfold thinDensity
    congr 1
    funext u
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    dsimp only [tieRatio]
    congr 1
    have eq (g) : Ht A' B' f t g = Ht A B f t ((g ∘ e.symm) ∘ Sum.inl) := by
      simp only [Ht,(hg g).1,(hg g).2]
    simp_rw [eq]
    exact pad_integral e (fun g => W (xstar1 (Ht A B f t g)) (xstar2 (Ht A B f t g)) *
      (Set.Iio u).indicator (fun _ => (1:ℝ)) (spacing (Ht A B f t g)))
  rw [hV,← hd,← hd (fun _ _ => 1)]
  refine ⟨rank_free_crossing P (hab.trans h.indep) (fun t ht => (hr t ht).1) (fun t ht => (hr t ht).2)
    hC hD hCD hAC hBC hAD hBD hf n _ hΔ hP, fun K hK => ?_⟩
  rw [sub_div]
  exact rank_free_spacing P (hab.trans h.indep) (fun t ht => (hr t ht).1) (fun t ht => (hr t ht).2)
    hC hD hCD hAC hBC hAD hBD hf hn _ hΔ hP hK

end GaussianComparison.Static
