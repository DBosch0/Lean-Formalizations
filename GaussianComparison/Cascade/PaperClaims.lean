import GaussianComparison.Cascade.ProductCor
import GaussianComparison.Cascade.FinSync

/-! Paper V. Quantitative forms with the constants and quantifiers used in the text. -/
open Finset Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise

noncomputable section
namespace GaussianComparison.Cascade
variable {k : ℕ}

/-- The integrability field in the zero-temperature lemma follows from the
standing landscape assumptions, without a separate moment assumption. -/
theorem Sys.Good.finOuter {n p : ℕ} {S : Sys n p k} {QL QR : KM k} {SR : Set (Mat p k)}
    (h : S.Good QL QR SR) (hfin : SR.Finite) {c : ℝ}
    (hmass : ∀ R ∈ SR, exp (-c * n) ≤ S.π₀.real {R}) : FinOuter SR S.π₀ S.Φ c := by
  refine ⟨h.hn, hfin, h.outer.ne, h.prob, h.outer.supp, hmass, ?_⟩
  intro R hR
  let s : State k := (0,0,0)
  let H := S.H (r := 0) s
  have he (ω : Branch (Noise n p k → ℝ) 0) (R : Mat p k) :
      H ω R = -S.lam * S.Φ R (Xc (ω 0) * R) := by
    have hz : ∀ l, msq ((0 : ℕ → KM k) l - prevM 0 l) = 0 := fun l => by
      have : (0 : ℕ → KM k) l - prevM 0 l = 0 := by unfold prevM; split_ifs <;> simp
      rw [this]; exact CFC.sqrt_zero
    have h1 : hF (0 : ℕ → KM k) ω = 0 := Finset.sum_eq_zero fun l _ => by rw [hz, Matrix.mul_zero]
    have h2 : gF (0 : ℕ → KM k) ω = 0 := Finset.sum_eq_zero fun l _ => by rw [hz, Matrix.mul_zero]
    simp only [H,s,Sys.H,Yst,h1,h2]; simp
  obtain ⟨K,_,hk⟩ := h.H_lip (r := 0) (s := s) ⟨le_rfl,zero_le_one⟩
  have hv := (hk R hR).integrable (expMom_mkL n p k)
  have hev : MeasurePreserving (Function.eval (0 : Fin 1)) (brLaw (mkL n p k) 0) (gam n p k) :=
    measurePreserving_eval (fun l : Fin 1 => mkL n p k l) 0
  have hc : Continuous (fun z : Noise n p k → ℝ => S.Φ R (Xc z * R)) :=
    (h.land.smooth R hR).continuous.comp (continuous_Xc.matrix_mul continuous_const)
  apply (hev.integrable_comp hc.aestronglyMeasurable).mp
  refine (hv.div_const (-S.lam)).congr (Eventually.of_forall fun ω => ?_)
  exact (congrArg (fun x => x / (-S.lam)) (he ω R)).trans
    (mul_div_cancel_left₀ _ (neg_ne_zero.mpr h.hlam.ne'))

/-- The Lipschitz case uses the prescribed matrix. Only quadratic losses need a scalar cap. -/
def statCap : Loss k → ℝ
  | .lip _ _ => 0
  | .quad H => Cav.quadCap H

theorem typeAllB_explicit {α : ℝ} (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    TypeAllB α ℓ (statCap ℓ) := by
  cases ℓ with
  | lip u Q => exact fun {m V μ} => Cav.typeAllB_lip hα hℓ
  | quad H => exact fun {m V μ} => Cav.typeAllB_quad hα hℓ

theorem cor_statbound_explicit {α : ℝ} (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → UnitV V → ∀ {lam : ℝ}, 0 < lam →
      ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ {ν : Fin m → ℝ}, IntType ν →
      limsup (fun j => ((EgsV (n j) (p j) V ℓ.u 0 : ℝ) : EReal)) atTop ≤
          limsup (fun j => ((Fmu (n j) (p j) lam V μ ℓ.u : ℝ) : EReal)) atTop ∧
        limsup (fun j => ((Fmu (n j) (p j) lam V μ ℓ.u : ℝ) : EReal)) atTop ≤ SstatNu α lam V μ ℓ ν (statCap ℓ) := by
  intro m V μ hV hU lam hlam n p hs ν hν
  exact cor_statbound_of hℓ (typeAllB_explicit hα hℓ) hV hU hlam hs hν

theorem cor_matrix_compact_c_ub_explicit {α : ℝ} (hα : 0 < α) {ℓ : Loss k} (hℓ : ℓ.OK) :
    ∀ {Λs : Set (Fin k → ℝ)}, IsCompact Λs → (∀ x ∈ Λs, x ⬝ᵥ x ≤ 1) → ∀ {κ : ℝ}, 0 < κ →
      ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → IsNetV Λs κ V → ∀ {lam : ℝ}, 0 < lam →
      ∀ {ν : Fin m → ℝ}, IntType ν → ∀ {n p : ℕ → ℕ}, Sizes α n p →
        limsup (fun j => ((EgsK (n j) (p j) Λs ℓ.u : ℝ) : EReal)) atTop ≤ SstatNu α lam V μ ℓ ν (statCap ℓ) := by
  intro Λ hc hunit κ hκ m V μ hV hnet lam hlam ν hν n p hs
  exact cor_matrix_compact_c_ub_of hℓ (typeAllB_explicit hα hℓ) hc hunit hκ hV hnet hlam hν hs

theorem cor_matrix_gramshell_ub_explicit {α : ℝ} (hα : 0 < α) {QL : KM k} (hQL : QL.PosDef) :
    ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}, FinSet V μ → UnitV V →
      ∀ {n p : ℕ → ℕ}, Sizes α n p → ∀ M : KM k, M.PosDef → ∀ lam > 0, ∀ ν : Fin m → ℝ, IntType ν →
        limsup (fun j => ((EVsh (n j) (p j) QL (Set.range (rowsV V)) : ℝ) : EReal)) atTop ≤
          ((1 / 2 * trace M⁻¹ : ℝ) : EReal) + SstatNu α lam V μ (.quad (HM QL M)) ν (Cav.quadCap (HM QL M)) := by
  intro m V μ hV hU n p hs M hM lam hlam ν hν
  exact cor_matrix_gramshell_ub_of hα hQL (C := fun M => Cav.quadCap (HM QL M))
    (fun N hN => typeAllB_explicit hα (ℓ := .quad (HM QL N)) (HM_posDef hQL hN))
    hV hU hs M hM hlam hν

theorem lem_huber_explicit {H : KM k} (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (∀ T ≥ (1 : ℝ), (∃ c, LipschitzWith c (uTr H T)) ∧ ∀ y, uTr H T y ≤ quadU H y) ∧
    Tendsto (epsH lam H) atTop (𝓝 0) ∧ ∀ T ≥ (1 : ℝ), ∀ {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ},
      FinSet V μ → UnitV V →
        (∀ n p : ℕ, 0 < n → 0 < p → ∀ ν, IsType p ν →
          0 ≤ Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ∧
          Fnu n p lam V μ (quadU H) ν - Fnu n p lam V μ (uTr H T) ν ≤ epsH lam H T) ∧
        ∀ ν : Fin m → ℝ, ((∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1) → ∀ B ∈ QLe (Qty V ν),
          0 ≤ TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ∧
          TinQ lam (quadU H) (Qty V ν) B - TinQ lam (uTr H T) (Qty V ν) B ≤ epsH lam H T :=
  ⟨fun T hT => ⟨uTr_lip hH.posSemidef (by linarith), uTr_le_quadU hH.posSemidef T⟩,
    epsH_tendsto lam H, fun T hT m V μ hV hU =>
      ⟨fun n p hn hp ν hν => fnu_gap hV hU hH hlam hT hn hp hν, fun ν hν B hB => tinQ_gap ruelleFact hH hlam hT hU hν hB⟩⟩

/-- A prefix of any enumeration covering the monomial tests suffices, even with repetitions. -/
theorem lem_finsync_prefix (r : ℕ) {η : ℝ} (hη : 0 < η)
    (e : ℕ → DIdx) (he : ∀ i : DIdx, 2 ≤ i.s → ∃ j, e j = i) :
    ∃ M : ℕ, ∃ ε₀ > 0, ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
      (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → Measure (Leaf r × S)), Measurable G →
      (∀ ω, IsProbabilityMeasure (G ω)) → ∀ K : Ω → S → S → ℝ,
      (Measurable fun x : Ω × S × S => K x.1 x.2.1 x.2.2) → (∀ ω, GramK (K ω)) →
      (∀ l ≤ r, repE P G 2 (fun _ x => if meet (x 0).1 (x 1).1 = l then 1 else 0) = dl r) →
      ∑ j ∈ range M, gDef P G (e j).s ((e j).phi K) (kerKJ K (e j).a0 (e j).b0) ≤ ε₀ →
      dl r * ∑ l ∈ range (r + 1), condVarK P G K l ≤ dl r / 4 + η := by
  classical
  obtain ⟨T, ht, ε, hε, h⟩ := lem_finsync r hη
  choose f hf using fun i : T => he i (ht i i.property)
  have hinj : Function.Injective f := fun i j h => Subtype.ext ((hf i).symm.trans ((congrArg e h).trans (hf j)))
  let M := T.attach.sup f + 1
  refine ⟨M, ε, hε, ?_⟩
  intro Ω S _ _ P _ G hG hP K hm hg hl hd
  apply h P G hG hP K hm hg hl
  let D := fun i : DIdx => gDef P G i.s (i.phi K) (kerKJ K i.a0 i.b0)
  have hsub : T.attach.image f ⊆ range M := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  calc
    ∑ i ∈ T, D i = ∑ j ∈ T.attach.image f, D (e j) := by
      rw [sum_image hinj.injOn]
      simp only [hf, sum_attach]
    _ ≤ ∑ j ∈ range M, D (e j) := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ ≤ ε := hd

/-- The same continuous modulus works at every size and eventually with
constant G(1/α)+1 along every converging sequence of aspect ratios. -/
theorem lem_typemod_uniform {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ} (hV : FinSet V μ) {lam : ℝ} (hlam : 0 < lam)
    {u : (Fin k → ℝ) → ℝ} (hu : (∃ c, LipschitzWith c u) ∨ ∃ H : KM k, H.IsSymm ∧ u = quadU H) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ x, 0 ≤ x → 0 ≤ G x) ∧
      (∀ n p : ℕ, 0 < n → 0 < p → ∀ ν ν' : Fin m → ℝ, IsType p ν → IsType p ν' →
        ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
          |Fnu n p lam V μ u ν - Fnu n p lam V μ u ν'| ≤ G ((p : ℝ) / n) * (√θ + θ * log (exp 1 / θ))) ∧
      ∀ {α : ℝ} {n p : ℕ → ℕ}, 0 < α → Sizes α n p →
        ∀ᶠ j in atTop, ∀ ν ν' : Fin m → ℝ, IsType (p j) ν → IsType (p j) ν' →
          ∀ θ, θ = 1 / 2 * ∑ x, |ν x - ν' x| →
            |Fnu (n j) (p j) lam V μ u ν - Fnu (n j) (p j) lam V μ u ν'| ≤
              (G α⁻¹ + 1) * (√θ + θ * log (exp 1 / θ)) := by
  obtain ⟨G,hG,h0,h⟩ := lem_typemod_fixed hV hlam hu
  refine ⟨G,hG,h0,h,?_⟩
  intro α n p hα hs
  have ht : Tendsto (fun j => (p j : ℝ) / n j) atTop (𝓝 α⁻¹) := by
    simpa only [inv_div] using hs.ratio.inv₀ hα.ne'
  filter_upwards [(tendsto_order.mp ((hG.tendsto _).comp ht)).2 (G α⁻¹ + 1) (by linarith)] with j hj
  intro ν ν' hv hv' θ hθ
  obtain ⟨hn,hp⟩ := hs.pos j
  have ht0 : 0 ≤ θ := by rw [hθ]; positivity
  have ht1 : θ ≤ 1 := hθ ▸ theta_le_one hv hv' hp
  exact (h _ _ hn hp _ _ hv hv' θ hθ).trans
    (mul_le_mul_of_nonneg_right hj.le (add_nonneg (sqrt_nonneg _) (xlogx_nonneg ht0 ht1)))

/-- Transport to unit-ball coordinates before applying the product theorem.
The same configuration labels, probability weights and type penalty are used. -/
theorem scale_product {m : ℕ} {V : Fin m → Fin k → ℝ} {μ : Fin m → ℝ}
    (hV : FinSet V μ) {R : ℝ} (hR : 0 < R) (hb : ∀ i, V i ⬝ᵥ V i ≤ R ^ 2)
    (u : (Fin k → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) :
    let W := R⁻¹ • V
    let v := fun y => u (R • y)
    FinSet W μ ∧ UnitV W ∧ ∀ n p : ℕ, EgsV n p V u G = EgsV n p W v G ∧
      ∀ lam : ℝ, Fmu n p lam V μ u = Fmu n p lam W μ v ∧
        (Sys.mk lam (prodMG p lam V μ G) fun _ => sepPhi n u).FF =
          (Sys.mk lam (prodMG p lam W μ G) fun _ => sepPhi n v).FF := by
  intro W v
  have he (i) : R • W i = V i := smul_inv_smul₀ hR.ne' _
  refine ⟨⟨hV.ne, ?_, hV.pos, hV.sum⟩, ?_, ?_⟩
  · intro i j hij
    apply hV.inj
    rw [← he i, ← he j, hij]
  · intro i
    have h := hb i
    rw [← he i, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
    nlinarith only [h]
  intro n p
  have eq (ω : Noise n p k → ℝ) (c : Fin p → Fin m) :
      sepPhi n u (Xc ω * rowsV V c) = sepPhi n v (Xc ω * rowsV W c) := by
    have er : rowsV V c = R • rowsV W c := by
      ext i j
      exact (congrFun (he (c i)) j).symm
    rw [er, Matrix.mul_smul]
    rfl
  constructor
  · simp only [EgsV,gsV,eq]
  intro lam
  have ee (ω : Noise n p k → ℝ) : Eng n lam u V ω = Eng n lam v W ω := by
    funext c
    simp only [Eng,eq]
  have hμ := fun i => (hV.pos i).le
  simp only [Fmu_eq hμ,FFG_eq hμ,ee,and_self]

/-- The two-spin conclusion in the original coordinates, with the variational
value evaluated in unit-ball coordinates. -/
theorem cor_matrix_compact_two_scaled {α : ℝ}
    {V : Fin 2 → Fin k → ℝ} {μ : Fin 2 → ℝ} (hV : FinSet V μ)
    {R : ℝ} (hR : 0 < R) (hb : ∀ i, V i ⬝ᵥ V i ≤ R ^ 2) (hα : 0 < α)
    {u : (Fin k → ℝ) → ℝ} {ℓ : Loss k} (hℓ : ℓ.OK) (hu : ℓ.u = fun y => u (R • y)) :
    let W := R⁻¹ • V
    (∀ lam > 0, ∀ {n p : ℕ → ℕ}, Sizes α n p →
      Tendsto (fun j => ((Fmu (n j) (p j) lam V μ u : ℝ) : EReal)) atTop (𝓝 (infS α lam W μ ℓ 0))) ∧
    ∃ L : ℝ, Tendsto (fun lam => infS α lam W μ ℓ 0) atTop (𝓝 (L : EReal)) ∧
      ∀ {n p : ℕ → ℕ}, Sizes α n p → Tendsto (fun j => EgsV (n j) (p j) V u 0) atTop (𝓝 L) := by
  obtain ⟨hW,hU,h⟩ := scale_product hV hR hb u 0
  obtain ⟨hf,L,hl,hg⟩ := cor_matrix_compact_two hW hU hα hℓ
  refine ⟨fun lam hlam n p hs => ?_, L, hl, fun {n p} hs => ?_⟩
  · exact (hf lam hlam hs).congr (fun j => by
      rw [hu, ((h (n j) (p j)).2 lam).1])
  · exact (hg hs).congr (fun j => by rw [hu, (h (n j) (p j)).1])

end GaussianComparison.Cascade
