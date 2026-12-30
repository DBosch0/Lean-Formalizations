import GaussianComparison.Quant.Augmented

namespace GaussianComparison.Quant.Edges
open MeasureTheory ProbabilityTheory Real Finset GaussianComparison.Gauss Augmented
noncomputable section
variable {n p K : ℕ} [NeZero K]

private theorem coordinates {a b : ℕ} (f : Fin a → Fin b) (hf : Function.Injective f) :
    MeasurePreserving (fun x i => x (f i)) (gaussPi b) (gaussPi a) := by
  refine ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply _,?_⟩
  have h : iIndepFun (fun (i : Fin b) (x : Fin b → ℝ) => x i) (gaussPi b) :=
    iIndepFun_pi (μ := fun _ => gaussianReal 0 1) (X:=fun _ x => x) (fun _ => aemeasurable_id)
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply (f i)).aemeasurable)).mp
    (h.precomp hf)]
  exact congrArg Measure.pi (funext fun i =>
    (measurePreserving_eval (fun _ : Fin b => gaussianReal 0 1) (f i)).map_eq)

private theorem radius {a b : ℕ} (f : (Fin b → ℝ) → Fin a → ℝ)
    (mp : MeasurePreserving f (gaussPi b) (gaussPi a)) :
    Integrable (fun x => enrm (f x)) (gaussPi b) ∧
      (∫ x, enrm (f x) ∂gaussPi b) = ChiMean.mean a := by
  have e : (∫ x, enrm (f x) ∂gaussPi b) = ChiMean.mean a := by
    have h := integral_map (μ:=gaussPi b) mp.measurable.aemeasurable (f:=enrm) continuous_enrm.aestronglyMeasurable
    rw [mp.map_eq] at h
    exact h.symm
  refine ⟨?_,e⟩
  by_cases ha : a = 0
  · subst a; simp [enrm]
  apply Integrable.of_integral_ne_zero
  rw [e,ChiMean.formula (Nat.pos_of_ne_zero ha)]
  have hp : 0 < (a:ℝ) := by positivity
  exact (div_pos (mul_pos (by positivity) (Gamma_pos_of_pos (by positivity)))
    (Gamma_pos_of_pos (by positivity))).ne'

abbrev D (n p : ℕ) := n*p+p+n+1

private theorem g :
    Integrable (fun x => enrm (gB n x)) (gaussPi (D n p)) ∧
    (∫ x, enrm (gB n x) ∂gaussPi (D n p)) = ChiMean.mean p := by
  apply radius
  apply coordinates (ig n)
  intro i j h
  exact Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ (Fin.castSucc_injective _ h))

private theorem h :
    Integrable (fun x => enrm (hB p x)) (gaussPi (D n p)) ∧
    (∫ x, enrm (hB p x) ∂gaussPi (D n p)) = ChiMean.mean n := by
  apply radius
  apply coordinates (ih p)
  intro i j h
  exact Fin.natAdd_injective _ _ (Fin.castSucc_injective _ h)

private theorem last :
    Integrable (fun x => x (Fin.last (n*p+p+n))) (gaussPi (D n p)) ∧
    (∫ x, x (Fin.last _) ∂gaussPi (D n p)) = 0 := by
  have mp := measurePreserving_eval (fun _ : Fin (D n p) => gaussianReal 0 1) (Fin.last _)
  have e := integral_map (μ:=gaussPi (D n p)) mp.measurable.aemeasurable (f:=id) aestronglyMeasurable_id
  simp only [id_eq,mp.map_eq,integral_id_gaussianReal] at e
  exact ⟨(memLp_coord_gauss _).integrable (by norm_num),e.symm⟩

theorem high_mean {u : Fin K → Fin n → ℝ} {v : Fin K → Fin p → ℝ}
    (hu : ∀ i, enrm (u i) = 1) (hv : ∀ i, enrm (v i) = 1) :
    ∫ x, high u v x ∂gaussPi (D n p) ≤ √n + √p := by
  obtain ⟨hc,hi,_⟩ := gaussian_conc_tail_gaussV zero_le_one (high_lip hu hv)
  have hg := g (n:=n) (p:=p)
  have hh := h (n:=n) (p:=p)
  have hl := last (n:=n) (p:=p)
  have e := OrderMean.expectation (hc.measurable.add (measurable_pi_apply (Fin.last _)))
    ((continuous_enrm.comp continuous_gB).measurable.add
      (continuous_enrm.comp continuous_hB).measurable) (hi.add hl.1) (hg.1.add hh.1)
  have he : ∀ t, (gaussPi (D n p)).real {x | t < high u v x + x (Fin.last _)} ≤
      (gaussPi (D n p)).real {x | t < enrm (gB n x) + enrm (hB p x)} := by
    intro t
    refine (measureReal_mono ?_).trans ((slepian_net u v hu hv t).trans (measureReal_mono ?_))
    · intro x hx
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun i => bil x (u i) (v i))
      exact ⟨i,by rw [← hi]; exact hx⟩
    · rintro x ⟨i,hi⟩
      have a := inner_le_enrm (gB n x) (v i)
      have b := inner_le_enrm (hB p x) (u i)
      rw [hu,mul_one] at b
      rw [hv,mul_one] at a
      exact hi.trans_le (add_le_add a b)
  specialize e he
  simp only [Pi.add_apply,Function.comp_apply] at e
  rw [integral_add hi hl.1,hl.2,add_zero,integral_add hg.1 hh.1,hg.2,hh.2,add_comm (ChiMean.mean p)] at e
  exact e.trans (add_le_add (ChiMean.upper _) (ChiMean.upper _))

private theorem cover (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    ∃ L, 0 < L ∧ ∃ u : Fin L → Fin n → ℝ, (∀ i, enrm (u i) = 1) ∧
      ∀ z, ∃ i, (1-δ)*enrm z ≤ z ⬝ᵥ u i := by
  obtain ⟨L,u,hu,hcov⟩ := exists_enet hn hd
  have hl : 0 < L := by
    obtain ⟨a,h⟩ := sph_nonempty hn
    obtain ⟨i,_⟩ := hcov a h
    exact Nat.zero_lt_of_lt i.isLt
  refine ⟨L,hl,u,hu,?_⟩
  intro z
  obtain ⟨a,ha,he⟩ := witness hn z
  obtain ⟨i,hi⟩ := hcov a ha
  have h := (inner_le_enrm z (a - u i)).trans (mul_le_mul_of_nonneg_left hi (enrm_nonneg _))
  change z ⬝ᵥ (a - u i) ≤ _ at h
  rw [dotProduct_sub,dotProduct_comm z a,he] at h
  exact ⟨i,by linarith⟩

private theorem approx (hn : 0 < n) {v : Fin K → Fin p → ℝ}
    (hv : ∀ i, enrm (v i) = 1) {δ : ℝ} (hd : 0 < δ) :
    (1-δ)*ChiMean.mean n - ChiMean.mean p ≤ ∫ x, low n v x ∂gaussPi (D n p) := by
  obtain ⟨L,hl,u,hu,hcov⟩ := cover hn hd
  have : NeZero L := ⟨hl.ne'⟩
  obtain ⟨hc,hi,_⟩ := gaussian_conc_tail_gaussV zero_le_one (low_lip hn hv)
  have hg := g (n:=n) (p:=p)
  have hh := h (n:=n) (p:=p)
  have hj := last (n:=n) (p:=p)
  have e := OrderMean.expectation
    ((measurable_const.mul (continuous_enrm.comp continuous_hB).measurable).sub
      (continuous_enrm.comp continuous_gB).measurable)
    (hc.measurable.add (measurable_pi_apply (Fin.last _)))
    ((hh.1.const_mul (1-δ)).sub hg.1) (hi.add hj.1)
  have he : ∀ t, (gaussPi (D n p)).real {x | t < (1-δ)*enrm (hB p x) - enrm (gB n x)} ≤
      (gaussPi (D n p)).real {x | t < low n v x + x (Fin.last _)} := by
    intro t
    refine (measureReal_mono ?_).trans ((Augmented.lower u v hu hv t).trans (measureReal_mono ?_))
    · intro x hx
      change t < (1-δ)*enrm (hB p x) - enrm (gB n x) at hx
      simp only [Set.mem_ofPred_eq,mm2,lt_inf'_iff,lt_sup'_iff,mem_univ,true_implies,true_and]
      intro i
      obtain ⟨j,hj⟩ := hcov (hB p x)
      have a := inner_le_enrm (gB n x) (-v i)
      have hneg : enrm (-v i) = 1 := by simpa [enrm] using hv i
      rw [hneg,mul_one] at a
      change gB n x ⬝ᵥ (-v i) ≤ _ at a
      rw [dotProduct_neg] at a
      exact ⟨j,by linarith⟩
    · intro x hx
      obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => enrm (Gv (n:=n) x (v i)))
      simp only [Set.mem_ofPred_eq,mm2,lt_inf'_iff,lt_sup'_iff,mem_univ,true_implies,true_and] at hx
      obtain ⟨j,hj⟩ := hx i
      rw [bil_eq] at hj
      have h := inner_le_enrm (u j) (Gv (n:=n) x (v i))
      rw [hu,one_mul] at h
      change t < low n v x + _
      unfold low
      rw [hi]
      exact hj.trans_le (add_le_add h le_rfl)
  specialize e he
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply] at e
  rw [integral_add hi hj.1,hj.2,add_zero,integral_sub (hh.1.const_mul _) hg.1,
    integral_const_mul,hg.2,hh.2] at e
  exact e

theorem low_mean (hn : 0 < n) {v : Fin K → Fin p → ℝ}
    (hv : ∀ i, enrm (v i) = 1) :
    ChiMean.mean n - ChiMean.mean p ≤ ∫ x, low n v x ∂gaussPi (D n p) := by
  have ht : Continuous (fun δ : ℝ => (1-δ)*ChiMean.mean n - ChiMean.mean p) := by fun_prop
  have h := le_of_tendsto (ht.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
    (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.mono fun _ hd => approx hn hv hd)
  simpa using h

private theorem compact_bound {ι : Type*} (U : ι → Set (Fin n → ℝ))
    (ho : ∀ i, IsOpen (U i)) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ (m : ℕ) [NeZero m] (f : Fin m → ι),
      (gaussPi n).real (⋃ i, U (f i)) ≤ a) : (gaussPi n).real (⋃ i, U i) ≤ a := by
  classical
  have aux (S : Set (Fin n → ℝ)) : (gaussPi n).real S ≤ a ↔ gaussPi n S ≤ ENNReal.ofReal a := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ha]; rfl
  rw [aux,
    (isOpen_iUnion ho).measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
  obtain ⟨T,ht⟩ := hc.elim_finite_subcover U ho hK
  by_cases he : T.Nonempty
  · let e := (Fintype.equivFin T).symm
    have : NeZero (Fintype.card T) :=
      ⟨(Fintype.card_pos_iff.mpr (by obtain ⟨x,hx⟩ := he; exact ⟨⟨x,hx⟩⟩)).ne'⟩
    refine (measure_mono ?_).trans ((aux
      _).mp (h _ (fun i => (e i).val)))
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨h1,h2⟩ := Set.mem_iUnion.mp hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,h1⟩
    exact Set.mem_iUnion.mpr ⟨j,by rw [hj]; exact h2⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp he] at ht
    simp at ht
    simp [ht]

def big (n p : ℕ) (t : ℝ) (v : Sph n × Sph p) :=
  {x : Space n p | √n+√p+t < bil x v.1 v.2}

def small (n p : ℕ) (t : ℝ) (v : Sph p) :=
  {x : Space n p | enrm (Gv (n:=n) x v) < √n-√p-t}

theorem big_open (t : ℝ) (v : Sph n × Sph p) : IsOpen (big n p t v) :=
  isOpen_lt continuous_const (by unfold bil; fun_prop)

theorem small_open (t : ℝ) (v : Sph p) : IsOpen (small n p t v) :=
  isOpen_lt (continuous_enrm.comp (by unfold Gv; fun_prop)) continuous_const

theorem big_tail (n p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (gaussPi (D n p)).real (⋃ v, big n p t v) ≤ exp (-t^2/2) := by
  refine compact_bound _ (big_open _) (exp_pos _).le ?_
  intro m inst f
  let u := fun i => (f i).1.val
  let v := fun i => (f i).2.val
  have hu : ∀ i, enrm (u i) = 1 := fun i => (f i).1.property
  have hv : ∀ i, enrm (v i) = 1 := fun i => (f i).2.property
  have e := ((gaussian_conc_tail_gaussV zero_le_one (high_lip hu hv)).2.2 t ht).1
  rw [one_pow,mul_one] at e
  refine (measureReal_mono ?_).trans e
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  change √n+√p+t < bil x (u i) (v i) at hi
  have h : bil x (u i) (v i) ≤ high u v x := le_sup' (fun j => bil x (u j) (v j)) (mem_univ i)
  change t ≤ high u v x - ∫ y, high u v y ∂gaussPi (D n p)
  linarith [high_mean hu hv]

theorem small_tail (hp : 0 < p) (hn : p+2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (gaussPi (D n p)).real (⋃ v, small n p t v) ≤ exp (-t^2/2) := by
  refine compact_bound _ (small_open _) (exp_pos _).le ?_
  intro m inst f
  let v := fun i => (f i).val
  have hv : ∀ i, enrm (v i) = 1 := fun i => (f i).property
  have hn' : 0 < n := by omega
  have e := ((gaussian_conc_tail_gaussV zero_le_one (low_lip hn' hv)).2.2 t ht).2
  rw [one_pow,mul_one] at e
  refine (measureReal_mono ?_).trans e
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  change enrm (Gv (n:=n) x (v i)) < √n-√p-t at hi
  have h : low n v x ≤ enrm (Gv (n:=n) x (v i)) := inf'_le (fun j => enrm (Gv (n:=n) x (v j))) (mem_univ i)
  change low n v x - (∫ y, low n v y ∂gaussPi (D n p)) ≤ -t
  linarith [(ChiMean.gap hp hn).trans (low_mean hn' hv)]

end
end GaussianComparison.Quant.Edges
