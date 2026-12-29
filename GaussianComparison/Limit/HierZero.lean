import GaussianComparison.Limit.HierCodeFin
import GaussianComparison.Limit.HierSupInf

/-! The degenerate Gaussian increment in the one-step pure-code problem. -/
noncomputable section
open Real MeasureTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)
namespace GaussianComparison.Limit
open HierCode

/-- At zero variance the tilted integral has no random increment. -/
def Pclosed (α γ A t B κ : ℝ) : ℝ :=
  if t = 0 then Jin B κ - √A * vgam γ / √α + κ / 2 * (A - A * B)
  else Pform α γ A t B κ

def PinfClosed (α γ B κ : ℝ) : ℝ :=
  sInf {v | ∃ A t : ℝ, 0 ≤ A ∧ 0 ≤ t ∧ v = Pclosed α γ A t B κ}

lemma I1_zero {p : ℕ} (hp : 0 < p) (γ k A : ℝ) :
    I1 γ k A 0 p = -(k * √A) * ((∫ g, nrm g ∂gaussPi p) / √p) *
      (∫ c, qmin hp c ∂codeMeas p (Mcode γ p)) := by
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0, Mcode_pos γ p⟩⟩
  have he (g : Fin p → ℝ) : √(sqn (Matrix.of fun r (_ : Fin 1) => g r)) = nrm g := by
    simp [sqn, frob, nrm, pow_two]
  simp_rw [I1, logZtG_zero, integral_const_mul, integral_iInf_frob hp (Mcode_pos γ p), he]
  rw [integral_div, integral_const_mul, integral_mul_const, integral_mul_const]
  have hp0 : 0 < (p : ℝ) := by positivity
  field_simp
  ring_nf
  rw [sq_sqrt hp0.le]
  ring

/-- The shared-code limit for every nonnegative variance. -/
theorem lem_hiercode_closed {α γ : ℝ} {n p : ℕ → ℕ} (hα : 1 < α) (hγ : 0 < γ) (hs : Sizes α n p) {A0 τ2 B0 κ : ℝ}
    (hA0 : 0 ≤ A0) (hτ : 0 ≤ τ2) (hB0 : B0 ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 < κ) :
    Tendsto (fun j => PshPure γ (n j) (p j) A0 τ2 B0 κ) atTop (𝓝 (Pclosed α γ A0 τ2 B0 κ)) := by
  rcases hτ.eq_or_lt with hτ|hτ
  case inr => simpa only [Pclosed, ite_eq_right hτ.ne'] using lem_hiercode hα hγ hs hA0 hτ hB0 hκ
  subst τ2
  have hα0 : 0 < α := by linarith
  have hnt : Tendsto n atTop atTop := by
    have h1 : Tendsto (fun j => (n j : ℝ) / p j * p j) atTop atTop :=
      hs.ratio.pos_mul_atTop hα0 (tendsto_natCast_atTop_atTop.comp hs.tend)
    refine tendsto_natCast_atTop_iff.1 (h1.congr fun j => ?_)
    have : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hs.pos j).2.ne'
    field_simp
  have hkt : Tendsto (fun j => κ * √((n j : ℝ) / p j)) atTop (𝓝 (κ * √α)) :=
    ((Real.continuous_sqrt.tendsto α).comp hs.ratio).const_mul κ
  have hg : Tendsto (fun j => (∫ g, nrm g ∂gaussPi (p j)) / √(p j)) atTop (𝓝 1) :=
    PureCode.tendsto_of_abs_sub_le
      (PureCode.sqrt_div_tendsto_zero (tendsto_natCast_atTop_atTop.comp hs.tend) C4)
      fun j => (pi_norm_mean (hs.pos j).2 (id : Fin (p j) → Fin (p j)) Function.injective_id).2
  have hT1 : Tendsto (fun j => I1 γ (κ * √((n j : ℝ) / p j)) A0 0 (p j)) atTop
      (𝓝 (-(κ * √α * √A0) * 1 * (-vgam γ))) :=
    (((hkt.mul_const (√A0)).neg.mul hg).mul (qmin_mean hγ hs.tend fun j => (hs.pos j).2)).congr
      fun j => (I1_zero (hs.pos j).2 γ _ A0).symm
  have hT2 : Tendsto (fun j => I2 κ B0 (n j)) atTop (𝓝 (-(κ * Jin B0 κ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hnt.eventually (I2_lim hB0 hκ (half_pos hε))] with j h1
    rw [Real.dist_eq, sub_neg_eq_add]
    exact h1.2.trans_lt (by linarith)
  have hlim := ((((hs.ratio.inv₀ hα0.ne').mul hT1).add hT2).const_mul (-κ⁻¹)).add_const (κ / 2 * (A0 + 0 - A0 * B0))
  have e : -κ⁻¹ * (α⁻¹ * (-(κ * √α * √A0) * 1 * (-vgam γ)) + -(κ * Jin B0 κ)) + κ / 2 * (A0 + 0 - A0 * B0) =
      Pclosed α γ A0 0 B0 κ := by
    simp only [Pclosed, ite_true, add_zero]
    field_simp
    ring_nf
    rw [sq_sqrt hα0.le]
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [hnt.eventually (I2_lim hB0 hκ one_pos)] with j h1
  exact (PshPure_eq (hs.pos j).1 (hs.pos j).2 hκ le_rfl h1.1).symm


/-- The extra endpoint cannot lower the variational value. -/
theorem PinfClosed_eq {α γ B κ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hB : B < 1) (hk : 0 < κ) :
    PinfClosed α γ B κ = Pinf α γ B κ := by
  let S := {v | ∃ A t : ℝ, 0 ≤ A ∧ 0 < t ∧ v = Pform α γ A t B κ}
  let T := {v | ∃ A t : ℝ, 0 ≤ A ∧ 0 ≤ t ∧ v = Pclosed α γ A t B κ}
  have hs : S.Nonempty := ⟨_,0,1,le_rfl,one_pos,rfl⟩
  have hb : BddBelow S := by
    refine ⟨Jin B κ - (γ + Dcost B) / (α * κ), ?_⟩
    rintro _ ⟨A,t,hA,ht,rfl⟩
    exact Pform_ge hα hk ht hA hB
  have hsub : S ⊆ T := by
    rintro _ ⟨A,t,hA,ht,rfl⟩
    exact ⟨A,t,hA,ht.le,by rw [Pclosed, ite_eq_right ht.ne']⟩
  have hl : ∀ x ∈ T, sInf S ≤ x := by
    rintro _ ⟨A,t,hA,ht,rfl⟩
    rcases ht.eq_or_lt with ht|ht
    case inr =>
      rw [Pclosed, ite_eq_right ht.ne']
      exact csInf_le hb ⟨A,t,hA,ht,rfl⟩
    subst t
    rw [Pclosed, ite_eq_left rfl]
    obtain ⟨hv,hv1,hc⟩ := Cf_vgam hγ
    have hu (u : ℝ) (hu : 0 < u) : √A * vgam γ / √α ≤ Jt α γ A u κ := by
      have hz : (0 : ℝ) ≤ sSup (bset α κ u 0) := by
        apply le_csSup (bset_bdd hα hk hu one_pos le_rfl (by norm_num)).1
        exact ⟨√u, sqrt_pos.2 hu, by simp [sq_sqrt hu.le, hu.ne']⟩
      rw [Jt_eq]
      refine le_trans ?_ (le_csSup (Jt_le hα hk hu hA zero_lt_one).1
        ⟨vgam γ,0,hv,le_rfl,le_rfl,by nlinarith,rfl⟩)
      have he : C2 (vgam γ) 0 = γ := by simpa [C2,Cf] using hc
      simp only [he, sub_self, max_self, zero_div, sub_zero]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hz)
    by_contra! h
    let u := (sInf S - (Jin B κ - √A * vgam γ / √α + κ / 2 * (A - A * B))) / κ
    have hp : 0 < u := div_pos (sub_pos.2 h) hk
    have he := div_mul_cancel₀ (sInf S - (Jin B κ - √A * vgam γ / √α +
      κ / 2 * (A - A * B))) hk.ne'
    have hm : sInf S ≤ Pform α γ A u B κ := csInf_le hb ⟨A,u,hA,hp,rfl⟩
    unfold Pform at hm
    have hju := hu u hp
    unfold u at hm hju
    linarith
  exact le_antisymm (le_csInf hs fun _ hx => csInf_le (show BddBelow T from ⟨_,hl⟩)
    (hsub hx)) (le_csInf (hs.mono hsub) hl)


/-- Full variational statement including zero variance. -/
theorem thm_hiersupinf_closed {α γ : ℝ} (hα : 1 < α) (hγ : 0 < γ) :
    sSup {v | ∃ κ B0 : ℝ, 0 < κ ∧ B0 ∈ Set.Ico (0 : ℝ) 1 ∧ v = PinfClosed α γ B0 κ} = √(sq α γ) ∧
    0 < kstar α γ ∧ B0star α γ ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < tau2min α γ ∧
    PinfClosed α γ (B0star α γ) (kstar α γ) = √(sq α γ) ∧
    (∀ τ2 ≥ tau2min α γ, Pclosed α γ (A0star α γ) τ2 (B0star α γ) (kstar α γ) = √(sq α γ)) ∧
    (1 - α ^ (-(1 / 2 : ℝ)) ≤ sq α γ → B0star α γ = 0 ∧ A0star α γ = 0) := by
  obtain ⟨hs,hk,hB,ht,hi,hf,hphase⟩ := thm_hiersupinf hα hγ
  have ha : 0 < α := by linarith
  refine ⟨?_,hk,hB,ht,?_,?_,hphase⟩
  · convert hs using 2
    ext x
    constructor <;> rintro ⟨k,B,hk',hB',rfl⟩ <;> refine ⟨k,B,hk',hB',?_⟩
    · exact PinfClosed_eq ha hγ hB'.2 hk'
    · exact (PinfClosed_eq ha hγ hB'.2 hk').symm
  · rwa [PinfClosed_eq ha hγ hB.2 hk]
  · intro t h
    rw [Pclosed, ite_eq_right (ht.trans_le h).ne']
    exact hf t h

end GaussianComparison.Limit
