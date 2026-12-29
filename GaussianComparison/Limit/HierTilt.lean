import GaussianComparison.Limit.HierCode

open Finset Real MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open GaussianComparison.Static
open GaussianComparison.Gauss (gaussPi)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace GaussianComparison.Limit

namespace HierCode

/-! ### The tilt term: definitions -/

section TiltDef

variable {p M : ℕ}

/-- `√p a R₀ + τ z·R`: the tilt of the codeword `R` when the root direction is the first basis vector. -/
def tX (hp : 0 < p) (a τ : ℝ) (z : Fin p → ℝ) (R : Mat p 1) : ℝ := a * √p * R ⟨0, hp⟩ 0 + τ * ip z R

/-- `E₁ exp(k max_i [√p a R_{i,0} + τ z·R_i])`. -/
def Ztl (hp : 0 < p) (k a τ : ℝ) (c : Fin M → Mat p 1) : ℝ :=
  ∫ z, exp (k * ⨆ i, tX hp a τ z (c i)) ∂gaussPi p

lemma measurable_ip_left (R : Mat p 1) : Measurable fun z : Fin p → ℝ => ip z R := by unfold ip; fun_prop

lemma measurable_tX (hp : 0 < p) (a τ : ℝ) (R : Mat p 1) : Measurable fun z => tX hp a τ z R := by
  have := measurable_ip_left R; unfold tX; fun_prop

lemma measurable_ip2 : Measurable fun x : (Fin p → ℝ) × Mat p 1 => ip x.1 x.2 :=
  Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp measurable_fst).mul
    ((measurable_mat_entry k 0).comp measurable_snd)

lemma measurable_tX2 (hp : 0 < p) (a τ : ℝ) : Measurable fun x : (Fin p → ℝ) × Mat p 1 => tX hp a τ x.1 x.2 := by
  have h1 := measurable_ip2 (p := p)
  have h2 : Measurable fun x : (Fin p → ℝ) × Mat p 1 => x.2 ⟨0, hp⟩ 0 := (measurable_mat_entry _ 0).comp measurable_snd
  unfold tX; exact (h2.const_mul _).add (h1.const_mul _)

lemma exp_sup_le [Nonempty (Fin M)] (k : ℝ) (X : Fin M → ℝ) : exp (k * ⨆ i, X i) ≤ ∑ i, exp (k * X i) := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := X)
  rw [← hi]
  exact Finset.single_le_sum (f := fun i => exp (k * X i)) (fun i _ => (exp_pos _).le) (Finset.mem_univ i)

lemma integrable_exp_ip (b : ℝ) (R : Mat p 1) : Integrable (fun z => exp (b * ip z R)) (gaussPi p) := by
  have e : (fun z : Fin p → ℝ => exp (b * ip z R)) = fun z => ∏ k, exp ((b * R k 0) * z k) := by
    funext z; rw [← Real.exp_sum]; congr 1; simp only [ip, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact Integrable.fintype_prod (f := fun k x => exp ((b * R k 0) * x)) fun k => integrable_exp_mul_gaussianReal _

lemma integrable_Ztl [Nonempty (Fin M)] (hp : 0 < p) (k a τ : ℝ) (c : Fin M → Mat p 1) :
    Integrable (fun z => exp (k * ⨆ i, tX hp a τ z (c i))) (gaussPi p) := by
  have hm : Measurable fun z => exp (k * ⨆ i, tX hp a τ z (c i)) :=
    ((Measurable.iSup fun i => measurable_tX hp a τ (c i)).const_mul k).exp
  have hint : ∀ i, Integrable (fun z => exp (k * tX hp a τ z (c i))) (gaussPi p) := fun i => by
    have e : (fun z => exp (k * tX hp a τ z (c i))) = fun z => exp (k * (a * √p * c i ⟨0, hp⟩ 0)) *
        exp ((k * τ) * ip z (c i)) := by
      funext z; rw [← exp_add]; congr 1; unfold tX; ring
    rw [e]; exact (integrable_exp_ip _ _).const_mul _
  refine (integrable_finsetSum Finset.univ fun i _ => hint i).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_sup_le k _

end TiltDef

/-! ### Lower bound for the tilt term -/

section TiltLower

variable {p : ℕ}

/-- `z⊥ · R⊥`. -/
def pz (hp : 0 < p) (z : Fin p → ℝ) (R : Mat p 1) : ℝ := ip z R - z ⟨0, hp⟩ * R ⟨0, hp⟩ 0

/-- `|z⊥|²`. -/
def pn2 (hp : 0 < p) (z : Fin p → ℝ) : ℝ := ∑ k, z k ^ 2 - z ⟨0, hp⟩ ^ 2

lemma sum_split (hp : 0 < p) (f : Fin p → ℝ) :
    ∑ k, f k = f ⟨0, hp⟩ + ∑ k, if k = ⟨0, hp⟩ then 0 else f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp⟩ : Fin p))]
  congr 1
  rw [← Finset.add_sum_erase _ (fun k => if k = ⟨0, hp⟩ then 0 else f k) (Finset.mem_univ (⟨0, hp⟩ : Fin p))]
  simp only [if_true, zero_add]
  exact Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]

lemma sqn_eq (R : Mat p 1) : sqn R = ∑ k, R k 0 ^ 2 := by
  simp only [sqn, frob, Fin.sum_univ_one]; exact Finset.sum_congr rfl fun k _ => by ring

lemma pn2_eq (hp : 0 < p) (z : Fin p → ℝ) : pn2 hp z = ∑ k, (if k = ⟨0, hp⟩ then 0 else z k) ^ 2 := by
  have h := sum_split hp fun k => z k ^ 2
  have h2 : ∑ k, (if k = ⟨0, hp⟩ then 0 else z k) ^ 2 = ∑ k, if k = ⟨0, hp⟩ then 0 else z k ^ 2 :=
    Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [pn2, h2]; linarith

lemma pn2_nonneg (hp : 0 < p) (z : Fin p → ℝ) : 0 ≤ pn2 hp z := by
  rw [pn2_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pz_eq (hp : 0 < p) (z : Fin p → ℝ) (R : Mat p 1) :
    pz hp z R = ip (fun k => if k = ⟨0, hp⟩ then 0 else z k) R := by
  have h := sum_split hp fun k => z k * R k 0
  have h2 : ip (fun k => if k = ⟨0, hp⟩ then 0 else z k) R = ∑ k, if k = ⟨0, hp⟩ then 0 else z k * R k 0 := by
    simp only [ip, ite_mul, zero_mul]
  rw [pz, h2, ip]; linarith

/-- The event `{z₀ ≥ √p ζ, |z⊥|² ≤ pB}`. -/
def Gz (hp : 0 < p) (ζ B : ℝ) : Set (Fin p → ℝ) := {z | √p * ζ ≤ z ⟨0, hp⟩ ∧ pn2 hp z ≤ p * B}

/-- The event `z⊥·R⊥ ≥ √p μ |R⊥|`. -/
def Ez (hp : 0 < p) (μ : ℝ) : Set ((Fin p → ℝ) × Mat p 1) :=
  {x | √p * μ * √(p - x.2 ⟨0, hp⟩ 0 ^ 2) ≤ pz hp x.1 x.2}

/-- The window for the root cosine. -/
def Iv (hp : 0 < p) (v v' : ℝ) : Set (Mat p 1) := {R | √p * v ≤ R ⟨0, hp⟩ 0 ∧ R ⟨0, hp⟩ 0 ≤ √p * v'}

lemma measurableSet_Gz (hp : 0 < p) (ζ B : ℝ) : MeasurableSet (Gz hp ζ B) := by
  have m1 : MeasurableSet {z : Fin p → ℝ | √p * ζ ≤ z ⟨0, hp⟩} := measurableSet_le measurable_const (by fun_prop)
  have m2 : MeasurableSet {z : Fin p → ℝ | pn2 hp z ≤ p * B} :=
    measurableSet_le (by unfold pn2; fun_prop) measurable_const
  exact m1.inter m2

lemma measurableSet_Iv (hp : 0 < p) (v v' : ℝ) : MeasurableSet (Iv hp v v') :=
  (measurableSet_le measurable_const (measurable_mat_entry _ 0)).inter
    (measurableSet_le (measurable_mat_entry _ 0) measurable_const)

lemma measurableSet_Ez (hp : 0 < p) (μ : ℝ) : MeasurableSet (Ez hp μ) := by
  have h2 : Measurable fun x : (Fin p → ℝ) × Mat p 1 => x.2 ⟨0, hp⟩ 0 := (measurable_mat_entry _ 0).comp measurable_snd
  have h3 : Measurable fun x : (Fin p → ℝ) × Mat p 1 => x.1 ⟨0, hp⟩ := by fun_prop
  have h4 : Measurable fun x : (Fin p → ℝ) × Mat p 1 => pz hp x.1 x.2 := measurable_ip2.sub (h3.mul h2)
  exact measurableSet_le (((h2.pow_const 2).const_sub _).sqrt.const_mul _) h4

/-- The exponent of the leaf event. -/
def rateL (ζ m s η : ℝ) : ℝ :=
  log s + (1 - s ^ 2) / 2 - ((ζ + s * η) ^ 2 + m ^ 2) / 2 - η * (|1 - s ^ 2| / 2 + s * (|ζ + s * η| + |m|))

/-- Every codeword in the window is hit with probability at least `e^{p rateL}/2`; two-sided window for `z₀`. -/
lemma leaf_low2 (hp : 0 < p) {ζ m s η : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (hη : 0 < η)
    (hpη : (2 + V4) / (η ^ 2 * p) ≤ 1 / 2) {R : Mat p 1} (hR : sqn R = p) (hR0 : R ⟨0, hp⟩ 0 ^ 2 < p) :
    exp (p * rateL ζ m s η) / 2 ≤
      (gaussPi p).real {z | (z ∈ Gz hp ζ (m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2)) ∧ z ⟨0, hp⟩ ≤ √p * (ζ + 2 * s * η)) ∧
        (z, R) ∈ Ez hp (m - s * η)} := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hsp2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  set i0 : Fin p := ⟨0, hp⟩ with hi0
  set D := √((p : ℝ) - R i0 0 ^ 2) with hD
  have hDpos : 0 < D := Real.sqrt_pos.2 (by linarith)
  have hD2 : D ^ 2 = p - R i0 0 ^ 2 := Real.sq_sqrt (by linarith)
  set r : Fin p → ℝ := fun k => if k = i0 then 0 else R k 0 / D with hr
  have hr1 : ∑ k, r k ^ 2 = 1 := by
    have h := sum_split hp fun k => R k 0 ^ 2
    rw [← sqn_eq, hR] at h
    have h2 : ∀ k, r k ^ 2 = (if k = i0 then 0 else R k 0 ^ 2) / D ^ 2 := fun k => by
      simp only [hr]; split_ifs <;> simp [div_pow]
    simp_rw [h2]
    rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity), hD2]; linarith
  have hr0 : r i0 = 0 := by simp [hr]
  have he0 : ∀ f : Fin p → ℝ, ∑ k, e0 hp k * f k = f i0 := fun f => by simp [e0, Pi.single_apply, hi0]
  have horth : ∑ k, e0 hp k * r k = 0 := by rw [he0, hr0]
  have hpzr : ∀ z, pz hp z R = D * ∑ k, z k * r k := fun z => by
    rw [pz_eq, ip, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hr, ← hi0]; split_ifs
    · simp
    · field_simp
  have h := tilt_good hp (e1 := e0 hp) (e2 := r) (sum_e0_sq hp).le hr1.le horth (β1 := ζ + s * η) (β2 := m) hs hη
    (E := {z | (z ∈ Gz hp ζ (m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2)) ∧ z ⟨0, hp⟩ ≤ √p * (ζ + 2 * s * η)) ∧
      (z, R) ∈ Ez hp (m - s * η)}) ?_
  · refine le_trans ?_ h
    have : (1 : ℝ) / 2 ≤ 1 - (2 + V4) / (η ^ 2 * p) := by linarith
    calc exp (p * rateL ζ m s η) / 2 = exp (p * rateL ζ m s η) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (exp_pos _).le
  · rintro y ⟨g1, g2, g3⟩
    rw [he0] at g1
    have k1 := abs_lt.1 g1
    have k2 := abs_lt.1 g2
    have k3 := abs_lt.1 g3
    set z : Fin p → ℝ := fun k => √p * ((ζ + s * η) * e0 hp k + m * r k) + s * y k with hz
    have hz0 : z i0 = √p * (ζ + s * η) + s * y i0 := by
      simp only [hz, hr0]; simp [e0, hi0]
    have hzr : ∑ k, z k * r k = √p * m + s * ∑ k, r k * y k := by
      have : ∀ k, z k * r k = √p * (ζ + s * η) * (e0 hp k * r k) + √p * m * r k ^ 2 + s * (r k * y k) := fun k => by
        simp only [hz]; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        horth, hr1]; ring
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show √p * ζ ≤ z i0
      rw [hz0]; nlinarith [mul_lt_mul_of_pos_left k1.1 hs]
    · show pn2 hp z ≤ _
      rw [pn2_eq]
      have h1 : ∑ k, (if k = i0 then 0 else z k) ^ 2 ≤ ∑ k, (√p * m * r k + s * y k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with hk
        · simp [sq_nonneg]
        · have : e0 hp k = 0 := by simp [e0, Pi.single_apply, hi0 ▸ hk]
          simp only [hz, this]; refine le_of_eq ?_; ring
      refine h1.trans ?_
      have h2 : ∑ k, (√p * m * r k + s * y k) ^ 2 =
          p * m ^ 2 * ∑ k, r k ^ 2 + 2 * m * s * (√p * ∑ k, r k * y k) + s ^ 2 * ∑ k, y k ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        linear_combination (m ^ 2 * r k ^ 2) * hsp2
      rw [h2, hr1]
      have h3 : √p * ∑ k, r k * y k ≤ p * η := by
        calc √p * ∑ k, r k * y k ≤ √p * (η * √p) := mul_le_mul_of_nonneg_left k2.2.le hsp.le
          _ = √(p : ℝ) ^ 2 * η := by ring
          _ = _ := by rw [hsp2]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * m * s)
      have h5 := mul_le_mul_of_nonneg_left k3.2.le (sq_nonneg s)
      nlinarith
    · show z i0 ≤ √p * (ζ + 2 * s * η)
      rw [hz0]; nlinarith [mul_lt_mul_of_pos_left k1.2 hs]
    · show √p * (m - s * η) * D ≤ pz hp z R
      rw [hpzr, hzr]
      have : √p * (m - s * η) ≤ √p * m + s * ∑ k, r k * y k := by
        nlinarith [mul_lt_mul_of_pos_left k2.1 hs]
      nlinarith [mul_le_mul_of_nonneg_right this hDpos.le]

/-- Every codeword in the window is hit with probability at least `e^{p rateL}/2`. -/
lemma leaf_low (hp : 0 < p) {ζ m s η : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (hη : 0 < η)
    (hpη : (2 + V4) / (η ^ 2 * p) ≤ 1 / 2) {R : Mat p 1} (hR : sqn R = p) (hR0 : R ⟨0, hp⟩ 0 ^ 2 < p) :
    exp (p * rateL ζ m s η) / 2 ≤
      (gaussPi p).real {z | z ∈ Gz hp ζ (m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2)) ∧ (z, R) ∈ Ez hp (m - s * η)} :=
  (leaf_low2 hp hs hm hη hpη hR hR0).trans (measureReal_mono fun _ h => ⟨h.1.1, h.2⟩)

/-- Every leaf in `Gz` hits a codeword with small probability. -/
lemma leaf_up {v v' μ B η : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ v') (hv1 : v' < 1) (hμ : 0 < μ) (hB : 0 < B)
    (hη : 0 < η) (hw : v ^ 2 + (μ * √(1 - v' ^ 2) / √B) ^ 2 < 1) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, ∀ ζ : ℝ, ∀ z ∈ Gz hp ζ B,
      (shellUnif p).real {R | R ∈ Iv hp v v' ∧ (z, R) ∈ Ez hp μ} ≤
        exp (-(p * (C2 v (μ * √(1 - v' ^ 2) / √B) - η))) := by
  have hv'0 : 0 ≤ v' := hv0.trans hv
  have h1v : 0 < 1 - v' ^ 2 := by nlinarith
  filter_upwards [cap2_up hv0 (by positivity) hw hη] with p hcap hp ζ z hz
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hsp2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have := isProbabilityMeasure_shellUnif p
  set i0 : Fin p := ⟨0, hp⟩ with hi0
  -- on the window, `|R⊥| ≥ √p √(1−v'²)`
  have hD : ∀ R ∈ Iv hp v v', √p * √(1 - v' ^ 2) ≤ √((p : ℝ) - R i0 0 ^ 2) := by
    intro R hR
    rw [← Real.sqrt_mul hp0.le]
    refine Real.sqrt_le_sqrt ?_
    have h1 : 0 ≤ R i0 0 := (by positivity : 0 ≤ √p * v).trans hR.1
    have h2 := pow_le_pow_left₀ h1 hR.2 2
    rw [mul_pow, hsp2] at h2; linarith
  have hlow : ∀ R ∈ Iv hp v v', (z, R) ∈ Ez hp μ → p * (μ * √(1 - v' ^ 2)) ≤ pz hp z R := by
    intro R hR hE
    refine le_trans ?_ (show √p * μ * √(p - R i0 0 ^ 2) ≤ pz hp z R from hE)
    calc p * (μ * √(1 - v' ^ 2)) = √p * μ * (√p * √(1 - v' ^ 2)) := by
          linear_combination (-(μ * √(1 - v' ^ 2))) * hsp2
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD R hR) (by positivity)
  by_cases hq : pn2 hp z = 0
  · -- `z⊥ = 0`: the event is empty
    have hz0 : ∀ k, (if k = i0 then 0 else z k) = 0 := by
      rw [pn2_eq] at hq
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 hq k (Finset.mem_univ k)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have : {R | R ∈ Iv hp v v' ∧ (z, R) ∈ Ez hp μ} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun R hR => ?_
      have h1 := hlow R hR.1 hR.2
      rw [pz_eq] at h1
      have h2 : ip (fun k => if k = i0 then 0 else z k) R = 0 := by
        simp only [ip, hz0, zero_mul, Finset.sum_const_zero]
      rw [h2] at h1
      have : 0 < p * (μ * √(1 - v' ^ 2)) := by positivity
      linarith
    rw [this, measureReal_empty]; exact (exp_pos _).le
  · have hqpos : 0 < pn2 hp z := lt_of_le_of_ne (pn2_nonneg hp z) (Ne.symm hq)
    set q := √(pn2 hp z) with hqdef
    have hq0 : 0 < q := Real.sqrt_pos.2 hqpos
    have hq2 : q ^ 2 = pn2 hp z := Real.sq_sqrt hqpos.le
    set e : Fin p → ℝ := fun k => (if k = i0 then 0 else z k) / q with he
    have he1 : ∑ k, e k ^ 2 = 1 := by
      simp only [he, div_pow]; rw [← Finset.sum_div, ← pn2_eq, hq2, div_self hqpos.ne']
    have he2 : ∑ k, e0 hp k * e k = 0 := by simp [e0, Pi.single_apply, he, hi0]
    refine le_trans (measureReal_mono fun R hR => ?_) (hcap (e0 hp) e (sum_e0_sq hp) he1 he2)
    refine ⟨by rw [ip_e0]; exact hR.1.1, ?_⟩
    have h1 := hlow R hR.1 hR.2
    have h2 : ip e R = pz hp z R / q := by
      rw [pz_eq]; simp only [ip, he]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2, le_div_iff₀ hq0]
    refine le_trans ?_ h1
    have h3 : q ≤ √p * √B := by
      rw [← Real.sqrt_mul hp0.le]; exact Real.sqrt_le_sqrt hz.2
    have hsB : 0 < √B := Real.sqrt_pos.2 hB
    calc √p * (μ * √(1 - v' ^ 2) / √B) * q ≤ √p * (μ * √(1 - v' ^ 2) / √B) * (√p * √B) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = √(p : ℝ) ^ 2 * (μ * √(1 - v' ^ 2)) := by field_simp
      _ = _ := by rw [hsp2]

/-- The value of the tilt on the leaf event. -/
lemma leaf_value (hp : 0 < p) {a τ v v' ζ μ B : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) (hv0 : 0 ≤ v) (hζ : 0 ≤ ζ)
    (hμ : 0 < μ) {z : Fin p → ℝ} {R : Mat p 1} (hz : z ∈ Gz hp ζ B) (hR : R ∈ Iv hp v v') (hE : (z, R) ∈ Ez hp μ) :
    p * (a * v + τ * (ζ * v + μ * √(1 - v' ^ 2))) ≤ tX hp a τ z R := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hsp2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have hR0 : 0 ≤ √p * v := by positivity
  have hD1 : √p * √(1 - v' ^ 2) ≤ √((p : ℝ) - R ⟨0, hp⟩ 0 ^ 2) := by
    rw [← Real.sqrt_mul hp0.le]
    refine Real.sqrt_le_sqrt ?_
    have h2 := pow_le_pow_left₀ (hR0.trans hR.1) hR.2 2
    rw [mul_pow, hsp2] at h2; linarith
  have h3 : p * (μ * √(1 - v' ^ 2)) ≤ pz hp z R := by
    refine le_trans ?_ (show √p * μ * √(p - R ⟨0, hp⟩ 0 ^ 2) ≤ pz hp z R from hE)
    calc p * (μ * √(1 - v' ^ 2)) = √p * μ * (√p * √(1 - v' ^ 2)) := by
          linear_combination (-(μ * √(1 - v' ^ 2))) * hsp2
      _ ≤ _ := mul_le_mul_of_nonneg_left hD1 (by positivity)
  have h4 : p * (ζ * v) ≤ z ⟨0, hp⟩ * R ⟨0, hp⟩ 0 := by
    calc p * (ζ * v) = (√p * ζ) * (√p * v) := by linear_combination (-(ζ * v)) * hsp2
      _ ≤ _ := mul_le_mul hz.1 hR.1 hR0 ((by positivity : 0 ≤ √p * ζ).trans hz.1)
  have h5 : p * (a * v) ≤ a * √p * R ⟨0, hp⟩ 0 := by
    calc p * (a * v) = a * √p * (√p * v) := by linear_combination (-(a * v)) * hsp2
      _ ≤ _ := mul_le_mul_of_nonneg_left hR.1 (by positivity)
  have h6 : ip z R = pz hp z R + z ⟨0, hp⟩ * R ⟨0, hp⟩ 0 := by rw [pz]; ring
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hτ.le
  rw [tX, h6]
  linarith

/-- The exponent of the lower bound at the point `(v, ζ, m, s)`, with perturbation `η`. -/
def lowF (γ a τ κ v ζ m s η : ℝ) : ℝ :=
  (κ - η) * (a * v + τ * (ζ * v + (m - s * η) * √(1 - (v + η) ^ 2))) + rateL ζ m s η +
    min γ (C2 v ((m - s * η) * √(1 - (v + η) ^ 2) / √(m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2))) - 2 * η) - Cf v - 2 * η

/-- **Lower bound for the tilt term**, at a fixed perturbation `η`. -/
lemma tilt_lower_eta {γ a τ κ v ζ m s η : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) (hv0 : 0 ≤ v) (hζ : 0 ≤ ζ) (hm : 0 < m)
    (hs : 0 < s) (hη : 0 < η) (hv1 : v + η < 1) (hμ : 0 < m - s * η) (hκ : η < κ)
    (hw : v ^ 2 + ((m - s * η) * √(1 - (v + η) ^ 2) / √(m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2))) ^ 2 < 1)
    (hθ : Cf v + η < min γ (C2 v ((m - s * η) * √(1 - (v + η) ^ 2) /
      √(m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2))) - 2 * η)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, ∀ k, κ - η ≤ k →
      (codeMeas p (Mcode γ p)).real {c | Ztl hp k a τ c < exp (p * lowF γ a τ κ v ζ m s η)} ≤ ε := by
  set B := m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2) with hB
  have hBpos : 0 < B := by positivity
  set μ := m - s * η with hμdef
  set w := μ * √(1 - (v + η) ^ 2) / √B with hwdef
  set θ := min γ (C2 v w - 2 * η) with hθdef
  have hCv : 0 ≤ Cf v := Cf_nonneg (by nlinarith)
  have hθ0 : 0 < θ := by linarith
  have hlim : ∀ {x : ℝ}, 0 < x → Tendsto (fun p : ℕ => exp (-(p * x))) atTop (𝓝 0) := fun {x} hx =>
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hx))
  have hη2 : Tendsto (fun p : ℕ => (2 + V4) / (η ^ 2 * p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  filter_upwards [leaf_up (v' := v + η) hv0 (by linarith) hv1 hμ hBpos hη hw,
    cap_window hv0 (show v < v + η by linarith) hv1 hη,
    hη2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (hlim (show 0 < θ - Cf v - η by linarith)).eventually (ge_mem_nhds (show (0 : ℝ) < ε / 8 by positivity)),
    (hlim hη).eventually (ge_mem_nhds (show (0 : ℝ) < ε / 16 by positivity)),
    (hlim hη).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))] with p hup hwin hV hb1 hb2 hb3 hp k hk
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hsp : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hsp2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have := isProbabilityMeasure_shellUnif p
  have : Nonempty (Fin (Mcode γ p)) := ⟨⟨0, Mcode_pos γ p⟩⟩
  -- the subset of codewords
  set M' : ℕ := ⌈exp (p * θ)⌉₊ with hM'
  have hMM : M' ≤ Mcode γ p := Nat.ceil_mono (exp_le_exp.2 (by
    rw [mul_comm γ]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hp0.le))
  have hM1 : exp (p * θ) ≤ M' := Nat.le_ceil _
  have hM2 : (M' : ℝ) ≤ 2 * exp (p * θ) := by
    have h1 := Nat.ceil_lt_add_one (exp_pos (p * θ)).le
    have h2 : 1 ≤ exp (p * θ) := Real.one_le_exp (by positivity)
    linarith
  set I := Iv hp v (v + η) with hI
  set q := (shellUnif p).real I with hq
  have hqlow : exp (-(p * (Cf v + η))) ≤ q := by
    have h := hwin (e0 hp) (sum_e0_sq hp)
    simp only [ip_e0] at h; exact h
  have hMq : exp (p * (θ - Cf v - η)) ≤ M' * q := by
    calc exp (p * (θ - Cf v - η)) = exp (p * θ) * exp (-(p * (Cf v + η))) := by rw [← exp_add]; congr 1; ring
      _ ≤ M' * q := mul_le_mul hM1 hqlow (exp_pos _).le (Nat.cast_nonneg _)
  have hMq0 : 0 < M' * q := (exp_pos _).trans_le hMq
  set y := exp (p * rateL ζ m s η) / 2 with hy
  set pp := exp (-(p * (C2 v w - η))) with hpp
  have hae : ∀ᵐ R ∂shellUnif p, R ∈ I → y ≤ (gaussPi p).real {z | z ∈ Gz hp ζ B ∧ (z, R) ∈ Ez hp μ} := by
    filter_upwards [ae_sqn_shellUnif hp] with R hR hRI
    refine leaf_low hp hs hm.le hη hV hR ?_
    have h1 : 0 ≤ R ⟨0, hp⟩ 0 := (by positivity : 0 ≤ √p * v).trans hRI.1
    have h2 := pow_le_pow_left₀ h1 hRI.2 2
    rw [mul_pow, hsp2] at h2
    have : (v + η) ^ 2 < 1 := by nlinarith
    nlinarith
  have hcount := count_lower (gaussPi p) (shellUnif p) hMM (measurableSet_Gz hp ζ B) (measurableSet_Iv hp v (v + η))
    (measurableSet_Ez hp μ) (y := y) (pp := pp) (by positivity) (exp_pos _).le hae (hup hp ζ) hMq0
  have hbound : 4 / (M' * q) + 4 * (M' * pp) ≤ ε := by
    have h1 : 4 / (M' * q) ≤ 4 * exp (-(p * (θ - Cf v - η))) := by
      rw [exp_neg, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _) hMq
    have h2 : M' * pp ≤ 2 * exp (-(p * η)) := by
      calc M' * pp ≤ 2 * exp (p * θ) * pp := mul_le_mul_of_nonneg_right hM2 (exp_pos _).le
        _ = 2 * exp (p * θ + -(p * (C2 v w - η))) := by rw [hpp, exp_add]; ring
        _ ≤ 2 * exp (-(p * η)) := by
            refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) zero_le_two
            have := mul_le_mul_of_nonneg_left (min_le_right γ (C2 v w - 2 * η)) hp0.le
            change p * θ ≤ _ at this
            linarith
    linarith
  refine le_trans (measureReal_mono fun c hc => ?_) (hcount.trans hbound)
  -- on the complement, `Z` is large
  simp only [Set.mem_ofPred_eq] at hc ⊢
  by_contra hcon
  push Not at hcon
  refine absurd hc (not_lt.2 ?_)
  set D := {z | z ∈ Gz hp ζ B ∧ ∃ i, c i ∈ I ∧ (z, c i) ∈ Ez hp μ} with hD
  have hDm : MeasurableSet D := by
    have : D = Gz hp ζ B ∩ ⋃ i, {z | c i ∈ I ∧ (z, c i) ∈ Ez hp μ} := by ext z; simp [hD]
    rw [this]
    refine (measurableSet_Gz hp ζ B).inter (MeasurableSet.iUnion fun i => ?_)
    exact (MeasurableSet.const _).inter (measurable_prodMk_right (measurableSet_Ez hp μ))
  set V := a * v + τ * (ζ * v + μ * √(1 - (v + η) ^ 2)) with hV'
  have hV0 : 0 ≤ V := by positivity
  have hpt : ∀ z ∈ D, p * ((κ - η) * V) ≤ k * ⨆ i, tX hp a τ z (c i) := by
    rintro z ⟨hzG, i, hiI, hiE⟩
    have h1 : p * V ≤ tX hp a τ z (c i) := leaf_value hp ha hτ hv0 hζ hμ hzG hiI hiE
    have h7 : tX hp a τ z (c i) ≤ ⨆ i, tX hp a τ z (c i) :=
      le_ciSup (f := fun i => tX hp a τ z (c i)) (Set.finite_range _).bddAbove i
    have h8 : p * V ≤ ⨆ i, tX hp a τ z (c i) := h1.trans h7
    have h9 : 0 ≤ p * V := by positivity
    calc p * ((κ - η) * V) = (κ - η) * (p * V) := by ring
      _ ≤ k * (p * V) := mul_le_mul_of_nonneg_right hk h9
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by linarith)
  have hint : exp (p * ((κ - η) * V)) * (gaussPi p).real D ≤ Ztl hp k a τ c := by
    have h1 : ∫ z, D.indicator (fun _ => exp (p * ((κ - η) * V))) z ∂gaussPi p ≤ Ztl hp k a τ c := by
      refine integral_mono ((integrable_const _).indicator hDm) (integrable_Ztl hp k a τ c) fun z => ?_
      by_cases hz : z ∈ D
      · rw [Set.indicator_of_mem hz]; exact exp_le_exp.2 (hpt z hz)
      · rw [Set.indicator_of_notMem hz]; exact (exp_pos _).le
    rwa [integral_indicator_const _ hDm, smul_eq_mul, mul_comm] at h1
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hcon (exp_pos _).le).trans hint)
  have h1 : exp (p * rateL ζ m s η) / 2 * exp (p * (θ - Cf v - η)) / 4 ≤ y * (M' * q) / 4 := by
    have := mul_le_mul_of_nonneg_left hMq (by positivity : 0 ≤ y)
    exact div_le_div_of_nonneg_right this (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (exp_pos _).le)
  have e1 : exp (p * lowF γ a τ κ v ζ m s η) =
      exp (p * ((κ - η) * V)) * (exp (p * rateL ζ m s η) * exp (p * (θ - Cf v - η))) * exp (-(p * η)) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1
    simp only [lowF, ← hμdef, ← hB, ← hwdef, ← hθdef, ← hV']; ring
  rw [e1]
  have h2 : 0 < exp (p * ((κ - η) * V)) * (exp (p * rateL ζ m s η) * exp (p * (θ - Cf v - η))) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hb3 h2.le]

/-- The bracket of `𝖩_t` (times `ακ`), with `k = κ√α`. -/
def tiltJ (γ a τ k v ζ b w : ℝ) : ℝ :=
  k * (a * v + τ * (ζ * v) + b * w) - ζ ^ 2 / 2 - (b ^ 2 / τ ^ 2 - 1 - log (b ^ 2 / τ ^ 2)) / 2 - max (C2 v w - γ) 0

/-- The ratio `w_η` of `lowF`. -/
def Wη (v m s η : ℝ) : ℝ := (m - s * η) * √(1 - (v + η) ^ 2) / √(m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2))

lemma lowF_eq (γ a τ κ v ζ m s η : ℝ) : lowF γ a τ κ v ζ m s η =
    (κ - η) * (a * v + τ * (ζ * v + (m - s * η) * √(1 - (v + η) ^ 2))) + rateL ζ m s η +
      min γ (C2 v (Wη v m s η) - 2 * η) - Cf v - 2 * η := rfl

lemma Wη_cont {v m s : ℝ} (h : 0 < m ^ 2 + s ^ 2) : ContinuousAt (Wη v m s) 0 := by
  have h1 : Continuous fun η : ℝ => (m - s * η) * √(1 - (v + η) ^ 2) := by fun_prop
  have h2 : Continuous fun η : ℝ => √(m ^ 2 + s ^ 2 + η * (2 * m * s + s ^ 2)) := by fun_prop
  refine ContinuousAt.div h1.continuousAt h2.continuousAt ?_
  simp only [zero_mul, add_zero]; exact (Real.sqrt_pos.2 h).ne'

lemma C2_cont {v : ℝ} {W : ℝ → ℝ} (hW : ContinuousAt W 0) (h : v ^ 2 + W 0 ^ 2 < 1) :
    ContinuousAt (fun η => C2 v (W η)) 0 := by
  unfold C2
  have h1 : ContinuousAt (fun η => 1 - v ^ 2 - W η ^ 2) 0 := by fun_prop
  exact continuousAt_const.mul (h1.log (by linarith : (0 : ℝ) < 1 - v ^ 2 - W 0 ^ 2).ne')

lemma rateL_cont (ζ m s : ℝ) : Continuous (rateL ζ m s) := by unfold rateL; fun_prop

lemma lowF_cont {γ a τ κ v ζ m s : ℝ} (h : 0 < m ^ 2 + s ^ 2) (hw : v ^ 2 + Wη v m s 0 ^ 2 < 1) :
    ContinuousAt (lowF γ a τ κ v ζ m s) 0 := by
  have h1 := C2_cont (Wη_cont h) hw
  have h2 := (rateL_cont ζ m s).continuousAt (x := 0)
  have h3 : Continuous fun η : ℝ => (κ - η) * (a * v + τ * (ζ * v + (m - s * η) * √(1 - (v + η) ^ 2))) := by
    fun_prop
  have h4 : ContinuousAt (fun η => min γ (C2 v (Wη v m s η) - 2 * η)) 0 :=
    continuousAt_const.inf (h1.sub (by fun_prop))
  have h5 := (((h3.continuousAt (x := 0)).add h2).add h4).sub (continuousAt_const (y := Cf v)) |>.sub
    (by fun_prop : ContinuousAt (fun η : ℝ => 2 * η) 0)
  exact h5

/-- The value of `lowF` at `η = 0`. -/
lemma lowF_zero {γ a τ κ v ζ b w m s x : ℝ} (hτ : 0 < τ) (hv1 : 0 < 1 - v ^ 2) (hx0 : 0 < x) (hs0 : 0 < s)
    (hb : b = x * τ) (hs2 : s ^ 2 = x ^ 2 - m ^ 2) (hmw : m * √(1 - v ^ 2) = x * w) :
    Wη v m s 0 = w ∧ lowF γ a τ κ v ζ m s 0 = tiltJ γ a τ κ v ζ b w := by
  have hD2 : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hv1.le
  have hsx : √(m ^ 2 + s ^ 2) = x := by rw [hs2, add_sub_cancel, Real.sqrt_sq hx0.le]
  have hW0 : Wη v m s 0 = w := by
    simp only [Wη, mul_zero, sub_zero, add_zero, zero_mul, hsx]
    rw [hmw]; field_simp
  refine ⟨hW0, ?_⟩
  have hC2 : C2 v w = Cf v - log (s / x) := by
    have h1 : 1 - v ^ 2 - w ^ 2 = (1 - v ^ 2) * (s / x) ^ 2 := by
      have h2 : (m * √(1 - v ^ 2)) ^ 2 = (x * w) ^ 2 := by rw [hmw]
      rw [mul_pow, hD2] at h2
      rw [div_pow, hs2]; field_simp; linarith
    rw [C2, Cf, h1, Real.log_mul hv1.ne' (by positivity), Real.log_pow]; push_cast; ring
  have h3 : τ * (m * √(1 - v ^ 2)) = b * w := by rw [hmw, hb]; ring
  have h4 : min γ (C2 v w) = C2 v w - max (C2 v w - γ) 0 := by
    rcases le_total γ (C2 v w) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have h5 : b ^ 2 / τ ^ 2 = x ^ 2 := by rw [hb]; field_simp
  have h6 : log (s / x) = log s - log x := Real.log_div hs0.ne' hx0.ne'
  rw [lowF_eq, hW0, rateL, tiltJ, h5, Real.log_pow]
  simp only [mul_zero, sub_zero, add_zero, zero_mul]
  rw [h4, hC2, h6]
  push_cast
  linear_combination κ * h3 - hs2 / 2

/-- **Lower bound for the tilt term.** -/
lemma tilt_lower_pt {γ a τ κ v ζ b w : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) (hκ : 0 < κ) (hv0 : 0 ≤ v) (hζ : 0 ≤ ζ)
    (hb : 0 < b) (hw : 0 < w) (hvw : v ^ 2 + w ^ 2 < 1) (hvγ : Cf v < γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ p : ℕ in atTop, ∀ hp : 0 < p, ∀ k, κ - δ ≤ k →
      (codeMeas p (Mcode γ p)).real {c | Ztl hp k a τ c < exp (p * (tiltJ γ a τ κ v ζ b w - ε))} ≤ ε := by
  have hw2 : 0 < w ^ 2 := pow_pos hw 2
  have hv1 : 0 < 1 - v ^ 2 := by linarith
  have hvlt : v < 1 := by nlinarith
  have hpos : 0 < 1 - v ^ 2 - w ^ 2 := by linarith
  have hD0 : 0 < √(1 - v ^ 2) := Real.sqrt_pos.2 hv1
  have hD2 : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hv1.le
  obtain ⟨x, hx⟩ : ∃ x, x = b / τ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = x * w / √(1 - v ^ 2) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hms : m ^ 2 < x ^ 2 := by
    rw [hm, div_pow, mul_pow, div_lt_iff₀ (by positivity), hD2]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  obtain ⟨s, hs⟩ : ∃ s, s = √(x ^ 2 - m ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = x ^ 2 - m ^ 2 := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have hB : 0 < m ^ 2 + s ^ 2 := by positivity
  obtain ⟨hW0, hF0⟩ := lowF_zero (γ := γ) (a := a) (κ := κ) (ζ := ζ) (b := b) (w := w) (m := m) hτ hv1 hx0 hs0
    (by rw [hx]; field_simp) hs2 (by rw [hm]; field_simp)
  have hw0 : v ^ 2 + Wη v m s 0 ^ 2 < 1 := by rw [hW0]; exact hvw
  have hWc := Wη_cont (v := v) hB
  have hCc := C2_cont hWc hw0
  have hFc := lowF_cont (γ := γ) (a := a) (τ := τ) (κ := κ) (ζ := ζ) hB hw0
  have hC2lt : Cf v < C2 v w := by
    have := Real.log_lt_log hpos (show 1 - v ^ 2 - w ^ 2 < 1 - v ^ 2 by linarith)
    simp only [Cf, C2]; linarith
  have e1 : ∀ᶠ η in 𝓝 (0 : ℝ), tiltJ γ a τ κ v ζ b w - ε < lowF γ a τ κ v ζ m s η :=
    hFc.eventually_const_lt (show _ < lowF γ a τ κ v ζ m s 0 by rw [hF0]; linarith)
  have e2 : ∀ᶠ η in 𝓝 (0 : ℝ), v + η < 1 := by
    have h : Continuous fun η : ℝ => v + η := by fun_prop
    exact (h.tendsto 0).eventually_lt_const (by simpa using hvlt)
  have e3 : ∀ᶠ η in 𝓝 (0 : ℝ), 0 < m - s * η := by
    have h : Continuous fun η : ℝ => m - s * η := by fun_prop
    exact (h.tendsto 0).eventually_const_lt (by simpa using hm0)
  have e4 : ∀ᶠ η in 𝓝 (0 : ℝ), η < κ := eventually_lt_nhds hκ
  have e5 : ∀ᶠ η in 𝓝 (0 : ℝ), v ^ 2 + Wη v m s η ^ 2 < 1 := by
    have h : ContinuousAt (fun η => v ^ 2 + Wη v m s η ^ 2) 0 := continuousAt_const.add (hWc.pow 2)
    exact h.eventually_lt_const hw0
  have e6 : ∀ᶠ η in 𝓝 (0 : ℝ), 0 < min γ (C2 v (Wη v m s η) - 2 * η) - (Cf v + η) := by
    have h4 : ContinuousAt (fun η => min γ (C2 v (Wη v m s η) - 2 * η)) 0 :=
      continuousAt_const.inf (hCc.sub (by fun_prop))
    have h5 : ContinuousAt (fun η => min γ (C2 v (Wη v m s η) - 2 * η) - (Cf v + η)) 0 := h4.sub (by fun_prop)
    refine h5.eventually_const_lt ?_
    show 0 < min γ (C2 v (Wη v m s 0) - 2 * 0) - (Cf v + 0)
    rw [hW0, mul_zero, sub_zero, add_zero]; exact sub_pos.2 (lt_min hvγ hC2lt)
  obtain ⟨η, ⟨h1, h2, h3, h4, h5, h6⟩, hη⟩ :=
    (((e1.and (e2.and (e3.and (e4.and (e5.and e6))))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  refine ⟨η, hη, ?_⟩
  filter_upwards [tilt_lower_eta (γ := γ) ha hτ hv0 hζ hm0 hs0 hη h2 h3 h4 h5 (sub_pos.1 h6) hε] with p hP hp k hk
  have := isProbabilityMeasure_shellUnif p
  refine le_trans (measureReal_mono fun c hc => ?_) (hP hp k hk)
  exact lt_of_lt_of_le hc (exp_le_exp.2 (mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)))

end TiltLower

end HierCode

end GaussianComparison.Limit
