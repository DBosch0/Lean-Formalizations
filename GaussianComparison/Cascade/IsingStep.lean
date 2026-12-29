import GaussianComparison.Cascade.IsingInverse

/-! Reduction to an order-preservation problem for a single tilted normal.
The statement has no cascade depth or path parameters. -/
open GaussianComparison.Static MeasureTheory Real
noncomputable section
namespace GaussianComparison.Cascade.Ising

structure Profile where
  L : ℝ → ℝ
  m : ℝ → ℝ
  v : ℝ → ℝ
  shape : Shape fun t => (m t,v t)
  bound : ∀ t, |m t| ≤ 1 ∧ |v t| ≤ 1
  deriv : ∀ t, HasDerivAt L (m t) t
  cont : Continuous m
  strict : StrictMono m
  range_m : Set.range m = interior

def Cross (P Q : Profile) := ∀ s t e : ℝ, Q.m (s+e) < P.m s → P.m t < Q.m (t+e) → t < s

def Above (P Q : Profile) := ∀ s t : ℝ, P.m s = Q.m t → Q.v t ≤ P.v s

def Profile.avg (P : Profile) (σ z : ℝ) := tilt σ (fun s => z * P.L s)

def Profile.finite (P : Profile) (σ z a : ℝ) :=
  Integrable (fun w : Mark => exp (z * P.L (a+σ*w 0))) normal

def StepOrder : Prop :=
  ∀ (P Q : Profile), Cross P Q → Above P Q → ∀ σ z a b : ℝ, 0 ≤ σ → 0 ≤ z →
    P.finite σ z a → Q.finite σ z b →
    P.avg σ z P.m a = Q.avg σ z Q.m b → Q.avg σ z Q.v b ≤ P.avg σ z P.v a

variable {r i j k : ℕ} {x y : ℕ → ℝ} {ν : Field}

def Curve.profile (hx : x ∈ Mono1 r) (hi : i ≤ r) (hj : j ≤ r) (C : Curve r i j (grid r x)) :
    Profile where
  L := C.L
  m := C.m
  v := C.v
  shape := C.shape
  bound := C.bound
  deriv := C.deriv_L hx hi hj
  cont := C.cont_m hx hi hj
  strict := C.strict_m hx hi hj
  range_m := by
    ext a
    exact ⟨by rintro ⟨s,rfl⟩; exact C.inside (mono_grid hx) hi hj s,
      fun ha => ⟨_,C.right_inv hx hi hj ha⟩⟩

lemma StepOrder.backward (H : StepOrder) (hx : x ∈ Mono1 r) (hy : y ∈ Mono1 r)
    (hi : i ≤ r) (he : ∀ k ≤ i, x k = y k) (hle : ∀ k ≤ r, x k ≤ y k)
    (hj : j ≤ i) (C : Curve r i j (grid r x)) (D : Curve r i j (grid r y)) :
    Above (C.profile hx hi (hj.trans hi)) (D.profile hy hi (hj.trans hi)) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    intro s t e
    change C.m s = D.m t at e
    change D.v t ≤ C.v s
    rw [C.terminal (mono_grid hx) hi,D.terminal (mono_grid hy) hi,e]
  | of_succ j hj ih =>
    have h : j+1 ≤ r := Nat.le_trans hj hi
    have X := mono_grid hx
    have Y := mono_grid hy
    obtain ⟨A⟩ := curve_exists X hi _ h
    obtain ⟨B⟩ := curve_exists Y hi _ h
    have E : sd (grid r x) (j+1) = sd (grid r y) (j+1) := by
      simp [sd,dq,grid,qs,min_eq_left h,min_eq_left (show j ≤ r by omega),he _ hj,he j (by omega)]
    intro s t e
    change C.m s = D.m t at e
    change D.v t ≤ C.v s
    rw [(C.step X h A s).2,(D.step Y h B t).2,← E] at e
    rw [C.step_value X hi hj A,D.step_value Y hi hj B,← E]
    refine H _ _ (fun _ _ _ => A.cross hx hy hi h (he _ hj) hle B) (ih A B)
      (sd (grid r x) (j+1)) (zt r (j+1)) s t (by unfold sd; positivity)
      (zt_pos (Nat.succ_pos j)).le (step_int A h X s) ?_ e
    rw [E]
    exact step_int B h Y t

private lemma avg_zero (P : Profile) (σ a : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    P.avg σ 0 f a = ∫ w : Tree r, f (σ*w 0 0+a) ∂branches r := by
  have hm : (branches r).map (fun w => w 0) = normal := brLaw_map_eval (gK 1) 0
  have H := integral_map (μ := branches r) (measurable_pi_apply 0).aemeasurable
    (hf.comp (show Measurable (fun z : Mark => a+σ*z 0) by fun_prop)).aestronglyMeasurable
  rw [hm] at H
  unfold Profile.avg tilt
  simp only [zero_mul,integral_tilted,exp_zero,integral_const,
    probReal_univ,one_smul,div_one]
  simpa only [Function.comp_apply,add_comm a] using H

lemma Curve.root_avg (hx : x ∈ Mono1 r) (hi : i ≤ r) (C : Curve r i 0 (grid r x))
    (hν : IntType ν) :
    let P := C.profile hx hi (Nat.zero_le r)
    let σ := sd (grid r x) 0
    let a := center (opt ν r x)
    P.avg σ 0 P.m a = ν 1-ν 0 ∧ P.avg σ 0 P.v a = level ν r x i := by
  dsimp only
  erw [avg_zero (r := r) _ _ _ _ C.shape.meas.fst,avg_zero (r := r) _ _ _ _ C.shape.meas.snd]
  have hs : Same r (grid r x) (grid r x) := fun _ _ _ => rfl
  have e := root_mean hν hx
  have f := root_level ν hx hi
  simp only [C.mean _ (mono_grid hx) hs,C.value (Nat.zero_le i) _ (mono_grid hx) hs,state_root] at e f
  exact ⟨e,f.symm⟩

theorem StepOrder.earlier (H : StepOrder) : Earlier := by
  intro ν hν r _ x y hx hy j hj hle he i h
  have hi := h.le.trans hj
  have he' : ∀ k ≤ i, x k = y k := fun k hk => he k (hk.trans hi) (by omega)
  have hz : ∀ k ≤ r, x k ≤ y k := by
    intro k hk
    by_cases e : k = j
    · rwa [e]
    exact (he _ hk e).le
  have hr := Nat.zero_le r
  obtain ⟨C⟩ := curve_exists (mono_grid hx) hi 0 hr
  obtain ⟨D⟩ := curve_exists (mono_grid hy) hi 0 hr
  have A := C.root_avg hx hi hν
  have B := D.root_avg hy hi hν
  dsimp only at A B
  have E : sd (grid r x) 0 = sd (grid r y) 0 := by rw [sd_zero,sd_zero,he' 0 (Nat.zero_le i)]
  rw [← E] at B
  rw [← A.2,← B.2]
  exact H _ _ (fun _ _ _ => C.cross hx hy hi hr (he' _ (Nat.zero_le _)) hz D)
    (H.backward hx hy hi he' hz (Nat.zero_le i) C D) _ 0 _ _ (by unfold sd; positivity) le_rfl
    (by simp [Profile.finite]) (by simp [Profile.finite]) (A.1.trans B.1.symm)

end GaussianComparison.Cascade.Ising

namespace GaussianComparison.Cascade

theorem bmConvFact_of_stepOrder (h : Ising.StepOrder) : BMConvFact :=
  bmConvFact_of_earlier h.earlier

end GaussianComparison.Cascade
