import GaussianComparison.Quant.ProfileSpace

/-! Realise the abstract averaging argument for columns with common matrices. -/
namespace GaussianComparison.Quant.ProfileGroup
open Profile ProfileSpace BlockData Finset Pooling
open scoped Classical
noncomputable section
variable {a h v : ℝ}
abbrev Fit := ℕ ⊕ ℚ ⊕ ℚ

def idx : Fit → Index
  | .inl j => .inl j
  | .inr (.inl q) => .inr (.inl q)
  | .inr (.inr q) => .inr (.inr (.inl q))

def all (i : Index) (x : space a h v) := x.val i
def fitting (i : Fit) (x : space a h v) := all (idx i) x

def mid (x y : space a h v) : space a h v :=
  let f := fun i => (x.val i+y.val i)/2
  if hf : f ∈ space a h v then ⟨f,hf⟩ else x

variable (A : Data a h v) {r : ℕ} [NeZero r]
    (w : Fin r → A.P → ℝ) (hw : ∀ i, avg (fun j => w i j ^ 2) = 1)

def atom (i : Fin r) : Data a h v := { A with w := w i, norm := hw i }

def mixSet : Set (space a h v) :=
  {x | ∃ t : Fin r → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
    ∀ j, x.val j = ∑ i, t i * coord (atom A w hw i) j}

theorem mix_coord (t : Fin r → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) (j : Index) :
    coord (mix A w t hw ht hs) j = ∑ i, t i * coord (atom A w hw i) j := by
  rcases j with n|q|q|⟨q,s⟩
  · change spec (lift (Fin r) A.l) (fun x => x^n) = ∑ i, t i * spec A.l (fun x => x^n)
    rw [law,← Finset.sum_mul,hs,one_mul]
  · change J (lift (Fin r) A.l) (test (Fin r) A.T) _ = ∑ i, t i * J A.l A.T |(q:ℝ)|
    rw [test_trace,← Finset.sum_mul,hs,one_mul]
  · exact BlockData.fit A.l w t ht _
  exact kernel A.l A.T w t ht _ _

omit [NeZero r] in
theorem atom_mem (i : Fin r) : point (atom A w hw i) ∈ mixSet A w hw := by
  refine ⟨fun j => if j = i then 1 else 0,fun j => by dsimp; split <;> norm_num,by simp,fun j => ?_⟩
  simp [ite_mul,point]

theorem midpoint (x : space a h v) (hx : x ∈ mixSet A w hw)
    (y : space a h v) (hy : y ∈ mixSet A w hw) :
    mid x y ∈ mixSet A w hw ∧ ∀ j, (mid x y).val j = (x.val j + y.val j)/2 := by
  obtain ⟨t,ht,hs,he⟩ := hx
  obtain ⟨s,hp,hu,hf⟩ := hy
  let u := fun i => (t i+s i)/2
  have hn (i) : 0 ≤ u i := by unfold u; exact div_nonneg (add_nonneg (ht i) (hp i)) (by norm_num)
  have hm : ∑ i, u i = 1 := by unfold u; rw [← Finset.sum_div,sum_add_distrib,hs,hu]; norm_num
  have h1 : (fun j => (x.val j + y.val j)/2) = coord (mix A w u hw hn hm) := by
    ext j
    rw [mix_coord,he,hf,← sum_add_distrib,Finset.sum_div]
    exact sum_congr rfl fun i _ => by unfold u; ring
  have h2 : (fun j => (x.val j + y.val j)/2) ∈ space a h v := h1.symm ▸ (point _).property
  simp only [mid,dite_eq_left h2]
  exact ⟨⟨u,hn,hm,fun j => (congrFun h1 j).trans (mix_coord A w hw u hn hm j)⟩,fun _ => trivial⟩

def group (t : Fin r → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    Group (fitting (a:=a) (h:=h) (v:=v)) all where
  c := ⟨r,t,ht,hs,fun i => point (atom A w hw i)⟩
  b := point (mix A w t hw ht hs)
  S := mixSet A w hw
  m := mid
  atoms := atom_mem A w hw
  closed := fun x hx y hy => (midpoint A w hw x hx y hy).1
  fit := fun j x hx y hy => (midpoint A w hw x hx y hy).2 (idx j)
  data := fun j x hx y hy => (midpoint A w hw x hx y hy).2 j
  meanL := fun j => (mix_coord A w hw t ht hs (idx j)).symm
  meanD := fun j => (mix_coord A w hw t ht hs j).symm

theorem score (F : space a h v → ℝ) (hc : Continuous F)
    (ha : ∀ x y z : space a h v, (∀ i, z.val i = (x.val i+y.val i)/2) →
      (∀ i, x.val (idx i) = y.val (idx i)) → (F x+F y)/2 = F z) :
    Score F fitting all := by
  have he (j : Index) : Continuous (all (a:=a) (h:=h) (v:=v) j) :=
    (continuous_apply j).comp continuous_subtypeVal
  exact ⟨hc,fun i => he (idx i),he,fun _ _ h => congrArg F (Subtype.ext (funext h)),ha⟩

def shift : Fit → ℝ
  | .inr (.inr q) => |(q:ℝ)|
  | _ => 0

theorem variance (t : Fin r → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) (j : Fit) :
    let g := group A w hw t ht hs
    let z := shift j
    g.c.avg (fun x => (fitting j x - fitting j g.b)^2) =
      ∑ i, t i * (L A.l (w i) z - ∑ k, t k*L A.l (w k) z)^2 := by
  intro g z
  rw [← g.meanL]
  rcases j with n|q|q
  · change (∑ i, t i * (spec A.l (fun x => x^n) -
      ∑ k, t k * spec A.l (fun x => x^n))^2) = _
    simp [← sum_mul,hs,z,shift,L,BlockData.avg]
  · change (∑ i, t i * (J A.l A.T |(q:ℝ)| -
      ∑ k, t k * J A.l A.T |(q:ℝ)|)^2) = _
    simp [← sum_mul,hs,z,shift,L,BlockData.avg]
  rfl

theorem finite (F : space a h v → ℝ) (hf : Score F fitting all) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : Finset (Fit × ℕ), ∀ (A : Data a h v) (r : ℕ) [NeZero r]
      (w : Fin r → A.P → ℝ) (hw : ∀ i, avg (fun j => w i j ^ 2) = 1)
      (t : Fin r → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1),
      |(∑ i, t i * F (point (atom A w hw i))) - F (point (mix A w t hw ht hs))| ≤
        δ + 8 * ∑ j ∈ T, (j.2:ℝ) * ∑ i, t i *
          (L A.l (w i) (shift j.1) - ∑ k, t k*L A.l (w k) (shift j.1))^2 := by
  obtain ⟨T,hT⟩ := Pooling.uniform hf hd
  refine ⟨T,?_⟩
  intro A r _ w hw t ht hs
  have he := hT (group A w hw t ht hs)
  rw [Cloud.expand] at he
  simp_rw [variance A w hw t ht hs] at he
  exact he
end
end GaussianComparison.Quant.ProfileGroup
