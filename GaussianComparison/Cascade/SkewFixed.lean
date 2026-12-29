/- Approximation and truncation with the root observable held fixed. -/
import GaussianComparison.Cascade.SkewForm
import GaussianComparison.Cascade.SkewTransport

open MeasureTheory Real Filter Topology Finset Matrix
open GaussianComparison.Static GaussianComparison.Limit
noncomputable section
namespace GaussianComparison.Cascade.SkPass

set_option linter.unusedSectionVars false
variable {M S : Type*} [MeasurableSpace M] [MeasurableSpace S] {r : ℕ}
  {P : ℕ → Measure M} [∀ i, IsProbabilityMeasure (P i)]
  {π₀ : Measure S} [IsFiniteMeasure π₀] [NeZero π₀]
  {H U : Branch M r → S → ℝ} {F : ℕ → Branch M r → S → ℝ}

open scoped Matrix.Norms.Elementwise MatrixOrder
variable {k N : ℕ} {Sm : M → S → Mat N k} {Sg : ℕ → KM k} {CS μ : ℝ}
variable {s : S → Mat N k} (hN : 0 < N) (hs : Measurable s)
  (hb : ∀ a, frob (s a) (s a) ≤ N * CS) (hc : 0 < CS) (hu : 0 < μ)
  (hi : ∀ l < r, (Sg (l + 1) - Sg l - (μ * dl r) • (1 : KM k)).PosSemidef)
include hN hs hb hc hu hi

set_option maxHeartbeats 800000 in
lemma coded (hf : Code (Function.uncurry H)) :
    RecFin (skLaw P N k) π₀ (skH H (fun _ => s) Sg) ∧ Bound P π₀ H (fun _ => s) Sg CS μ := by
  obtain ⟨E,_,_,_,_,_,u,D,G,K,A,hm,hb',hg,he⟩ := hf
  let Q := fun j => (P j).map u
  have pq : ∀ j, IsProbabilityMeasure (Q j) := fun j => ⟨by simp [Q,Measure.map_apply hm]⟩
  have hq : ExpMom Q := by
    refine ⟨pq,fun j c => ?_⟩
    have mp : MeasurePreserving u (P j) (Q j) := ⟨hm,rfl⟩
    refine (mp.integrable_comp (by fun_prop)).mp ?_
    refine (integrable_const (exp (|c| * D))).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_exp]
    exact exp_le_exp.mpr (mul_le_mul (le_abs_self _) (hb' _) (norm_nonneg _) (abs_nonneg _))
  let v : SkMark M N k → SkMark E N k := Prod.map u id
  let T (w : Branch (SkMark M N k) r) := fun i => v (w i)
  have tr : Transport (skLaw P N k) (skLaw Q N k) v T := by
    refine ⟨fun j => (show MeasurePreserving u (P j) (Q j) from ⟨hm,rfl⟩).prod
      (MeasurePreserving.id _),fun w i _ z => ?_,fun a b j => ?_⟩
    · funext i'; by_cases h : i' = i <;> simp [T,h]
    · funext i; simp only [T,spl]; split_ifs <;> rfl
  have m : Measurable (Function.uncurry (fun _ : E => s)) := hs.comp measurable_snd
  have b : ∀ (_ : E) a, frob (s a) (s a) ≤ N * CS := fun _ => hb
  have hg' := hok_skH hg m (fun _ _ => rfl) b Sg
  have heq : H = fun w a => G (fun i => u (w i)) a := funext fun w => funext fun a => he (w,a)
  rw [heq]
  have hπ := NeZero.ne π₀
  refine ⟨tr.fin hg'.meas tr.br (recFin_of_lip hg'.hK (expMom_skLaw hq) hπ hg'.int
    (Eventually.of_forall hg'.lip)),?_⟩
  have h := lem_skew_vanish hN hq π₀ hπ hg m (fun _ _ => rfl) hc hu b hi
  have aux {χ : KM k × KM k → ℝ} (hχ : Continuous χ) :
      avStat (skLaw P N k) π₀ (skH (fun w a => G (fun i => u (w i)) a) (fun _ => s) Sg)
        (skOv (fun _ => s)) χ =
      pairB (skLaw Q N k) π₀ (skH G (fun _ => s) Sg) (fun j x y =>
        χ (skOv (fun _ => s) x y, skCond Q π₀ G (fun _ => s) Sg j x.1)) := by
    obtain ⟨_,_,ht⟩ := bt (r := r) m b hχ
    exact (tr.av hg'.meas tr.br ht).trans (freeze _ _).symm
  unfold Bound
  rw [aux csk,aux cth]; exact h

lemma bfin {D : ℝ} (hd : 0 ≤ D) (hm : Measurable (Function.uncurry H)) (ha : ∀ w a, |H w a| ≤ D) :
    RecFin (skLaw P N k) π₀ (skH H (fun _ => s) Sg) := by
  have z : Code (Function.uncurry (fun (_ : Branch M r) (_ : S) => (0:ℝ))) :=
    Code.spin (b := fun _ => 0) measurable_const (C := 0) (by simp)
  have f := (coded (P := P) (π₀ := π₀) hN hs hb hc hu hi z).1
  let L (w : Branch (SkMark M N k) r) (a : S) := H (fun i => (w i).1) a
  have ml : Measurable (Function.uncurry L) := hm.comp ((measurable_pi_iff.mpr fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd)
  have h := recFin_pert _ _ (NeZero.ne π₀) (mh (Sm := fun _ : M => s) (H := fun (_ : Branch M r) (_ : S) => 0) measurable_const (hs.comp measurable_snd) Sg) ml hd
    (fun w a => ha _ a) f 1
  convert h using 1
  funext w a; simp [Hpert,L,skH,add_comm]

omit hN hs hb hc hu hi in
lemma cut_code {f : Branch M r × S → ℝ} (a : Code f) (D : ℝ) :
    Code fun x => max (-D) (min D (f x)) := by
  refine a.bin a (fun x _ => max (-D) (min D x))
    (measurable_const.max (measurable_const.min measurable_fst)) zero_le_one fun x y z w => ?_
  rw [one_mul]
  refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg (y-w)) : |x-z| ≤ _)
  have b : ∀ p q : ℝ, |max (-D) p - max (-D) q| ≤ |p-q| := by
    intro p q
    simp only [max_def]; split_ifs <;> exact abs_le.mpr (by constructor <;> linarith [le_abs_self (p-q),neg_le_abs (p-q)])
  refine (b _ _).trans ?_
  simp only [min_def]; split_ifs <;> exact abs_le.mpr (by constructor <;> linarith [le_abs_self (x-z),neg_le_abs (x-z)])

lemma cap_bound {D : ℝ} (hd : 0 ≤ D) {f : Branch M r × S → ℝ} (a : SkSeq f) :
    Bound P π₀ (fun w y => max (-D) (min D (f (w,y)))) (fun _ => s) Sg CS μ := by
  induction a with
  | @basic f a => exact (coded hN hs hb hc hu hi (H := fun w y => max (-D) (min D (f (w,y)))) (cut_code a D)).2
  | @lim f u a e ih =>
    let K (g : Branch M r × S → ℝ) (w : Branch M r) (y : S) := max (-D) (min D (g (w,y)))
    have m (g : Branch M r × S → ℝ) (hg : SkSeq g) : Measurable (Function.uncurry (K g)) :=
      measurable_const.max (measurable_const.min hg.meas)
    have bd (g : Branch M r × S → ℝ) (w y) : |K g w y| ≤ D :=
      abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
    have fin (g) (hg : SkSeq g) := bfin (P := P) (π₀ := π₀) hN hs hb hc hu hi hd (m g hg) (bd g)
    have sm : Measurable (Function.uncurry (fun _ : M => s)) := hs.comp measurable_snd
    have af := SkSeq.lim u a e
    refine bound_pass (H := K f) (F := fun n => K (u n)) (U := fun _ _ => D)
      sm (fun _ => hb) ⟨mh (m f af) sm _,fin f af,?_,fun n => mh (m _ (a n)) sm _,fun n => fin _ (a n),?_,?_⟩ ih
    · exact bfin hN hs hb hc hu hi hd measurable_const (fun _ _ => (abs_of_nonneg hd).le)
    · exact fun n w y => add_le_add_left (abs_le.mp (bd (u n) _ y)).2 _
    · exact fun w y => (tendsto_const_nhds.max (tendsto_const_nhds.min (e (_,y)))).add_const _

set_option maxHeartbeats 1000000 in
lemma fixed (hm : Measurable (Function.uncurry H))
    (hf : RecFin (skLaw P N k) π₀ (skH H (fun _ => s) Sg)) :
    Bound P π₀ H (fun _ => s) Sg CS μ := by
  let K (n : ℕ) (w : Branch M r) (y : S) := max (-(n:ℝ)) (min (n:ℝ) (H w y))
  have m (n) : Measurable (Function.uncurry (K n)) := measurable_const.max (measurable_const.min hm)
  have bd (n : ℕ) (w y) : |K n w y| ≤ n :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have sm : Measurable (Function.uncurry (fun _ : M => s)) := hs.comp measurable_snd
  refine bound_pass (P := P) (π₀ := π₀) (H := H) (Sg := Sg) (CS := CS) (μ := μ) (F := K) (U := fun w y => max (H w y) 0) sm (fun _ => hb)
    ⟨mh hm sm _,hf,?_,fun n => mh (m n) sm _,fun n => bfin hN hs hb hc hu hi (Nat.cast_nonneg n) (m n) (bd n),
      ?_,?_⟩ (fun n => cap_bound (P := P) (π₀ := π₀) (f := Function.uncurry H) hN hs hb hc hu hi (Nat.cast_nonneg n) (all_seq hm))
  · have z := bfin (P := P) (π₀ := π₀) (H := fun _ _ => 0) hN hs hb hc hu hi (le_refl (0:ℝ)) measurable_const (by simp)
    have a := maxfin (mh hm sm _) z hf (mh (H := fun _ _ => 0) measurable_const sm _)
    have eq : skH (fun w y => max (H w y) 0) (fun _ => s) Sg = (fun w y => max (skH H (fun _ => s) Sg w y) (skH (fun _ _ => 0) (fun _ => s) Sg w y)) := by
      funext w y; simp only [skH,max_add_add_right]
    rw [eq]; exact a
  · intro n w y
    unfold skH K
    exact add_le_add_left (max_le ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (le_max_right _ _))
      ((min_le_right _ _).trans (le_max_left _ _))) _
  · intro w y
    let x := H (fun i => (w i).1) y
    unfold skH K
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
    have h := abs_le.mp hn
    dsimp only [x] at h
    rw [min_eq_right h.2,max_eq_right h.1]

end GaussianComparison.Cascade.SkPass
