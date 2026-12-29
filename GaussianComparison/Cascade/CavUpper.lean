import GaussianComparison.Cascade.CavSmooth
import GaussianComparison.Cascade.TypeAllA

open Real MeasureTheory Matrix Filter Topology
open GaussianComparison.Static GaussianComparison.Limit
open scoped MatrixOrder Matrix.Norms.Elementwise
noncomputable section
namespace GaussianComparison.Cascade.Cav
variable {k m : ℕ} {V : Fin m → Fin k → ℝ} {μ ν : Fin m → ℝ}
  {α lam : ℝ} {u : (Fin k → ℝ) → ℝ} {G : (Fin k → ℝ) → Fin k → ℝ}
  {Hs : (Fin k → ℝ) → KM k} {D : ℝ} {Q : KM k}

/-- Convert a bound at every recurrent level into a bound on the whole sequence.
The compact path constraints give boundedness even without an a priori upper bound on the sequence. -/
theorem upper_of_levels (hV : FinSet V μ) (hU : UnitV V) (hν : IntType ν)
    (hα : 0 < α) (hl : 0 < lam) {ℓ : Loss k} {ℓ' : Loss k} (hok : ℓ'.OK) (heq : ℓ'.u = ℓ.u)
    {C : ℝ} (hbd : ℓ.bd C = QLe Q) {x : ℕ → ℝ}
    (hne : ∃ L : ℝ, ∀ ε > 0, ∃ᶠ j in atTop, L - ε ≤ x j)
    (hlev : ∀ L : ℝ, (∀ ε > 0, ∃ᶠ j in atTop, L - ε ≤ x j) →
      ∃ a b, StatPair α lam V μ ℓ ν C a b ∧ L ≤ Pnu α lam V μ ℓ ν a b) :
    ∃ a b, StatPair α lam V μ ℓ ν C a b ∧ LimsupLe x (Pnu α lam V μ ℓ ν a b) := by
  let S := {L : ℝ | ∀ ε > 0, ∃ᶠ j in atTop, L - ε ≤ x j}
  have hS : S.Nonempty := hne
  have hb : BddAbove S := by
    by_contra hn
    have hex (j : ℕ) : ∃ a b, StatPair α lam V μ ℓ ν C a b ∧ (j : ℝ) ≤ Pnu α lam V μ ℓ ν a b := by
      obtain ⟨L, hL, hj⟩ := not_bddAbove_iff.mp hn (j : ℝ)
      obtain ⟨a,b,h,h'⟩ := hlev L hL
      exact ⟨a,b,h,hj.le.trans h'⟩
    choose A B hs hv using hex
    have ha (j) : A j ∈ QLe Q := hbd ▸ (hs j).hA
    have hw j := QLe.wpath (ha j)
    obtain ⟨f,hf,a,hap,haw,hat,-⟩ := helly_QP hw
    obtain ⟨g,hg,b,hbp,_,hbt,hbc⟩ := helly_QP (fun j => QLe.wpath (hs (f j)).hB)
    have hQ := Qty_psd (V := V) hν.1.1
    have hb' : b ∈ QLe (Qty V ν) := ⟨hbp, fun s h =>
      le_of_closure (fun _ => hQ) hQ tendsto_const_nhds (fun j => (hs (f j)).hB.2)
        (fun F hF hE => hbc F hF hE s h)⟩
    have ht := Pnu_tendsto hV hU hα hl hok (fun _ => hν.1) hν.1 tendsto_const_nhds
      (fun j => (ha (f (g j))).1) hap (fun j => hw (f (g j))) haw (hat.comp hg.tendsto_atTop)
      (fun j => (hs (f (g j))).hB) hb' hbt
    unfold Pnu at ht
    rw [heq] at ht
    have htop : Tendsto (fun j => (f (g j) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hf.comp hg).tendsto_atTop
    exact (not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono (fun j => hv (f (g j))) htop)) _ ht
  have hsup : sSup S ∈ S := by
    intro ε hε
    obtain ⟨L,hL,h⟩ := exists_lt_of_lt_csSup hS (show sSup S - ε < sSup S by linarith)
    exact (hL (L - (sSup S - ε)) (sub_pos.mpr h)).mono fun j hj => by linarith
  obtain ⟨a,b,hs,h⟩ := hlev _ hsup
  refine ⟨a,b,hs,fun ε hε => ?_⟩
  by_contra hn
  have hm : Pnu α lam V μ ℓ ν a b + ε ∈ S := by
    intro δ hδ
    exact (show ∃ᶠ j in atTop, ¬ x j ≤ Pnu α lam V μ ℓ ν a b + ε from
      fun hneg => hn (hneg.mono fun _ h => not_not.mp h)).mono fun j hj => by linarith
  linarith [le_csSup hb hm]

/-- Paper V, typewise upper bound for smooth losses satisfying the pointwise gradient constraint. -/
theorem smooth_upper (hV : FinSet V μ) (hU : UnitV V) (hν : IntType ν)
    (hα : 0 < α) (hl : 0 < lam) (hu : U3 u G Hs D) {Q₀ : KM k} (hok : (Loss.lip u Q₀).OK) (hQ : Q.PosSemidef)
    (hG : ∀ (P : CavB k m) [Fact P.OK], P.u = u → P.G = G →
      ∀ {r : ℕ}, 1 ≤ r → ∀ {ρ : ℕ → KM k} {v : Fin m → ℝ}, MonoT r ρ →
      v ∈ stdSimplex ℝ (Fin m) → (Qty P.V v - ρ r).PosSemidef →
      (Q - SbB P r ρ (Qty P.V v)).PosSemidef)
    {n p : ℕ → ℕ} (hSz : Sizes α n p) {νp : ℕ → Fin m → ℝ}
    (hνp : ∀ j, IsType (p j) (νp j)) (hνpt : Tendsto νp atTop (𝓝 ν)) :
    ∃ a b, StatPair α lam V μ (.lip u Q) ν 0 a b ∧
      LimsupLe (fun j => Fnu (n j) (p j) lam V μ u (νp j)) (Pnu α lam V μ (.lip u Q) ν a b) := by
  refine upper_of_levels (ℓ := .lip u Q) (x := fun j => Fnu (n j) (p j) lam V μ u (νp j)) hV hU hν hα hl hok rfl (Q := Q) rfl ?_
    (fun _ => smooth_level hV hU hν hα hl hu hQ hG hSz hνp hνpt)
  obtain ⟨hfin, -, hcont⟩ := lem_usc hV hU hα hl hok
  have he := (EReal.coe_toReal (hfin ν hν.1).1 (hfin ν hν.1).2).symm
  have hlo := lower_of_cont (fun j => (hSz.pos j).2) (thm_matrix_typeall_a hV hU hα hok hl hSz)
    (hcont u Q₀ rfl ν hν) he hνp hνpt
  exact ⟨_, fun ε hε => (hlo ε hε).frequently⟩

end GaussianComparison.Cascade.Cav
