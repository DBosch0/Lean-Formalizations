import GaussianComparison.Attention.ShortcutPositiveBlock
import GaussianComparison.Attention.ShortcutSlepian

namespace GaussianComparison.Attention.Shortcut
open Real MeasureTheory GaussianComparison.Gauss
noncomputable section

variable {n p : ℕ}

def joinFields (a : Fin n → Fields) : Fin (n+n) → ℝ :=
  Fin.append (fun i => (a i).1) (fun i => (a i).2)

def splitFields (x : Fin (n+n) → ℝ) (i : Fin n) : Fields :=
  (x (Fin.castAdd n i),x (Fin.natAdd n i))

def primaryFields (x : GordonNoise (n+n) p) (v : Fin p → ℝ) :=
  splitFields (fun i => Gv x v i/2)

def auxFields (x : GordonNoise (n+n) p) := splitFields (fun i => x (ih p i))

def auxTotal (z : Fin n → Fields) (x : GordonNoise (n+n) p) :=
  (0.505/4)*(enrm (fun j : Fin p => x (ig (n+n) j)))^2 +
    ∑ i, splitCost (z i) (auxFields x i)

theorem join_energy (a : Fin n → Fields) :
    enrm (joinFields a)^2 = ∑ i, fieldEnergy (a i) := by
  rw [enrm,sq_sqrt (by positivity),Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,joinFields,fieldEnergy,Finset.sum_add_distrib]

theorem join_pair (a : Fin n → Fields) (b : Fin (n+n) → ℝ) :
    ∑ i, b i * joinFields a i = ∑ i, pairDot (a i) (splitFields b i) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,joinFields,pairDot,splitFields,Finset.sum_add_distrib,mul_comm]

theorem primary_pair (a : Fin n → Fields) (x : GordonNoise (n+n) p) (v : Fin p → ℝ) :
    bilinearNoise x (joinFields a) (-v) =
      -2 * ∑ i, pairDot (a i) (primaryFields x v i) := by
  rw [primaryFields,← join_pair,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Gv,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,mul_assoc,← Finset.mul_sum]
  ring

theorem split_pair (a : Fin n → Fields) (x : GordonNoise (n+n) p) (v : Fin p → ℝ)
    (hv : enrm v = 1) :
    -(0.505/4)*(enrm (fun j : Fin p => x (ig (n+n) j)))^2 +
      ∑ i, (pairDot (a i) (auxFields x i)-fieldEnergy (a i)/0.505) ≤
      splitNoise x (joinFields a) (-v) := by
  let g := fun j : Fin p => x (ig (n+n) j)
  have he : enrm (-v) = 1 := by simpa [enrm] using hv
  have hi := inner_le_enrm g v
  rw [hv,mul_one] at hi
  rw [splitNoise,he,one_mul,join_pair,Finset.sum_sub_distrib,← Finset.sum_div,← join_energy]
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  unfold auxFields
  have hn := enrm_nonneg (joinFields a)
  linear_combination enrm (joinFields a) * hi +
    (1/0.505) * sq_nonneg (enrm (joinFields a)-0.505/2*enrm g)


def sparseMask (b : Fin n → Bool) :=
  ∑ i, (if b i then (4100000:ℝ) else 0) ≤ 0.00005*n

def BulkFailure (z : Fin n → Fields) (x : GordonNoise (n+n) p) :=
  ∃ (v : Fin p → ℝ) (b : Fin n → Bool), enrm v = 1 ∧ sparseMask b ∧
    0.05725*n < ∑ i, bulkCost (z i) (b i) (primaryFields x v i)

theorem bulk_comparison (z : Fin n → Fields) (p : ℕ) :
    (gaussPi ((n+n)*p+p+(n+n)+1)).real {x : GordonNoise (n+n) p | BulkFailure z x} ≤
    2 * (gaussPi ((n+n)*p+p+(n+n)+1)).real
      {x : GordonNoise (n+n) p | 0.0572*n ≤ auxTotal z x} := by
  let I := {a : (Fin p → ℝ) × (Fin n → Bool) × (Fin n → Fields) //
      enrm a.1 = 1 ∧ sparseMask a.2.1}
  let U := fun a : I => fun i => bulkVector (z i) (a.val.2.1 i) (a.val.2.2 i)
  let C := fun a : I => fun i => bulkCost (z i) (a.val.2.1 i) (a.val.2.2 i)
  refine le_trans (measureReal_mono ?_) (paired_slepian (fun a => joinFields (U a))
    (fun a => -a.val.1) (fun a => ∑ i, C a i) (-(0.05725*n)) _ ?_)
  · rintro x ⟨v,b,hv,hb,h⟩
    refine ⟨⟨(v,b,primaryFields x v),hv,hb⟩,?_⟩
    rw [primary_pair]
    simp only [U,C,bulk_self]
    linarith only [h]
  · intro x a h
    have hh := split_pair (U a) x _ a.property.1
    have hm := a.property.2
    unfold sparseMask at hm
    have hi (i : Fin n) :
        -(splitCost (z i) (auxFields x i)+(if a.val.2.1 i then 4100000 else 0)) ≤
        pairDot (U a i) (auxFields x i) - fieldEnergy (U a i)/0.505 + C a i := by
      rw [sub_add_eq_add_sub]
      exact bulk_split _ _ _ _
    have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
    rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at ht
    change 0.0572*n ≤ auxTotal z x
    unfold auxTotal
    linarith only [hh,ht,hm,h]

end
end GaussianComparison.Attention.Shortcut
