# Paper III proof review

[Paper PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf) · [Scripts](https://github.com/DBosch0/Papers/tree/main/paper3/python) · [Results](https://github.com/DBosch0/Papers/tree/main/paper3/results)

The [claim map](paper3.md) covers five lettered summaries, 11 other theorems, 25 propositions, 13 lemmas, 12 corollaries and one definition in [Paper III](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf). The map points to 116 audited declarations.

## Exact finite-size statements

The [size assumptions](../GaussianComparison/Limit/Setting.lean) allow ρ = n/p to tend to α. We use ρ in the finite model and α in the limiting rates. The original fixed-scale results remain available. The following declarations address the five differences identified in the review.

| Claim | Lean declaration | How the proof treats the revised assumptions |
|---|---|---|
| Quenched radial estimates | [qradial_ratio](../GaussianComparison/Limit/RatioRadial.lean) | We move the two tail cutoffs by ρ/α. A near-optimal tilt gives a lower bound on the rate at nearby cutoffs. A smaller interval fits inside the moving local window. |
| Pairs given the spectrum | [ranktwo_ratio and ranktwo_ratio_extended](../GaussianComparison/Limit/RatioPair.lean) | Strict feasibility leaves room for a smaller threshold. We use the Gaussian pair representation for the spectrum at scale ρ, then take the infimum over feasible pairs. The extended-real result includes an empty feasible set. |
| Root condensation | [rootcond_ratio](../GaussianComparison/Limit/RatioRoot.lean) | We rescale the eigenvalue gap, the bottom eigenvalue and the inverse-gap sum before applying the finite estimate. Both probabilities use the same exact band for the matrix at scale ρ. |
| Auxiliary replicas | [Replica.auxiliary_pair_ratio](../GaussianComparison/Limit/RatioAux.lean) | The two outer temperatures carry √ρ. A uniform lower bound for the normalising integral controls the variation of the Gaussian exponent. The joint error includes a repeated index and both overlap deviations for Gibbs and hard sampling. |
| Derivatives | [prop_deriv_closed and prop_deriv_C1](../GaussianComparison/Limit/ClosedDeriv.lean) | We prove the time formula on the closed interval and the matrix formulas along the stated directions. Gaussian interpolation along segments gives joint continuous differentiability on the whole domain, including singular covariance matrices. |

## Earlier revisions

- **Fixed spherical codes.** [The random overlap estimate](../GaussianComparison/Limit/Paper3Scope.lean) now allows any positive deterministic code sizes. The pair count cancels against the normalisation in Markov's inequality. The rate assumption enters when applying part (a). Distinct dimensions are still required for the almost-sure statement, as in the paper.
- **Pure-code rate.** [The rate formula](../GaussianComparison/Limit/Paper3Scope.lean#L108) gives both extended-real rates for every real threshold. The rate is infinite for negative thresholds and up to and including the lower spectral edge in the squared variable. Above the edge it equals the lower-branch rate up to 1 and vanishes thereafter. The earlier threshold proof alone did not state this formula.
- **Characteristic.** [The boundary criterion](../GaussianComparison/Limit/Level.lean#L379) now quantifies over absolutely continuous paths satisfying the equation almost everywhere. Integrating the continuous speed recovers differentiability in the interior. [The tail identity and endpoint comparison](../GaussianComparison/Limit/Level.lean#L270) give the paper's single error allowance by using opposite sides of the soft bounds. The older sufficient-condition theorem in Transport still gives twice that allowance.

## Reading the other entries

- The first- and second-moment results encode exponential bounds with eventual inequalities. This allows zero counts. The ordinary criterion needs arbitrarily small exponents arbitrarily close on the right. The spectral criterion uses the averaged conditional ratio with zero contribution when the count mean vanishes. Neither criterion supplies the estimates needed for a specific model.
- For finite rank, discard the finite prefix before n ≥ m + 3. Lean specifies the origin value separately. The planted-code calculation uses coordinates aligned with the spike. The edge upper bound follows from the pure-code limit. The alternative conditioning proof is outside this audit.
- The cube proof supplies existence of an optimal lift and a conditional second-moment bound. The numerical check over overlaps is outside Lean. The perceptron reduction keeps n/p in the finite expression. The [two further arguments](paper3.md#zero-margin-perceptron) separate the limit of the actual value from the sign of the one-level formula.
- The scalar transport and lifted formulas hold with the landscape fixed. The integrated sign in the scalar bound is written before multiplication by a positive constant and with the opposite overlap difference. For the symmetric path estimate set the two temperatures equal, take depth p and perturbation p⁻¹ᐟ² in [the finite estimate](../GaussianComparison/Cascade/SymPathNS.lean#L1198). The two inverse powers then vanish at fixed temperature.
- The random cascade identities average over independent integrable landscapes at positive depth. Continuous adaptive rates on the finite grid can be extended constantly beyond the time endpoints and the last level to meet the global boundedness convention. The adaptive entropy condition is log(3/δ)/β → 0. Existence of a measurable finite path gives neither uniqueness nor a limiting path. The optimal upper bound follows separately from the spectral solution and does not certify a covariance sign.

## Reproducing the mechanical checks

From the Lean directory run

```sh
source ~/.elan/env
lake build && lake lean scratch/Axioms.lean > /tmp/paper3-axioms.log &&
  python3 scratch/check_paper3.py /tmp/paper3-axioms.log
```

The full build passed. All 7,132 reports used only propext, Classical.choice and Quot.sound or no axioms. The [checker](../scratch/check_paper3.py) checks the labels, the names in the map and the complete dependency lists, including wrapped lines. Matching hypotheses and conclusions is a separate mathematical review. The count excludes conjectures, remarks, numerical evaluations and unlabelled intermediate arguments.
