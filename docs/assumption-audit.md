# Which hypotheses can be weakened in Papers I–V?

[Papers I–V, scripts and results](https://github.com/DBosch0/Papers)

The [statement inventory](statement-index.md) tracks the manuscript labels. The table links the implementations of the proposed reductions. The arguments below give mathematical context. Lean sometimes uses a different proof, in particular the within-pattern swap identity in Paper I and a continuous convex-hull selector in Paper V.

| Paper | Relaxations proved in Lean | Where the qualifications still matter |
|---|---|---|
| I | [Centered rows](../GaussianComparison/General/Offset.lean), [quadratic empirical tests](../GaussianComparison/W2/ConvGood.lean), [joint tagged tests](../GaussianComparison/W2/JointQuadratic.lean), [tagged masks](../GaussianComparison/MSR/TaggedMasks.lean) and [contraction along the orbit](../GaussianComparison/MSR/Orbit.lean). | Fixed labels need the joint pattern limit. Contraction alone gives no strict minimum. |
| II | [Shell crossing](../GaussianComparison/Static/ShellCrossing.lean), [density ratios](../GaussianComparison/Static/ThinRatio.lean), [second moments](../GaussianComparison/Static/SkewLaw.lean), [averaged basin bounds](../GaussianComparison/Static/BasinAverage.lean) and [semidefinite self-overlaps](../GaussianComparison/Static/SingularGG.lean). | The crossing theorem still requires separation. The array argument still uses GG identities. |
| III | [Attainment](../GaussianComparison/Limit/Cube.lean), [second moments](../GaussianComparison/Limit/SecMom.lean), [spectral ratio](../GaussianComparison/Limit/CorSpectral.lean), [integrated sign](../GaussianComparison/Limit/Transport.lean), [exact boundary test](../GaussianComparison/Limit/Level.lean), [entropy](../GaussianComparison/Limit/HierAdUp.lean) and [adaptive bounds](../GaussianComparison/Limit/AdaptiveOpt.lean). | The optimal spectral comparison does not imply a covariance sign. The characteristic is conditional on the landscape. |
| IV | [Value bounds](../GaussianComparison/Attention/LimitThm.lean), [compact projected set and localisation](../GaussianComparison/Attention/Projected.lean) and [jump obstruction](../GaussianComparison/Attention/Jump.lean). | Equality of the value bounds remains conditional. Projected uniqueness is needed only for a single overlap pair. |
| V | [Averaged transport](../GaussianComparison/Cascade/AveragePath.lean), [kernel and support](../GaussianComparison/Cascade/Support.lean), [Jensen defect](../GaussianComparison/Cascade/Jensen.lean), [near-optimal types and temperature sequences](../GaussianComparison/Cascade/NearType.lean), [compact nets](../GaussianComparison/Cascade/StatBound.lean) and [smoothing](../GaussianComparison/Cascade/HJSmooth.lean) with the [Lipschitz-gradient reduction](../GaussianComparison/Cascade/HJC11.lean). | Witnesses must bound the actual fixed-type limsup. The smoothed extension concerns part (a). Zero weights can change the ground state. |

## I · Dynamics

### Proved — quadratic growth in propagation of chaos

[Empirical law and chaos](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=21) · [Lean joint chaos](../GaussianComparison/W2/JointQuadratic.lean)

Allow any Borel test continuous almost everywhere for the limiting product law with
$|\varphi(z)|\le C(1+\sum_i |z_i|^2)$, including the row inputs. This includes the missing exponent 2 in the chaos corollary and combines the two test classes in the qualitative empirical theorem.

Indeed the empirical theorem applied to the continuous squared norm gives convergence in $L^1$ of the empirical second moment. By exchangeability the second moment of any tagged row converges to the limiting second moment. For a fixed tuple of left and right rows, sum these identities and use the existing joint weak convergence. For $Y_n$ the squared norm of the tuple, $\mathbb E(Y_n-M)_+$ converges to $\mathbb E(Y-M)_+$ by subtracting the bounded continuous truncation from the first moment. Thus the $Y_n$ are uniformly integrable. Clip the test at height $K$, apply bounded almost-everywhere continuous convergence and remove the clip. For empirical averages the same argument applies to the expected empirical tail, using the empirical theorem for $(|z|^2-M)_+$. No independence between tagged rows at finite size is needed. This gives no new rate.

### Proved — less symmetry for masked SGD

[Mask assumptions and SGD](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=31) · [Lean](../GaussianComparison/MSR/TaggedMasks.lean)

For an ordered list of $m$ fixed distinct features it suffices that their **patterns** converge jointly to the product of the limiting feature pattern law. Keep convergence of both frequency vectors in probability to deterministic laws, and independence of masks from design and inputs. This condition is also necessary when the conclusion retains the patterns.

Condition on all masks. Permutations within each feature pattern class preserve the conditional trajectory law. Thus tagged trajectories have the law of sampling without replacement within their respective classes. On classes of positive limiting mass, the joint empirical convergence in the SGD theorem implies convergence of each class empirical law by restriction and division by its frequency. The replacement error is at most $\sum_c {m_c\choose2}/N_c$ for class sizes $N_c$ and tag counts $m_c$ (omit empty classes). It vanishes in probability on these classes. The chance a tag has a zero-mass pattern vanishes by the tag assumption. Integrating bounded product tests gives the claim, since the limiting class laws are deterministic. For uniformly sampled distinct indices independent of the model, no tag assumption is needed. Deterministic masks with a fixed exceptional first feature show why frequencies alone cannot control a prescribed index.

### Existing reductions and boundaries

* [Fixed point existence](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=15) already uses only measurable row data, row $C^2$, pairing, block definiteness and square integrable gradients at zero. [Conditioning](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=11) already removes Gaussian row inputs from the listed comparisons with suitable moments. This does not remove Gaussian design or prove quantitative response estimates under only $C^2$.
* For conclusions about saddle coordinates and responses one can subtract $f(0;\xi)$ row by row. Hence no growth or differentiability of this additive offset is needed there. Restore the exact offset for values, with integrability for means and square integrability for variance bounds.
* [Long time](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=34) needs only gradient contraction along successive iterates for its geometric tail and law limits. Sum the step lengths $\eta\|\nabla\Phi(w_t)\|$ from time $t$ onwards. The bound is $\|\nabla\Phi(w_{T_0})\|(1-\eta\mu)^{t-T_0}/\mu$. The same coupling of two empirical times proves the law claims. Retain a curvature or uniqueness argument for strict minimality and uniqueness on the ball. A trajectory started at a saddle can be constant. The paper's Gordon criterion is a sufficient test for the stronger hypothesis.
* Keep the split and a quantitative inverse bound in the general comparison. A flat uncoupled direction destroys uniqueness. The [merely convex flow](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=41) already removes strong convexity for a different limiting conclusion. It does not supply the same fixed-discretisation rates for BEN. The [ridge counterexample](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=21) precludes arbitrary design-dependent tests.

## II · Static comparison

### Proved — remove full covariance rank from the crossing and spacing formulas

[Shell assumptions](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=6) · [Crossing](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=17) · [Jitter identity](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=17) · [Lean crossing](../GaussianComparison/Static/ShellCrossing.lean)

For ordinary finite sets of distinct coupled matrices on the stated positive definite shells, **no additional nondegeneracy assumption is needed**. With extra local labels, require distinct Gaussian coefficient vectors for distinct points. This handles arbitrarily large finite nets. Here is a proof that avoids a density for the whole field.

1. Condition on the independent landscape. Write $H_t(x)=f_x+v_x\cdot G$ using one standard Gaussian vector. At each interior time all $v_x$ have squared norm $(2-t)n\langle Q_L,Q_R\rangle_F$ by the covariance lemma. The auxiliary blocks contain $R Q_L^{1/2}$ and $L Q_R^{1/2}$ with nonzero scales, so they separate distinct coupled points. A line intersects a sphere in at most two points. Thus for three distinct points $v_y-v_x$ and $v_z-v_x$ are linearly independent. Pair ties have probability zero, and conditional on a specified pair tie there is almost surely no third point at that height.
2. For ordered points $x,y$ in distinct outer columns let $D=H_y-H_x$. Given $D=u$, let $b(u)$ be the chance that $x,y$ win their respective inner maxima and every other outer column has maximum above $H_y$. For $u>0$ this event selects exactly the ordered first and second winners. Compute this probability by replacing $G$ with
$$G-\frac{d\cdot G}{\|d\|^2}d+\frac{u-f_y+f_x}{\|d\|^2}d,\qquad d=v_y-v_x.$$
The component along $d$ is then fixed and the independent orthogonal component is unchanged. For jitter use the same formula in enlarged dimension with vectors $(v_x,\eta e_x)$. All comparisons defining the event have boundaries only at a third point tying the specified height when $(u,\eta)=(0,0)$. Hence by bounded convergence $b_\eta(u)\to b_0(0)$ jointly as $(u,\eta)\to(0,0)$ from $u>0$. The one-dimensional normal density $p_{D,\eta}(u)$ is continuous there too.
3. Each ordered spacing contribution divided by $h$ is the average over $0<u<h$ of $p_{D,\eta}(u)b_\eta(u)$. Consequently its jittered right density tends to its unjittered right density. Both are dominated by $(2\pi)^{-1/2}/\|v_y-v_x\|$, at most a pair-dependent constant times $(1-t)^{-1/2}$ by the auxiliary blocks. This bound is independent of the landscape and jitter. Sum finitely many terms with weights $\Pi(x,y)$ or 1, integrate over landscape and time, and send jitter to zero in the existing identity. This proves the weighted identity and the spacing bound. Use the weighted density directly wherever the unweighted density vanishes.

Duplicated coupled indices with identical offsets can have a permanent tie. The unqualified unique-winner formulation cannot cover them. The argument concerns each finite size, without a uniform bound as the net grows. For general coefficient arrays see the equal-norm and separation hypotheses of [RankFree](../GaussianComparison/Static/RankFree.lean).

### Proved — integrated basin estimates and general measures

[Skew decomposition and basin corollary](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=15) · [Lean](../GaussianComparison/Static/SkewLaw.lean)

Finite support can be replaced by finite second moments of both matrices. Every monomial after expanding the skew product contains one left and one right entry per independent replica, integrable by Cauchy–Schwarz. The covariance algebra is unchanged. Write $M$ for joint averaging over time and disorder. The same basin conclusion follows from just
$$M\sqrt{\mathrm{Var}_\nu A_L\,\mathrm{Var}_\nu A_R}\le c/(\beta m),\qquad
M[\|\Sigma_L\|\operatorname{tr}\Sigma_R]\le c^2kp/(\beta_*\beta m).$$
Integrate the lemma directly. Separate average variance bounds suffice for the first product by Cauchy–Schwarz. Separate first moments do not control the second product. No automatic single-basin estimate follows for mixtures. Keep the asymptotic qualification for matrix Gordon in view of the [finite-size example](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=26).

### Proved — singular self-overlaps for array symmetry and synchronization

[Matrix symmetry](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=21) · [Scalar synchronization](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=46) · [Paper V positivity](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=10) · [Lean synchronization](../GaussianComparison/Static/Synchronization.lean)

Positive semidefinite $Q$ suffices for the matrix symmetry theorem. Add $I_k$ to every diagonal block and leave off-diagonal blocks unchanged. This preserves exchangeability and the GG identities because the special test sees only off-diagonal blocks and the remaining test can absorb a deterministic diagonal shift. The modified array is still a limit of shell Gram arrays. For each approximant stack $R/\sqrt p$ above an independent uniformly selected one of $m$ disjoint coordinate copies of the $k$-frame $I_k$, then scale by $\sqrt{p+mk}$. Its normalised self-overlap is $Q+I_k$. For any fixed finite number of replicas the probability of a collision tends to zero as $m\to\infty$. Thus apply the existing theorem once at $Q+I_k$ and read off symmetry of the unchanged off-diagonal blocks. This avoids changing coordinates in the entrywise-power tests. It does not assert that every other shell theorem extends automatically.

In the scalar facts a zero diagonal forces the entire component to vanish by the two-by-two Gram inequality. Delete those components, apply synchronization, and put back constant zero functions. If all diagonals vanish the conclusion is immediate. The GG identities themselves remain essential inputs to this argument.

## III · Limits and adaptive paths

### Proved — the lifted hypercube maximum exists for every $\alpha>0$

[Lift definition](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=32) · [Critical value](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=33) · [Lean](../GaussianComparison/Limit/Cube.lean#L2701)

The positive maximizer exists without an attainment hypothesis. Put $z=\kappa\sqrt\alpha$. From $x_\kappa^2+\kappa x_\kappa=1$,
$$\ell(\kappa)=x_\kappa/2-\log(x_\kappa)/\kappa-\log(2\Phi(z))/(\alpha\kappa).$$
At zero, $x_\kappa=1-\kappa/2+O(\kappa^2)$ and $-\log x_\kappa=\operatorname{arsinh}(\kappa/2)=\kappa/2+O(\kappa^3)$. Since $\log(2\Phi(z))=\sqrt{2/\pi}\,z-z^2/\pi+O(z^3)$,
$$\ell(\kappa)=1-\sqrt{2/(\pi\alpha)}+(1/\pi-1/4)\kappa+O_\alpha(\kappa^2).$$
The slope is strictly positive. At infinity $x_\kappa\sim1/\kappa$, so $\ell\to0$ and $\kappa\ell=\log\kappa+1/2-(\log2)/\alpha+o(1)$ is eventually positive. If the zero-end limit is positive, a small positive trial beats both ends. Otherwise a sufficiently large trial does. Continuity on a remaining compact interval gives an interior positive maximum. Apply the existing critical-point result. This proves neither uniqueness nor exactness of the lifted lower bound.

### Proved — a weaker spectral second-moment test

[Concentration](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=18) · [Spectral identification](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=23)

In the deterministic landscape setting define $r_n(x)=\mathbb E[\exp(-nD_n^{\mathfrak S}(x))]$ with the integrand zero for zero conditional count mean. Conditional Cauchy–Schwarz gives $\mathbb P(V_1\le nx)\ge r_n(x)$. Applying **unconditional** Gaussian concentration gives
$$\mathbb EV_1/n\le x+\sqrt{2c\,[-\log r_n(x)]/n}.$$
Hence it suffices to have $x_j\downarrow x_q$ with $\lim_{j\to\infty}\limsup_n[-\log r_n(x_j)]/n=0$. Even a subexponentially rare set of spectra with subexponential second-moment ratio suffices. The lower bound is unchanged. Gaussian tails about the mean then give $L^1$ convergence. In fact for finite $x_q$ the lower bound on the mean follows directly from concentration and $\mathbb P(V_1\le nx)\to0$ for $x<x_q$, so a uniform linear envelope on $f$ is dispensable here if each finite problem remains well-defined with the same concentration constant. For the [ordinary criterion](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=19) a right liminf of zero suffices by part (b). These tests still require estimates. They do not certify the continuum inequality in the [numerical cube bound](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=35).

### Proved — exact scalar characteristic criterion

[Speed bounds and characteristic](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=38) · [Lean](../GaussianComparison/Limit/Level.lean)

Replace positivity throughout the rectangle by
$$F(t,0)\ge F(1,0)\quad(0\le t\le1),\qquad\text{equivalently}\qquad
\int_t^1 w(s,0)c(s,0)\,ds\ge0.$$
This is necessary and sufficient for the stated characteristic in the strip. Indeed $\partial_aF=-w<0$. Along $a=(1-t)Q_L$ the derivative is $w(Q_L-c)\ge0$, so $F(t,(1-t)Q_L)\le F(1,0)$. There is a unique intervening root $a(t)$ of $F(t,a)=F(1,0)$. The positive minimum of $w$ on the rectangle and the bounded time derivative give a Lipschitz root by comparing two times. The chain rule gives $a'=-c$ almost everywhere, including at the boundary by one-sided expansion. Conversely a characteristic keeps $F$ constant and monotonicity gives the criterion. In particular positivity just at $a=0$ suffices. For the upper bound alone at any fixed tilt $a$, only the full integral of $w(t,(1-t)a)[c(t,(1-t)a)-a]$ must be nonnegative. This does not settle [general inner positivity](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=40).

### Proved — adaptive entropy and the optimal bound

[Adaptive corollary](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=97) · [Lean entropy estimate](../GaussianComparison/Limit/HierAdUp.lean#L700)

* The leaf error after normalisation is $\log|N_{\delta_n}|/(n\beta_n)\le\log(3/\delta_n)/\beta_n$. Require this to vanish. For fixed mesh $\beta_n\to\infty$ suffices. Keep admissibility, path measurability and the other endpoint conditions. The Lean theorem allows converging meshes with the normalised condition.
* To discard the covariance correction at fixed tilts it suffices to have admissible pairs $(\lambda_j,\delta_j)\to(\kappa,0)$ for which the positive part of the size-limsup of the integrated covariance tends to zero. Apply the corollary for each pair first. No uniformity over all small parameters is needed.
* At $\kappa^*$ the **conclusion** needs no covariance assumption. The [attained sup–inf](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=47) gives for every tilt
$$\sup_B\mathsf P(A_0,\tau^2,B,\kappa^*)\ge\mathsf P(A_0,\tau^2,B^*,\kappa^*)\ge\sqrt{s_q}=\lim_n\mathbb EV_1/n.$$
Take the infimum over tilts. This uses the spectral solution and does not prove a covariance sign or equality of the two minimax orders. The private fine-mesh note gives a proposed obstruction at the adaptive optimum. It is separate from Lean and was not independently verified in this audit. Keep the general [shared-cascade conjecture](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=48) separate from the solved pure code.

## IV · Attention

### Proved — remove stationarity from the value implication

[Potential](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=8) · [Achievability and limit](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=16) · [Lean assumptions](../GaussianComparison/Attention/Limit.lean#L42) · [Lean achievability](../GaussianComparison/Attention/SEFixed.lean#L449)

Keep the positive two-time limit and schedule in the achievability proposition. Let $U$ be the resulting expected proximal loss plus ridge, $Q=Q_w$ and $\Lambda=1/(2\tau)$. The proposition gives $\mathbb E\|\hat h-w\|^2=Q/\alpha$. Thus for every $\beta$
$$\Phi(\beta,\Lambda,Q)=U+\frac{(\beta-\Lambda\sqrt{2Q/\alpha})^2}{2\Lambda}.$$
It suffices that $\Phi(\beta,\Lambda,Q)\le e_*$ for some $\beta\ge0$ at the limiting parameters. In particular the original optimal pair at a global minimiser suffices **without assuming stationarity**. The achieved upper bound is at most $e_*$ and the lower bound forces equality. The square must vanish in the exact case. This argument does not infer a zero $Q$ derivative.

A second sufficient condition is $\inf U_{\rm amp}=e_*$ over the [finite schedules](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=11). For each tolerance choose one fixed finite schedule and then send dimension to infinity. This permits unrelated schedules for different tolerances and needs no infinite trajectory. Proving that infimum equality remains open here.

### Proved — localisation to the projected minimiser set

[Theorem and proof](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=16) · [Lean](../GaussianComparison/Attention/LimitThm.lean#L151)

Let $D$ be the projection of all global minimisers of $e$ to $(|\theta'|,|m|)$. Lower semicontinuity and the ridge coercivity used in the paper give existence and compactness directly. Outside any open neighbourhood of $D$ the constrained infimum exceeds $e_*$ by a positive gap (or the complement is empty). Apply the closed-set lower bound with half that gap. This localises every configuration below $e_*+\eta$ without either named hypothesis. To include empirical minimisers one still needs an upper bound below the excluded infimum. For the original single-point conclusion only $D$ being a singleton is needed. Uniqueness of $Q_w$ and branch equality are unnecessary. For phase identification it suffices that all projected minimisers lie on the winning branch, with any required nonzero overlap. A strict comparison of the two branch values alone does not exclude a mixed minimiser.

The [jump obstruction](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=18) remains. To exclude the weaker value witness above by the same method one must exclude all candidate limiting schedules and parameters allowed by it. A sampled stationary pair below threshold cannot do that.

## V · Cascades and product sets

### Proved — a quantitative replacement for outer convexity, including coupled landscapes

[Bounds from concentration](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=13) · [Lean](../GaussianComparison/Cascade/Jensen.lean#L123)

Write $T(A,E)=T[A,E]$ for the paper's joint term at fixed depth. Let $J$ be the supremum of
$$T\left(\sum_i w_i A_i,E\right)-\sum_i w_i T(A_i,E)$$
over final guesses $E\in\mathcal K_B$ and finite convex combinations in $\mathcal K_A$. Under the other hypotheses of part (c),
$$\mathbb F_n\le\mathcal S_{n,r}+\mathrm{err}+J.$$
In particular uniform approximation by a convex function of $A$ within $\zeta$ for each $E$ costs at most $2\zeta$, even for an outer-dependent landscape. The approximants need no continuity in $E$.

The manuscript and Lean use a continuous mixture of near-minimisers. For each pair of parameters, choose a minimiser that remains within $\epsilon$ of the minimum in a neighbourhood. Take a finite subcover and a subordinate partition of unity. Average both the path and its functional value with the same weights. Brouwer gives a consistent endpoint $E=\bar B$. The average over all Euler steps is then one convex combination at that fixed endpoint. Apply the bound $J$ once, compare each step with the same competitor and use affinity of the cost in $B$. Let the mesh tend to zero before sending $\epsilon$ to zero. The overlap bound is still required.

### Proved — fixed-type convexity only near the variational infimum

[All-temperature theorem](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=20) · [Fixed-type hypothesis](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=21) · [Product corollary](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=22) · [Lean](../GaussianComparison/Cascade/NearType.lean#L23)

For a fixed temperature and continuous type cost $G$ (possibly zero), set $L=\inf_\nu(\mathcal S^\nu+G(\nu)/\alpha)$. It suffices to find interior types $\nu_j$ approaching this **value** and witnesses $(A_j,B_j)$ of the theorem's stationary upper bound at those types with finite defects
$$d_j=\mathcal P^{\nu_j}(A_j,B_j)-\inf_A\mathcal P^{\nu_j}(A,B_j)\longrightarrow0.$$
Indeed the lower bound is unconditional. For each fixed $j$, round the type at growing size, use that single type in the partition sum, and apply the upper witness. The resulting limsup is at most $\mathcal S^{\nu_j}+G(\nu_j)/\alpha+d_j$. Now let $j$ grow. One arbitrary stationary point need not be an upper witness. A sufficient condition independent of witness selection is a uniform bound on the defect for all admissible stationary pairs at these types. The existing upper semicontinuity argument supplies interior near-minimising types but does not control their defects.

For the ground state alone it suffices to have the defect tend to zero along an unbounded sequence of temperatures with vanishing type error. The finite-alphabet entropy error is at most $(p/n)\log(1/\min\mu)/\lambda$, hence the ground-state limsup and liminf coincide. For compact alphabets one likewise only needs convergence on a sequence of finer nets for the existence assertion, by the paper's uniform energy approximation. General fixed-type convexity for three or more spins remains open here.

### Proved — weaker positivity and high-temperature regularity

* [Transport](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=30) needs only one admissible sequence along which its displayed error vanishes and the limsup of $\lambda$ times the integrated expected kernel is nonpositive. For instance take the Gordon schedule $r=p$, $\lambda=\beta=p^{1/12}$, $\eta=p^{-1/12}$, $\varepsilon=p^{-1/6}$. The averaged positive part of the kernel being $o(p^{-1/12})$ suffices. Pointwise matrix positivity for every field, temperature and net is stronger. Even pointwise, it suffices to check the Frobenius pairing against $(R-R')^\top(R-R')/(2p)$, since this is precisely $Q_R-\operatorname{sym}\Gamma_R^{12}$.
* For [high-temperature product limit (a)](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=23), convex $C^{1,1}$ losses with $K$-Lipschitz gradient and the same gradient constraint suffice. Convolve with a smooth probability kernel supported on a ball of radius $h$. Convexity, the Lipschitz gradient bound and the gradient matrix constraint are preserved, the latter by Jensen on each directional derivative squared. The uniform loss error is at most $h\sqrt{\operatorname{tr}Q_L}$. Every normalised type free energy and the full free energy change by at most that amount. Passing to the existing continuous type limits along rounded types makes these limits uniformly Cauchy as $h\downarrow0$. A triangle inequality gives (a) with the same temperature range. This proof does not extend the concentration theorem to arbitrary temperatures.
* Full support of the reference measure is a convention for positive temperature if one first restricts the alphabet to its support. Keep it for identifying the ground state on the original alphabet. A zero-weight spin can minimise the energy while contributing nothing to the partition sum.
