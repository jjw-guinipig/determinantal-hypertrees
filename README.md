# Cohen–Lenstra statistics for determinantal 2-hypertrees

The Lean development here accompanies Jiwan Jung’s paper *Cohen–Lenstra statistics for determinantal 2-hypertrees* ([arXiv:2612.16909](https://arxiv.org/abs/2612.16909)). It gives kernel-checked proofs of Theorem A, Corollary B, Proposition 3.1, and the quantitative estimates in Lemmas 3.2 and 4.1.

**Reproduce the checks.** Download [Source code (zip) for v1.0.2](https://github.com/jjw-guinipig/determinantal-hypertrees/archive/refs/tags/v1.0.2.zip) and extract it. With Git, Elan, and Python 3.9 or newer installed, run `bash verify.sh --fetch-cache` from the extracted folder. See [Running the checks](#running-the-checks) for details.

These are complete formal proofs of the listed statements, not a line-by-line formalization of every argument in the manuscript. Version 1.0.2 connects the compact-cut/upper-Laplace graphon route to both parts of Theorem A through the regular-mass and far-weight limits, the exceptional-mass bootstrap, the [marked-moment theorem](Hypertrees/MainTheorems.lean#L17) (`Hypertree.propositionC`), and fixed-cycle moments. The theorem statements and hypotheses are unchanged. The actual cut quotient, compactness, continuity, entropy rate, and empirical upper large-deviation bound are proved; none is an unproved input to the final estimate. The axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

## One triangle, two rank tests

Choose one oriented triangle deterministically before sampling the determinantal hypertree $T_n$. Its boundary is a nonzero column, so $B_\Sigma$ has rank one. An independent copy of this deterministic choice gives the same triangle, so $B_\Sigma-B_{\Sigma'}$ has rank zero. At every odd prime, adjoining the triangle gives the parameter-one Cohen–Lenstra limit, while its boundary class does not approach the conditional uniform law. [Lean example: `OneTriangle.quotient_and_boundary`](examples/OneTriangle.lean).

For a fixed number $u$ of added oriented triangles, assume their ordered tuple $\Sigma$ is asymptotically independent of $T_n$ in total variation. Theorem A separates the two questions:

| | Conclusion | Necessary and sufficient condition over $\mathbb F_p$ |
| --- | --- | --- |
| Theorem A(a) | The $p$-primary first homology after adjoining $\Sigma$ has the parameter-$u$ Cohen–Lenstra limit. | $\Pr(\mathrm{rank} B_\Sigma=u)\to1$ |
| Theorem A(b) | Given $T_n$, the joint law of the boundary classes approaches the product uniform law on its $p$-primary homology, in expected total variation. | $\Pr(\mathrm{rank}(B_\Sigma-B_{\Sigma'})=u)\to1$, where $\Sigma'$ is an independent copy of $\Sigma$. |

Taking $u=0$ settles the Kahle–Newman conjecture for every odd prime.

## Reading the proof

Start with the [manuscript type checks](verification/ManuscriptClaims.lean). The common input in §3 is Proposition 3.1. For $k$ fixed cycles with linearly independent edge columns modulo $p$, the expected number of surjections to $G$ killing all $k$ classes tends to $|G|^{-k}$. Applying this to the sampled boundaries controls the quotient moments. Applying it to differences of two tuples controls collisions between their projected boundary classes. The converse arguments detect rank loss with the scalar target $\mathbb F_p$. To trace Proposition 3.1 back to the estimates, see the [compact-cut regular-mass and far-weight limits](Hypertrees/Manuscript/GraphonCutRegularMass.lean#L53) and the [small-support bound](Hypertrees/PositiveSmallSupport.lean#L150).

| Paper | Statement | Proof |
| --- | --- | --- |
| Proposition 3.1, fixed-cycle moments | [FixedCycleMoments](Hypertrees/Manuscript/FixedCycles.lean#L30) | [fixedCycleMoments](Hypertrees/Manuscript/FixedCycleLimit.lean#L134) |
| Theorem A(a), filled homology | [TheoremAQuotient](Hypertrees/Manuscript/Model.lean#L68) | [Sufficiency](Hypertrees/Manuscript/FullRankApplications.lean#L63) · [Converse and equivalence](Hypertrees/Manuscript/QuotientConverse.lean#L227) |
| Theorem A(b), conditional boundary law | [TheoremABoundary](Hypertrees/Manuscript/Model.lean#L73) | [Sufficiency](Hypertrees/Manuscript/FullRankApplications.lean#L140) · [Converse and equivalence](Hypertrees/Manuscript/BoundaryConverse.lean#L119) |
| Corollary B, weighted missing faces | [CorollaryB](Hypertrees/Manuscript/WeightedSampling.lean#L83) | [General weights](Hypertrees/Manuscript/BoundaryConverse.lean#L125) · [Equal weights](Hypertrees/Manuscript/UniformMissing.lean#L75) |

In Corollary B the faces are drawn without replacement and oriented by vertex order. Conditional equidistribution holds precisely when the largest inclusion probability tends to zero. This condition also implies the quotient law.

## Quantitative estimates

Lemma 4.1 bounds the sum of the positive-degree coefficients of the mean determinant polynomial up to a fixed quadratic cutoff by $O_G(n^{-4})$. Lemma 3.2 gives $M_n(\mathcal R)=1+O_G(n^{-4})$ for each sufficiently small fixed regularity threshold. The finite and compact-cut graphon proofs share the coefficient assembly. Version 1.0.1 introduced the graphon proof of the regular-mass estimate; version 1.0.2 uses its regular-mass and far-weight limits throughout the proof of Theorem A. [Finite statements and assembly](Hypertrees/QuantitativeEstimates.lean) · [Graphon endpoint](Hypertrees/Manuscript/GraphonCutRegularMass.lean)

At the end of the proof of Proposition 3.1, the expected number of surjections to a fixed finite abelian $p$-group differs from one by $O_{G,\delta}(n^{-2+\delta})$ for $0<\delta<1$. For $G=\mathbb F_p$ the error is $O_p(n^{-2})$. The source includes both proofs for odd primes and the actual primary homology, with $n+1$ vertices in the Lean indexing. [Surjection moment rates](Hypertrees/Manuscript/SurjectionMomentRates.lean)

### The compact-cut graphon route

The space `Graphon.Cut.Space` consists of actual measurable probability-valued kernels on the unit interval satisfying the orientation symmetry $W_g(x,y)=W_{-g}(y,x)$, modulo zero relabeling cut distance. Relabelings are measure-preserving measurable equivalences. The cut norm takes the maximum over the finitely many label coordinates. The space is proved complete and totally bounded, hence compact; a formal completion is not substituted for actual kernels. The entropy rate `rateQ` is the descended integral $I(W)=\frac12\int D(W(x,y)\Vert\mathrm{Unif}(G))\,dx\,dy$.

For a cochain on $N=n+1$ vertices, `empirical f` is its actual interval step kernel with uniform diagonal cells. Exact identities connect its nontrivial character-operator norm, cubic trace, $\Phi$, and smoothed logarithmic functional to the finite quantities. Uniform diagonal completion preserves the nontrivial character matrix exactly; the union of the diagonal cells has total area $1/N$ and is accounted for explicitly.

The modules below give the dependency order. Finite weak regularity, finite entropy counting, determinant comparisons, and the coefficient estimates are reused as proved combinatorial inputs. The space, analytic operators, continuum estimates, and upper Laplace theorem are constructed and proved in these modules.

| Stage | Main files and results |
| --- | --- |
| Actual cut metric and relabeling quotient | [GraphonCutMetric](Hypertrees/Manuscript/GraphonCutMetric.lean) |
| Realization of cut-Cauchy limits and completeness | [GraphonWeakCompact](Hypertrees/Manuscript/GraphonWeakCompact.lean), [GraphonCutComplete](Hypertrees/Manuscript/GraphonCutComplete.lean) |
| Interval step embedding, density, and genuine cell relabelings | [GraphonStep](Hypertrees/Manuscript/GraphonStep.lean), [GraphonStepDensity](Hypertrees/Manuscript/GraphonStepDensity.lean), [GraphonStepRelabel](Hypertrees/Manuscript/GraphonStepRelabel.lean) |
| Compact step families and total boundedness | [GraphonStepCompact](Hypertrees/Manuscript/GraphonStepCompact.lean), [GraphonStepCanonical](Hypertrees/Manuscript/GraphonStepCanonical.lean), [GraphonCutCompact](Hypertrees/Manuscript/GraphonCutCompact.lean): `Cut.spaceCompact` |
| Actual $L^2$ integral operators and exact finite norms | [GraphonOperator](Hypertrees/Manuscript/GraphonOperator.lean), [GraphonStepOperator](Hypertrees/Manuscript/GraphonStepOperator.lean) |
| Cut continuity of operator norm, cubic trace, $\Phi$, and positive-smoothed logarithmic weight | [GraphonOperatorCut](Hypertrees/Manuscript/GraphonOperatorCut.lean), [GraphonTraceContinuity](Hypertrees/Manuscript/GraphonTraceContinuity.lean), [GraphonPhiContinuity](Hypertrees/Manuscript/GraphonPhiContinuity.lean), [GraphonSmoothedLogContinuity](Hypertrees/Manuscript/GraphonSmoothedLogContinuity.lean) |
| Entropy averaging, quotient descent, and lower semicontinuity | [GraphonEntropyAverage](Hypertrees/Manuscript/GraphonEntropyAverage.lean), [GraphonRateCut](Hypertrees/Manuscript/GraphonRateCut.lean): `lowerSemicontinuous_rateQ` |
| Empirical upper Laplace and closed-set upper LDP | [GraphonLaplaceFinite](Hypertrees/Manuscript/GraphonLaplaceFinite.lean), [GraphonLaplace](Hypertrees/Manuscript/GraphonLaplace.lean): `empirical_laplace_upper`, `empirical_closed_upper` |
| Small-character entropy comparison and actual analytic envelope | [GraphonEntropyComparison](Hypertrees/Manuscript/GraphonEntropyComparison.lean), [GraphonCutAnalyticEnvelope](Hypertrees/Manuscript/GraphonCutAnalyticEnvelope.lean) |
| Uniform far-character smoothing and actual Gaussian far mass | [GraphonFarSmoothing](Hypertrees/Manuscript/GraphonFarSmoothing.lean), [GraphonFarSet](Hypertrees/Manuscript/GraphonFarSet.lean), [GraphonCutFarMass](Hypertrees/Manuscript/GraphonCutFarMass.lean) |
| Quantitative assembly and literal triangle regularity | [GraphonCutRegularMass](Hypertrees/Manuscript/GraphonCutRegularMass.lean), [GraphonRegularityBridge](Hypertrees/Manuscript/GraphonRegularityBridge.lean) |
| Regular-weight limits, exceptional bootstrap, and final theorems | [GraphonCutRegularMass](Hypertrees/Manuscript/GraphonCutRegularMass.lean#L53), [CochainExceptionalMass](Hypertrees/CochainExceptionalMass.lean), [MarkedLimitFromSparse](Hypertrees/MarkedLimitFromSparse.lean), [FixedCycleLimit](Hypertrees/Manuscript/FixedCycleLimit.lean) |

The upper Laplace theorem concerns the actual uniform cochain law. For every closed set $K$, continuous potential $\Psi$, real $b$ with $\Psi\le I+b$ on $K$, and $\varepsilon>0$, it proves, eventually,

$$
\mathbb E\!\left[\mathbf 1_{\{W_f\in K\}}\exp\bigl(N^2\Psi(W_f)\bigr)\right]
\le \exp\bigl((b+\varepsilon)N^2\bigr).
$$

The closed-set upper LDP is the zero-potential specialization. No lower LDP bound is needed or claimed.

For the small-character branch, the actual integral operators give

$$
\Phi(W)\le 4\bigl(|G|\omega+|G|^2\omega^2\bigr)I(W)
\quad\text{when}\quad
\max_{\chi\ne0}\|T_\chi(W)\|\le\omega.
$$

At a sufficiently small fixed radius this is $\Phi\le I$. Applying the upper Laplace theorem on the closed norm sublevel set proves the analytic envelope used by the coefficient assembly. This proof does not call the older finite asymptotic envelope theorem.

For the far-character branch, a squared character energy at least $\eta^2$ and cubic trace at most $1-\tau$, with $\tau>0$, imply the actual continuum residual bound

$$
\int\sum_g\bigl(W_g-(W*W)_g\bigr)^2
\ge \frac{(\eta^2\tau/3)^2}{|G|}.
$$

Positive smoothing converts it into a uniform entropy gap on the closed far set. The upper Laplace theorem and the deterministic determinant comparison give, for every $\rho,\eta>0$, an eventual bound $\operatorname{farRegularMass}\le\exp(-gN^2/64)$, where `GraphonCutFarMass.gap G η ρ` is explicitly positive. This quantitative choice of the smoothing parameter strengthens the manuscript's compactness selection step; the proof does not need a separate lower-semicontinuity theorem for the singular extended relative-entropy defect.

The quantitative endpoints are

```lean
Graphon.regular_mass_fourth_via_cut_laplace
Graphon.triangle_regular_mass_fourth_via_cut_laplace
```

For a finite abelian $p$-group $G$ with $|G|\ge2$, the first proves

$$
\exists C\ge0\;\forall\,0<\rho\le\tfrac18,\qquad
|\operatorname{regularMass}(p,\rho,n,G)-1|\le C/(n+1)^4
\quad\text{eventually in }n.
$$

The second gives the corresponding assertion for `triangleRegularMass`, the manuscript's condition on the triangle law and every maximal subgroup, for $0<\rho\le1/4$. The proved regularity sandwich transports the same constant. In each assertion $C$ is independent of $\rho$; the eventual starting index may depend on $\rho$. Compactness, continuity, the upper LDP, and the two analytic estimates are proved dependencies, not hypotheses of these final declarations.

The earlier quantitative measurable-kernel alternative remains available in [GraphonRegularMass](Hypertrees/Manuscript/GraphonRegularMass.lean). It uses the continuum residual gap, finite profile counting, and the older finite small-character envelope. The compact-cut regular-mass and far-weight limits now supply the exceptional-mass bootstrap, the marked-moment theorem, fixed-cycle moments, and both parts of Theorem A. Their proof dependencies are audited through the final theorem declarations, excluding the earlier alternative and the finite asymptotic analytic endpoints. The separate quantitative surjection-moment rate theorems retain their finite estimates.

## Running the checks

Install Git, Elan, and Python 3.9 or newer, then open a terminal in the directory containing `lean-toolchain`. Elan selects Lean 4.36.0 from that file. Lake uses the mathlib revision recorded in `lake-manifest.json`. [Lean installation guide](https://lean-lang.org/install/manual/)

In Bash (including Git Bash on Windows), run:

```bash
bash verify.sh --fetch-cache
```

This fetches the required mathlib cache, builds the project, audits its axioms, and checks the manuscript statements, both graphon routes, and the one-triangle example. It also runs the four [exact finite regression scripts](verification/) using only the Python standard library: bicyclic-support examples, determinantal weights and sample torsion, relabeling and scalar moments, and weighted sampling and forest exposures. These are supplementary finite checks, not proofs of the asymptotic statements.

A successful run ends with `All four Python regression checks passed.` On later runs, use `bash verify.sh`. In Git Bash the script accepts either `python3` or `python`; set `PYTHON` to an executable path if you need to select a different installation.

The audit checks each project declaration for dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. It prints `AUDIT PASS` with the declaration counts on success. To inspect a statement in VS Code, open the project folder, open the manuscript type checks and use **Go to Definition** on its type or its proof.

The [compact-cut route audit](verification/GraphonCutRoute.lean) traverses declaration types and proof bodies. It checks 14 roots, including the graphon endpoints, the three convergence bridges, the marked-moment theorem, fixed-cycle moments, both parts of Theorem A, and Corollary B. Each final root must depend on actual cut-space compactness, rate lower semicontinuity, the empirical upper Laplace theorem, both continuum analytic estimates, the quantitative regular-mass theorem, and the three convergence bridges. The audit rejects the old finite asymptotic envelope, far-mass and regular-mass endpoints and limits, the earlier alternative endpoint, and `sorryAx`. The [earlier kernel-route audit](verification/GraphonRoute.lean) separately documents that alternative's use of the finite small-character envelope.

[GitHub Actions](.github/workflows/verify.yml) runs the same verification script on pushes and pull requests.

## Development disclosure

Generative-AI systems were used in developing the mathematics and in constructing this formalization. The companion paper gives the detailed disclosure of the tools and their roles. AI output is not treated as verification: the formal claims listed here are checked by the Lean kernel and the repository’s axiom audit, and the author remains responsible for the mathematical statements, references, and source in this repository.

## Citation

The repository citation metadata is in [CITATION.cff](CITATION.cff), which names the companion paper as the preferred citation:

> Jiwan Jung, *Cohen–Lenstra statistics for determinantal 2-hypertrees*, [arXiv:2612.16909](https://arxiv.org/abs/2612.16909).

## License

The code in this repository is licensed under [Apache-2.0](LICENSE). This license does not apply to the companion manuscript.
