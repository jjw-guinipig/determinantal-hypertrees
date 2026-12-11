# Cohen–Lenstra statistics for determinantal 2-hypertrees

This repository contains a Lean 4 formalization of the paper *Cohen–Lenstra statistics for determinantal 2-hypertrees* by Jiwan Jung ([arXiv:2612.16909](https://arxiv.org/abs/2612.16909)).

The main results of the paper are proved in full: Theorem A, Corollary B, the fixed-cycle moment estimate (Proposition 3.1), and the quantitative estimates in Lemmas 3.2 and 4.1. Every project declaration depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. In particular, the case $u=0$ of Theorem A settles the Kahle–Newman conjecture for every odd prime.

The repository is organized so that a reader can find each statement of the paper, see how it is stated in Lean, and check it, without having to reconstruct the formal development first.

## The main result

Let $T_n$ be the determinantal 2-hypertree, and fix a number $u$ of oriented triangles to be added. Assume that their ordered tuple $\Sigma$ is asymptotically independent of $T_n$ in total variation, and let $\Sigma'$ be an independent copy of $\Sigma$. Write $B_\Sigma$ for the matrix of boundary columns of the triangles in $\Sigma$, reduced modulo $p$. For every odd prime $p$, Theorem A separates two questions and answers each by a rank condition:

| | Conclusion | Necessary and sufficient condition over $\mathbb F_p$ |
| --- | --- | --- |
| Theorem A(a) | The $p$-primary part of the first homology after adjoining $\Sigma$ has the parameter-$u$ Cohen–Lenstra limit. | $\Pr(\operatorname{rank} B_\Sigma=u)\to1$ |
| Theorem A(b) | Given $T_n$, the joint law of the boundary classes approaches the product uniform law on its $p$-primary homology, in expected total variation. | $\Pr(\operatorname{rank}(B_\Sigma-B_{\Sigma'})=u)\to1$ |

Taking $u=0$ gives the Kahle–Newman conjecture.

The two conditions are genuinely different. Choose a single oriented triangle deterministically, before $T_n$ is sampled. Its boundary is a nonzero column, so $B_\Sigma$ has rank one. An independent copy of a deterministic choice is the same triangle, however, so $B_\Sigma-B_{\Sigma'}$ has rank zero. Hence, at every odd prime, adjoining the triangle gives the parameter-one Cohen–Lenstra limit, while its boundary class does not approach the conditional uniform law. This example is checked in [`examples/OneTriangle.lean`](examples/OneTriangle.lean), as `OneTriangle.quotient_and_boundary`.

## How the proof is organized

This section explains how the main parts fit together and where each estimate enters.

The arguments of §3 share a single input, Proposition 3.1. For $k$ fixed cycles whose edge columns are linearly independent modulo $p$, the expected number of surjections to $G$ killing all $k$ classes tends to $|G|^{-k}$. Applied to the sampled boundaries, this controls the quotient moments in Theorem A(a). Applied to differences of two tuples, it controls collisions between the projected boundary classes in Theorem A(b). The converse directions detect rank loss with the scalar target $\mathbb F_p$.

The best place to start reading is [`verification/ManuscriptClaims.lean`](verification/ManuscriptClaims.lean), which restates the main results in Lean and type-checks each one against its proof. The table below links each result to its Lean statement and proof.

| Paper | Statement | Proof |
| --- | --- | --- |
| Proposition 3.1, fixed-cycle moments | [FixedCycleMoments](Hypertrees/Manuscript/FixedCycles.lean#L30) | [fixedCycleMoments](Hypertrees/Manuscript/FixedCycleLimit.lean#L132) |
| Theorem A(a), filled homology | [TheoremAQuotient](Hypertrees/Manuscript/Model.lean#L68) | [Sufficiency](Hypertrees/Manuscript/FullRankApplications.lean#L63) · [Converse and equivalence](Hypertrees/Manuscript/QuotientConverse.lean#L227) |
| Theorem A(b), conditional boundary law | [TheoremABoundary](Hypertrees/Manuscript/Model.lean#L73) | [Sufficiency](Hypertrees/Manuscript/FullRankApplications.lean#L140) · [Converse and equivalence](Hypertrees/Manuscript/BoundaryConverse.lean#L119) |
| Corollary B, weighted missing faces | [CorollaryB](Hypertrees/Manuscript/WeightedSampling.lean#L83) | [General weights](Hypertrees/Manuscript/BoundaryConverse.lean#L125) · [Equal weights](Hypertrees/Manuscript/UniformMissing.lean#L75) |

To follow Proposition 3.1 down to the estimates it uses, see the [regular cochain mass](Hypertrees/DenseRegularMass.lean#L163) and the [small-support bound](Hypertrees/PositiveSmallSupport.lean#L150).

In Corollary B, the faces are drawn without replacement and oriented by vertex order. Conditional equidistribution holds exactly when the largest inclusion probability tends to zero, and this condition also implies the quotient law.

One convention to keep in mind: in the Lean code, the hypertree with index $n$ has $n+1$ vertices, so the bounds below appear in Lean with $n+1$ in place of $n$.

## Quantitative estimates

Lemma 4.1 bounds the sum of the positive-degree coefficients of the mean determinant polynomial, up to a fixed quadratic cutoff, by $O_G(n^{-4})$. Lemma 3.2 gives $M_n(\mathcal R)=1+O_G(n^{-4})$ for each sufficiently small fixed regularity threshold. [Lean statements and proofs](Hypertrees/QuantitativeEstimates.lean)

In Lean, these two estimates are proved with finite cochain estimates. The main results therefore do not rely on the parts of the graphon argument that remain unformalized (see below).

The proof of Proposition 3.1 also gives a rate. The expected number of surjections to a fixed finite abelian $p$-group differs from one by $O_{G,\delta}(n^{-2+\delta})$ for every $0<\delta<1$, and by $O_p(n^{-2})$ when $G=\mathbb F_p$. Both bounds are proved for odd primes and for the actual primary homology. [Surjection moment rates](Hypertrees/Manuscript/SurjectionMomentRates.lean)

## The graphon route of §4.1

This part is formalized only partially. The graphon modules cover measurable probability-valued kernels, convolution, the almost-everywhere entropy equality case, and the cubic obstruction for a nonzero idempotent character kernel. The compact-family theorem takes compactness and lower semicontinuity as hypotheses. A complete Lean proof of §4.1 along this route would still need the cut topology and the large-deviation results for the empirical cochain law, together with the small-character envelope argument. [Convolution](Hypertrees/Manuscript/GraphonConvolution.lean) · [Cubic obstruction](Hypertrees/Manuscript/GraphonTrace.lean)

## Running the checks

Install Git, Elan, and Python 3.9 or newer. Then open a terminal in the directory containing `lean-toolchain`. Elan selects Lean 4.36.0 from that file, and Lake uses the mathlib revision recorded in `lake-manifest.json`. [Lean installation guide](https://lean-lang.org/install/manual/)

In Bash (including Git Bash on Windows), run

```bash
bash verify.sh --fetch-cache
```

This fetches the required mathlib cache and builds the project. It then

1. audits the axioms of every project declaration (`Audit.lean`),
2. checks the ten manuscript statements (`verification/ManuscriptClaims.lean`),
3. checks the one-triangle example (`examples/OneTriangle.lean`), and
4. runs the four [exact finite regression scripts](verification/), which use only the Python standard library.

The Python scripts cover bicyclic-support examples, determinantal weights and sample torsion, relabeling and scalar moments, and weighted sampling and forest exposures. They are supplementary finite checks, not proofs of the asymptotic statements.

A successful run ends with `All four Python regression checks passed.` On later runs, `bash verify.sh` is enough. The script accepts either `python3` or `python`. To use a different installation, set `PYTHON` to its path.

The audit fails if any project declaration depends on an axiom other than `propext`, `Classical.choice`, and `Quot.sound`. Otherwise it prints `AUDIT PASS` with the declaration counts. [GitHub Actions](.github/workflows/verify.yml) runs the same script on every push and pull request.

To inspect a statement in VS Code, open the project folder, open [`verification/ManuscriptClaims.lean`](verification/ManuscriptClaims.lean), and use **Go to Definition** on its type or its proof.

## Citation

To cite the Lean formalization, please use [CITATION.cff](CITATION.cff). The mathematics is in the companion paper:

> Jiwan Jung, *Cohen–Lenstra statistics for determinantal 2-hypertrees*, [arXiv:2612.16909](https://arxiv.org/abs/2612.16909).

## License

The code in this repository is licensed under [Apache-2.0](LICENSE). This license does not apply to the companion paper.
