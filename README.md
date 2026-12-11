# Cohen–Lenstra statistics for determinantal 2-hypertrees

The Lean development here accompanies Jiwan Jung’s paper *Cohen–Lenstra statistics for determinantal 2-hypertrees* ([arXiv:2612.16909](https://arxiv.org/abs/2612.16909)). It gives kernel-checked proofs of Theorem A, Corollary B, Proposition 3.1, and the quantitative estimates in Lemmas 3.2 and 4.1.

These are complete formal proofs of the listed statements, not a line-by-line formalization of every argument in the manuscript. The finite cochain route reaches the main results in Lean; the graphon route in §4.1 is only partially formalized, as described below. The axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

## One triangle, two rank tests

Choose one oriented triangle deterministically before sampling the determinantal hypertree $T_n$. Its boundary is a nonzero column, so $B_\Sigma$ has rank one. An independent copy of this deterministic choice gives the same triangle, so $B_\Sigma-B_{\Sigma'}$ has rank zero. At every odd prime, adjoining the triangle gives the parameter-one Cohen–Lenstra limit, while its boundary class does not approach the conditional uniform law. [Lean example: `OneTriangle.quotient_and_boundary`](examples/OneTriangle.lean).

For a fixed number $u$ of added oriented triangles, assume their ordered tuple $\Sigma$ is asymptotically independent of $T_n$ in total variation. Theorem A separates the two questions:

| | Conclusion | Necessary and sufficient condition over $\mathbb F_p$ |
| --- | --- | --- |
| Theorem A(a) | The $p$-primary first homology after adjoining $\Sigma$ has the parameter-$u$ Cohen–Lenstra limit. | $\Pr(\operatorname{rank} B_\Sigma=u)\to1$ |
| Theorem A(b) | Given $T_n$, the joint law of the boundary classes approaches the product uniform law on its $p$-primary homology, in expected total variation. | $\Pr(\operatorname{rank}(B_\Sigma-B_{\Sigma'})=u)\to1$, where $\Sigma'$ is an independent copy of $\Sigma$. |

Taking $u=0$ settles the Kahle–Newman conjecture for every odd prime.

## Reading the proof

Start with the [manuscript type checks](verification/ManuscriptClaims.lean). The common input in §3 is Proposition 3.1. For $k$ fixed cycles with linearly independent edge columns modulo $p$, the expected number of surjections to $G$ killing all $k$ classes tends to $|G|^{-k}$. Applying this to the sampled boundaries controls the quotient moments. Applying it to differences of two tuples controls collisions between their projected boundary classes. The converse arguments detect rank loss with the scalar target $\mathbb F_p$. To trace Proposition 3.1 back to the estimates, see the [regular cochain mass](Hypertrees/DenseRegularMass.lean#L163) and the [small-support bound](Hypertrees/PositiveSmallSupport.lean#L150).

| Paper | Statement | Proof |
| --- | --- | --- |
| Proposition 3.1, fixed-cycle moments | [FixedCycleMoments](Hypertrees/Manuscript/FixedCycles.lean#L30) | [fixedCycleMoments](Hypertrees/Manuscript/FixedCycleLimit.lean#L132) |
| Theorem A(a), filled homology | [TheoremAQuotient](Hypertrees/Manuscript/Model.lean#L68) | [Sufficiency](Hypertrees/Manuscript/FullRankApplications.lean#L63) · [Converse and equivalence](Hypertrees/Manuscript/QuotientConverse.lean#L227) |
| Theorem A(b), conditional boundary law | [TheoremABoundary](Hypertrees/Manuscript/Model.lean#L73) | [Sufficiency](Hypertrees/Manuscript/FullRankApplications.lean#L140) · [Converse and equivalence](Hypertrees/Manuscript/BoundaryConverse.lean#L119) |
| Corollary B, weighted missing faces | [CorollaryB](Hypertrees/Manuscript/WeightedSampling.lean#L83) | [General weights](Hypertrees/Manuscript/BoundaryConverse.lean#L125) · [Equal weights](Hypertrees/Manuscript/UniformMissing.lean#L75) |

In Corollary B the faces are drawn without replacement and oriented by vertex order. Conditional equidistribution holds precisely when the largest inclusion probability tends to zero. This condition also implies the quotient law.

## Quantitative estimates

Lemma 4.1 bounds the sum of the positive-degree coefficients of the mean determinant polynomial up to a fixed quadratic cutoff by $O_G(n^{-4})$. Lemma 3.2 gives $M_n(\mathcal R)=1+O_G(n^{-4})$ for each sufficiently small fixed regularity threshold. The Lean proofs of these two estimates use finite cochain estimates. [Lean statements and proofs](Hypertrees/QuantitativeEstimates.lean)

At the end of the proof of Proposition 3.1, the expected number of surjections to a fixed finite abelian $p$-group differs from one by $O_{G,\delta}(n^{-2+\delta})$ for $0<\delta<1$. For $G=\mathbb F_p$ the error is $O_p(n^{-2})$. The source includes both proofs for odd primes and the actual primary homology, with $n+1$ vertices in the Lean indexing. [Surjection moment rates](Hypertrees/Manuscript/SurjectionMomentRates.lean)

The graphon modules treat measurable probability-valued kernels, convolution, the almost-everywhere entropy equality case, and the cubic obstruction for a nonzero idempotent character kernel. The compact-family theorem takes compactness and lower semicontinuity as hypotheses. An end-to-end proof of §4.1 by the graphon route still requires the cut-topology and large-deviation results for the empirical cochain law, together with the small-character envelope argument. [Convolution](Hypertrees/Manuscript/GraphonConvolution.lean) · [Cubic obstruction](Hypertrees/Manuscript/GraphonTrace.lean)

## Running the checks

Install Git, Elan, and Python 3.9 or newer, then open a terminal in the directory containing `lean-toolchain`. Elan selects Lean 4.36.0 from that file. Lake uses the mathlib revision recorded in `lake-manifest.json`. [Lean installation guide](https://lean-lang.org/install/manual/)

In Bash (including Git Bash on Windows), run:

```bash
bash verify.sh --fetch-cache
```

This fetches the required mathlib cache, builds the project, audits its axioms, and checks ten manuscript statements and the one-triangle example. It also runs the four [exact finite regression scripts](verification/) using only the Python standard library: bicyclic-support examples, determinantal weights and sample torsion, relabeling and scalar moments, and weighted sampling and forest exposures. These are supplementary finite checks, not proofs of the asymptotic statements.

A successful run ends with `All four Python regression checks passed.` On later runs, use `bash verify.sh`. In Git Bash the script accepts either `python3` or `python`; set `PYTHON` to an executable path if you need to select a different installation.

The audit checks each project declaration for dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. It prints `AUDIT PASS` with the declaration counts on success. To inspect a statement in VS Code, open the project folder, open the manuscript type checks and use **Go to Definition** on its type or its proof.

[GitHub Actions](.github/workflows/verify.yml) runs the same verification script on pushes and pull requests.

## Development disclosure

Generative-AI systems were used in developing the mathematics and in constructing this formalization. The companion paper gives the detailed disclosure of the tools and their roles. AI output is not treated as verification: the formal claims listed here are checked by the Lean kernel and the repository’s axiom audit, and the author remains responsible for the mathematical statements, references, and source in this repository.

## Citation

The repository citation metadata is in [CITATION.cff](CITATION.cff), which names the companion paper as the preferred citation:

> Jiwan Jung, *Cohen–Lenstra statistics for determinantal 2-hypertrees*, [arXiv:2612.16909](https://arxiv.org/abs/2612.16909).

## License

The code in this repository is licensed under [Apache-2.0](LICENSE). This license does not apply to the companion manuscript.
