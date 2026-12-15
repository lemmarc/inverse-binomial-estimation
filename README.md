# Convex Ordering, Exact Risk Equality, and Minimax Estimation under Inverse-Binomial Sampling

**Lemmarc · Repository version 1.0.1**

[Read the paper](manuscript/paper.pdf) · [LaTeX](manuscript/paper.tex) · [Theorem-to-Lean map](THEOREMS.md) · [Lean architecture](#lean-architecture)

[Reproduction](REPRODUCE.md) · [Verification](VERIFICATION.md) · [Prior work](PRIOR-ART.md) · [Contributions](AI-DISCLOSURE.md) · [Citation](CITATION.cff) · [Licensing](LICENSING.md) · [Checksums](PUBLIC-MANIFEST.sha256)

External human peer review has not yet occurred.

## Research scope

How accurately can we estimate $`p^q`$ if we stop a sequence of independent Bernoulli trials as soon as we have observed $`r`$ successes? Let $`N_p`$ be the total number of trials, with integer $`r\ge 2`$, $`0<p<1`$ and real $`0<q<r`$. For $`c>0`$ we study the estimator and its ratio to the target

```math
\delta_{q,c}(n)=c\frac{\Gamma(n-q)}{\Gamma(n)},\qquad
X_p=\frac{\delta_{q,c}(N_p)}{p^q}.
```

### Three results

**I. Convex order and sharpness.** Let $`G`$ have the unit-rate Gamma law of shape $`r`$. For $`0<p_1<p_2<1`$,

```math
X_{p_2}\preceq_{\mathrm{cx}} X_{p_1}\preceq_{\mathrm{cx}} cG^{-q}.
```

As $`p`$ decreases to zero, $`X_p`$ converges in distribution to $`cG^{-q}`$. For every finite-valued convex loss on the positive ray, the comparison risk equals both the limit and the supremum of the risks, even when the positive part has infinite expectation.

**II. Exact equality.** If the risk at $`p_1`$ is finite, the risks at the two parameters agree precisely when the loss is affine on

```math
\left(0,\frac{c\Gamma(r-q)}{p_1^q\Gamma(r)}\right].
```

For a finite Gamma comparison risk, equality with it holds exactly for losses affine on the entire positive ray. The two domains explain the strict stop-loss bounds and the [risk plateau for two successes](manuscript/figures/mendo-plateau.pdf).

**III. Asymmetric minimax risk.** For weights $`a,b>0`$, consider the loss

```math
L(x)=a(1-x)_+ + b(x-1)_+.
```

Write $`F_s`$ for the unit-rate Gamma CDF of shape $`s`$. Set $`F_{r-q}(m)=a/(a+b)`$. The unique optimal family numerator is $`m^q`$ and the minimax risk is $`a-(a+b)F_r(m)`$.

Theorem III gives deterministic attaining rules on $`(0,\infty)`$, $`[0,\infty)`$, $`(0,1]`$, $`(0,1)`$ and $`[0,1]`$, even against randomized count or stopped-history rules. The open unit interval uses a fixed cutoff chosen in §6.3.

For $`a=b=q=1`$, Corollary 2 resolves **Mendo’s uniform absolute-risk conjecture** strictly. With $`m`$ the Gamma median of shape $`r-1`$, the normalized absolute risk of $`m/(N_p-1)`$ is strictly below $`2m^{r-1}e^{-m}/\Gamma(r)`$ at every interior parameter and approaches it at zero.

## Evidence and limitations

Denuit and Robert’s [Proposition 2.1, p. 48](https://doi.org/10.1016/j.insmatheco.2022.11.003) gives the ordinary non-strict parameter order after Gamma–Poisson thinning throughout $`0<q<r`$. The conjecture proof uses established tools. The exact affinity interval, fractional-power minimax synthesis, sharp extended-risk theory and Lean development are the principal candidates for distinctive contributions. The [bounded literature review](PRIOR-ART.md) leaves mathematical and formalization priority open.

A separate technical audit checked eleven fresh exports with both the standard kernel and Lean4Lean. The [audit summary](evidence/reproduction/README.md) records one raw digest discrepancy. Independent human peer review has not been obtained.

[Limitations](LIMITATIONS.md)

### Lean architecture

Start with the [theorem inventory](THEOREMS.md) for hypotheses, source lines and checked types. For the full power range, go directly to **V34A** for Theorems I–II and **V34B** for Theorem III. To explore both in Lean, use `import Lemmarc.D001.V34B.Actions` after [building the proof modules](REPRODUCE.md#build-and-audit-the-frozen-proof-sources).

| Module group | Role and dependencies |
| --- | --- |
| V31 | Foundations for count mixtures, [inverse Gamma moments](Lemmarc/D001/V31/GammaMoments.lean#L20) and [extended Jensen inequalities](Lemmarc/D001/V31/RayJensen.lean#L52). |
| V32 | Uses V31 to connect the [stopped Bernoulli experiment](Lemmarc/D001/V32/StoppedBernoulli.lean#L308) to a Gamma mixture and prove [convex domination for the first power](Lemmarc/D001/V32/ConvexDomination.lean#L11). |
| V33A | Uses V32, Gamma support and Jensen equality to prove the [strict Mendo bound](Lemmarc/D001/V33A/StrictMendo.lean#L18). |
| V33B | Builds a count coupling on V32 to [compare two sampling probabilities](Lemmarc/D001/V33B/ParameterChain.lean#L22) for the first power. |
| V33C | Combines V32 and V33B to characterize [finite-risk equality](Lemmarc/D001/V33C/Equality.lean#L18), stop-loss comparisons and [risk plateaus](Lemmarc/D001/V33C/Plateau.lean#L81) for the first power. |
| V34A | Reuses V32 and all three V33 groups for the [convex-order chain](Lemmarc/D001/V34A/Chain.lean#L29), [boundary sharpness](Lemmarc/D001/V34A/Sharpness.lean#L28) and [both affinity criteria](Lemmarc/D001/V34A/StoppedEquality.lean#L10). |
| V34B | Combines V34A with earlier Gamma, support and loss lemmas to prove the [optimal family risk](Lemmarc/D001/V34B/OptimalFamily.lean#L10) and derive [five minimax implications](THEOREMS.md#external-obligation-and-minimax-fidelity). |

The estimator-specific proofs, including the family optimum, need no external lower bound. The five count-kernel implications take [`MendoLimsupLower`](Lemmarc/D001/V34B/External.lean#L53) as an explicit hypothesis. The paper applies Mendo’s Theorem 3 to discharge that hypothesis and proves the reduction from stopped histories by conventional arguments.

### Reproduce the results

In a disposable copy, verify the [manifest](PUBLIC-MANIFEST.sha256) and the frozen source hashes before building.

```sh
shasum -a 256 -c PUBLIC-MANIFEST.sha256
sh scripts/verify.sh sources
```

Follow the [Lean setup](REPRODUCE.md#lean-and-dependencies) for the pinned dependencies, then run `sh scripts/verify.sh check`. The [replay loop](REPRODUCE.md#export-and-replay-the-proof-targets) exports the ordered declarations and runs both kernels. For the paper, follow the [figure and manuscript instructions](REPRODUCE.md#figure-and-manuscript) to regenerate the figure from the locked Python environment and compile with Tectonic. The plot illustrates an exact finite sum using floating-point evaluations.

## Citation and reuse

Lemmarc. *Convex Ordering, Exact Risk Equality, and Minimax Estimation under Inverse-Binomial Sampling*. Research manuscript, version 1.0.0. [Citation metadata](CITATION.cff)

| Purpose | Address |
| --- | --- |
| Public correspondence | [contact@lemmarc.org](mailto:contact@lemmarc.org) |
| Research inquiries | [research@lemmarc.org](mailto:research@lemmarc.org) |
| Mathematical corrections and attribution reports | [corrections@lemmarc.org](mailto:corrections@lemmarc.org) |

For a correction, identify the theorem, parameter values and disputed step. For attribution, include a source and the relevant result or page. For reproduction issues, include the revision, platform, commands and a redacted error excerpt. Omit credentials and personal paths.

### Reuse

Original software is licensed under [Apache-2.0](LICENSES/Apache-2.0.txt) and original research content under [CC BY 4.0](LICENSES/CC-BY-4.0.txt), within the [documented scope](LICENSING.md). Both grants exclude branding, [machine evidence and associated records](notices/MACHINE-EVIDENCE.md) and third-party material. Third-party terms and [notices](notices/README.md) remain in effect.
