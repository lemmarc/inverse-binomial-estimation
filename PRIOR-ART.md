# Prior work and attribution

## Inverse-binomial estimation

- **DeGroot (1959).** Theorem 4.1, pp. 87–88, constructs the unique unbiased count estimator by coefficient extraction from a power series in the failure probability. Taking the target to be a positive power of the success probability gives the Gamma-ratio formula with its unbiased numerator. The power estimate and its integer falling-factorial form are prior-art recoveries. [Journal article](https://doi.org/10.1214/aoms/1177706361)
- **Hubert and Pyke (2000).** Their introduction and Eq. (1.1), pp. 263–264, situate asymptotic sequential estimation of powers of a Bernoulli probability in a weighted squared-error setting. The common-uniform embedding in §6, pp. 290–291, couples trial counts for ordered success probabilities. [IMS chapter](https://doi.org/10.1214/lnms/1215089757)
- **Mendo (2009).** Section 2 establishes the exact normalized mean absolute error, its monotonicity, and a strictly sharp boundary bound for the unbiased estimator `(r−1)/(N−1)`. [Journal article](https://doi.org/10.1109/LCOMM.2009.091128) · [Author's version, Eqs. (4)–(6)](https://arxiv.org/abs/0904.3812v3)
- **Mendo (2012, general loss).** Theorem 1 supplies the Gamma asymptotic risk under its stated regularity assumptions. Theorem 3 and Eq. (18) supply the asymptotic minimax lower bound used here. Section 4.2 identifies the median numerator and poses its uniform normalized absolute-risk bound as a conjecture. Section 4.3, Proposition 4 and Corollary 3, gives the strict normalized squared-risk bound and minimaxity of `(r−2)/(N−1)` for `r≥3`. The conjecture already appears in §4.3 of arXiv v1, jointly credited to Luis Mendo and José M. Hernando in January 2010. [Journal article](https://doi.org/10.1016/j.jspi.2012.03.026) · [Sole-author v3](https://arxiv.org/abs/1001.3084v3) · [Joint v1](https://arxiv.org/abs/1001.3084v1)
- **Mendo (2012, linear-linear loss).** Theorem 1 gives a strict bound for the unbiased one-power estimator under asymmetric absolute loss. Equations (26)–(27) give the one-power optimal asymptotic Gamma quantile and value. Proposition 2 and Eq. (32) give exact minimaxity of the unbiased estimator at the weight ratio for which its numerator is the optimal quantile. [Journal article](https://doi.org/10.1007/s11749-011-0267-x) · [Author's version v3](https://arxiv.org/abs/1009.2022v3)
- **Alm (2003).** If $m_n$ is the median of Gamma$(n+1,1)$, Theorem 1 shows that $m_n-n$ decreases from $\log 2$. This bounds the median strictly below the mean at every positive integer shape. The manuscript uses the bound for the symmetric one-power plateau and for feasibility of the unclipped median rule in the open unit action space. [Journal article](https://doi.org/10.3150/bj/1068128981)

## Probabilistic mechanism

Huber's Gamma Bernoulli approximation scheme augments Bernoulli trials with independent exponential marks. Its scaled sum at the stopping count has a Gamma distribution independent of the success probability. Conditioning the reciprocal-power payoff back on the count gives the Gamma-ratio form. The fixed-parameter comparison and its strict interior form for absolute loss follow from classical conditional Jensen and its equality criterion. [Huber, journal article](https://doi.org/10.1002/rsa.20654) · [Author's version, §2 and Lemmas 1–3](https://arxiv.org/abs/1309.5413v2)

**Denuit and Robert (2023), [Proposition 2.1, journal p. 48](https://doi.org/10.1016/j.insmatheco.2022.11.003).** This gives the ordinary non-strict finite-parameter comparison in Theorem I. In the notation of §3 let $t_i=(1-p_i)/p_i$ for $0<p_1<p_2<1$. Given $G$, draw $K_1$ with Poisson mean $t_1G$ and thin to $K_2$ with retention probability $t_2/t_1$. Set $U_1=cG^{-q}$, $U_2=K_1$ and $W=K_2-K_1$. Conditional independence of the thinning and $G$ given $K_1$ gives their hypothesis (2.2),

$$
\mathbb E[U_1\mid U_2,W]=\mathbb E[U_1\mid U_2].
$$

Their comparison conditions on $U_2+W=K_2$ and on $U_2=K_1$. Gamma–Poisson conjugacy identifies the two conditional means with the normalized estimators. The result applies over the whole first-moment range $0<q<r$. This range supplies no separate priority claim. The manuscript treats signed extended convex risks explicitly via an affine minorant.

[Dendoncker, Denuit and Robert (2026)](https://hdl.handle.net/2078.5/276679), Propositions 2.1 and 3.1, give related comparisons under a square-integrability assumption. See also [Leskelä and Vihola, Theorem 1.2](https://doi.org/10.3150/16-BEJ827) on conditional convex order and couplings. [Jones (2017)](https://scholarship.claremont.edu/cmc_theses/1579/), Sections 5–7, uses the Gamma Bernoulli scheme for error guarantees and sampling costs.

## Scope of the contribution

The manuscript develops an estimator-specific synthesis across real powers. It gives the exact finite-parameter affine interval, explicit stop-loss and plateau consequences, an extended convex-risk limit, and a globally attaining fractional-power asymmetric minimax estimator. Its minimax proof invokes Mendo's external lower bound, and its weighted-quantile argument and projection tools are established methods. Its Lean development certifies the identified estimator-specific results and the indicated conditional minimax implications. [Theorem inventory](THEOREMS.md) · [Verification scope](VERIFICATION.md)

The strict inequality resolves the conjecture in Mendo’s §4.2 using established projection and Jensen arguments. The bounded review through December 10, 2026 identified no earlier explicit equivalent of this resolution, the exact finite affinity interval or the complete fractional-power asymmetric minimax synthesis in the material examined. Historical priority for the mathematics and its formalization remains unresolved.

The review included selected full texts and partial records, citation screens in Scholar and zbMATH, and repository-level searches. It did not cover MathSciNet or authenticated GitHub code search. Full texts of [Baran and Magiera](https://doi.org/10.1007/s00362-008-0137-0) and the Hubert (1986) and Baran (2008) dissertations remained unavailable. Coverage of Jokiel-Rokita and Magiera (2007), Huber and Jones (2019), recent adjacent work, publisher editions, citations and unindexed code was incomplete. Search records and abstracts cannot exclude equivalent theorems.

The independent review checked the applicability of Mendo's Theorem 3 in arXiv v3. Its source note concerns two occurrences of “maximum” in the proof of Theorem 2 after (157)–(158), where the argument requires “minimum.” Theorem 3 states the minimum explicitly. The independent review did not establish equivalence to the publisher's typeset edition or undertake a fresh related-work search. Alm's theorem was checked in parsed text and DeGroot's proof through a scan of the original. [Mendo's arXiv v3, p. 26](https://arxiv.org/pdf/1001.3084v3#page=26) · [Audit scope](evidence/reproduction/README.md)

## Scope of the comparison

This account identifies related results and their bearing on the claims. It does not establish historical priority.
