# Verification and evidence

## Scope

The estimator-specific results have Lean proofs. The general minimax argument also uses a published lower bound and a conventional reduction. The recorded kernel checks do not establish those external steps.

External human peer review has not yet occurred.

### Mathematical boundary

The estimator-specific convex ordering, equality criteria, asymptotic risk claims and optimized family theorem are Lean statements about the inverse-binomial experiment with $r\ge 2$, $0<q<r$, and the other frozen hypotheses. Their proofs use the pinned foundations and project definitions. Theorem III additionally compares against arbitrary competing estimators. Seven V34B declarations invoke the explicit mathematical premise `MendoLimsupLower`, including all five general count-kernel minimax implications. The manuscript applies Mendo's Theorem 3 to discharge that premise by a conventional proof. The reduction of full stopped histories to count kernels is also conventional. [Theorem correspondence](THEOREMS.md) · [External premise](Lemmarc/D001/V34B/External.lean) · [Manuscript](manuscript/paper.tex)

## Meaning of the checks

- **Standard Lean kernel.** Pinned Lean accepts the elaborated declarations and their proofs relative to their assumptions and transitive axioms. The archived standard checker also accepted each selected export.
- **Independent Lean4Lean replay.** The independent kernel supplied with the pinned Lean toolchain accepts the same exported declarations. The recorded counts include overlapping and transitive definitions, lemmas and theorems.
- **Mathematical validity.** The manuscript proves the mathematical statements, including the applicability of the published lower bound to the transformed loss and the stopped-history extension.
- **Historical priority and peer review.** Mathematical and formalization priority remain unresolved. The research has had internal AI review and independent proof-checker replay. Independent human peer review has not been obtained. [Prior art](PRIOR-ART.md) · [AI disclosure](AI-DISCLOSURE.md)

The V34A audits cover 72 distinct public theorem declarations. The V34B actions bundle audits 38 public theorems, 31 without an external lower-bound premise and seven with it. These audits report exactly `propext`, `Classical.choice` and `Quot.sound` as the transitive axioms. The explicit Mendo premise appears in the elaborated theorem types as a mathematical hypothesis. [V34A structural audit](evidence/v34a/structure/Inspect.log) · [V34A sharpness audit](evidence/v34a/sharpness/Inspect.log) · [V34B full types](evidence/v34b/actions/FullTypes.log)

## Scope of the original checks

All 61 entries in the [formal-source inventory](evidence/formal-sources.sha256), all eleven ordered target lists and the dependency pins are unchanged. The [theorem map](THEOREMS.md) records the verification boundary. The historical checks apply to those inputs. The verifier description and figure metadata have been edited. No kernel exports were run for this packaging correction.

## Independent review and technical reproduction

The following account concerns the earlier manuscript and its revision before the original public distribution. This packaging correction changes PDF metadata without rebuilding the manuscript or changing the mathematical text.

The independent review examined Theorems I–III, Corollaries 1–2 and Appendix A using AI. It found no material proof gap or counterexample in the stated domains and independently checked Mendo's lower-bound application in arXiv v3, the signed expectation argument, both equality domains, the stopped-history reduction and attainment on all five action spaces. The subsequent revision clarifies the choice of fixed cutoff for the open unit interval and records the source-text note. Independent human peer review has not been obtained. [Selected audit findings](evidence/reproduction/README.md)

The technical reproduction verified all 191 standalone payload files, rebuilt the selected Lean modules with fresh public dependencies and inspected 271 target entries covering 180 distinct declarations. Every inspected entry reported exactly `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. The elaborated types include five count-kernel minimax implications and two supporting lower bounds with the explicit `MendoLimsupLower` argument. All eleven fresh exports passed both the standard kernel and Lean4Lean. The 22 checker runs exited zero. The declaration counts include dependencies and overlapping targets. [Selected audit findings](evidence/reproduction/README.md) · [Fresh digests and coverage](evidence/reproduction/replay-digests.tsv)

All eleven checked declaration counts matched their comparison records. Ten fresh digests matched, including V32 primary against its migrated standalone record. The V32 Mendo comparison used the original `OpenLemma` export and the migrated `Lemmarc` export, with differing selected roots and ordering. Both kernels accepted the fresh artifact with 47,291 checked declarations. The matched count and differing digests describe distinct properties of the exports. [Export comparison](evidence/reproduction/README.md#v32-mendo-export-comparison)

The technical audit acquired 3,257 Mathlib archives from the official public cache and used independent workspaces and caches on a shared host (Level B). Its subprocess read test succeeded both inside and outside the audit root. The regenerated figure and both manuscript builds matched the standalone versions byte-for-byte. The earlier manuscript revision preserved the Lean source, pins, formal verification drivers and ordered target files. That revision separately built the revised manuscript twice with the pinned toolchain and populated resource cache. See the reproduction record for details. [Reproduce](REPRODUCE.md)

## Archived replay results

Every bundle from V33A through V34B includes its archived command and exit-status transcript, target list, elaborated types, axiom report, source hashes, historical export digest, standard kernel result and independent kernel result. V34B also includes `FullTypes.log` with fully elaborated types. Transcripts keep the original relative output paths, with a private absolute path prefix removed from the V33A transcript. V32 archival checks use the original `OpenLemma` namespace. The release sources use the migrated `Lemmarc` namespace.

| Bundle and subject | Selected theorem targets | Declaration count in archived Lean4Lean log | Evidence |
| --- | ---: | ---: | --- |
| V32 primary, historical inverse-binomial experiment with $q=1$ | Historical | 46,468 | [Run with both checker reports](evidence/v32/recovery-primary.log), [types and axioms](evidence/v32/Inspect.log) |
| V32 non-strict Mendo bound | Historical | 47,291 | [Run with both checker reports](evidence/v32/recovery-mendo.log), [types and axioms](evidence/v32/InspectMendo.log) |
| V33A strict Mendo bound | 7 | 47,326 | [Commands](evidence/v33a/strict/commands.log), [standard kernel](evidence/v33a/strict/leanchecker.log), [independent replay](evidence/v33a/strict/lean4lean.log) |
| V33B one-power chain | 19 | 46,496 | [Commands](evidence/v33bc/B/commands.log), [standard kernel](evidence/v33bc/B/leanchecker.log), [independent replay](evidence/v33bc/B/lean4lean.log) |
| V33C equality subset | 10 | 46,514 | [Commands](evidence/v33bc/E/commands.log), [standard kernel](evidence/v33bc/E/leanchecker.log), [independent replay](evidence/v33bc/E/lean4lean.log) |
| V33C plateau and $r=2$ specialization | 29 | 47,365 | [Commands](evidence/v33bc/C/commands.log), [standard kernel](evidence/v33bc/C/leanchecker.log), [independent replay](evidence/v33bc/C/lean4lean.log) |
| V34A moments and row projection | 18 | 44,158 | [Commands](evidence/v34a/moments/commands.log), [standard kernel](evidence/v34a/moments/leanchecker.log), [independent replay](evidence/v34a/moments/lean4lean.log) |
| V34A convex order and equality | 62 | 46,581 | [Commands](evidence/v34a/structure/commands.log), [standard kernel](evidence/v34a/structure/leanchecker.log), [independent replay](evidence/v34a/structure/lean4lean.log) |
| V34A distribution and risk limits | 54 | 46,852 | [Commands](evidence/v34a/sharpness/commands.log), [standard kernel](evidence/v34a/sharpness/leanchecker.log), [independent replay](evidence/v34a/sharpness/lean4lean.log) |
| V34B optimized estimator family | 19 | 47,481 | [Commands](evidence/v34b/family/commands.log), [standard kernel](evidence/v34b/family/leanchecker.log), [independent replay](evidence/v34b/family/lean4lean.log) |
| V34B family and action spaces | 38 | 47,640 | [Commands](evidence/v34b/actions/commands.log), [standard kernel](evidence/v34b/actions/leanchecker.log), [independent replay](evidence/v34b/actions/lean4lean.log) |

The [formal-source inventory](evidence/formal-sources.sha256) identifies the exact Lean and Lake inputs. The release contains the local dependencies for the selected proof roots, the earlier inspection source listed in the inventory and the default library test module. See the [reproduction procedures](REPRODUCE.md).

## Standalone check with existing pinned dependencies

On December 9, 2026, `sh scripts/verify.sh sources` and `sh scripts/verify.sh check` exited zero in a temporary release-only copy with the nine existing dependency checkouts and their build caches copied in. The local proof modules were built without preexisting project build outputs. There were 271 target checks across 11 overlapping sets, covering 180 distinct declarations. The V33B-C, V34A and V34B compact inspection reports exactly matched their archived counterparts. The V33A audit printed explicit binders and put each axiom report immediately after its theorem type. The source digests and all 11 archived export digests also matched. [standalone build and inspection transcript](evidence/standalone/check-transcript.log) · [Archived export digest checks](evidence/standalone/archived-export-checks.log)

One fresh export tested the portable dual-replay path. The command `sh scripts/verify.sh replay v32/primary` submitted the 11 selected declarations for the migrated, one-power experiment to both kernels. The standard kernel reported acceptance, Lean4Lean checked 46,441 declarations, and the export occupied 303,916,760 bytes. This selected target set has its own export digest and uses the current `Lemmarc` namespace. [standalone replay transcript](evidence/standalone/v32-replay-transcript.log) · [Standard kernel](evidence/standalone/v32-primary-leanchecker.log) · [Lean4Lean](evidence/standalone/v32-primary-lean4lean.log) · [Export digest](evidence/standalone/v32-primary-export.sha256)

The standalone audit also freshly inspected the migrated experiment, Gamma coupling, quantile regularity and non-strict Mendo anchor declarations. The standalone check relied on the historical V34A and V34B results above. The independent replays extended fresh dual-kernel coverage to all eleven standalone bundles. [Active V32 primary types](evidence/standalone/v32-primary.log) · [Active V32 Mendo types](evidence/standalone/v32-mendo.log)
