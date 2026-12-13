# Independent V5 audit summary

## Inputs and scope

The mathematical checkpoint is `d5fec2706bfc5b36ee67c28712a07f3bda4b7249`. Both audits used artifacts from the V4 candidate at `09a03163b59e24385a2a95d87e83fccf6188cf7a`. The SHA-256 of the V4 public manifest was `b2338328b5ecd559f78b0ea2f3469c73c28db10d314d21e4fa561f329582ceba`. V5C preserves the formal sources, ordered target files, pins, and verification drivers. Its revised manuscript has a separate build and manifest.

## V5A mathematical review

The independent AI reviewer examined Theorems I–III, Corollaries 1–2 and Appendix A against blind inputs, whose manifest SHA-256 was `22e6b9af86bec9409d77334559dbc1da6e007f4c768eeef49d9ac086ca593e6d`. The review was frozen December 9, 2026, at 21:16:38 America/New_York. V5C rechecked the input manifest, freeze record, result archive and report bytes. The reviewer found no material proof gap or counterexample. In particular, the signed expectations, both equality domains, the stopped-history reduction, the use of Mendo's Theorem 3 in arXiv v3 and attainment on all five action spaces passed review.

- N01 clarified which fixed cutoff attains the open-unit action-space result. V5C adds a cross-reference to the construction in §6.3.
- N02 identified a wording error in the proof of Mendo's Theorem 2 in arXiv v3. Theorem 3 states the minimum used by the manuscript. The referenced theorem and the manuscript's application are unchanged. [Source details](../../PRIOR-ART.md)
- Publisher-edition equivalence for the main Mendo source, priority and formalization priority remain open. Independent human peer review has not been obtained.

## V5B.1 technical reproduction

- Integrity checks passed for all 191 V4 payloads and all 1,497 sealed audit files. The audit evidence manifest SHA-256 was `aa459a6beadec57870ae5b519363f7e713c3b82e2e851700deb731cca4ec30a3`.
- Freshly acquired inputs included nine pinned Lake package checkouts and 3,257 official Mathlib cache archives (194,567,786 bytes). The isolated working directories and caches shared the host filesystem (Level B). An audit process read an outside harmless control file as well as the inside control.
- The build and elaboration checked 271 ordered target entries representing 180 distinct declarations. Each reported exactly `propext`, `Classical.choice` and `Quot.sound`. The seven declarations with a separate mathematical premise include five count-kernel minimax implications and two lower bounds. [Theorem inventory](../../THEOREMS.md)
- All eleven exports passed both the standard Lean checker and Lean4Lean, with all 22 checker exit codes zero. They totaled 3,380,686,077 bytes. Eleven checked counts matched their comparison records and ten export digests matched. Ten archived target inspection logs matched byte-for-byte. The V3.3A inspection emits binders and orders axiom reports differently. The Mendo inspection comparator used the V4 migrated report. [Fresh replay digests and comparison results](replay-digests.tsv)
- The regenerated figure and both fresh manuscript builds matched their frozen V4 PDFs. All 11 manuscript pages at 105 dpi and the standalone figure at 150 dpi had zero differing pixels. The first restricted manuscript build reported a missing Latin Modern italic resource. The full public build fetched eight remaining resources and the cached offline rebuild passed. [Build instructions](../../REPRODUCE.md)

### V3.2 Mendo export comparison

The original digest `0dfe856a5a97a49965da9667b12ab7c85a1578f67f79c3fae98182d714ded7e3` identifies a three-root `OpenLemma` export. The V5B.1 digest `fd4905063bd479fa1166ffcd4f854a2dfc11ffbbe7909c2ef616554fa2556fd4` identifies a four-root `Lemmarc` export. Both kernels accepted the V5B.1 export, and Lean4Lean checked 47,291 declarations.

V5C compared both raw NDJSON streams. All five names in the union of selected roots occur in both exports with matching normalized types. All 49,298 serialized named objects matched after resolving table indices, normalizing migrated names, comparing records by name and ignoring bound-variable labels while retaining de Bruijn references, binder information, types and declaration payloads. The number of serialized named objects is a structural comparison count. V5C did not trace the origins of individual binder labels.

Targeted re-exports from the same V5B.1 compiled sources reproduced both the migration digest `9370e63456b1cc5b5b646320e68a5dc1a3d1b15109fc8f45f394085c416cbf0e` with the three historical roots in their original order and migrated names, and the frozen V5B.1 digest with its four ordered roots. The different inputs and representations account for the observed discrepancy without requiring another kernel replay.
