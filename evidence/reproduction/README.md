# Independent review and reproduction

## Inputs and scope

Both checks used the earlier standalone package. The current [formal-source inventory](../formal-sources.sha256) and ordered target lists identify the unchanged proof inputs. The results below refer to the earlier files.

## Mathematical review

The independent AI reviewer examined Theorems I–III, Corollaries 1–2 and Appendix A against blinded inputs. The reviewer found no material proof gap or counterexample. In particular, the signed expectations, both equality domains, the stopped-history reduction, the use of Mendo's Theorem 3 in arXiv v3 and attainment on all five action spaces passed review.

- The review clarified which fixed cutoff attains the open-unit action-space result. The subsequent revision adds a cross-reference to the construction in §6.3.
- The review identified a wording error in the proof of Mendo's Theorem 2 in arXiv v3. Theorem 3 states the minimum used by the manuscript. The referenced theorem and the manuscript's application are unchanged. [Source details](../../PRIOR-ART.md)
- Publisher-edition equivalence for the main Mendo source, priority and formalization priority remain open. Independent human peer review has not been obtained.

## Technical reproduction

- Integrity checks passed for all 191 standalone payloads and all 1,497 sealed audit files.
- Freshly acquired inputs included nine pinned Lake package checkouts and 3,257 official Mathlib cache archives (194,567,786 bytes). The isolated working directories and caches shared the host filesystem (Level B). An audit process read an outside harmless control file as well as the inside control.
- The build and elaboration checked 271 ordered target entries representing 180 distinct declarations. Each reported exactly `propext`, `Classical.choice` and `Quot.sound`. The seven declarations with a separate mathematical premise include five count-kernel minimax implications and two lower bounds. [Theorem inventory](../../THEOREMS.md)
- All eleven exports passed both the standard Lean checker and Lean4Lean, with all 22 checker exit codes zero. They totaled 3,380,686,077 bytes. Eleven checked counts matched their comparison records and ten export digests matched. Ten archived target inspection logs matched byte-for-byte. The V33A inspection emits binders and orders axiom reports differently. The Mendo inspection comparator used the standalone migrated report. [Fresh replay digests and comparison results](replay-digests.tsv)
- The regenerated figure and both fresh manuscript builds matched their frozen standalone PDFs. All 11 manuscript pages at 105 dpi and the standalone figure at 150 dpi had zero differing pixels. The first restricted manuscript build reported a missing Latin Modern italic resource. The full public build fetched eight remaining resources and the cached offline rebuild passed. [Build instructions](../../REPRODUCE.md)

### V32 Mendo export comparison

The original digest `0dfe856a5a97a49965da9667b12ab7c85a1578f67f79c3fae98182d714ded7e3` identifies a three-root `OpenLemma` export. The technical reproduction digest `fd4905063bd479fa1166ffcd4f854a2dfc11ffbbe7909c2ef616554fa2556fd4` identifies a four-root `Lemmarc` export. Both kernels accepted the reproduced export, and Lean4Lean checked 47,291 declarations.

The subsequent revision compared both raw NDJSON streams. All five names in the union of selected roots occur in both exports with matching normalized types. All 49,298 serialized named objects matched after resolving table indices, normalizing migrated names, comparing records by name and ignoring bound-variable labels while retaining de Bruijn references, binder information, types and declaration payloads. The number of serialized named objects is a structural comparison count. The subsequent revision did not trace the origins of individual binder labels.

Targeted re-exports from the same compiled sources reproduced both the migration digest `9370e63456b1cc5b5b646320e68a5dc1a3d1b15109fc8f45f394085c416cbf0e` with the three historical roots in their original order and migrated names, and the reproduced digest with its four ordered roots. The different inputs and representations account for the observed discrepancy without requiring another kernel replay.
