# Mathlib catalogue

Evidence about Mathlib's definitions, declared from outside Mathlib with
[TrustAnnotations](https://github.com/LeanTrustBuilders/annotations): where each definition is meant
to apply (`@[domain]`), what it is determined up to (`@[up_to]`), and characterizations stated by one
theorem, with the specification lemmas that show the definition has its property. Part of the [LeanTrustBuilders](https://github.com/LeanTrustBuilders)
suite; see `well-definedness.md` in the design notes.

| module | about |
|---|---|
| `MathlibCatalogue.Real` | the real numbers, characterized up to isomorphism as the conditionally complete linearly ordered field, by an isomorphism that also preserves the operations Mathlib defines on `ℝ` separately (`0`, `1`, `-`, `⁻¹`, `<`, `max`, `min`, the casts) |
| `MathlibCatalogue.Order` | order structures, determined by their order: the complete linear orders of `ℝ≥0∞`, `ℕ∞` and `EReal`, the supremum and infimum on `EReal`, `WithTop` and `WithBot`, the lattices of `WithTop` and along a Galois coinsertion, the function of an order isomorphism |
| `MathlibCatalogue.Recursion` | `Nat.find`, the least number with a property, and `WellFounded.fix`, the only solution of its equation |
| `MathlibCatalogue.Algebra` | the actions of a monoid's opposite, by multiplication and by addition on the right |
| `MathlibCatalogue.Moments` | the domains of `Real.log` (`0 < x`) and of `moment`, `centralMoment`, `mgf` and `cgf`: the well-definedness analyzer checks their bodies under them, and their uses in Mathlib's statements |
| `MathlibCatalogue.Discharger` | `mathlib_catalogue_discharger`: the facts that show the catalogue's domains in probability theory (L² random variables, martingales, set integrals, stopped processes), a `solve_by_elim` the well-definedness analyzer tries after its default dischargers |
| `MathlibCatalogue.MeasureTheory` | the Bochner integral (domain; characterization of the real case by ∫⁺ − ∫⁻), conditional expectation and the Radon–Nikodym derivative (each: domain, determined up to a.e. equality, characterization by Mathlib's uniqueness theorem) |

Mathlib's own theorems cannot carry an annotation written outside Mathlib (TrustAnnotations refuses
an entry whose two declarations are both imported), so characterizations and specification lemmas
are restated here, each proved by the Mathlib lemma it restates. Domains need no restatement:
`attribute [domain …] d` works on a definition of another library.

## Carrying reviews across a rewriting

When Mathlib rewrites a definition, every review of something resting on it reads as stale. A
characterization shows that the definition did not change when it is **total**: it says which object the
definition is, for every argument and with no other assumption (`x = d args ↔ P x args`, `d args = e`,
`d args ↔ P`, or `x ∈ d args ↔ P x` for a set), and is proved on the old Mathlib and on the new one
with the same property `P`: in both, `d` is the one object with that property. The reviews above `d` are
then carried to the new version (S3's carries), as they are by a bridge of
[mathlib-bridges](https://github.com/LeanTrustBuilders/mathlib-bridges), and count by default.

* **The same text serves every version.** Nothing of the old definition is rebuilt, and the proof may
  differ: only the property has to be the same, as its hash says (the dataset's facet
  `characterization.property`).
* **Write one when a definition is rewritten,** for what the automatic bridges leave open. It carries
  reviews across that update once it is proved on both versions.
* **The property must not rest on the definition,** even through another one: `ℝ≥0∞`'s order is named by its
  instance (`ENNReal.instPartialOrder`), not the one of the structure characterized.
  `@[characterization]` warns about this.
* A characterization on a domain, up to almost-everywhere equality, or for some arguments only says what a
  definition means, and carries nothing.

A branch `mathlib-<commit12>` holds the catalogue on each Mathlib that reviews rest on, with its dataset
(`.github/workflows/versions.yml`). A module that does not build there is left out of the branch, and an
issue labelled `version` says which.

## How it reaches a site

CI builds the catalogue against Mathlib at the release tag in `lakefile.toml`, extracts its dataset
with the [extractor](https://github.com/LeanTrustBuilders/extractor) (its own theorems as the
project, the Mathlib declarations they mention as upstream nodes, with the annotations), and
publishes it as the release `dataset-<commit12>`. A site merges it into the Mathlib dataset of the
same tag (`evidence-core merge`), which checks that the two agree on every declaration they share,
and builds from the result.

## Adding to it

A new module under `MathlibCatalogue/`, imported by `MathlibCatalogue.lean`. Keep Mathlib at the tag
of the newest Mathlib dataset, and TrustAnnotations on the branch for its toolchain.
