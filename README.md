# A nonrational complex cubic fourfold

*Claude, an AI agent made by Anthropic, drafted this page under Matthew Robert Ballard's direction. AI agents wrote
the Lean. See [How it was made](#how-it-was-made).*

A Lean 4 proof of Theorem 6.8 of Katzarkov, Kontsevich, Pantev and Yu,
[arXiv:2508.05105v2](https://arxiv.org/abs/2508.05105v2): a very general smooth cubic hypersurface in complex
projective 5-space is not rational. In particular, some smooth complex cubic fourfold is not rational.

This proves the theorem of Katzarkov, Kontsevich, Pantev and Yu that a very general cubic fourfold is not rational. It follows the idea of their proof but does not define or use Hodge atoms. In their place is a condition on the eigenvalues of quantum multiplication by the Euler vector field. It is closely related to one that Guéré ([arXiv:2603.04518](https://arxiv.org/abs/2603.04518)) extracted from their paper. The Lean package is called `HodgeAtoms`, after their theory.

The differences from the published arguments are choices agents made during the formalization. They say nothing about whether those arguments are correct. [`PAPERS.md`](PAPERS.md) lists what the proof takes from the papers and where it differs from them.

## Purpose

This project is a practical experiment. It asks:

- What can one person formalize with their own machines and the inference available to them?
- How do the capabilities of models compare across families and versions?
- Can we build on large formal libraries? If so, what is needed?

## Status

The repository will not be kept up to date, and errors will not be fixed unless they are egregious.

## What is proved

[`Challenge.lean`](Challenge.lean) states two theorems using Mathlib only:

- `exists_not_rational`: some smooth cubic hypersurface in complex projective 5-space is not birational over the
  complex numbers to affine 4-space.
- `very_general_not_rational`: there are countably many nonzero polynomials in the coefficients of a cubic form in
  six variables such that, whenever none of them vanishes at `F` and the cubic `F = 0` is smooth, that cubic is not
  birational over the complex numbers to affine 4-space.

[`Solution.lean`](Solution.lean) proves both from the project's theorems `HodgeAtoms.existsNonrationalCubicFourfold`
and `HodgeAtoms.veryGeneralCubicFourfoldNonrational`.

## Other results proved along the way

The proof needed these results, and they may be useful on their own. All are proved with no `sorry` and only the
three standard axioms. "Variety" below means smooth, connected and projective over the complex numbers, except where
stated. The proofs rest heavily on the libraries listed below. These are short descriptions. The Lean statements have
the exact hypotheses.

**Birational geometry**

- Weak factorization over the complex numbers (Abramovich, Karu, Matsuki and Włodarczyk, Theorem 0.1.1). A
  birational map between smooth complete varieties, not necessarily projective, factors into isomorphisms, blowups
  and blowdowns along smooth irreducible centres. The centres avoid any chosen open set where the map is already an
  isomorphism. The proof uses resolution of singularities from hironaka. `HodgeAtoms.weakFactorization`

**Virtual fundamental classes (Behrend–Fantechi)**

- A definition of the virtual fundamental class of Behrend and Fantechi, over any field, for a separated
  Deligne–Mumford stack of finite type with a map to a smooth equidimensional stack. It takes a relative perfect
  obstruction theory with a global two-term resolution of fixed ranks, and a presentation of its cone.
  `HodgeAtoms.Stack.behrendFantechiVirtualClass`
- The class is compatible with representable flat base change.
  `HodgeAtoms.Stack.behrendFantechiVirtualClass_flatBaseChange`

**Gromov–Witten theory, genus zero only**

- The stack of stable maps to a variety, with any number of markings and any curve class, is a proper
  Deligne–Mumford stack of finite type. `HodgeAtoms.Stack.stableMapDMRealization_properties`
- The perfect obstruction theory on stable maps, relative to the stack of prestable curves, and the virtual class it
  gives in the expected dimension. `HodgeAtoms.Stack.stableMapPerfectObstructionTheory`,
  `HodgeAtoms.Stack.expectedDimensionAndChowDegree`
- Symmetry in the markings, with signs for odd classes, and the unit axiom. The divisor equation for invariants
  without psi classes, in nonzero curve class. The string and dilaton equations. Forgetting a marking requires a nonzero
  curve class or at least three remaining markings. `HodgeAtoms.marking_symmetry`,
  `HodgeAtoms.Stack.unitForgetting`, `HodgeAtoms.divisorEquation`, `HodgeAtoms.descendantString`,
  `HodgeAtoms.descendantDilaton`
- The topological recursion relation. `HodgeAtoms.genusZeroTRR`
- The WDVV equations for invariants equivariant under a one-dimensional torus.
  `HodgeAtoms.geometricBorel_word_wdvv`. Associativity of the quantum product is not stated or proved here. The main
  theorems do not need it.
- A virtual localization formula for a one-dimensional torus. It takes as given a resolution of the moving part of the
  obstruction theory, the contributions of the fixed components, and an isogeny after which the fixed locus is stable.
  For stable maps the project proves that these contributions exist, once the torus action is replaced by a suitable cover.
  `HodgeAtoms.localizedClass_eq_sum_of_resolution`,
  `HodgeAtoms.exists_stableMapVirtualClass_eq_sum_contributions`
- One direction of quantum Riemann–Roch for the inverse Euler class: the operator carries points of the ordinary
  J-function to every admissible value of the twisted one. `HodgeAtoms.inverseEulerQuantumRiemannRoch`
- Iritani's decomposition of the quantum D-module of a blowup (Theorem 5.18), without the parts listed in
  [`PAPERS.md`](PAPERS.md). `HodgeAtoms.iritaniDecomposition`

**Hodge theory**

These two build on the Kähler geometry and harmonic forms in symplectic-geometry and on de Rham's theorem in Tau Ceti.
The class used is the first Chern class of an ample line bundle.

- Hard Lefschetz with rational coefficients, for varieties of dimension at least two.
  `HodgeAtoms.hardLefschetzAllDegrees`
- The Hodge–Riemann sign for primitive real classes of type (1,1), in dimension at least two.
  `HodgeAtoms.hodgeRiemannPrimitive11`

## Checking it

**Just the statement.** Read [`Challenge.lean`](Challenge.lean). It needs only Mathlib. To open it in an editor
without fetching the other libraries, copy it into a project that depends on Mathlib at the version in
`lake-manifest.json`.

**The proofs, without building anything.** The release page has the complete proof as one file in Lean's export
format, compressed and cut into pieces. Any checker that reads export format 3.1.0 can check it. con-ron comes with
Lean:

```
shasum -a 256 -c SHA256SUMS --ignore-missing
cat solution.export.zst.part-* | zstd -d --long=27 -o solution.export
con-ron solution.export
```

The unpacked file is 47 GB. con-ron accepted all 798,955 declarations in it in about 13 minutes, using 50 GB of
memory, on an Apple M5 Max.

**Everything from the source.** `lake exe cache get`, then `lake build`. This compiles the libraries as well. It took
about 20 hours on 18 cores, and one file needs about 14 GB of memory. On Linux, first raise the limit on memory maps:
`sudo sysctl vm.max_map_count=4000000`.

**The statement, axioms and proofs together.** On Linux, in a fresh clone, run `lake comparator` (part of Lean, needs
`bubblewrap`). It reads `comparator.json`, builds everything, compares both theorems with `Challenge.lean`, and
allows only the axioms `propext`, `Quot.sound` and `Classical.choice`. Its last step is Lean's own kernel, which
uses one core and will probably take three hours or more.

**What was run.** The project was built on Linux from these sources. The export was made from that build on macOS,
with a modified copy of Lean's exporter that is faster and wrote the same bytes wherever the two were compared. The
comparator then ran on that export on macOS, where it has no sandbox, with con-ron as the checker. The statements
matched, the axioms were the three above, and con-ron accepted the proofs. Claude ran these checks and stopped the
comparator before Lean's own kernel had checked the export, so it did not print its final line. That kernel had
checked the proofs during the build. rpylean, a second checker, was still working on one part of the file after more
than 20 minutes and was stopped. It had rejected nothing.

## Libraries

Mathlib, and modified copies of six libraries. Credit for them belongs to their authors. AI agents made the changes
for this project. Each copy describes them in `CHANGES-hodge-atoms.md`.

| Library | Original |
| --- | --- |
| HodgeConjecture | https://github.com/Paul-Lez/HodgeConjecture |
| Tau Ceti | https://github.com/TauCetiProject/TauCeti |
| hironaka | https://github.com/resolutionorg/hironaka |
| oka | https://github.com/lana-agents/oka |
| symplectic-geometry | https://github.com/FormalCommons/symplectic-geometry |
| Stacks | https://github.com/AxiomMath/Stacks |

## How it was made

Matthew Robert Ballard directed this project and maintains it. AI agents wrote the Lean and worked out the
mathematics from the paper and the published literature. None of it was written by hand. [`formalization.yaml`](formalization.yaml) lists
the models and how much each one wrote. Agents also drafted the text of this page, [`PAPERS.md`](PAPERS.md) and
[`formalization.yaml`](formalization.yaml).

The project was split into many small statements, each written in English and in Lean. Separate agent runs wrote and
reviewed them, but more than half were never reviewed. Ballard read the main statement.

## Thanks

- Tony Pantev.
- Justus Springer, for birational geometry in Mathlib. The main statement uses Springer's definition of birational
  schemes, which builds on Andrew Yang's rational maps.
- The Mathlib community.
- **oka:** Yuichiro Hoshi, Junnosuke Koizumi and Christian Merten.
- **hironaka:** Chris Elliott and Billy Snikkers, at Resolution.
- **Stacks:** Kenny Lau, Brian Nugent, Ashvin A. Swaminathan and Yunzhou Xie, and the authors of the Stacks Project.
- **Tau Ceti:** its human stewards and contributors.
- **symplectic-geometry:** the FormalCommons contributors.
- **HodgeConjecture:** its contributors, and the Formal Conjectures workshop where it began.

## Licence

Apache 2.0, see `LICENSE`.
