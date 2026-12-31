# How the argument relates to the papers

*AI agents compared the formal proof with the papers. Claude, an AI agent made by Anthropic, wrote this page from their
reports under Matthew Robert Ballard's direction. The authors of the papers had no part in it.*

The formal proof follows ideas from three papers:

- **KKPY**: Katzarkov, Kontsevich, Pantev and Yu, *Birational invariants from Hodge structures and quantum multiplication* ([arXiv:2508.05105v2](https://arxiv.org/abs/2508.05105v2))
- **Guéré**: *On the irrationality of cubic fourfolds* ([arXiv:2603.04518v2](https://arxiv.org/abs/2603.04518v2))
- **Iritani**: *Quantum cohomology of blowups* ([arXiv:2307.13555v3](https://arxiv.org/abs/2307.13555v3))

The first part lists what it takes from them. The second lists the arguments that the agents did not find in any of the three, and what the formal proof leaves out. These are choices agents made during the formalization. They say nothing about whether the original arguments are correct.

Notation: for a smooth projective complex variety, D is the complex span of the rational Hodge classes and W is the sum of the H^{p,q} with p - q = 2. The polynomials f and g are the characteristic polynomials, on D and on W, of quantum multiplication by the Euler vector field, with parameters restricted to D. A cubic means a smooth cubic fourfold, and h is its hyperplane class.

## What comes from the papers

**The obstruction (KKPY, Guéré).** If a fourfold is rational, every eigenvalue that occurs on W has algebraic multiplicity at least three on D. This bound comes from KKPY's obstruction by Hodge atoms (pp. 5-6, 63, 70-71). Guéré states it without defining atoms, as Property ♣ (Definitions 30 and 33, pp. 20-21; Corollary 52, pp. 32-33), and shows that it survives when eigenvalues merge (Proposition 34, pp. 21-22). The formal proof does not use atoms either.

**The two subspaces (KKPY, Guéré).** With Hodge parameters, the operator preserves D and W (Guéré, Proposition 12, pp. 7-8; KKPY pp. 5, 49, 61-62).

**Why three (KKPY, Guéré).** Among the possible centres, only surfaces with h^{2,0} > 0 contribute to W, and they are birational to surfaces with nef canonical class. There the operator has a single eigenvalue, and D contains the unit, an ample class and the class of a point (KKPY pp. 56, 61, 71; Guéré p. 32).

**From projective space to rational fourfolds (KKPY, Guéré).** The condition is carried along a weak factorization, by blowups in centres of dimension at most two (KKPY p. 63; Guéré pp. 29-33).

**The decomposition for a blowup (Iritani).** After an extension of the coefficients and a change of parameters, the quantum connection of the blowup of X along a smooth centre Z of codimension r ≥ 2 decomposes into that of X and r - 1 copies of that of Z (Theorem 5.18, pp. 58-59). The formal proof follows Iritani's construction: shift operators, localization and quantum Riemann-Roch, and Fourier transforms on the blowup of X x P^1 along Z x 0. His eigenvalues at the starting point, zero for X and nonzero for the copies of Z (Remark 5.21, pp. 62-63), are what separates the two. KKPY use this separation too (pp. 4, 44-45).

**Hodge symmetry of the decomposition (all three).** KKPY deduce from uniqueness that the decomposition respects the Hodge group (p. 52). Guéré shows that his form of it is built from morphisms of Hodge structures (Theorem 40, pp. 25-28). The formal proof also argues by uniqueness, using Iritani's reconstruction from initial data by Birkhoff factorization (pp. 59-62).

**The cubic (KKPY, Guéré).** With the insertion variables set to zero, f = T^2(T^3 - 729q) and g = T when the rational (2,2) classes are the multiples of h^2. So the eigenvalue zero occurs on W but only twice on D. The matrix is in KKPY (p. 68), from Givental's differential equation, and in Guéré (Example 14, p. 10). Both show that the operator vanishes on primitive classes.

**Reducing the variables (all three).** The divisor equation absorbs the divisor variables, and the string equation leaves the unit variable only as a shift of the operator (KKPY pp. 29-31; Guéré pp. 5-6, 20, who keeps the divisor variables; Iritani p. 11). Curve classes are grouped by numerical equivalence, as in KKPY (p. 8).

## What the agents did not find in the papers

**Very general cubics.** KKPY (p. 69) and Guéré (p. 33) start from a cubic whose rational (2,2) classes are the multiples of h^2. The formal proof does not show that a very general cubic has this property. It shows that, outside countably many proper closed sets, every class of a surface is a multiple of h^2. The surfaces in cubic fourfolds are covered by countably many families. If the cubics in a family fill a dense set, some of them lie near the Fermat cubic and have only the multiples of h^2 as rational (2,2) classes, and intersection numbers carry the conclusion to the whole family. The other families are excluded. If the cubic is rational, then every rational (2,2) class is a combination of classes of surfaces, by weak factorization, and so is a multiple of h^2. Rationality is therefore used twice, here and for the obstruction.

**Existence.** To show that some cubic has only the multiples of h^2 as rational (2,2) classes, KKPY cite Voisin. The formal proof differentiates periods near the Fermat cubic. The method follows Voisin's *Hodge Theory and Complex Algebraic Geometry* (volume I, chapter 9, and volume II, chapters 5 and 6).

**The entries of the matrix.** The formal proof computes the two numbers it needs, 18 and 45, by counting lines that meet linear spaces.

**The form of the condition.** The formal proof states the obstruction as three divisibilities: g divides f^d, (f')^d and (f'')^d, where d is the degree of g. This needs no evaluation of the variables and no eigenvalues, and it survives every change of coefficients. For a cubic whose rational (2,2) classes are the multiples of h^2, the third one fails once the insertion variables are set to zero, because then g = T and f''(0) = -1458q. The condition is closely related to Property ♣. The formal proof does not compare the two.

**Going down a blowup.** Guéré shifts the eigenvalues of the centre away from a chosen eigenvalue of the base. The formal proof shows that the resultant of g for the base and f for each copy of the centre is nonzero, by computing it at Iritani's starting point. Guéré uses resultants for another purpose (Lemma 25, p. 18).

**Two steps in the decomposition.** Iritani compares two expansions by residues and stationary phase, and shows that the result is exact because it is a Laurent polynomial (pp. 37-39). The formal proof proves the same identity directly, by a formal calculation. Iritani reads the initial values of the change of parameters from coefficients of 1/z (p. 60), and determines its inverse from differential equations (pp. 60-62). The formal proof reads the whole inverse from the coefficient of 1/z in the unit column of the normalized negative Birkhoff factor.

**What is left out.** The general theory of Hodge atoms is not formalized. KKPY attach to every smooth projective variety a collection of atoms, built from the spectral decomposition of non-archimedean F-bundles with an action of the Hodge group, and more generally of other symmetry groups. They show how atoms behave under blowups and projective bundles, and deduce a criterion for nonrationality in every dimension at least two (Proposition 5.30, p. 63). They give other applications, such as the equality of Hodge numbers of birational Calabi-Yau manifolds (Theorem 6.16). The formal proof keeps only one numerical condition, on D and W, and uses it only to exclude rationality of cubic fourfolds. Iritani also shows that the decomposition respects the pairings, and deduces an identification of formal F-manifolds. Guéré's Theorem 63 attaches a projective K3 surface to every smooth rational cubic fourfold. The formal proof contains none of these. The formal version of Iritani's Theorem 5.18 also leaves out the leading terms of the isomorphism (property 4) and part of the starting values (property 6). Of the Jacobian matrix (property 7) it states only that it is invertible, without Iritani's formula for it.
