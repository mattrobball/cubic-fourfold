module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

/-!
# Integral coefficients mapped to rational singular cohomology

The coefficient homomorphism `H^k(T;ℤ) → H^k(T;ℚ)` on Tau Ceti singular cohomology
(`TopCat.singularCohomology`, chains and values in `ℤ`, respectively in `ℚ`) is induced by one map
of cochain complexes, the change of coefficients along `ℤ → ℚ` (`singularCoefficientChange`, which
applies `ℤ → ℚ` to the value of a cochain on every singular simplex), read through the comparison
`singularCochainULiftIso` of `ULift`-coefficients with plain coefficients in universe `0`; then the
cohomology of the rational cochains, computed as abelian groups, is identified with the rational
cohomology viewed as an abelian group (restriction of scalars preserves homology).

`ModuleCat ℤ` carries its `ℤ`-linear structure as a category of modules (`ModuleCat.Algebra.instLinear`),
the one `singularCoefficientChange` and the cup product use at `k = ℤ`.
-/

@[expose] public section

open CategoryTheory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The coefficient homomorphism `H^k(T;ℤ) → H^k(T;ℚ)` on Tau Ceti singular cohomology, induced by
`ℤ → ℚ` on cochain values (the change of coefficients `singularCoefficientChange`); its target is
the rational cohomology viewed as an abelian group. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map"]
noncomputable def integralCoefficientMap (T : TopCat.{0}) (k : ℕ) :
    T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k ⟶
      (ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
        (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
  HomologicalComplex.homologyMap
    ((singularCochainULiftIso ℤ T).1.inv ≫
      (singularCoefficientChange.{0} (Int.castRingHom ℚ) T).1.1 ≫
        ((ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map (singularCochainULiftIso ℚ T).1.hom) k ≫
    (((T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).sc k).mapHomologyIso
      (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ))).hom

end HodgeAtoms
