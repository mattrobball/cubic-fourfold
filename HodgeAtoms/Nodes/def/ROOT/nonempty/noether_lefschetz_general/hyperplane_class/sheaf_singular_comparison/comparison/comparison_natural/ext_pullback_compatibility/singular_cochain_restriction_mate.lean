module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.Functors
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainRestriction
@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
namespace HodgeAtoms.SheafSingular

universe u

/-- For a commutative ring `R` in universe `u` and a continuous map `g : Y' ⟶ Z'` of
topological spaces in universe `u` whose inverse-image functor on sheaves of abelian groups
in universe `u` is additive, the counit mate of HodgeConjecture's singular-cochain
restriction map with coefficients in `R`: applying the inverse-image functor on sheaves of
abelian groups along `g` degreewise and composing with the counit of the
pullback-pushforward adjunction gives a morphism of `ℕ`-indexed complexes of sheaves of
abelian groups in universe `u` from the inverse image of the singular-cochain sheaf
complex of `Z'` to the singular-cochain sheaf complex of `Y'`. -/
@[blueprint "singular_cochain_restriction_mate"]
noncomputable def singularCochainRestrictionMate (R : Type u) [CommRing R]
    {Y' Z' : TopCat.{u}} (g : Y' ⟶ Z')
    [(TopCat.Sheaf.pullback AddCommGrpCat.{u} g).Additive] :
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} g).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (singularCochainSheafComplex R Z') ⟶
      singularCochainSheafComplex R Y' :=
  ((TopCat.Sheaf.pullback AddCommGrpCat.{u} g).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (singularRestrictionSheafComplex R g) ≫
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).counit.mapHomologicalComplex
      (ComplexShape.up ℕ)).app (singularCochainSheafComplex R Y')

end HodgeAtoms.SheafSingular
