module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Double
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v r w

/-- A global presentation of a derived object by finite locally free terms
in degrees `-1` and `0`. -/
@[blueprint "ringed_site_global_two_term_presentation"]
structure RingedSiteGlobalTwoTermPresentation {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{r})
    [HasSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}]
    [∀ U, HasWeakSheafify (J.over U) AddCommGrpCat.{r}]
    [∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{r}]
    [HasDerivedCategory.{w} (SheafOfModules.{r} R)]
    (E : DerivedCategory (SheafOfModules.{r} R)) where
  neg : SheafOfModules.{r} R
  zero : SheafOfModules.{r} R
  differential : neg ⟶ zero
  neg_locallyFree : SheafOfModules.isFiniteLocallyFree R neg
  zero_locallyFree : SheafOfModules.isFiniteLocallyFree R zero
  iso : DerivedCategory.Q.obj
    (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      differential (by decide)) ≅ E

/-- A global two-term presentation on the small étale site of a DM stack. -/
@[blueprint "dm_global_two_term_presentation"]
abbrev GlobalTwoTermPresentation (X : StackInGroupoids.{u}) (hX : HodgeAtoms.IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] (E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :=
  RingedSiteGlobalTwoTermPresentation (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) E

end HodgeAtoms.Stack
