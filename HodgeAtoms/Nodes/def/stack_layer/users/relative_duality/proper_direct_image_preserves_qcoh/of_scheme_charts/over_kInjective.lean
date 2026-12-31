module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZero
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

public section

open CategoryTheory CategoryTheory.Limits

universe m w v u

namespace HodgeAtoms.Stack

/-- Restriction of sheaves of modules to a slice sends K-injective complexes to K-injective
complexes, once extension by zero is known to be additive and exact. The site, morphism, ring
and module universes stay independent, and exactness is a hypothesis so it is not synthesized
from a larger statement. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.over_kInjective"]
theorem overFunctor_mapHomologicalComplex_isKInjective
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{max u v m}]
    [HasSheafify J AddCommGrpCat.{max u v m}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v m}]
    (R : Sheaf J RingCat.{w}) (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{max u v m}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v m}]
    [(SheafOfModules.overFunctor.{max u v m} R U).Additive]
    [(Stacks.SheafOfModules.extensionByZero.{m, w, v, u} R U).Additive]
    [PreservesFiniteLimits (Stacks.SheafOfModules.extensionByZero.{m, w, v, u} R U)]
    [PreservesFiniteColimits (Stacks.SheafOfModules.extensionByZero.{m, w, v, u} R U)]
    (I : CochainComplex (SheafOfModules.{max u v m} R) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((SheafOfModules.overFunctor.{max u v m} R U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
  Stacks.CochainComplex.isKInjective_mapHomologicalComplex_of_exact
    (SheafOfModules.overFunctor.{max u v m} R U)
    (Stacks.SheafOfModules.extensionByZero.{m, w, v, u} R U)
    (Stacks.SheafOfModules.extensionByZeroAdjunction.{m, w, v, u} R U) I

end HodgeAtoms.Stack
