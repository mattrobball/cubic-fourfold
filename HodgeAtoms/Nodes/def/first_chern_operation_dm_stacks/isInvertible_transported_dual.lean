module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Invertibility of the transported dual: for a Deligne-Mumford stack `Y` and an invertible
sheaf of modules `L` on its small étale site, the dual of `L` over the commutative structure
sheaf, transported back to modules over the ring-valued structure sheaf along
`structureSheafComparison`, is invertible. -/
@[blueprint "isInvertible_transported_dual_dm_stack"]
theorem isInvertible_transportedDualEtale
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.toSchPseudofunctor) L] :
    TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj
        (SheafOfModules.dual.{u + 1}
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y).hom).obj L))) := by
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y).hom L
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
      (SheafOfModules.dual.{u + 1}
        ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L)) :=
    SheafOfModules.IsInvertible.dual.{u + 1} _
  exact isInvertible_restrictScalars_of_isIso (structureSheafComparison Y).inv _

end HodgeAtoms.Stack
