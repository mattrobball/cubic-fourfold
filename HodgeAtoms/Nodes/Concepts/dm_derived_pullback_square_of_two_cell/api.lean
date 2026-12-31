module

public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import all HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell

/-!
# The derived pullback square of a 2-cell, written as its three factors
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The derived pullback square of a 2-cell at an object: the inverse of the composition
comparison, the comparison of the 2-cell, and the other composition comparison. -/
theorem dmDerivedPullbackSquareOfTwoCell_hom_app {W U V X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom U X) (a : StackInGroupoids.Hom W U)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (a.vcomp q) (b.vcomp p))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    (K : DerivedCategory (DifferentialStackModules X)) :
    (dmDerivedPullbackSquareOfTwoCell q a p b c hX hU hV hW).hom.app K =
      (dmDerivedPullbackCompIso q a hX hU hW).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hX hW c).hom.app K ≫
          (dmDerivedPullbackCompIso p b hX hV hW).hom.app K := by
  rfl

end HodgeAtoms
