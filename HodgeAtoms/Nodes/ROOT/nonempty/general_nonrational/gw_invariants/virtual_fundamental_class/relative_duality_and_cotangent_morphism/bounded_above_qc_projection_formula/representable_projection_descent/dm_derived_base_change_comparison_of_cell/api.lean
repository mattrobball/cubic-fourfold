module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The derived base change comparison for a specified square cell is the mate of
the pullback comparison formed from the two composition comparisons and the
inverse of the derived two-morphism comparison of the cell. -/
theorem dmDerivedBaseChangeComparisonOfCell_eq
    {X S Y T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom T S) (k : StackInGroupoids.Hom Y X)
    (p : StackInGroupoids.Hom Y T)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (k.vcomp f) (p.vcomp g))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (gComp : dmStackDerivedPullback (p.vcomp g) hS hY ≅
      dmStackDerivedPullback g hS hT ⋙ dmStackDerivedPullback p hT hY)
    (fComp : dmStackDerivedPullback (k.vcomp f) hS hY ≅
      dmStackDerivedPullback f hS hX ⋙ dmStackDerivedPullback k hX hY) :
    dmDerivedBaseChangeComparisonOfCell f g k p cell hX hS hY hT gComp fComp =
      mateEquiv (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism p hT hY)).derivedAdj
        (gComp.symm ≪≫ (dmEtaleDerivedTwoMorphism hS hY cell).symm ≪≫ fComp).hom := by
  rfl

end HodgeAtoms.Stack
