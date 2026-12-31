module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The right mate of the derived pullback comparison for a specified invertible square cell. -/
@[blueprint "dm_derived_base_change_comparison_of_cell"]
def dmDerivedBaseChangeComparisonOfCell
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
      dmStackDerivedPullback f hS hX ⋙ dmStackDerivedPullback k hX hY) :=
  let fE := inducedEtaleRingedToposMorphism f hS hX
  let pE := inducedEtaleRingedToposMorphism p hT hY
  let pullbackComparison :=
    gComp.symm ≪≫ (dmEtaleDerivedTwoMorphism hS hY cell).symm ≪≫ fComp
  mateEquiv (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ pE).derivedAdj pullbackComparison.hom

end HodgeAtoms.Stack
