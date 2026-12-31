module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The pullback square uses exactly the specified 2-cell, also for
non-Cartesian squares of stack morphisms. -/
@[blueprint "dm_derived_pullback_square_of_two_cell"]
def dmDerivedPullbackSquareOfTwoCell {W U V X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom U X) (a : StackInGroupoids.Hom W U)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (a.vcomp q) (b.vcomp p))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W) :
    dmStackDerivedPullback q hX hU ⋙ dmStackDerivedPullback a hU hW ≅
      dmStackDerivedPullback p hX hV ⋙ dmStackDerivedPullback b hV hW :=
  (dmDerivedPullbackCompIso q a hX hU hW).symm ≪≫ dmEtaleDerivedTwoMorphism hX hW c ≪≫
    dmDerivedPullbackCompIso p b hX hV hW

end HodgeAtoms
