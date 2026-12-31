module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Change cotangent presentation by the descended map of the identity square,
after the natural identification with its identity pullback. -/
@[blueprint "dm_cotangent_identity_square_iso"]
noncomputable def dmCotangentIdentitySquareIso {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (A B : RelativeDmCotangentPresentation f)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    A.cotangentObject hX hS ≅ B.cotangentObject hX hS := by
  let g := 𝟙 X.toSchPseudofunctor
  let h := 𝟙 S.toSchPseudofunctor
  let cell : g ≫ f ≅ f ≫ h :=
    (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
      (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm
  let c := (RelativeDmCotangentDescent hX hX hS hS f f g h cell A B).val
  letI : IsIso c := relativeDmCotangentIdentityDescent_isIso hX hS f A B
  exact ((dmDerivedPullbackIdentityIso X hX).app (A.cotangentObject hX hS)).symm ≪≫ asIso c

end HodgeAtoms.Stack
