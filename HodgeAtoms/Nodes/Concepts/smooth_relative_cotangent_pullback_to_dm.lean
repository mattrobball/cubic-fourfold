module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.cechDerivedPullbackToDm
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

attribute [local instance] cechSiteHasDerivedCategory

/-- Compute derived pullback of the smooth-atlas cotangent model for h by the
map of Čech sites for g and descent to the small étale site of X. The
comparison `comm` is required to be a smooth atlas lift; for an arbitrary
comparison `smoothRelativeCotangentOnCech` need not model `L_{B/S}`. -/
@[blueprint "smooth_relative_cotangent_pullback_to_dm"]
def smoothRelativeCotangentPullbackToDm {X B S : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (pG : RelativeDmCotangentPresentation g) (aS : SmoothAtlas S.toSchPseudofunctor)
    (k : pG.base.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ pG.base.map ≫ h)
    (_hlift : IsSmoothAtlasLift h aS pG.base k comm)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
  (cechDerivedPullbackToDm hX hB pG).obj
    (DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS aS pG.base k comm))

end HodgeAtoms.Stack
