module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- The component of `etaleModuleCompIso` is the composite of the two pullback comparisons. -/
theorem etaleModuleCompIso_hom_app
    {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etaleModuleCompIso f g hX hY hZ).hom.app M =
      (CategoryTheory.Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposCompositionIso f g hX hY hZ)).hom.app M ≫
      (CategoryTheory.Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism f hX hY)
        (inducedEtaleRingedToposMorphism g hY hZ)).hom.app M := by
  rfl

/-- `etaleModuleCompIso` is the composite of the ringed-topos two-cell pullback
comparison along the composition isomorphism and the module-pullback composition
comparison. -/
theorem etaleModuleCompIso_eq
    {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    etaleModuleCompIso f g hX hY hZ =
      CategoryTheory.Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposCompositionIso f g hX hY hZ) ≪≫
      CategoryTheory.Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism f hX hY)
        (inducedEtaleRingedToposMorphism g hY hZ) := by
  rfl

end HodgeAtoms
