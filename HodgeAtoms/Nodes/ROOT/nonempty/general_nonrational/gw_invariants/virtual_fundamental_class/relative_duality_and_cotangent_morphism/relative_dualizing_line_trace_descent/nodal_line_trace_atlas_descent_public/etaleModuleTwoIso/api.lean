module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- `etaleModuleTwoIso` is the module-pullback two-morphism comparison along the induced
étale ringed-topos two-cell isomorphism. -/
theorem etaleModuleTwoIso_eq
    {X Y : StackInGroupoids.{u}} {f g : StackInGroupoids.Hom Y X}
    (a : @Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := StackInGroupoids.toSchPseudofunctor Y)
        (G := StackInGroupoids.toSchPseudofunctor X)) f g)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    etaleModuleTwoIso a hX hY =
      CategoryTheory.Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso hX hY a) := by
  rfl

end HodgeAtoms
