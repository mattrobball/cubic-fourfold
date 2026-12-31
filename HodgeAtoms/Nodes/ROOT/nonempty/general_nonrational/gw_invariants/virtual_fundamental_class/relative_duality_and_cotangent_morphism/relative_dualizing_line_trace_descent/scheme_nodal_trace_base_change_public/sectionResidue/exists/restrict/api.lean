module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

/-- The canonical frame of the pullback of the structure sheaf to an affine scheme, written out. -/
theorem structureSheafFrame_eq {C : Scheme.{u}} {B : Type u} [CommRing B]
    (k : Spec (CommRingCat.of B) ⟶ C) :
    structureSheafFrame k =
      Scheme.Modules.pullbackObjUnitIso k ≪≫ tildeSelf.symm ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm := by
  rfl

end HodgeAtoms
