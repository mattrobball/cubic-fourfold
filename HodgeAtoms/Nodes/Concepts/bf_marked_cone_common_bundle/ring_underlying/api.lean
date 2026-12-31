module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.comm_ring_sheaf_universe_lift
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import TauCeti.Algebra.Category.Ring.ULift

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The underlying ring functor is lifted global sections on the base. -/
theorem markedRingUnderlying {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T))) :
    site.structureSheafAsSmall.{0,1,1}.obj =
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S).op ⋙
        Scheme.Γ ⋙ CommRingCat.uliftFunctor.{1} := by
  exact congrArg (fun P => (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).op ⋙
    P ⋙ CommRingCat.uliftFunctor.{1}) site.carrierSheaf_eq

end HodgeAtoms.Stack
