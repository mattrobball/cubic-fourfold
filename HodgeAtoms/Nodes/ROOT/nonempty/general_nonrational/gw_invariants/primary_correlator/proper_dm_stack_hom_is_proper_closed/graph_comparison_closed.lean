module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.graph_comparison_closed_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.graph_comparison_closed_closed


@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `properDMStack_hom_isProper_closed`: for a morphism `p : X ⟶ Y` over `B` with `Y`
separated over `B` and `t : h_T ⟶ Y`, there is a comparison morphism
`X ×_Y h_T ⟶ X ×_{h_B} h_T` (the second built from `t` followed by `Y ⟶ h_B`) compatible with
both projections, and its map on point spaces is closed (it is a base change of the proper
diagonal of `Y` over `B`). -/
@[blueprint "proper_dm_stack_hom_closed_graph_comparison"]
theorem properDMStack_hom_graphComparison_closed {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (T : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack T) Y.X) :
    ∃ L : StackInGroupoids.Hom (twoFibreProductStack p.left t)
        (twoFibreProductStack X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase)),
      Nonempty (((show (twoFibreProductStack p.left t).toSchPseudofunctor ⟶
            (twoFibreProductStack X.toBase
              (Pseudofunctor.StrongTrans.vcomp t Y.toBase)).toSchPseudofunctor from L) ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase)) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left t) ∧
      Nonempty (((show (twoFibreProductStack p.left t).toSchPseudofunctor ⟶
            (twoFibreProductStack X.toBase
              (Pseudofunctor.StrongTrans.vcomp t Y.toBase)).toSchPseudofunctor from L) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase)) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t) ∧
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _) (stackPointsMap L) := by
  obtain ⟨L, hfst, hsnd⟩ := properDMStack_hom_graphComparison_exists p t
  refine ⟨L, hfst, hsnd, ?_⟩
  exact properDMStack_hom_graphComparison_closed_of_compat hY.2.1 p T t L hfst hsnd

end HodgeAtoms.Stack
