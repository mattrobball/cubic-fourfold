module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.reduced_image_le_factor_closed
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `W` be an integral closed substack of `X`, `φ : X ⟶ Y` over `B`, and `V'`, `V` integral
closed substacks of `Y` with morphisms `r' : W ⟶ V'`, `r : W ⟶ V` over `B`, each with dense
image on point spaces in its target and each with composite with the inclusion into `Y`
isomorphic to the inclusion of `W` followed by `φ`. Then `V' ≤ V` as closed substacks: the
reduced image through a dense factorization is contained in every closed target through which
the morphism factors with the same composite. -/
@[blueprint "reduced_image_le_factor_target"]
theorem reducedImage_le_of_factorTarget {B : Scheme.{u}} {X Y : StackOver B}
    (W : IntegralClosedSubstack X) (φ : StackOver.Hom X Y)
    (V' : IntegralClosedSubstack Y)
    (r' : StackOver.Hom (W.W.toStackOver X) (V'.W.toStackOver Y))
    (hcomm' : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V'.W.toStack.toSchPseudofunctor from
          r'.left) ≫
          (show V'.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V'.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from φ.left)))
    (hdense' : @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (V : IntegralClosedSubstack Y)
    (r : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          r.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from φ.left))) :
    V'.W ≤ V.W :=
  reducedImage_le_of_factorClosed W φ V' r' hcomm' hdense' V.W r hcomm

end HodgeAtoms.Stack
