module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {C M : StackOver S}
variable {π : StackInGroupoids.Hom C.X M.X}
variable {actC : DmStackGroupAction (G := G) C.X C.toBase}
variable {actM : DmStackGroupAction (G := G) M.X M.toBase}
variable (m : EquivariantDmStackMorphism C.X M.X C.toBase M.toBase π actC actM)

set_option quotPrecheck false in
local notation "Sq(" Y ";" k "," p ";" f "," a ")" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- The projection and action squares with their prescribed equivariance cells,
on the same product curve and over the same product base. -/
@[blueprint "dm_action_cartesian_squares"]
structure DmActionCartesianSquares where
  projection : Sq((groupSchemeActionProduct G C).X.toSchPseudofunctor;
    groupSchemeActionProjectionPseudofunctor G C, m.onProduct;
    π, groupSchemeActionProjectionPseudofunctor G M)
  action : Sq((groupSchemeActionProduct G C).X.toSchPseudofunctor;
    actC.smul, m.onProduct; π, actM.smul)
  projection_cell : cartesianSquareCell projection = @eqToIso _
    (Pseudofunctor.StrongTrans.homCategory (F := (groupSchemeActionProduct G C).X.toSchPseudofunctor)
      (G := M.X.toSchPseudofunctor)) _ _ m.onProduct_snd.symm
  action_cell : cartesianSquareCell action = @eqToIso _
    (Pseudofunctor.StrongTrans.homCategory (F := (groupSchemeActionProduct G C).X.toSchPseudofunctor)
      (G := M.X.toSchPseudofunctor)) _ _ m.smul_hom

end HodgeAtoms
