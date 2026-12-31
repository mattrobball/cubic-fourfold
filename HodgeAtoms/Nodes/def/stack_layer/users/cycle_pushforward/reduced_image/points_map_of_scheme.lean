module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The point map of a closed substack `V` sends the point of `t : h_U ⟶ V` at `s` to the point
of the composite of `t` with the inclusion at `s`. -/
@[blueprint "substack_points_map_of_scheme"]
theorem ClosedSubstack.pointsMap_ofScheme {B : Scheme.{u}} (X : StackOver B)
    (V : ClosedSubstack X.X) (U : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack U) V.toStack) (s : U) :
    ClosedSubstack.pointsMap V (StackPoints.ofScheme t s) =
      StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver X V).left) s := by
  refine Quot.sound ⟨Spec (U.residueField s),
    ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso
      (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (U.residueField s)))))).app _ ≪≫
    (Cat.Hom.toNatIso
      ((ClosedSubstack.inclusionOver X V).left.naturality
        (U.fromSpecResidueField s).op.toLoc)).app _ ≪≫
    (Cat.Hom.toNatIso
      (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (U.residueField s)))))).symm.app _

end HodgeAtoms.Stack
