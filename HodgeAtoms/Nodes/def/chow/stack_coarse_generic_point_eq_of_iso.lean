module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Isomorphic fibre objects give the same point. -/
@[blueprint "stack_coarse_generic_point_eq_of_iso"]
theorem coarseGenericPoint_eq_of_iso {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (y₁ y₂ : X.toSchPseudofunctor.obj (.mk (op T)))
    (hIso : y₁ ≅ y₂) (t : T) :
    StackPoints.ofObj y₁ t = StackPoints.ofObj y₂ t := by
  apply Quot.sound
  exact ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, 𝟙 _, ⟨(X.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ((X.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.mapIso hIso)⟩⟩

end HodgeAtoms.Stack
