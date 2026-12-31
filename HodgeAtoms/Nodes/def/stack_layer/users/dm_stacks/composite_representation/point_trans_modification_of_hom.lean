module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

/-! # A modification between point transformations from a morphism of the fibre objects -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism `k : β₂ ⟶ β₁` in the fibre `G(Z)` induces a modification from the point
transformation of `β₂` to the point transformation of `β₁`. -/
@[blueprint "point_trans_modification_of_hom"]
theorem exists_pointTrans_modification (G : SchPseudofunctor.{u}) (Z : Scheme.{u})
    {β₁ β₂ : G.obj ⟨op Z⟩} (k : β₂ ⟶ β₁) :
    Nonempty (Pseudofunctor.StrongTrans.Modification (pointTrans G Z β₂)
      (pointTrans G Z β₁)) :=
  ⟨(Pseudofunctor.yonedaPullbackMap G Z k).as⟩

end HodgeAtoms.Stack
