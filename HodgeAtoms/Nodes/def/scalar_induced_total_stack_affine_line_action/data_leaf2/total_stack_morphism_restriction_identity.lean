module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_identity_fiber_coherence
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_identity_naturality_transport

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  (α : P ⟶ Q)

local notation "induced(" T ")" =>
  Pseudofunctor.CoGrothendieck.map
    (Pseudofunctor.whiskerLeft (Functor.toPseudofunctor (Functor.op (ι X T))) α)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_morphism_restriction_identity"]
theorem totalStackMorphism_restriction_id_app
    {T : C} (e : (totalStack P).obj ⟨op T⟩) :
    (totalStackMorphismRestrictionApp α (𝟙 T) e).hom ≫
        totalStackMapIdHom Q T (induced(T).obj e) =
        induced(T).map (totalStackMapIdHom P T e) := by
  have hbase :
      ((totalStackMorphismRestrictionApp α (𝟙 T) e).hom ≫
        totalStackMapIdHom Q T (induced(T).obj e)).base =
          (induced(T).map (totalStackMapIdHom P T e)).base := by
    change 𝟙 _ ≫ (Cat.Hom.toNatIso (X.mapId ⟨op T⟩)).hom.app e.base = _
    simp [totalStackMapIdHom]
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase
    (totalStackMorphism_restriction_id_fiber_coherence α e hbase
      (totalStackMorphism_restriction_id_naturality_transport α e))

end HodgeAtoms.Stack
