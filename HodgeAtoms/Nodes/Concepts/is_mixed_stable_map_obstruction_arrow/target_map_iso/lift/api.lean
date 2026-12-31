module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import all HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso

public section

open CategoryTheory Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The equivalence of 2-fibre products given by an isomorphism `ep : p₁ ≅ p₂` of the left maps is
the lift of the two projections with the cell of `p₁` precomposed with the inverse of `ep`. -/
theorem twoFibreProductStackEquivOfIsoLeft_def {M B C : StackInGroupoids.{u}}
    {p₁ p₂ : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {q : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor} (ep : p₁ ≅ p₂) :
    twoFibreProductStackEquivOfIsoLeft (M := M) (B := B) (C := C) (q := q) ep =
      TauCeti.Stack.twoFiberProduct.lift p₂ q (TauCeti.Stack.twoFiberProduct.fst p₁ q)
        (TauCeti.Stack.twoFiberProduct.snd p₁ q)
        (whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst p₁ q) ep.symm ≪≫
          TauCeti.Stack.twoFiberProduct.iso p₁ q) := by
  rfl

end HodgeAtoms.Stack
