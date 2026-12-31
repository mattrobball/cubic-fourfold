module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The projection is the underlying morphism of the product projection over the field. -/
theorem productProjPi_eq (k : Type u) [Field k] (n r : ℕ) (j : Fin r) :
    productProjPi k n r j =
      (Pi.π (fun _ : ULift.{u} (Fin r) => P_std k n) (ULift.up j)).left := by
  rfl

end HodgeAtoms.Stack
