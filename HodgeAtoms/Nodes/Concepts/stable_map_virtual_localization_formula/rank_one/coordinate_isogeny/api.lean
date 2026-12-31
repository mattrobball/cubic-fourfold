module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.coordinateIsogeny
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.coordinateIsogeny
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

/-!
# The coordinate isogeny of torus obstruction data
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

/-- The coordinate isogeny is the stack map of the coordinate change followed by the isogeny. -/
theorem TorusObstructionFixedData.coordinateIsogeny_eq {k : Type u} [Field k]
    (D : TorusObstructionFixedData k) :
    D.coordinateIsogeny =
      schemeStackMap ((splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom ≫ D.isogeny).hom.hom.left :=
  (rfl)

end HodgeAtoms
