module

public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.coordinateIsogeny
import all HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.coordinateIsogeny
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

namespace EquivariantFixedComponentData

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

/-- The coordinate isogeny is the map of stacks underlying the isogeny, written with the
coordinate identification of the split torus. -/
theorem coordinateIsogeny_eq_schemeStackMap :
    D.coordinateIsogeny =
      schemeStackMap
        ((splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom ≫ D.isogeny).hom.hom.left :=
  (rfl)

end EquivariantFixedComponentData

end HodgeAtoms
