module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A morphism between scheme stacks is the scheme-stack map of the morphism of schemes
obtained by evaluating its underlying presheaf morphism at the identity. -/
theorem schemeStackMap_preimage_homOfStrongTrans {W S : Scheme.{u}}
    (k : StackInGroupoids.Hom (schemeStack W) (schemeStack S)) :
    schemeStackMap (yoneda.preimage
      (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj S) k)) = k := by
  rw [schemeStackMap_def]
  change Pseudofunctor.ofPresheafMap
    (yoneda.map (yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj S) k))) = k
  rw [yoneda.map_preimage]
  exact rcspbOfPresheafMapHomOfStrongTrans (A := AlgSpace.ofScheme.obj W)
    (B := AlgSpace.ofScheme.obj S) k

end HodgeAtoms.Stack
