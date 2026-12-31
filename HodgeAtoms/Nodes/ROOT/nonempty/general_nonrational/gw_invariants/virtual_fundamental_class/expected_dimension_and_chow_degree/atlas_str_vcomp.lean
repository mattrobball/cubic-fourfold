module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.delta_flat

/-! # The structure map of a smooth atlas, as a map of scheme stacks

For a smooth atlas `a : h_U ⟶ B` of a stack `B` over a scheme `S`, the composite
`h_U ⟶ B ⟶ h_S` of the atlas map with the structure map of `B` over `S` is the map of
scheme stacks induced by the structure map `U ⟶ S` of the atlas object of `B` over `U`
that the atlas map sends `id_U` to (`B.atlasStr a`).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The composite of a smooth atlas of a stack over a scheme with the structure map of the
stack is the map of scheme stacks induced by the structure map of the atlas object. -/
@[blueprint "expected_dimension_and_chow_degree.vcomp_eq_schemeStackMap_atlasStr"]
theorem vcomp_eq_schemeStackMap_atlasStr {S : Scheme.{u}} {B : StackOver S}
    (a : SmoothAtlas B.X.toSchPseudofunctor) :
    a.map.vcomp B.toBase = schemeStackMap (B.atlasStr a) := by
  have hkey : homOfStrongTrans (X := yoneda.obj a.U) (Y := yoneda.obj S)
      (a.map.vcomp B.toBase) = yoneda.map (B.atlasStr a) := by
    ext b β
    exact (homOfStrongTrans_app (X := yoneda.obj a.U) (Y := yoneda.obj S)
      (a.map.vcomp B.toBase) b β).trans
        (StacksBridge.str_atlasMap B a b.unop β)
  calc a.map.vcomp B.toBase
      = schemeStackMap (yoneda.preimage (homOfStrongTrans
          (X := yoneda.obj a.U) (Y := yoneda.obj S) (a.map.vcomp B.toBase))) :=
        delta_flat_strongTrans_eq_schemeStackMap (a.map.vcomp B.toBase)
    _ = schemeStackMap (B.atlasStr a) := by rw [hkey, Functor.preimage_map]

end HodgeAtoms.Stack
