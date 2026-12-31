module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Monoidal.Ring

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CartesianMonoidalCategory MonoidalCategory CategoricalPullback
open scoped CommRingObj MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

attribute [local instance] CategoryTheory.uliftCategory

open RepresentedCone

/-- A section of a scheme map induces a section up to isomorphism on represented stacks. -/
@[blueprint "cone_represented_vertex_over"]
theorem representedVertexOver {U W : Scheme.{u}} (q : W ⟶ U) (vertex : U ⟶ W)
    (h : vertex ≫ q = 𝟙 U) :
    Nonempty (HodgeAtoms.schemeStackMap vertex ≫ HodgeAtoms.schemeStackMap q ≅
      𝟙 (schemeStack U).toSchPseudofunctor) := by
  refine ⟨?_⟩
  have vertexEq : yoneda.map vertex ≫ yoneda.map q = 𝟙 (yoneda.obj U) := by
    rw [← yoneda.map_comp, h]
    exact yoneda.map_id U
  exact (Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map vertex) (yoneda.map q)).symm ≪≫
    eqToIso (congrArg ofPresheafHom vertexEq) ≪≫
    Pseudofunctor.ofPresheafMapId.{u + 1} (yoneda.obj U)

end HodgeAtoms.Cones
