module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The scheme-stack map of an identity, compared to the identity of the scheme stack. -/
def coneSchemeMapId (T : Scheme.{0}) :
    (show (schemeStack T).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor
      from HodgeAtoms.schemeStackMap (𝟙 T)) ≅ 𝟙 (schemeStack T).toSchPseudofunctor :=
  eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom)
    (yoneda.map_id T)) ≪≫
  CategoryTheory.Pseudofunctor.ofPresheafMapId (yoneda.obj T)

end HodgeAtoms.Stack
