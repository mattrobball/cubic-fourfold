module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_linearized_vector_bundle
public import HodgeAtoms.Nodes.def.stack_layer.stack_vector_bundle_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection_base_change
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_vector_bundle

public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A coherently linearized vector bundle descends along a torsor to a vector
bundle of the same rank on the mixed quotient. -/
@[blueprint "stack_action_mixed_vector_bundle"]
theorem stackActionMixedQuotientMap_vectorBundle {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B) (r : ℕ)
    (h : IsCoherentActionLinearizedVectorBundle G f r) :
    IsStackVectorBundleProjection (stackActionMixedQuotientMap G X A B P Y D f).left r := by
  rw [stackActionMixedQuotientMap_eq]
  exact IsStackVectorBundleProjection.of_isTwoCartesian
    (stackActionMixedQuotientMapAlong_isTwoCartesian G X A _ Y D f)
    (stackActionQuotientMap_isStackVectorBundleProjection G X Y A D f r h)

end HodgeAtoms.Stack
