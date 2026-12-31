module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map from an algebraic-space representation of a 2-fibre product to its first factor
has the representability property of the map from the second factor. -/
@[blueprint "space_rep_first_projection_representable"]
theorem SpaceRep.firstProjection_isRepresentableWith {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G} {U : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f a) (hF : IsGroupoidValued F) {P : BaseHomProperty.{u}}
    (ha : IsRepresentableWith P a) :
    IsRepresentableWith P
      (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a)) := by
  have h_product := twoFibreProductFst_isRepresentableWith_of_groupoidValued (f := f) hF ha
  exact IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence h_product

end HodgeAtoms.Stack
