module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The invertible modification of the representing chart of a 2-fibre product: from the
composite of the projection of the representing space to `T` followed by `t` to the composite
of the first-projection chart morphism with `f`. This is the public form of the modification
used for the section pair of the representing chart. -/
noncomputable def spaceRepChartEta_public {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (_ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t) :
    @Iso ((ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})).toSchPseudofunctor ⟶
        S.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})).toSchPseudofunctor)
        (G := S.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom R.toBase) t)
      (Pseudofunctor.StrongTrans.vcomp
        (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst f t)) f) :=
  (Bicategory.associator R.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.fst f t) f ≪≫
      Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.iso f t) ≪≫
      (Bicategory.associator R.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.snd f t) t).symm ≪≫
      Bicategory.whiskerRightIso R.bicategoricalEquivalenceToBase t).symm

end HodgeAtoms.Stack