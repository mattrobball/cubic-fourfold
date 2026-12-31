module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The naturality component of the forward strong transformation of the bicategorical
equivalence of a space representation is the restriction isomorphism of the representation. -/
theorem SpaceRep.bicategoricalEquivalence_hom_naturality_hom_app {F G : SchPseudofunctor.{u}}
    {f : F ⟶ G} {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor ⟶ G}
    (R' : SpaceRep f t) {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (x : ULift.{u + 1} (Discrete (R'.space.obj b))) :
    ((R'.bicategoricalEquivalence.hom.naturality u.toLoc).hom.toNatTrans.app x) =
      (R'.naturality u).hom.app x := by
  rfl

end HodgeAtoms.Stack
