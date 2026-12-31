module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The forward strong transformation of the bicategorical equivalence attached to a space
representation is a fiberwise equivalence of stacks. -/
theorem SpaceRep.bicategoricalEquivalence_hom_isFiberwiseEquiv
    {F G : SchPseudofunctor.{u}} {f : F ⟶ G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G}
    (R : SpaceRep f t) :
    ∀ S : Scheme.{u},
      (R.bicategoricalEquivalence.hom.app ⟨op S⟩).toFunctor.IsEquivalence := by
  intro S
  change (R.equiv (op S)).IsEquivalence
  exact R.isEquivalence (op S)

end HodgeAtoms.Stack
