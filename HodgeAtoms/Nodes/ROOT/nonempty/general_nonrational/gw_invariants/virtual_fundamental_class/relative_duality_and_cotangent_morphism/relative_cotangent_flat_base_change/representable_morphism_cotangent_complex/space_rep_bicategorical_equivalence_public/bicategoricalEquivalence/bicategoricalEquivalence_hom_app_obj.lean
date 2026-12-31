module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The forward equivalence at a test scheme is the fibre equivalence of the
representation. -/
theorem SpaceRep.bicategoricalEquivalence_hom_app_obj {F G : SchPseudofunctor.{u}}
    {f : F ⟶ G} {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor ⟶ G}
    (R' : SpaceRep f t) (b : Scheme.{u}ᵒᵖ)
    (x : ULift.{u + 1} (Discrete (R'.space.obj b))) :
    (R'.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj x = (R'.equiv b).obj x := by
  rfl

end HodgeAtoms.Stack
