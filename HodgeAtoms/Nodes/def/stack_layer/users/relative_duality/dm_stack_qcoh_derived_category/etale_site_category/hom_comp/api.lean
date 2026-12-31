module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# Underlying map of a composite in the étale site

Kept apart from `etale_site_category/api.lean` so that its many importers do not rebuild.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The underlying morphism of algebraic spaces of a composite of charts is the composite of the
underlying morphisms. -/
theorem EtaleSiteHom.comp_φ {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {U V W : AlgebraicSpaceEtaleObject X P} (f : U ⟶ V) (g : V ⟶ W) :
    EtaleSiteHom.φ (f ≫ g) = EtaleSiteHom.φ f ≫ EtaleSiteHom.φ g := by
  rfl

end HodgeAtoms.Stack
