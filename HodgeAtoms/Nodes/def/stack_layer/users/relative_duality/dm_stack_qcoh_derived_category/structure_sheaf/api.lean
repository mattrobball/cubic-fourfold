module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf

/-!
# API for `structurePresheaf`

Restriction in the structure presheaf of the chart site is pullback of global functions.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The restriction map of the structure presheaf along a chart morphism is pullback of global
functions along its underlying morphism of algebraic spaces. -/
@[blueprint "HodgeAtoms.Stack.structurePresheaf_map_hom"]
theorem structurePresheaf_map_hom (X : SchPseudofunctor.{u})
    (P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop) {U V : (AlgebraicSpaceEtaleObject X P)ᵒᵖ}
    (f : U ⟶ V) :
    ((structurePresheaf X P).map f).hom = globalFunctionsMap (EtaleSiteHom.φ f.unop).hom :=
  rfl

end HodgeAtoms.Stack
