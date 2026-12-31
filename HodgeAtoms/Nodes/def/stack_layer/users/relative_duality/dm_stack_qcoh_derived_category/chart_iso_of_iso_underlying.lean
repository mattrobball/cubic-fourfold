module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of algebraic-space charts of an arbitrary pseudofunctor `X`, with any fixed
property `P` of scheme morphisms, whose underlying map of algebraic spaces is an isomorphism
is an isomorphism in the chart category. -/
@[blueprint "chart_iso_of_iso_underlying"]
theorem chart_iso_of_iso_underlying
    {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {U V : AlgebraicSpaceEtaleObject X P}
    (e : U ⟶ V) (heφ : IsIso e.φ) : IsIso e := by
  have : IsIso e.φ := heφ
  exact etaleSiteHom_isIso_of_underlying_isIso e

end HodgeAtoms.Stack
