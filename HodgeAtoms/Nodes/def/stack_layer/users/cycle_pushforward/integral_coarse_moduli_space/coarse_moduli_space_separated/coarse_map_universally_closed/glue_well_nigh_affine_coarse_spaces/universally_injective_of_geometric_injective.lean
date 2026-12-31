module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_relation_of_slice_cover.K_point_inj_of_geom_inj

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of schemes injective on geometric points is universally injective:
injectivity on geometric points gives injectivity on points over every field
(`K_point_inj_of_geom_inj`, Stacks Tag 01S4), and that is one of the equivalent
characterisations of universal injectivity (`tfae_universallyInjective`). -/
@[blueprint "universally_injective_of_geometric_injective"]
theorem universallyInjective_of_geometricInjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x₁ x₂ : Spec (.of K) ⟶ X),
      x₁ ≫ f = x₂ ≫ f → x₁ = x₂) :
    UniversallyInjective f := by
  have hfield := K_point_inj_of_geom_inj f h
  exact ((tfae_universallyInjective f).out 1 2).mpr hfield

end HodgeAtoms.Stack
