module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.pullback_support_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.pullback_support_generalizes_on_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- If one integral closed substack is strictly contained in another, an étale atlas of the
larger one has a closed support subset for the smaller one, and every point of that subset has a
generalization outside it. -/
@[blueprint "integralClosedSubstack_pullback_support_generalizes"]
theorem integralClosedSubstack_pullback_support_generalizes {B : Scheme.{u}}
    {Y : StackOver B} {A C : IntegralClosedSubstack Y} (hlt : A.W < C.W) :
    ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) C.W.toStack)
      (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p),
      ∃ (Z : Set U), IsClosed Z ∧ topologicalKrullDim (↑Z : Type u) = A.dimension ∧
        ∀ z : Z, ∃ y : U, y ∉ Z ∧ (z.1 ∈ closure ({y} : Set U)) := by
  obtain ⟨U, p, hEt, hSurj, Z, hZ, hZA, hZeq⟩ :=
    integralClosedSubstack_pullback_support_atlas hlt
  refine ⟨U, p, hEt, hSurj, Z, hZ, hZA, ?_⟩
  intro z
  let S : Set U :=
    (StackPoints.ofScheme (p.vcomp (C.W.inclusionOver Y).left)) ⁻¹' Set.range A.W.pointsMap
  have hzS : z.1 ∈ S := hZeq ▸ z.2
  obtain ⟨y, hy, hyz⟩ :=
    integralClosedSubstack_pullback_support_generalizes_on_atlas hlt U p hEt hSurj ⟨z.1, hzS⟩
  have hyZ : y ∉ Z := by
    rw [hZeq]
    exact hy
  exact ⟨y, hyZ, hyz⟩

end HodgeAtoms.Stack
