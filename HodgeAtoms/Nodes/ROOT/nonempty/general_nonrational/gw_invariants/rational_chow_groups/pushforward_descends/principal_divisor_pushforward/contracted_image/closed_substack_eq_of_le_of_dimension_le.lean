module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.dimension_lt_of_W_lt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.pullback_support_generalizes
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `A` and `C` be integral closed substacks of `Y` over `B`, with `C` finite dimensional.
If `A` is contained in `C` and has dimension at least that of `C`, then `A = C`. -/
@[blueprint "closed_substack_eq_of_le_of_dimension_le"]
theorem closedSubstack_eq_of_le_of_dimension_le {B : Scheme.{u}} {Y : StackOver B}
    (A C : IntegralClosedSubstack Y) (hle : A.W ≤ C.W) (hfinite : C.dimension < ⊤)
    (hdim : C.dimension ≤ A.dimension) : A = C := by
  by_cases hW : A.W = C.W
  · exact integralClosedSubstack_eq_of_W_eq hW
  · obtain ⟨U, p, hEt, hSurj, Z, hZ, hZA, hgen⟩ :=
      integralClosedSubstack_pullback_support_generalizes (lt_of_le_of_ne hle hW)
    have hdimStrict : A.dimension < C.dimension :=
      integralClosedSubstack_dimension_lt_of_W_lt U p hEt hSurj Z hZ hZA hgen hfinite
    exact absurd hdimStrict (not_lt_of_ge hdim)

end HodgeAtoms.Stack
