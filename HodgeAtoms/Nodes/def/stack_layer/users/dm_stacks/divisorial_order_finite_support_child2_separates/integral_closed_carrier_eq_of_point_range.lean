module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Integral closed substacks of an ambient stack with identical point images
have the same closed substack carrier. -/
@[blueprint "integral_closed_carrier_eq_of_point_range"]
theorem integralClosedCarrier_eq_of_pointRange {B : Scheme.{u}} {S : StackOver B}
    (D D' : IntegralClosedSubstack S)
    (h : Set.range D.W.pointsMap = Set.range D'.W.pointsMap) : D.W = D'.W := by
  have carrier_le {A A' : IntegralClosedSubstack S}
      (hA : Set.range A.W.pointsMap ⊆ Set.range A'.W.pointsMap) : A.W ≤ A'.W := by
    apply ClosedSubstack.le_iff.mpr
    intro T x hx
    let i := (ClosedSubstack.inclusionOver S A.W).left
    refine HodgeAtoms.Stack.IntegralClosedSubstack.map_mem_of_fieldPoints A i A'.W ?_ T ⟨x, hx⟩
    intro a
    let a₀ : StackFieldPoint S.X.toSchPseudofunctor :=
      ⟨a.S, a.isSpecOfField, (i.app ⟨op a.S⟩).toFunctor.obj a.x⟩
    have ha : A.W.pointsMap (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        Set.range A'.W.pointsMap := hA (Set.mem_range_self _)
    obtain ⟨b, hb⟩ := ha
    change A'.W.pointsMap b = (Quot.mk _ ⟨a₀.S, a₀.isSpecOfField, a₀.x⟩ :
      StackPoints S.X) at hb
    revert hb
    induction b using Quot.ind with
    | mk b =>
      intro hb
      let b₀ : StackFieldPoint S.X.toSchPseudofunctor :=
        ⟨b.S, b.isSpecOfField, b.x.obj⟩
      exact A'.W.mem_of_points_eq a₀ b₀ hb.symm b.x.property
  exact le_antisymm (carrier_le h.le) (carrier_le h.ge)

end HodgeAtoms.Stack.IntegralSubstack
