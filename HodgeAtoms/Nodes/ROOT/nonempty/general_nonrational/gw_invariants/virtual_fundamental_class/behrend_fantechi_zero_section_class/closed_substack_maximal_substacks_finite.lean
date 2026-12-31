module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_maximal_substacks_finite.points_noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_maximal_substacks_finite.maximal_points_component
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.integral_closed_carrier_eq_of_point_range
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder


@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed substack of a Deligne-Mumford stack of finite type over a Noetherian base
has only finitely many maximal integral closed substacks of each dimension. -/
@[blueprint "dm_closed_substack_maximal_substacks_finite"]
theorem closedSubstack_maximalSubstacks_finite
    {B : Scheme.{u}} [IsNoetherian B] {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : ClosedSubstack X.X) (d : ℤ) :
    {Z : IntegralClosedSubstack X | 0 ≤ d ∧
      Z.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧
      Z.W ≤ W ∧ ∀ Y : IntegralClosedSubstack X, Y.W ≤ W → Z.W ≤ Y.W → Y.W ≤ Z.W}.Finite := by
  classical
  by_cases hd : 0 ≤ d
  · let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    letI : TopologicalSpace.NoetherianSpace (dmFiniteTypeProperStacks.points X.X) :=
      closedSubstack_points_noetherian hX.2.2
    let s := Set.range W.pointsMap
    letI : TopologicalSpace.NoetherianSpace s := TopologicalSpace.NoetherianSpace.set s
    have hFiniteComponents : (irreducibleComponents s).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    let I : Set (IntegralClosedSubstack X) :=
      {Z | 0 ≤ d ∧ Z.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧
        Z.W ≤ W ∧ ∀ Y : IntegralClosedSubstack X, Y.W ≤ W → Z.W ≤ Y.W → Y.W ≤ Z.W}
    have hcomponent : ∀ Z ∈ I,
        ∃ C ∈ irreducibleComponents s,
          Set.range Z.W.pointsMap = Subtype.val '' C := by
      intro Z hZ
      obtain ⟨C, hC, hEq⟩ :=
        maximalIntegralSubstack_points_component hX W Z hZ.2.2.1 hZ.2.2.2
      exact ⟨C, hC, hEq⟩
    let f : IntegralClosedSubstack X → Set s := fun Z =>
      if hZ : Z ∈ I then Classical.choose (hcomponent Z hZ) else ∅
    have hf_maps : Set.MapsTo f I (irreducibleComponents s) := by
      intro Z hZ
      simp only [f, dif_pos hZ]
      exact (Classical.choose_spec (hcomponent Z hZ)).1
    have hf_inj : Set.InjOn f I := by
      intro Z hZ Z' hZ' hZZ'
      have hZrange := (Classical.choose_spec (hcomponent Z hZ)).2
      have hZ'range := (Classical.choose_spec (hcomponent Z' hZ')).2
      have hCeq : Classical.choose (hcomponent Z hZ) =
          Classical.choose (hcomponent Z' hZ') := by
        simpa [f, hZ, hZ'] using hZZ'
      have hRange : Set.range Z.W.pointsMap = Set.range Z'.W.pointsMap := by
        rw [hZrange, hZ'range, hCeq]
      have hW : Z.W = Z'.W := integralClosedCarrier_eq_of_pointRange Z Z' hRange
      have hdim : Z.dimension = Z'.dimension := hZ.2.1.trans hZ'.2.1.symm
      cases Z with
      | mk sep ft dm WZ irr atlas reduced dim dimEq =>
        cases Z' with
        | mk sep' ft' dm' WZ' irr' atlas' reduced' dim' dimEq' =>
          change WZ = WZ' at hW
          change dim = dim' at hdim
          subst WZ'
          subst dim'
          rfl
    exact Set.Finite.of_injOn hf_maps hf_inj hFiniteComponents
  · apply Set.Finite.subset Set.finite_empty
    intro Z hZ
    exact (hd hZ.1).elim

end HodgeAtoms.Stack
