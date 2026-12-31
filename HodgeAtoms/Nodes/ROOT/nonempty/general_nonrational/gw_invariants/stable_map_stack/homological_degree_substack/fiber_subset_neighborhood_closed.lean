module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Topology.Maps.Proper.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.ehresmann_fibration.proper
import StacksFrontier.Topology.Sheaves.Functors.Pushforward.ProperPushforward
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- For a projective morphism `π` of schemes over `Spec ℂ`, if an open set `W` of complex
points of the source contains the whole fiber over a complex point `b₀` of the target,
then some open neighbourhood of `b₀` has all of its fibers contained in `W`: the map on
complex points is proper, hence closed. -/
theorem exists_isOpen_complexFiber_subset_of_isProjective
    {C S : Over (Spec ↧ℂ)} (π : C ⟶ S) [IsProjective π.left]
    {W : Set (ComplexPoint C)} (hW : IsOpen W) {b₀ : ComplexPoint S}
    (hb : Point.map π ⁻¹' {b₀} ⊆ W) :
    ∃ U : Set (ComplexPoint S), IsOpen U ∧ b₀ ∈ U ∧
      ∀ b ∈ U, Point.map π ⁻¹' {b} ⊆ W := by
  obtain ⟨U, hU, hb₀, hsub⟩ := Stacks.Topology.exists_isOpen_preimage_subset_of_isClosedMap
    (ehresmannFibration_isProperMap π).isClosedMap hW fun x hx => hb hx
  refine ⟨U, hU, hb₀, fun b hbU x hx => hsub ?_⟩
  change Point.map π x ∈ U
  rw [show Point.map π x = b from hx]
  exact hbU

end HodgeAtoms
