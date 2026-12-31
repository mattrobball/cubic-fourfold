module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padded_rank.of_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- A relative perfect obstruction theory whose two resolution terms have constant
ranks has perfect amplitude: pulling its resolution back to an étale atlas of the
Deligne-Mumford stack gives a two-term finite locally free presentation on the atlas
scheme. -/
@[blueprint "smooth_virtual_class_pot_perfect_amplitude"]
theorem pot_perfectAmplitudeComplex_of_hasRanks
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (hR : E.HasRanks r₁ r₀) :
    PerfectAmplitudeComplex X.X hX.1 (DerivedCategory.Q.obj E.resolution) := by
  exact perfectAmplitudeComplex_of_twoTerm hX.1 E.resolution E.boundedBelow E.boundedAbove
    fun n hn => by
      rcases hn with rfl | rfl
      · exact isFiniteLocallyFree_of_etaleModuleHasRank _ r₁ hR.1
      · exact isFiniteLocallyFree_of_etaleModuleHasRank _ r₀ hR.2

end HodgeAtoms.Stack
