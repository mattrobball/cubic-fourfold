module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightProjectorSplitting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- **A weight summand of a perfect complex is perfect.** For a family of projectors of a complex
on a Deligne-Mumford stack that is split by weight summands, each summand of a complex of perfect
amplitude in degrees -1 and 0 has perfect amplitude in degrees -1 and 0. -/
theorem bigJFixed_weight_summand_perfect {X : StackInGroupoids.{0}} {r : ℕ}
    {hX : IsDeligneMumford X} {K : D[X]}
    {p : TauCeti.SplitTorus.characterGroup (Fin r) → (K ⟶ K)}
    (W : SplitTorusWeightProjectorSplitting r hX K p) (h : PerfectAmplitudeComplex X hX K)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    PerfectAmplitudeComplex X hX (W.summand χ) :=
  perfectAmplitudeComplex_of_retract (W.split χ) h

/-- **The complex of a relative perfect obstruction theory is perfect.** Its two-term resolution
by finite locally free modules has perfect amplitude in degrees -1 and 0. -/
theorem bigJFixed_obstruction_perfect {X Y : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsAlgebraicStack Y}
    (E : RelativePerfectObstructionTheory f hX hY) :
    PerfectAmplitudeComplex X hX (DerivedCategory.Q.obj E.resolution) :=
  perfectAmplitudeComplex_of_twoTerm hX E.resolution E.boundedBelow E.boundedAbove (by
    rintro n (rfl | rfl)
    · exact E.finiteLocallyFreeMinusOne
    · exact E.finiteLocallyFreeZero)

/-- **A weight summand of a pulled back perfect complex is perfect.** Pull a complex of perfect
amplitude in degrees -1 and 0 back along a map of Deligne-Mumford stacks; every weight summand of
a split family of projectors of the pullback has perfect amplitude in degrees -1 and 0. -/
theorem bigJFixed_pulled_summand_perfect {M F : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hF : IsDeligneMumford F) (i₀ : StackInGroupoids.Hom F M) {N : D[M]}
    (hN : PerfectAmplitudeComplex M hM N) {r : ℕ}
    {p : TauCeti.SplitTorus.characterGroup (Fin r) →
      ((dmStackDerivedPullback i₀ hM hF).obj N ⟶ (dmStackDerivedPullback i₀ hM hF).obj N)}
    (W : SplitTorusWeightProjectorSplitting r hF ((dmStackDerivedPullback i₀ hM hF).obj N) p)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    PerfectAmplitudeComplex F hF (W.summand χ) :=
  bigJFixed_weight_summand_perfect W (perfectAmplitudeComplex_dmPullback i₀ hM hF hN) χ

end HodgeAtoms.Stack
