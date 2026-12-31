module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.amplitude.smooth_cotangent_local_model
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- The shifted domain term in the transitivity triangle has perfect amplitude. -/
theorem bigJFixed_domain_amplitude {X B : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S))
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S))
    (P : RelativeDmCotangentPresentation g) (F : RelativeDmCotangentPresentation (g.vcomp h))
    (trans : StackCotangentTransitivityForComposite g h hX hB hS P F)
    (hSm : IsSmoothOver ⟨B, h⟩) :
    PerfectAmplitudeComplex X hX (trans.pullback⟦(1 : ℤ)⟧) := by
  rw [trans.pullback_eq]
  exact perfectAmplitudeComplex_smoothRelativeCotangentPullback_shiftOne g h hX hB hS hSm
    P F.base trans.chartComparison.baseMap trans.chartComparison.baseComm trans.atlasLift

/-- A direct summand of a perfect complex of amplitude in [-1,0] is nonpositive. -/
theorem bigJFixed_summand_isLE {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {U V W : DerivedCategory (DifferentialStackModules X)}
    (e : U ⊞ W ≅ V) (hv : PerfectAmplitudeComplex X hX V) : W.IsLE 0 := by
  let ρ : Retract W V := ⟨biprod.inr ≫ e.hom, e.inv ≫ biprod.snd, by simp⟩
  exact perfectAmplitudeComplex_isLE_zero hX W (perfectAmplitudeComplex_of_retract ρ hv)

end HodgeAtoms.Stack
