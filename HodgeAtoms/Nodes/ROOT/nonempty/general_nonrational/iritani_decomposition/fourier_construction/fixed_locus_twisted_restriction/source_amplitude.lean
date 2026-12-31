module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pulled_source
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- The domain term retains both amplitude bounds on the test stack. -/
theorem bigJFixed_source_amplitude {X Q : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hQ : IsDeligneMumford Q) (τ : StackInGroupoids.Hom Q X)
    {W : DerivedCategory (DifferentialStackModules X)} (hW : PerfectAmplitudeComplex X hX W) :
    let L := (dmStackDerivedPullback τ hX hQ).obj W
    L.IsGE (-1) ∧ L.IsLE 0 := by
  intro L
  have hw := perfectAmplitudeComplex_dmPullback τ hX hQ hW
  refine ⟨?_, perfectAmplitudeComplex_isLE_zero hQ L hw⟩
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact (perfectAmplitudeComplex_qc_bounded hQ L hw).2 i (by omega) (by omega)

end HodgeAtoms.Stack
