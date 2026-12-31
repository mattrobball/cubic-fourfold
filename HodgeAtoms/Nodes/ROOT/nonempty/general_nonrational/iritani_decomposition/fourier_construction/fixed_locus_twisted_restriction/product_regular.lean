module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_avoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_avoid
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- On a proper complex DM stack every endomorphism of a perfect complex
of amplitude in [-1,0] has complementary regular integer parameters. -/
theorem bigJFixed_product_regular {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (hq : IsSeparatedDMFiniteType Q) (pr : dmFiniteTypeProperStacks.IsProperStack Q)
    {P : DerivedCategory (DifferentialStackModules Q.X)}
    (hp : PerfectAmplitudeComplex Q.X hq.1 P) (d : P ⟶ P) :
    ∃ l : ℤ, IsIso (𝟙 P + l • d) ∧ IsIso (𝟙 P + (1-l) • d) :=
  bigJFixed_product_avoid hq.1 hp d (bigJFixed_etale_avoid hq pr)
end HodgeAtoms.Stack
