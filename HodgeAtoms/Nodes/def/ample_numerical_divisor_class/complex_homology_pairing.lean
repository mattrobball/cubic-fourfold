module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.chern_pairing_numerical_invariance
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The homology pairing `β ↦ ω · β := ⟨c₁(A^an), β⟩ : H₂(Y(ℂ), ℤ) →+ ℤ` of a numerical divisor
class `ω = [A] ∈ N¹(Y)` on a smooth connected projective complex variety `Y`: the integral
Kronecker pairing of the integral first Chern class of the analytification of a representative
invertible sheaf `A`, well defined on `N¹(Y)` by numerical invariance of the Chern pairing. -/
@[blueprint "def.ample_numerical_divisor_class.complex_homology_pairing"]
noncomputable def NumericalDivisorClass.complexHomologyPairing
    (Y : SmoothProjectiveComplexVariety)
    (ω : NumericalDivisorClass Y.structureMap) :
    AlgebraicTopology.Singular.IntegralSingularHomology 2 (TopCat.of (ComplexPoint Y.over)) →+ ℤ :=
  letI := ComplexPoint.secondCountableTopology Y.over
  Quotient.lift
    (fun A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme =>
      (((TopCat.of (ComplexPoint Y.over)).integralKronecker 2
        (((TopCat.of (ComplexPoint Y.over)).integralCohomologyEquiv 2).symm
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
            (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) A))))).toAddMonoidHom.comp
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2).toAddMonoidHom)
    (fun L L' hLL' => AddMonoidHom.ext fun β =>
      chernPairingNumericalInvariance Y (TopologicalSpace.dim Y.scheme) L L' (Quotient.sound hLL') β) ω

end HodgeAtoms
