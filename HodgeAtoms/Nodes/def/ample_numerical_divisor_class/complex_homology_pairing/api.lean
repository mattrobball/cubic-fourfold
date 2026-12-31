module

public import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing
import all HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing
public import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.NumericalDivisorClass

/-- On a representative invertible sheaf `A`, the homology pairing `complexHomologyPairing Y [A] β`
is the integral Kronecker pairing of the integral first Chern class of `A` with `β`. -/
@[simp]
theorem complexHomologyPairing_mk
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (TopCat.of (ComplexPoint Y.over))) :
    letI := ComplexPoint.secondCountableTopology Y.over
    let Ttop := TopCat.of (ComplexPoint Y.over)
    complexHomologyPairing Y (mk Y.structureMap A) β =
      (Ttop.integralKronecker 2
        ((Ttop.integralCohomologyEquiv 2).symm
          ((cochainModelComparison ℤ Ttop 2).hom
            (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) A))))
        (IntegralKronecker.homologyComparison Ttop 2 β) := by
  rw [mk_def]
  rfl

/-- On a representative invertible sheaf `A`, the homology pairing `complexHomologyPairing Y [A] β`
equals the singular Kronecker pairing of the cochain-model first Chern class of `A` with the
homology comparison image of `β`. -/
theorem complexHomologyPairing_mk_eq_singularKronecker
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (TopCat.of (ComplexPoint Y.over))) :
    letI := ComplexPoint.secondCountableTopology Y.over
    let Ttop := TopCat.of (ComplexPoint Y.over)
    complexHomologyPairing Y (mk Y.structureMap A) β =
      ((Ttop.singularKronecker ℤ 2
        ((cochainModelComparison ℤ Ttop 2).hom
          (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) A))).hom
        (IntegralKronecker.homologyComparison Ttop 2 β)) := by
  let _ := ComplexPoint.secondCountableTopology Y.over
  rw [complexHomologyPairing_mk, TopCat.integralKronecker_integralCohomologyEquiv_symm]
  have hlin : ∀ (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)) (_ : L₁ = L₂)
      (a : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ) ℤ _ L₁
        (ModuleCat.of ℤ ℤ) (TopCat.of (ComplexPoint Y.over)) 2)
      (b : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ) ℤ _ L₂
        (ModuleCat.of ℤ ℤ) (TopCat.of (ComplexPoint Y.over)) 2)
      (_ : HEq a b) (x),
      (@TopCat.singularKronecker (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)
        (TopCat.of (ComplexPoint Y.over)) ℤ _ L₁ 2 a).hom x =
      (@TopCat.singularKronecker (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)
        (TopCat.of (ComplexPoint Y.over)) ℤ _ L₂ 2 b).hom x := by
    rintro L _ rfl a _ rfl x; rfl
  exact hlin ModuleCat.instLinear Linear.preadditiveIntLinear (Subsingleton.elim _ _)
    ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) A))
    ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) A))
    HEq.rfl _

end HodgeAtoms.NumericalDivisorClass
