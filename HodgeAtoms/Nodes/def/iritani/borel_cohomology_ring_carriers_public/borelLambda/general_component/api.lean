module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda

public section

open CategoryTheory

namespace HodgeAtoms

/-- Defining equation for the degree-two component of `borelLambda Y R` for a general
coefficient ring `R`: it is the pullback along the finite-model projective projection of the
image of the integral first Chern class of the weight-one line bundle. -/
theorem borelLambda_component_two_eq_general (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (R : Type) [CommRing R] :
    letI := ChartedSpace.secondCountable_of_sigmaCompact (Fin 2 → ℂ)
      (TauCeti.ComplexProjectiveSpace 2)
    letI := weightOneLineBundle_holomorphic 2
    (borelLambda Y R) 2 =
      (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom
        ((HomologicalComplex.homologyMapIso
            (singularCochainULiftIso R (TopCat.of (TauCeti.ComplexProjectiveSpace 2))).1 2).hom.hom
          (((singularCoefficientChange (Int.castRingHom R)
              (TopCat.of (TauCeti.ComplexProjectiveSpace 2))).1.2 2).hom
            ((HomologicalComplex.homologyMapIso
                (singularCochainULiftIso ℤ (TopCat.of (TauCeti.ComplexProjectiveSpace 2))).1
                2).inv.hom
              ((cochainModelComparison ℤ (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) 2).hom
                (integralFirstChernClass 2 (TauCeti.ComplexProjectiveSpace 2)
                  (weightOneLineBundle 2).Fiber))))) := by
  unfold borelLambda
  exact DirectSum.of_eq_same _ _

end HodgeAtoms
