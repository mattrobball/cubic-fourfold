module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom

public section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

/-- Evaluating the canonical map at a constant polynomial. -/
theorem borelLoopParamCenterHom_C {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (e : Subring.center (BorelCohomologyRing Y R)) (c : R) :
    (borelLoopParamCenterHom Y e (MvPolynomial.C c)).1 =
      Polynomial.C (algebraMap R (BorelCohomologyRing Y R) c) := by
  simp [borelLoopParamCenterHom]

/-- Evaluating the canonical map at the polynomial parameter `z` (false). -/
theorem borelLoopParamCenterHom_X_false {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (e : Subring.center (BorelCohomologyRing Y R)) :
    (borelLoopParamCenterHom Y e (MvPolynomial.X false)).1 =
      Polynomial.X := by
  simp [borelLoopParamCenterHom]

/-- Evaluating the canonical map at the equivariant parameter `λ` (true). -/
theorem borelLoopParamCenterHom_X_true {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (e : Subring.center (BorelCohomologyRing Y R)) :
    (borelLoopParamCenterHom Y e (MvPolynomial.X true)).1 =
      Polynomial.C e.1 := by
  simp [borelLoopParamCenterHom]

/-- The `R[λ, z]`-algebra structure on `H^*_{T×ℂˣ}(Y; R)` sends a constant polynomial `c`
to the constant polynomial with coefficient the image of `c` in Borel cohomology. -/
theorem borelLoopAlgebra_algebraMap_C {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (c : R) :
    algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R) (MvPolynomial.C c) =
      Polynomial.C (algebraMap R (BorelCohomologyRing Y R) c) :=
  borelLoopParamCenterHom_C Y _ c

/-- The `R[λ, z]`-algebra structure on `H^*_{T×ℂˣ}(Y; R)` sends the loop parameter `z` (false)
to the polynomial indeterminate `X`. -/
theorem borelLoopAlgebra_algebraMap_X_false {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R) (MvPolynomial.X false) =
      Polynomial.X :=
  borelLoopParamCenterHom_X_false Y _

/-- The coefficient action of `R` on `H^*_{T×ℂˣ}(Y; R)` factors through the
`R[λ, z]`-algebra structure: scalars of `R` act as constant polynomials in `λ, z`. -/
instance borelLoopAlgebra_isScalarTower {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    IsScalarTower R (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R) :=
  IsScalarTower.of_algebraMap_smul fun c p => by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, borelLoopAlgebra_algebraMap_C,
      Polynomial.C_mul', algebraMap_smul]

end HodgeAtoms
