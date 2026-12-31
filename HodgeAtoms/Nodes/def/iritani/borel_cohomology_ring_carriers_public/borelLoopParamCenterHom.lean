module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
public import Mathlib.RingTheory.MvPolynomial

public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

section BorelCup



end BorelCup

section BorelRing

variable {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]



end BorelRing

section BorelRingApplications

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]







/-- Given a commutative coefficient ring `R` and a central parameter `λ` in Borel cohomology,
the canonical map from `R[λ, z]` to the center of `H^*_T(Y; R)[z]`. -/
def borelLoopParamCenterHom {R : Type} [CommRing R]
    (equivParam : Subring.center (BorelCohomologyRing Y R)) :
    MvPolynomial Bool R →+* Subring.center (Polynomial (BorelCohomologyRing Y R)) :=
  MvPolynomial.eval₂Hom
    { toFun := fun c => ⟨Polynomial.C (algebraMap R (BorelCohomologyRing Y R) c),
        Subring.mem_center_iff.mpr fun x => by
          ext n
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Algebra.commutes]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
    (fun b => match b with
      | true => ⟨Polynomial.C equivParam.1, Subring.mem_center_iff.mpr fun x => by
          ext n i
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
          exact congrArg (fun a : BorelCohomologyRing Y R => a i)
            (Subring.mem_center_iff.mp equivParam.2 (x.coeff n))⟩
      | false => ⟨Polynomial.X, Subring.mem_center_iff.mpr fun x => (Polynomial.commute_X x).eq.symm⟩)

/-- The `R[λ, z]`-algebra structure on `H^*_{T×ℂˣ}(Y; R)`. -/
instance borelLoopAlgebra {R : Type} [CommRing R] :
    Algebra (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R) :=
  ((Subring.center (BorelLoopCohomologyRing Y R)).subtype.comp
    (borelLoopParamCenterHom Y ⟨borelLambda Y R,
      Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y R x).symm)⟩)).toAlgebra' fun p x =>
      (Subring.mem_center_iff.mp
        (borelLoopParamCenterHom Y ⟨borelLambda Y R,
          Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y R x).symm)⟩ p).2 x).symm



end BorelRingApplications

end HodgeAtoms
