module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

section Pullback

variable {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']



/-- Pullback of `R[λ, z]`-algebras `H^*_{T×ℂˣ}(Y'; R) → H^*_{T×ℂˣ}(Y; R)`. -/
def borelLoopPullback {R : Type} [CommRing R] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) :
    BorelLoopCohomologyRing Y' R →ₐ[MvPolynomial Bool R] BorelLoopCohomologyRing Y R :=
  let g := Polynomial.mapRingHom (borelCohomologyRingPullback (R := R) f hf).toRingHom
  { g with
    commutes' := fun p => by
      change g (algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y' R) p) =
        algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R) p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hY' : algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y' R) (MvPolynomial.C c) =
            Polynomial.C (algebraMap R (BorelCohomologyRing Y' R) c) := by
          change (borelLoopParamCenterHom Y' ⟨borelLambda Y' R,
            Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y' R x).symm)⟩ (MvPolynomial.C c)).1 = _
          rw [borelLoopParamCenterHom_C]
        have hY : algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R) (MvPolynomial.C c) =
            Polynomial.C (algebraMap R (BorelCohomologyRing Y R) c) := by
          change (borelLoopParamCenterHom Y ⟨borelLambda Y R,
            Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y R x).symm)⟩ (MvPolynomial.C c)).1 = _
          rw [borelLoopParamCenterHom_C]
        rw [hY', hY]
        change Polynomial.map (borelCohomologyRingPullback (R := R) f hf).toRingHom
            (Polynomial.C (algebraMap R (BorelCohomologyRing Y' R) c)) = _
        rw [Polynomial.map_C]
        exact congrArg Polynomial.C ((borelCohomologyRingPullback (R := R) f hf).commutes c)
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq]
      | mul_X p b hp =>
        rw [map_mul, map_mul, map_mul, hp]
        congr 1
        cases b
        · have hY' : algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y' R)
              (MvPolynomial.X false) = Polynomial.X := by
            change (borelLoopParamCenterHom Y' ⟨borelLambda Y' R,
              Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y' R x).symm)⟩ (MvPolynomial.X false)).1 = _
            rw [borelLoopParamCenterHom_X_false]
          have hY : algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)
              (MvPolynomial.X false) = Polynomial.X := by
            change (borelLoopParamCenterHom Y ⟨borelLambda Y R,
              Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y R x).symm)⟩ (MvPolynomial.X false)).1 = _
            rw [borelLoopParamCenterHom_X_false]
          rw [hY', hY]
          exact Polynomial.map_X _
        · have hY' : algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y' R)
              (MvPolynomial.X true) = Polynomial.C (borelLambda Y' R) := by
            change (borelLoopParamCenterHom Y' ⟨borelLambda Y' R,
              Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y' R x).symm)⟩ (MvPolynomial.X true)).1 = _
            rw [borelLoopParamCenterHom_X_true]
          have hY : algebraMap (MvPolynomial Bool R) (BorelLoopCohomologyRing Y R)
              (MvPolynomial.X true) = Polynomial.C (borelLambda Y R) := by
            change (borelLoopParamCenterHom Y ⟨borelLambda Y R,
              Subring.mem_center_iff.mpr (fun x => (borelLambda_comm Y R x).symm)⟩ (MvPolynomial.X true)).1 = _
            rw [borelLoopParamCenterHom_X_true]
          rw [hY', hY]
          change Polynomial.map (borelCohomologyRingPullback (R := R) f hf).toRingHom
              (Polynomial.C (borelLambda Y' R)) = _
          rw [Polynomial.map_C]
          exact congrArg Polynomial.C (borelCohomologyRingPullback_lambda (R := R) f hf) }


end Pullback

end HodgeAtoms
