module
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_symmetric_coefficients
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import all HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
public section
namespace HodgeAtoms
/-- Coefficient extraction for `centerGaussianChernEvaluation` on a square-zero
extension, over abstract module data: the module component of the coefficient
at `m` is the module component of the symmetric descent at the Chern classes of
the coefficient at `m` of the ramified Gaussian coefficient series of the
constant-polynomial lift of the square-zero lifted input, with the ℂ- and
ℚ-algebra structures on the extension induced through the first component. -/
theorem centerGaussianChernEvaluation_coeff_snd
    {R A : Type} [CommRing R] [AddCommGroup A] [Module R A] [Module Rᵐᵒᵖ A]
    [IsCentralScalar R A] [Algebra ℂ R] [Algebra ℚ R] [IsScalarTower ℚ ℂ R]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ) (ch : Fin r → R)
    (f : LaurentSeries A) (m : ℤ) :
    let E := TrivSqZeroExt R A
    let incl := TrivSqZeroExt.inlHom R A
    letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
    letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
    letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    let eval := (MvPolynomial.aeval (incl ∘ ch)).comp
      (MvPolynomial.esymmAlgEquiv (Fin r) E (Fintype.card_fin r)).symm.toAlgHom
    TrivSqZeroExt.sndHom R A
        ((centerGaussianChernEvaluation r hr j (Units.map incl.toMonoidHom z)
          (incl ∘ ch) (f.map (TrivSqZeroExt.inrHom R A))).coeff m) =
      TrivSqZeroExt.sndHom R A (eval
        ⟨(iritaniCenterRamifiedGaussianCoefficient r hr j
            (Units.map MvPolynomial.C.toMonoidHom (Units.map incl.toMonoidHom z))
            MvPolynomial.X
            ((f.map (TrivSqZeroExt.inrHom R A)).map MvPolynomial.C)).coeff m,
          centerGaussianSymmetricCoefficients r hr j (Units.map incl.toMonoidHom z)
            (f.map (TrivSqZeroExt.inrHom R A)) m⟩) := by
  rfl
/-- Each Chern-Gaussian coefficient is obtained by symmetric descent of the
corresponding ramified coefficient over formal roots. -/
theorem centerGaussianChernEvaluation_coeff
    {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℚ R] [IsScalarTower ℚ ℂ R]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ) (ch : Fin r → R)
    (f : LaurentSeries R) (m : ℤ) :
    (centerGaussianChernEvaluation r hr j z ch f).coeff m =
      ((MvPolynomial.aeval ch).comp
        (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm.toAlgHom)
        ⟨(iritaniCenterRamifiedGaussianCoefficient r hr j
          (Units.map MvPolynomial.C.toMonoidHom z) MvPolynomial.X
          (f.map MvPolynomial.C)).coeff m,
          centerGaussianSymmetricCoefficients r hr j z f m⟩ := by
  rfl
end HodgeAtoms
