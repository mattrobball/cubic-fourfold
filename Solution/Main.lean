module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT
import HodgeAtoms.Nodes.ROOT.nonempty
import Solution.OfRoot

/-!
# The project's two main theorems for cubic forms, in Mathlib's terms

Only Mathlib is imported publicly, so `Solution.lean` reads its definitions and statements in the same
setting as `Challenge.lean`.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace CubicFourfold.Bridge

/-- Some smooth complex cubic fourfold is not birational to affine 4-space, for `Proj` of
`ℂ[x₀, …, x₅] / (F)` with any grading by the classes of forms. -/
theorem exists_not_rational :
    ∃ F : MvPolynomial (Fin 6) ℂ, F.IsHomogeneous 3 ∧ F ≠ 0 ∧
      ∀ (ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F})) [GradedAlgebra ℬ],
        (∀ n, ℬ n = (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n).map
          (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})).toLinearMap) →
        Smooth (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0)))) ∧
          ¬ Scheme.BirationalOver
            (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0))))
            (𝔸(Fin 4; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) :=
  exists_not_rational_of_nonempty HodgeAtoms.existsNonrationalCubicFourfold

/-- A very general complex cubic fourfold is not birational to affine 4-space, for `Proj` of
`ℂ[x₀, …, x₅] / (F)` with any grading by the classes of forms. -/
theorem very_general_not_rational :
    ∃ G : ℕ → MvPolynomial {d : Fin 6 →₀ ℕ // d.degree = 3} ℂ, (∀ i, G i ≠ 0) ∧
      ∀ (F : MvPolynomial (Fin 6) ℂ), F.IsHomogeneous 3 → F ≠ 0 →
        ∀ (ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F})) [GradedAlgebra ℬ],
          (∀ n, ℬ n = (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n).map
            (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})).toLinearMap) →
          Smooth (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0)))) →
          (∀ i, MvPolynomial.eval (fun d => F.coeff d.1) (G i) ≠ 0) →
            ¬ Scheme.BirationalOver
              (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℬ 0))))
              (𝔸(Fin 4; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) :=
  very_general_not_rational_of_root HodgeAtoms.veryGeneralCubicFourfoldNonrational

end CubicFourfold.Bridge
