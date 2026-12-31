module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The structure morphism from the projective space `ℙⁿ_R` to `Spec R` is surjective: the
standard chart `𝔸ⁿ_R ⟶ ℙⁿ_R` composed with the structure morphism is the morphism of spectra
induced by `C : R → R[X₀, …, Xₙ₋₁]`, which has the section given by evaluating at `0`. -/
@[blueprint "projective_space_to_spec_surjective"]
theorem projectiveSpace_toSpec_surjective (n : ℕ) (R : Type u) [CommRing R] :
    Surjective (ProjectiveSpace.toSpec n R) := by
  let ev : MvPolynomial (Fin n) R →+* R := (MvPolynomial.aeval (0 : Fin n → R)).toRingHom
  have hhom : (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)) ≫
      CommRingCat.ofHom ev = 𝟙 (CommRingCat.of R) := by
    ext r
    simp [ev]
  have hσ : Spec.map (CommRingCat.ofHom ev) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)) =
      𝟙 (Spec (.of R)) := by
    rw [← Spec.map_comp, hhom]
    simp
  haveI : Surjective (Spec.map (CommRingCat.ofHom ev) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))) := by
    rw [hσ]
    infer_instance
  have hsurjC : Surjective
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))) :=
    Surjective.of_comp (Spec.map (CommRingCat.ofHom ev)) _
  haveI : Surjective (ProjectiveSpace.chart (0 : Fin (n + 1)) ≫
      ProjectiveSpace.toSpec n R) := by
    rw [ProjectiveSpace.chart_toSpec]
    exact hsurjC
  exact Surjective.of_comp (ProjectiveSpace.chart (0 : Fin (n + 1))) _

end HodgeAtoms.Stack
