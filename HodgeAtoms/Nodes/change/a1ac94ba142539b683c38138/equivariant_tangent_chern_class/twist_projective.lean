module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import Hironaka.Algebra.Proj.BaseChange

public noncomputable section
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeAtoms

/-- A projective embedding via a symmetric algebra gives a presentation in
the projective space defined by base change from the integers. -/
theorem isProjective_of_projectiveOver (R : Type) [CommRing R] (X : Scheme.{0})
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    IsProjective (X ↘ Spec (.of R)) := by
  obtain ⟨n, j, hj, hjR⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi R (X := X)
  let B := Pi.basisFun R (Fin (n + 2))
  let e := SymmetricAlgebra.equivMvPolynomial B
  let f : TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 2)) R :=
    ⟨e.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _ B _ _).2 h⟩
  let g : MvPolynomial.homogeneousSubmodule (Fin (n + 2)) R →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R) :=
    ⟨e.symm.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _ B _ _).1
        (by simpa [e, ← MvPolynomial.mem_homogeneousSubmodule] using h)⟩
  let i := Proj.mapIso f g e.apply_symm_apply e.symm_apply_apply
  have hi : i.inv ≫ Proj.projToSpec (Fin (n + 2)) R =
      TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 2) → R) := by
    unfold i
    rw [Proj.mapIso_inv f g e.apply_symm_apply e.symm_apply_apply, TauCeti.SymmetricAlgebra.projToSpec_def]
    have hspec : Proj.projToSpec (Fin (n + 2)) R =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) R) := by
      rw [Proj.toSpecCoeff_def]
      rfl
    rw [hspec, ← Proj.toSpecCoeff_def]
    exact Proj.map_toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) R) g
      _ (fun r => Subtype.ext (by
        simp only [GradedRingHom.gradedZeroRingHom]
        exact e.symm.commutes r))
  refine ⟨⟨{ ambientDimension := n + 1
             immersion := j ≫ i.inv ≫ (projectiveSpaceProjIso (Fin (n + 2)) R).hom
             isClosedImmersion := by infer_instance
             immersion_toBase := ?_ }⟩⟩
  rw [Category.assoc, Category.assoc, projectiveSpaceProjIso_hom_toBase, hi,
    ← TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  exact hjR.comp_over

end HodgeAtoms
