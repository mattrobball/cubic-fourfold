module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.ProjectiveBundles
open TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

namespace HodgeAtoms.Stack

universe u

theorem affineProjectionChart_of_equiv {X : Scheme.{u}} [IsAffine X]
    (E : X.Modules) [E.IsQuasicoherent] {M : Type u} [AddCommGroup M] [Module Γ(X, ⊤) M]
    (e : M ≃ₗ[Γ(X, ⊤)] Γ(E, ⊤)) :
    ∃ i : projectiveBundle X E ≅ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) M),
      i.hom ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(X, ⊤) M =
        projectiveBundle.projection X E ≫ X.isoSpec.hom := by
  let e' : M ≃ₗ[Γ(X, ⊤)] ((Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).obj E) := e
  let t : (projectiveBundle.projection X E ⁻¹ᵁ ⊤).toScheme ≅ projectiveBundle X E :=
    (projectiveBundle X E).topIso
  refine ⟨t.symm ≪≫
    projectionChartIso (E := E) (isAffineOpen_top X) ≪≫
    Proj.symmetricAlgebraMapIso Γ(X, ⊤) e', ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    Proj.symmetricAlgebraMapIso_hom_projToSpec, projectionChartIso_hom_comp_projToSpec,
    IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ_top, morphismRestrict_ι_assoc,
    Scheme.isoSpec_hom]
  exact t.inv_hom_id_assoc
    (projectiveBundle.projection X E ≫ X.toSpecΓ)

end HodgeAtoms.Stack
