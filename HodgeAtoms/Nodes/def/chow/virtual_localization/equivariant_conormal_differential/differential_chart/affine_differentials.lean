module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
universe u
namespace HodgeAtoms

/-- Differentials of global functions generate the global differential module on
an affine scheme over an affine base. -/
theorem affine_span_universalDerivation (R : Type u) [CommRing R]
    (X : Scheme.{u}) [IsAffine X] [X.Over (Spec (CommRingCat.of R))] :
    Submodule.span Γ(X, ⊤) (Set.range fun b : Γ(X, ⊤) =>
      (X.universalDerivation R).d (X := op ⊤) b) = ⊤ := by
  let : Algebra R Γ(X, ⊤) :=
    ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let e := relativeDifferentialsSectionsEquiv R X U
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := e.surjective x
  have hy : y ∈ Submodule.span Γ(X, ⊤) (Set.range (KaehlerDifferential.D R Γ(X, ⊤))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine (Submodule.span_le (p := (Submodule.span Γ(X, ⊤) (Set.range fun b : Γ(X, ⊤) =>
    (X.universalDerivation R).d (X := op ⊤) b)).comap e.toLinearMap)).mpr ?_ hy
  rintro _ ⟨a, rfl⟩
  exact Submodule.subset_span ⟨a, (relativeDifferentialsSectionsEquiv_D R X U a).symm⟩

end HodgeAtoms
