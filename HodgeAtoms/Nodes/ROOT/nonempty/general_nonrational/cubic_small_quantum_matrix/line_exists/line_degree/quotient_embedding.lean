module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.structure_map
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- For any commutative ring `R` and index type `σ`, for a homogeneous ideal `I` of
`R[xᵢ : i ∈ σ]`, the canonical map `Proj(R[x] ⧸ I) → Proj(R[x])` is a closed immersion over `Spec R`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.quotient_embedding"]
theorem lineDegreeQuotientEmbedding {σ : Type} {R : Type} [CommRing R] (I : Ideal (MvPolynomial σ R))
    (hI : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R) I) :
    let B := TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ R) I
    letI : GradedRing B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (MvPolynomial.homogeneousSubmodule σ R) I hI
    let L := relativeProjOverComplex (MvPolynomial σ R ⧸ I) B
    let q : (MvPolynomial.homogeneousSubmodule σ R) →+*ᵍ B :=
      { toRingHom := Ideal.Quotient.mk I
        map_mem := fun {_ _} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece (MvPolynomial.homogeneousSubmodule σ R) I hx }
    let j : L.left ⟶ Proj (MvPolynomial.homogeneousSubmodule σ R) := Proj.map q (by
      show (HomogeneousIdeal.irrelevant B).toIdeal ≤
        ((HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ R)).map q).toIdeal
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro i hi y hy
      obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff (MvPolynomial.homogeneousSubmodule σ R) I).1 hy
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem (MvPolynomial.homogeneousSubmodule σ R) hi hx))
    IsClosedImmersion j ∧ j ≫ (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule σ R) ≫
        (Scheme.Spec.mapIso (ProjectiveSpace.degreeZeroEquiv σ R).toCommRingCatIso.op).symm.hom) = L.hom := by
  intro B L q j
  letI : GradedRing B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (MvPolynomial.homogeneousSubmodule σ R) I hI
  refine ⟨AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective q _ ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, rfl⟩
  · rw [lineDegreeStructureMap σ R]
    exact Proj.map_toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R) q _ (fun r => rfl)

end HodgeAtoms
