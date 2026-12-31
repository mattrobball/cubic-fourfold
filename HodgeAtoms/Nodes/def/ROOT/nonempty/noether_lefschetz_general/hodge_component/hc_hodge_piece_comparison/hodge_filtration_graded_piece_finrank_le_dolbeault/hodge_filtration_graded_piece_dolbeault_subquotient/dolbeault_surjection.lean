module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import TauCeti.Geometry.Hodge.Graded
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_graded_piece_finrank_le_dolbeault.hodge_filtration_graded_piece_dolbeault_subquotient.native_hodge_surjection
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Lie.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.LocalRing.ResidueField.Separable

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A subspace of Dolbeault cohomology surjects onto the adjacent graded piece of the
Hodge filtration for a smooth projective complex variety. -/
@[blueprint "hodge_filtration_graded_piece_dolbeault_subquotient_dolbeault_surjection"]
theorem hodgeFiltration_gradedPiece_dolbeault_surjection
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    ∃ S : Submodule ℂ
        (TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ p q),
      ∃ f : S →ₗ[ℂ] TauCeti.Hodge.weightGradedComplex
        (fun k : ℤ => hodgeFiltrationComplexSubmodule X (-k) ((p + q : ℕ) : ℤ)) (-(p : ℤ)),
        Function.Surjective f := by
  let Y := ComplexPoint X
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y)
  letI : CompactSpace Y := inferInstance
  have hproj := HodgeAtoms.complexPoint_projective_embedding X d
  obtain ⟨e, _⟩ :=
    (HodgeAtoms.hodgeDecomposition (E := Fin d → ℂ) Y (p + q) hproj).2.1 p q rfl
  obtain ⟨g, hg⟩ := HodgeAtoms.hodgeFiltration_gradedPiece_nativeHodge_surjection X d p q
  refine ⟨⊤, g.comp (e.symm.toLinearMap.comp (Submodule.subtype ⊤)), ?_⟩
  intro b
  obtain ⟨a, ha⟩ := hg b
  refine ⟨⟨e a, Submodule.mem_top⟩, ?_⟩
  show g (e.symm (e a)) = b
  rw [LinearEquiv.symm_apply_apply]
  exact ha

end HodgeAtoms
