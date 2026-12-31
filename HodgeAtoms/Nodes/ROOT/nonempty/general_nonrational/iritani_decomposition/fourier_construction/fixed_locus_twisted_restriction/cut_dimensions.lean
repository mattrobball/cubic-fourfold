module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_target
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import StacksFrontier.AlgebraicGeometry.Chow.DiagonalVirtualNormalBundle

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- The two evaluations are proper. The complementary power adds its
dimension to that of the matching target, whose relative dimension over
the ground field equals its topological dimension. -/
theorem bigJFixed_cut_dimensions (Y L U R : SmoothProjectiveComplexVariety)
    (m : ℕ) [SmoothOfRelativeDimension m U.over.hom]
    (a : L.over ⟶ Y.over) (b : R.over ⟶ Y.over) (s : R.over ⟶ U.over)
    (pb : IsPullback b.left s.left Y.over.hom U.over.hom) :
    IsProper a.left ∧ IsProper b.left ∧
    SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left + m) R.over.hom ∧
    Stacks.AlgebraicGeometry.RelativeDimension Y.over.hom (TopologicalSpace.dim Y.over.left) := by
  have h := bigJFixed_product_target Y U (D := TopologicalSpace.dim Y.over.left) (m := m) b s pb
  have ha : IsProper (a.left ≫ Y.over.hom) := by
    rw [Over.w]
    infer_instance
  exact ⟨IsProper.of_comp a.left Y.over.hom,h.2.2.2.2.2.1,h.2.2.1,
    Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension _ _⟩

end HodgeAtoms
