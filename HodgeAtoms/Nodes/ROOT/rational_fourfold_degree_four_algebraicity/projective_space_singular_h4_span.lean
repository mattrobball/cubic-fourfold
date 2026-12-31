module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.projective_space_scheme_singular_h4_equiv
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.complex_projective_space_rational_h4_span
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Compactness.Paracompact
import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- For a smooth projective complex fourfold isomorphic over `ℂ` to `ℙ⁴`, the rational
singular cohomology in degree four is spanned by a single class. -/
@[blueprint "projective_space_singular_h4_span"]
theorem projectiveSpaceSingularH4Span
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType X.hom]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U]
    (e : X.left ≅ ProjectiveSpace (Fin 5) (Spec (CommRingCat.of ℂ)))
    (he : e.hom ≫ ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)) = X.hom) :
    ∃ v : ↥((TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 4),
      ∀ y : ↥((TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 4), ∃ a : ℚ, a • v = y := by
  let P : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))
  let eP : X ≅ P := Over.isoMk e he
  let eXP := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
    (ModuleCat.of ℚ ℚ) 4).mapIso (complexAnalytification.mapIso eP).op |>.toLinearEquiv
  obtain ⟨ePC⟩ := projectiveSpaceSchemeSingularH4Equiv
  obtain ⟨v, hv⟩ := complexProjectiveSpaceRationalH4Span
  let eXC := eXP.symm ≪≫ₗ ePC
  refine ⟨eXC.symm v, ?_⟩
  intro y
  obtain ⟨a, ha⟩ := hv (eXC y)
  refine ⟨a, ?_⟩
  apply eXC.injective
  calc
    eXC (a • eXC.symm v) = a • v := by simp
    _ = eXC y := ha

end HodgeAtoms
