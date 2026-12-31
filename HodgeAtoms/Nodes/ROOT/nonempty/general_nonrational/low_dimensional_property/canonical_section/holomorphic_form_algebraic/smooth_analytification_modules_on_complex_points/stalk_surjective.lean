module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
public import Oka.Analytification.GAGA.SheafAnalytification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.stalk_bijective

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The stalk homomorphism of the comparison over the algebraic scheme is surjective. -/
@[blueprint "smooth_complex_point_comparison_stalk_surjective"]
theorem smoothComplexPointComparisonStalkSurjective
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom) :
    let T := schemeLFTOfOverComplex Y hLFT
    ∀ (e : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Y),
      ∀ (q : complexPointLocallyRingedSpace Y m ⟶
          (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace),
        q.base = (TopCat.isoOfHomeo e).inv →
        q ≫ ComplexAnalytic.analytificationπLRS T = complexPointEvaluationHom Y m →
        ∀ z : complexPointLocallyRingedSpace Y m, Function.Surjective (q.stalkMap z).hom := by
  dsimp only
  intro e q hqbase hcomp z
  exact (smoothComplexPointComparisonStalkBijective Y m hLFT e q hqbase hcomp z).2

end HodgeAtoms
