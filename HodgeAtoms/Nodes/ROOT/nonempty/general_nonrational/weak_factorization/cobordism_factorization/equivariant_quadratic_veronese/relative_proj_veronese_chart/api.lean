module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.GradedAlgebra

namespace HodgeAtoms

/-- The chart Veronese isomorphism is induced by the second Veronese section map
followed by the absolute Veronese isomorphism. -/
theorem relativeProjVeroneseChartIso_hom {X : Scheme} (A : GradedQuasicoherentAlgebra X)
    (d : ℕ) [NeZero d] (U : X.AffineZariskiSite) :
    (relativeProjVeroneseChartIso A d U).hom =
      (@Proj.mapIso _ _ _ _ _ _ _ _ _ _
        (veroneseGrading (A.obj.gradedSectionsGrading U.toOpens) d)
        ((veroneseGradedAlgebra A d).obj.gradedSectionsGrading U.toOpens)
        (instGradedAlgebraVeroneseGrading (A.obj.gradedSectionsGrading U.toOpens) d)
        inferInstance
        ((veroneseSectionMaps A d).2 U.toOpens) ((veroneseSectionMaps A d).1 U.toOpens)
        (veroneseSectionMaps_inverse A d U.toOpens).1
        (veroneseSectionMaps_inverse A d U.toOpens).2).hom ≫
        (Proj.veroneseIso (A.obj.gradedSectionsGrading U.toOpens) d).hom := by
  rfl

end HodgeAtoms
