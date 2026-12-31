module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DirectSum TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- On the chart over an affine open `U`, the relative Veronese isomorphism is the
chart Veronese isomorphism over `U`. -/
theorem relativeProjVeroneseIso_cover_hom {X : Scheme} (A : GradedQuasicoherentAlgebra X)
    (d : ℕ) [NeZero d] (U : X.AffineZariskiSite) :
    (veroneseGradedAlgebra A d).obj.relativeProjCover.f U ≫
        ((Over.forget X).mapIso (relativeProjVeroneseIso A d)).hom =
      (relativeProjVeroneseChartIso A d U).hom ≫ A.obj.relativeProjCover.f U :=
  HasColimit.ι_isoOfNatIso_hom _ U

end HodgeAtoms
