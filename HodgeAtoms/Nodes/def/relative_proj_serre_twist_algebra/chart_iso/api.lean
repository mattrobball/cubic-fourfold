module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_iso
import all HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_iso

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- The chart isomorphism is adjoint to the projection from the glued twisting sheaf. -/
@[blueprint "relative_proj_twist_chart_iso_hom"]
theorem relativeProjTwistChartIso_hom
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (n : ℤ) (i : S.affineOpens) :
    let U : S.AffineZariskiSite := ⟨i.1, i.2⟩
    let f : Proj (A.obj.gradedSectionsGrading i.1) ⟶ A.obj.relativeProj :=
      CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U
    (relativeProjTwistChartIso A n i).hom =
      ((@Scheme.Modules.pullbackPushforwardAdjunction
        (Proj (A.obj.gradedSectionsGrading i.1)) A.obj.relativeProj f).homEquiv
        (A.obj.relativeProjTwistingSheaf n)
        (Proj.twistingSheaf (A.obj.gradedSectionsGrading i.1) n)).symm
        ((A.obj.relativeProjTwistingSheafGlueData n).π U) := by
  rfl

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra
