module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_iso
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_iso.api

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- The chart isomorphism corresponds under adjunction to the projection onto the chart. -/
@[blueprint "relative_proj_twist_chart_iso_mate"]
theorem relativeProjTwistChartIso_mate
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (n : ℤ) (i : S.affineOpens) :
    let U : S.AffineZariskiSite := ⟨i.1, i.2⟩
    let f : Proj (A.obj.gradedSectionsGrading i.1) ⟶ A.obj.relativeProj :=
      CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U
    (@Scheme.Modules.pullbackPushforwardAdjunction
      (Proj (A.obj.gradedSectionsGrading i.1)) A.obj.relativeProj f).homEquiv
      (A.obj.relativeProjTwistingSheaf n)
      (Proj.twistingSheaf (A.obj.gradedSectionsGrading i.1) n) (relativeProjTwistChartIso A n i).hom =
      (A.obj.relativeProjTwistingSheafGlueData n).π U := by
  intro U f
  rw [relativeProjTwistChartIso_hom A n i]
  exact Equiv.apply_symm_apply _ _

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra
