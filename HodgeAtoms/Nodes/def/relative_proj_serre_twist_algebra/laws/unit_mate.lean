module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_iso
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_iso.mate

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

set_option profiler true in
/-- The chart isomorphism in degree zero corresponds under adjunction to the gluing
projection onto the chart over an affine open of the base, in expanded form. -/
theorem relativeProjTwistChartIso_zero_mate_expanded
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (i : S.affineOpens) :
    (Scheme.Modules.pullbackPushforwardAdjunction
      (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor
        ⟨i.1, i.2⟩)).homEquiv (A.obj.relativeProjTwistingSheaf 0)
      (Proj.twistingSheaf (A.obj.gradedSectionsGrading i.1) 0)
      (relativeProjTwistChartIso A 0 i).hom =
    (A.obj.relativeProjTwistingSheafGlueData 0).π ⟨i.1, i.2⟩ :=
  relativeProjTwistChartIso_mate A 0 i

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
