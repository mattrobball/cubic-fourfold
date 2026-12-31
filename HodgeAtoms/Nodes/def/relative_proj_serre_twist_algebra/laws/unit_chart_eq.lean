module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit_property.api
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_iso

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

set_option profiler true in
/-- The canonical relative twisting-sheaf unit agrees with the affine degree-zero unit on
the chart over an affine open of the base, in expanded form. -/
theorem relativeProjTwistingSheafUnit_chart_eq
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (i : S.affineOpens) :
    (Scheme.Modules.pullback
      (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor
        ⟨i.1, i.2⟩)).map (relativeProjTwistingSheafUnit A) ≫
        (relativeProjTwistChartIso A 0 i).hom =
      (Scheme.Modules.pullbackObjUnitIso
        (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor
          ⟨i.1, i.2⟩)).hom ≫
        (Proj.unitIsoTwistingSheafZero (A.obj.gradedSectionsGrading i.1)).hom :=
  (relativeProjTwistingSheafUnitAgreesOnCharts_iff A
    (relativeProjTwistingSheafUnit A)).mp (relativeProjTwistingSheafUnit_agreesOnCharts A) i

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
