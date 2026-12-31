module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.laws.adjunction_comp_aux
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.laws.unit_mate
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.laws.unit_chart_eq

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

set_option profiler true in
/-- The canonical relative twisting-sheaf unit, composed with a chart projection in
degree zero, is the chart pushforward of the affine degree-zero unit, precomposed with
the canonical map from the unit sheaf. -/
theorem relativeProjTwistingSheafUnit_comp_pi
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (i : S.affineOpens) :
    let U : S.AffineZariskiSite := ⟨i.1, i.2⟩
    let f := CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U
    let unit := (Proj.unitIsoTwistingSheafZero (A.obj.gradedSectionsGrading U.toOpens)).hom
    relativeProjTwistingSheafUnit A ≫ (A.obj.relativeProjTwistingSheafGlueData 0).π U =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward f).map unit := by
  have h := pullbackPushforwardAdjunction_unit_comp_eq
    (relativeProjTwistChartIso_zero_mate_expanded A i)
    (relativeProjTwistingSheafUnit_chart_eq A i)
  exact h

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
