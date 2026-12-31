module
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit_property
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_iso
import all HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.unit_property

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

theorem relativeProjTwistingSheafUnitAgreesOnCharts_iff
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (one : 𝟙_ (A.obj.relativeProj).Modules ⟶ A.obj.relativeProjTwistingSheaf 0) :
    relativeProjTwistingSheafUnitAgreesOnCharts A one ↔
      ∀ i : S.affineOpens,
        let f : Proj (A.obj.gradedSectionsGrading i.1) ⟶ A.obj.relativeProj :=
          CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor ⟨i.1, i.2⟩
        (Scheme.Modules.pullback f).map one ≫ (relativeProjTwistChartIso A 0 i).hom =
          (Scheme.Modules.pullbackObjUnitIso f).hom ≫
            (Proj.unitIsoTwistingSheafZero (A.obj.gradedSectionsGrading i.1)).hom := by
  rfl

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
