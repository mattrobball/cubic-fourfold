module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.graded_algebra_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.sections
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- Whether a relative unit restricts to the affine degree-zero unit on every chart. -/
def relativeProjTwistingSheafUnitAgreesOnCharts
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (one : 𝟙_ (A.obj.relativeProj).Modules ⟶ A.obj.relativeProjTwistingSheaf 0) : Prop :=
  ∀ i : S.affineOpens,
    let f : Proj (A.obj.gradedSectionsGrading i.1) ⟶ A.obj.relativeProj :=
      CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor ⟨i.1, i.2⟩
    (Scheme.Modules.pullback f).map one ≫ (relativeProjTwistChartIso A 0 i).hom =
      (Scheme.Modules.pullbackObjUnitIso f).hom ≫
        (Proj.unitIsoTwistingSheafZero (A.obj.gradedSectionsGrading i.1)).hom

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
