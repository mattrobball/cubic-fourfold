module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.graded_algebra_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.sections

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- The projection of the glued twist to a chart is adjoint to an isomorphism on
pullback to the chart. -/
@[blueprint "relative_proj_twist_chart_projection_isIso"]
theorem relativeProjTwistChartProjection_isIso
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (n : ℤ) (U : S.AffineZariskiSite) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U)).homEquiv
      (A.obj.relativeProjTwistingSheaf n)
      (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.toOpens) n)).symm
      ((A.obj.relativeProjTwistingSheafGlueData n).π U)) := by
  have h := (A.obj.relativeProjTwistingSheafGlueData n).isIso_restrictGluedHom
    (A.obj.bijective_relativeProjTwistingSheafGlueData_map_app n) U
  rw [TauCeti.ModulesGlueData.restrictGluedHom_eq,
    ← Scheme.Modules.restrictFunctorIsoPullback_hom_app_comp_homEquiv_symm] at h
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    ((Scheme.Modules.restrictFunctorIsoPullback (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U)).hom.app _) _
    (NatIso.hom_app_isIso (Scheme.Modules.restrictFunctorIsoPullback
      (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U)) _) h

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra
