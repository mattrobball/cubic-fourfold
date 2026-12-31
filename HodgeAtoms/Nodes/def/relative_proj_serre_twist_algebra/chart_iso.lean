module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.chart_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.graded_algebra_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.sections

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- The canonical chart isomorphism, as the pullback transpose of the gluing projection onto the
chart; it is invertible by TauCeti's `isIso_restrictGluedHom`. It is deliberately not written as
`restrictFunctorIsoPullback` followed by `restrictRelativeProjTwistingSheafIso`: that term
elaborates, but the proof that its map is this transpose exceeds the kernel and memory limits. -/
noncomputable def relativeProjTwistChartIso
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (n : ℤ) (i : S.affineOpens) :
    (Scheme.Modules.pullback
      (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor
        ⟨i.1, i.2⟩)).obj (A.obj.relativeProjTwistingSheaf n) ≅
      Proj.twistingSheaf (A.obj.gradedSectionsGrading i.1) n := by
  let U : S.AffineZariskiSite := ⟨i.1, i.2⟩
  exact @asIso _ _ _ _ (((Scheme.Modules.pullbackPushforwardAdjunction (CategoryTheory.Limits.colimit.ι A.obj.relativeProjGluingData.functor U)).homEquiv
    (A.obj.relativeProjTwistingSheaf n)
    (Proj.twistingSheaf (A.obj.gradedSectionsGrading U.toOpens) n)).symm
    ((A.obj.relativeProjTwistingSheafGlueData n).π U))
    (relativeProjTwistChartProjection_isIso A n U)

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
