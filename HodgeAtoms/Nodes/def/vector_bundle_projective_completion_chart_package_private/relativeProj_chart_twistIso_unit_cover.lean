module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import HodgeAtoms.Nodes.«def».relative_proj_serre_twist_algebra.unit_map_homEquiv_symm_eq

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Transposing the gluing projection of `𝒪(1)` along a relative Proj chart, read in
the chart's twisting sheaf along the chart cover, is the gluing projection itself. -/
@[blueprint "HodgeAtoms.Stack.relativeProj_chart_twistIso_unit_cover"]
theorem relativeProj_chart_twistIso_unit_cover
    {T : Scheme.{u}} (A : CommMon (GradedObject ℕ T.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (U : T.AffineZariskiSite) :
    (Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).unit.app
        (A.relativeProjTwistingSheaf 1) ≫
      (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map
        (((Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).homEquiv
            (A.relativeProjTwistingSheaf 1)
            (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1)).symm
          ((A.relativeProjTwistingSheafGlueData 1).π U)) =
    (A.relativeProjTwistingSheafGlueData 1).π U :=
  unit_map_homEquiv_symm_eq _ _

end HodgeAtoms.Stack
