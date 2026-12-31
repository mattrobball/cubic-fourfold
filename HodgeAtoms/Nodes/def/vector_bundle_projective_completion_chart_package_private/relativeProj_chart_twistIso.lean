module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.relativeProj_chart_twistIso_hom
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.relativeProj_chart_twistIso_unit

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Over an affine open `U`, the twisting sheaf `𝒪(1)` of the relative `Proj` restricts
along the chart `Proj (Γ(A, U)) ⟶ Proj(A)` to the chart twisting sheaf, and the chart
isomorphism is the transpose of the gluing projection. -/
@[blueprint "HodgeAtoms.Stack.relativeProj_chart_twistIso"]
theorem relativeProj_chart_twistIso
    {T : Scheme.{u}} (A : CommMon (GradedObject ℕ T.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (U : T.AffineZariskiSite) :
    ∃ β : (Scheme.Modules.pullback (A.relativeProjCover.f U)).obj
        (A.relativeProjTwistingSheaf 1) ≅
      Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1,
      (Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).unit.app
          (A.relativeProjTwistingSheaf 1) ≫
        (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map β.hom =
      (A.relativeProjTwistingSheafGlueData 1).π U := by
  haveI : IsOpenImmersion (A.relativeProjCover.f U) :=
    A.isOpenImmersion_relativeProjCover_f U
  exact ⟨(Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).symm.app
        (A.relativeProjTwistingSheaf 1) ≪≫
      A.restrictRelativeProjTwistingSheafIso 1 U,
    relativeProj_chart_twistIso_unit A U _ (relativeProj_chart_twistIso_hom A U)⟩

end HodgeAtoms.Stack
