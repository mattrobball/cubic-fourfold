module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The chart restriction isomorphism for `𝒪(1)` over an affine open `U`, as a composite
of the restriction-pullback comparison and TauCeti's chart isomorphism, is the transpose
of the gluing projection under the pullback-pushforward adjunction of the chart. -/
@[blueprint "HodgeAtoms.Stack.relativeProj_chart_twistIso_hom"]
theorem relativeProj_chart_twistIso_hom
    {T : Scheme.{u}} (A : CommMon (GradedObject ℕ T.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (U : T.AffineZariskiSite)
    [IsOpenImmersion (A.relativeProjCover.f U)] :
    ((Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).symm.app
        (A.relativeProjTwistingSheaf 1) ≪≫
      A.restrictRelativeProjTwistingSheafIso 1 U).hom =
    (Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).inv.app
        (A.relativeProjTwistingSheaf 1) ≫
      (Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).hom.app
        (A.relativeProjTwistingSheaf 1) ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).homEquiv
          (A.relativeProjTwistingSheaf 1)
          (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1)).symm
        ((A.relativeProjTwistingSheafGlueData 1).π U) := by
  change (Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).inv.app
        (A.relativeProjTwistingSheaf 1) ≫
      (A.restrictRelativeProjTwistingSheafIso 1 U).hom = _
  rw [CategoryTheory.CommMon.restrictRelativeProjTwistingSheafIso_hom,
    TauCeti.ModulesGlueData.restrictGluedHom_eq,
    ← Scheme.Modules.restrictFunctorIsoPullback_hom_app_comp_homEquiv_symm]
  congr

end HodgeAtoms.Stack
