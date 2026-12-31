module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.relativeProj_chart_twistIso_unit_cover

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- If `β` is the chart restriction isomorphism for `𝒪(1)` over `U` in the form of
`relativeProj_chart_twistIso_hom`, then its transpose under the chart
pullback-pushforward adjunction is the gluing projection. -/
@[blueprint "HodgeAtoms.Stack.relativeProj_chart_twistIso_unit"]
theorem relativeProj_chart_twistIso_unit
    {T : Scheme.{u}} (A : CommMon (GradedObject ℕ T.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (U : T.AffineZariskiSite)
    [IsOpenImmersion (A.relativeProjCover.f U)]
    (β : (Scheme.Modules.pullback (A.relativeProjCover.f U)).obj
        (A.relativeProjTwistingSheaf 1) ≅
      Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1)
    (hβ_hom : β.hom =
      (Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).inv.app
          (A.relativeProjTwistingSheaf 1) ≫
        (Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).hom.app
          (A.relativeProjTwistingSheaf 1) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).homEquiv
            (A.relativeProjTwistingSheaf 1)
            (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1)).symm
          ((A.relativeProjTwistingSheafGlueData 1).π U)) :
    (Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).unit.app
        (A.relativeProjTwistingSheaf 1) ≫
      (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map β.hom =
    (A.relativeProjTwistingSheafGlueData 1).π U := by
  have hcancel : (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map ((Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).inv.app (A.relativeProjTwistingSheaf 1)) ≫
        (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map ((Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).hom.app (A.relativeProjTwistingSheaf 1)) = 𝟙 _ :=
    congrArg (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map (Iso.inv_hom_id_app (Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)) (A.relativeProjTwistingSheaf 1))
  have hcalc : (Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).unit.app (A.relativeProjTwistingSheaf 1) ≫ (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map β.hom =
      (Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).unit.app (A.relativeProjTwistingSheaf 1) ≫ (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map (((((Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U))).homEquiv (A.relativeProjTwistingSheaf 1) (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1)).symm ((A.relativeProjTwistingSheafGlueData 1).π U))) := by
    calc
      (Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).unit.app (A.relativeProjTwistingSheaf 1) ≫ (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map β.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).unit.app (A.relativeProjTwistingSheaf 1) ≫
          (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map ((Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).inv.app (A.relativeProjTwistingSheaf 1)) ≫
          (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map ((Scheme.Modules.restrictFunctorIsoPullback (A.relativeProjCover.f U)).hom.app (A.relativeProjTwistingSheaf 1)) ≫
          (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map (((((Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U))).homEquiv (A.relativeProjTwistingSheaf 1) (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1)).symm ((A.relativeProjTwistingSheafGlueData 1).π U))) := by
        exact congrArg (fun t => (Scheme.Modules.pullbackPushforwardAdjunction
            (A.relativeProjCover.f U)).unit.app (A.relativeProjTwistingSheaf 1) ≫ t)
          (Eq.trans (congrArg (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map hβ_hom)
            (Eq.trans (CategoryTheory.Functor.map_comp _ _ _)
              (congrArg _ (CategoryTheory.Functor.map_comp _ _ _))))
      _ = (Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).unit.app (A.relativeProjTwistingSheaf 1) ≫ (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map (((((Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U))).homEquiv (A.relativeProjTwistingSheaf 1) (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1)).symm ((A.relativeProjTwistingSheafGlueData 1).π U))) := by
        have h := congrArg (fun t => (Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U)).unit.app (A.relativeProjTwistingSheaf 1) ≫ t ≫ (Scheme.Modules.pushforward (A.relativeProjCover.f U)).map (((((Scheme.Modules.pullbackPushforwardAdjunction (A.relativeProjCover.f U))).homEquiv (A.relativeProjTwistingSheaf 1) (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) 1)).symm ((A.relativeProjTwistingSheafGlueData 1).π U)))) hcancel
        simp only [Category.assoc, Category.id_comp] at h
        exact h
  exact Eq.trans hcalc (relativeProj_chart_twistIso_unit_cover A U)

end HodgeAtoms.Stack
