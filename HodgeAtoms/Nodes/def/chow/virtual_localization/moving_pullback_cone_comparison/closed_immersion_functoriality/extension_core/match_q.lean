module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.apply_q
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.top_cancel
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

attribute [local instance] etaleSite_hasPullbacks

theorem coneSpecialization_matchQ {U T : Scheme.{0}} (j : U ⟶ T)
    {F : StackInGroupoids.{0}} (hF : IsDeligneMumford F) (u : StackInGroupoids.Hom (schemeStack U) F)
    (Z : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    {Y C : DifferentialStackModules F} (α : Y ⟶ C) (t : Y.val.obj (op Z)) :
    letI hU : IsDeligneMumford (schemeStack U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    letI R := structureSheafCommRing (schemeStack U).toSchPseudofunctor
    letI G := inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 U)) hU hU
    letI H := Sheaf.modulePullback.{1} R R G
    letI trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    letI O := (zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U
      trivialChart.v trivialChart.isEtale).obj ⊤
    letI eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U
    letI uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    letI P := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism u hF hU)
    ∀ (M N : SheafOfModules.{1} (ringCatSheaf R))
      (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback j).obj j.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf U N)
      (pt : (sectionPairPresheaf u Z hF hU).obj (op O))
      (γ : P.obj Y ⟶ M) (q : M ⟶ P.obj C) (μ : P.obj C ⟶ N)
      (b : H.obj M ⟶ N) (d : M ⟶ H.obj M)
      (v : (sectionPairPresheaf (schemeStackMap (𝟙 U)) O hU hU).obj (op O))
      (_hv : ∀ x : M.val.obj (op O), d.val.app (op O) x =
        etaleSectionPullbackPub (schemeStackMap (𝟙 U)) hU hU M O O v x)
      (x : (schemeEtaleZariskiModulePresheaf U M).obj (op ⊤))
      (a σ : Γ(j.ker.sheaf, ⊤)),
      γ ≫ q = P.map α → q ≫ μ = d ≫ b →
      γ.val.app (op O) (etaleSectionPullbackPub u hF hU Y Z O pt t) =
        (uD.hom.app M).hom.app (op (AsSmall.equiv.functor.obj ⊤)) x →
      HEq (r.hom.app (op ⊤) (ULift.up (j.pullbackSections j.ker.sheaf ⊤ a)))
        (chartMateSection (𝟙 U) ((Sheaf.modulePullbackDirectImageAdjunction _ _ G).homEquiv M N b) ⊤ x) →
      μ.val.app (op O) (etaleSectionPullbackPub u hF hU C Z O pt (α.val.app (op Z) t)) =
        cast (etaleZariskiDirectImage_obj_eq_top U N ⊤)
          (r.hom.app (op ⊤) (ULift.up (j.pullbackSections j.ker.sheaf ⊤ σ))) →
      j.pullbackSections j.ker.sheaf ⊤ a = j.pullbackSections j.ker.sheaf ⊤ σ := by
  intro M N r pt γ q μ b d v hv x a σ hγ hq hx ha hσ
  let y := r.hom.app (op ⊤) (ULift.up (j.pullbackSections j.ker.sheaf ⊤ a))
  let y' := r.hom.app (op ⊤) (ULift.up (j.pullbackSections j.ker.sheaf ⊤ σ))
  have hb := coneSpecialization_projectionValue U M N b d v hv x y (eq_of_heq ha.symm)
  have h := coneSpecialization_applyQ hF _ u Z _ pt α t γ q μ d b hγ hq _ _ _ hx hb hσ
  have hm := ((PresheafOfModules.evaluation U.ringCatSheaf.obj (op ⊤)).mapIso r).toLinearEquiv.injective
  exact ULift.up.inj (@hm (ULift.up (j.pullbackSections j.ker.sheaf ⊤ a))
    (ULift.up (j.pullbackSections j.ker.sheaf ⊤ σ)) (coneSpecialization_topCancel U N y y' h))

end HodgeAtoms
