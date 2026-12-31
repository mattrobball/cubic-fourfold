module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.id_transport
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

attribute [local instance] etaleSite_hasPullbacks
theorem coneSpecialization_projectionValue (U : Scheme.{0}) :
    letI hU : IsDeligneMumford (schemeStack U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    letI R := structureSheafCommRing (schemeStack U).toSchPseudofunctor
    letI G := inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 U)) hU hU
    letI H := Sheaf.modulePullback.{1} R R G
    letI trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    letI O := (zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U
      trivialChart.v trivialChart.isEtale).obj ⊤
    letI eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U
    letI uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    ∀ (M N : SheafOfModules.{1} (ringCatSheaf R))
      (b : H.obj M ⟶ N) (d : M ⟶ H.obj M)
      (v : (sectionPairPresheaf (schemeStackMap (𝟙 U)) O hU hU).obj (op O))
      (_hv : ∀ x : M.val.obj (op O), d.val.app (op O) x =
        etaleSectionPullbackPub (schemeStackMap (𝟙 U)) hU hU M O O v x)
      (x : (schemeEtaleZariskiModulePresheaf U M).obj (op ⊤))
      (y : (schemeEtaleZariskiModulePresheaf U N).obj (op ⊤)),
      chartMateSection (𝟙 U) ((Sheaf.modulePullbackDirectImageAdjunction _ _ G).homEquiv M N b) ⊤ x = y →
      b.val.app (op O) (d.val.app (op O) ((uD.hom.app M).hom.app (op (AsSmall.equiv.functor.obj ⊤)) x)) =
      (uD.hom.app N).hom.app (op (AsSmall.equiv.functor.obj ⊤)) y := by
  intro M N b d v hv x y he
  let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
  let O := (zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U
    trivialChart.v trivialChart.isEtale).obj ⊤
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying
    (SchemeEtaleZariski.etaleZariskiRingedToposMorphism U))
  have ht := chartConormalMate_top_pair (𝟙 U) M N b x y v he
  have heq := congrArg (b.val.app (op O)) (hv ((uD.hom.app M).hom.app (op (AsSmall.equiv.functor.obj ⊤)) x))
  dsimp only at ht
  with_reducible exact heq.trans ht

end HodgeAtoms.Stack
