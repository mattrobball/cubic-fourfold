module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))




variable {r : ℕ} (hF : EtaleModuleHasRank F r)



/-- The lifted comparison is the composite of its five named maps: the inverse native pullback
comparison, the pullback of the native-lift isomorphism at the target, the module mate of the
Zariski–étale square, the direct image of the inverse ordinary étale pullback comparison, and
the inverse native-lift isomorphism at the source. -/
theorem projectiveBundleLiftedComparison_eq :
    ∀ {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x)
      (sq : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)
          (etaleZariskiRingedToposMorphism x'.base))
        (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x.base)
          (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
            (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)))),
      projectiveBundleLiftedComparison hY F hF a sq =
        ((asIso (nativeZariskiLift_pullback a.base)).inv.app
            (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj ≫
          (Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)).map
            (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x)).hom ≫
          (projectiveBundleZariskiBaseChange a.base sq).app
            (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x)) ≫
          (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism x'.base)).map
            (projectiveBundleEtaleBaseChange hY F a).inv ≫
          (projectiveBundleTestModule_liftIso hY F hF (projectiveBundlePoint x')).inv :
          (nativeZariskiModuleLift x'.base).obj
              ((Scheme.Modules.pullback a.base).obj
                (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj) ⟶
            (nativeZariskiModuleLift x'.base).obj
              (projectiveBundleTestModule hY F hF (projectiveBundlePoint x')).obj) := by
  intro x' x a sq
  simp only [projectiveBundleLiftedComparison, liftedZariskiComparison]

/-- Pointwise mate criterion for `projectiveBundleZariskiBaseChange`: at a module `E` where
the unit at `T'` (étale-to-Zariski adjunction of `T'`) at the pullback along `g` to `T'` of
the direct image of `E` to the Zariski site of `T` is invertible and the counit at `T` for `E`
is invertible, the mate component at `E` is invertible. -/
theorem projectiveBundleZariskiBaseChange_app_isIso_of_unit_counit {T' T : Scheme.{u}} (g : T' ⟶ T)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (etaleZariskiRingedToposMorphism T'))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T)
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T'))))
    {E : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))}
    (hunit : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism T')).unit.app
      ((Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj E))))
    (hcounit : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism T)).counit.app E)) :
    IsIso ((projectiveBundleZariskiBaseChange g sq).app E) := by
  haveI := hunit
  haveI := hcounit
  simp only [projectiveBundleZariskiBaseChange]
  simp only [CategoryTheory.mateEquiv_apply, NatTrans.comp_app, Functor.comp_obj, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp]
  infer_instance


/-- The comparison of the ordinary small étale pullbacks along an arrow between test
objects is the test-pullback identification, then the module-pullback two-cell and
composition comparisons for the point modification and the scheme-stack map, then the
induced module pullback of the inverse test-pullback identification at the target. -/
theorem projectiveBundleEtaleBaseChange_def {x' x : Y.toSchPseudofunctor.CoGrothendieck}
    (a : x' ⟶ x) :
    projectiveBundleEtaleBaseChange hY F a =
      projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x') ≪≫
        (Sheaf.modulePullbackTwoIso.{u + 1}
          ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford x'.base)
              (projectiveBundlePointIso a)).trans
            (etaleRingedToposCompositionIso (projectiveBundlePoint x)
              (schemeStackMap a.base) hY (schemeStack_isDeligneMumford x.base)
              (schemeStack_isDeligneMumford x'.base))) ≪≫
          Sheaf.modulePullbackCompIso.{u + 1}
            (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
              (schemeStack_isDeligneMumford x.base))
            (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
              (schemeStack_isDeligneMumford x.base)
              (schemeStack_isDeligneMumford x'.base))).app
          ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F) ≪≫
        (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
          (schemeStack_isDeligneMumford x.base)
          (schemeStack_isDeligneMumford x'.base))).mapIso
          (projectiveBundleTestEtalePullbackIso hY F (projectiveBundlePoint x)).symm := by
  rfl

/-- The Zariski base-change mate is the mate, under the module pullback-direct image
adjunctions along the etale-to-Zariski changes, of the hom component of the pullback
square built from the given ringed 2-cell. -/
theorem projectiveBundleZariskiBaseChange_eq_mate {T' T : Scheme.{u}} (g : T' ⟶ T)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (etaleZariskiRingedToposMorphism T'))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T)
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')))) :
    projectiveBundleZariskiBaseChange g sq =
      mateEquiv
        (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T))
        (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism T'))
        (HodgeAtoms.SchemeEtaleZariski.schemeCurveIndexPullbackSquare g sq).hom := by
  simp only [projectiveBundleZariskiBaseChange]

end HodgeAtoms.Stack
