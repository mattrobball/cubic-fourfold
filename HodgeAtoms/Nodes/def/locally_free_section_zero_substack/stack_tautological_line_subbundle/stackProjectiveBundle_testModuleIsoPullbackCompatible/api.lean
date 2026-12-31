module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

theorem nativeZariskiModuleLiftDesc_def {T : Scheme.{u}} (M : T.Modules)
    (N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1))
    (f : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift T).obj M ⟶
      (PresheafOfModules.restrictScalars (𝟙 _)).obj N.val) :
    nativeZariskiModuleLiftDesc M N f =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf
          (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj)).homEquiv
        ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift T).obj M) N).symm f := by
  rfl

theorem stackFiniteLocallyFree_pullbackEtale_def {S : Scheme.{u}}
    (Y : StackOver S) (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackEtale Y F x =
      (SheafOfModules.restrictScalars
        (structureSheafComparison (schemeStack x.base)).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) F)) := by
  rfl

theorem stackFiniteLocallyFree_pullbackEtaleDirectImage_def {S : Scheme.{u}}
    (Y : StackOver S) (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackEtaleDirectImage Y F x =
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).obj
        (stackFiniteLocallyFree_pullbackEtale Y F x) := by
  rfl

theorem stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_def {S : Scheme.{u}}
    (Y : StackOver S) (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y F x =
      nativeZariskiModuleLiftDesc (F.pullback x).obj
        (stackFiniteLocallyFree_pullbackEtaleDirectImage Y F x)
        (stackFiniteLocallyFree_liftPullbackToEtalePreMap Y F x) := by
  rfl

theorem stackFiniteLocallyFree_liftPullbackToEtalePreMap_app {S : Scheme.{u}}
    (Y : StackOver S) (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (U : (AsSmall.{u + 1} x.base.Opens)ᵒᵖ)
    (s : ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj
      (F.pullback x).obj).obj U) :
    (stackFiniteLocallyFree_liftPullbackToEtalePreMap Y F x).app U s =
      stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y F x U s := by
  have laws := stackFiniteLocallyFree_liftPullbackToEtalePreMap_laws Y F x
  exact presheafOfModules_mkHom_app_apply _ _
    (stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y F x) laws.1 laws.2.1 laws.2.2 U s

theorem stackFiniteLocallyFree_liftPullbackToEtaleAppFun_def {S : Scheme.{u}}
    (Y : StackOver S) (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (U : (AsSmall.{u + 1} x.base.Opens)ᵒᵖ)
    (s : ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj
      (F.pullback x).obj).obj U) :
    stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y F x U s =
      let T := x.base
      let F_T := stackFiniteLocallyFree_pullback (projectiveBundlePoint x) F
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      let G := zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale
      let V : T.Opens := AsSmall.equiv.inverse.obj U.unop
      let etSec : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F_T.carrier (G.obj V)) :=
        ⟨fun j =>
          let h_j : j.1.unop ⟶ T := pt (yoneda.obj T) (etaleElemToCoGroth (G.obj V) j).fiber
          let a_j : (Pseudofunctor.CoGrothendieck.map (projectiveBundlePoint x)).obj
              (etaleElemToCoGroth (G.obj V) j) ⟶ x :=
            Pseudofunctor.CoGrothendieck.cartesianLift x.fiber h_j
          let pbSec := h_j.pullbackSectionsLE (F.pullback x).obj V ⊤
            (zariskiRestriction_elem_preimage_top T V j) s.down
          ((F.pullbackIso x).inv.app (op (Over.mk a_j)) pbSec :
            (etaleSectionsFunctor F_T.carrier (G.obj V)).obj j),
          fun {_ _} a => stackFiniteLocallyFree_liftPullbackToEtaleSection_compat Y F x U s a⟩
      cast (etaleZariskiDirectImage_obj_eq Y F x U).symm
        (stackFiniteLocallyFree_toEtaleSection F_T (op (G.obj V)) etSec) := by
  rfl

theorem stackFiniteLocallyFree_pullbackEtaleDirectImage_map_cast {S : Scheme.{u}}
    (Y : StackOver S) {M₀ M₁ : StackFiniteLocallyFreeModule Y.X}
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (fEt : (SheafOfModules.restrictScalars
        (structureSheafComparison (schemeStack x.base)).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M₀)) ⟶
      (SheafOfModules.restrictScalars
        (structureSheafComparison (schemeStack x.base)).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M₁)))
    (Uop : (AsSmall.{u + 1} x.base.Opens)ᵒᵖ)
    (y0 : ((SheafOfModules.restrictScalars
        (structureSheafComparison (schemeStack x.base)).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M₀))).val.obj
      (op (zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
        ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.v
        ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object.isEtale
        |>.obj (AsSmall.equiv.inverse.obj Uop.unop)))) :
    ((eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₀ x) ≫
        (Sheaf.moduleDirectImage
          (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
          (eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₀ x) ≫ fEt ≫
            eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₁ x).symm) ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₁ x).symm).val.app Uop).hom
      (cast (etaleZariskiDirectImage_obj_eq Y M₀ x Uop).symm y0) =
      cast (etaleZariskiDirectImage_obj_eq Y M₁ x Uop).symm ((fEt.val.app _).hom y0) := by
  rfl

theorem stackProjectiveBundle_etalePullbackToLiftPullback_def {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    letI := stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_isIso Y F x
    stackProjectiveBundle_etalePullbackToLiftPullback Y hY F x =
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
        ((projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale F)
            (projectiveBundlePoint x)).hom ≫
          stackFiniteLocallyFree_etalePullbackComparison (projectiveBundlePoint x) hY
            (schemeStack_isDeligneMumford x.base) F ≫
          eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y F x).symm) ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y F x).symm ≫
        inv (stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y F x) := by
  rw [stackProjectiveBundle_etalePullbackToLiftPullback_eq]
  congr 1

/-- `stackFiniteLocallyFree_pullbackEtaleDirectImage` unfolds `stackFiniteLocallyFree_pullbackEtale`
inline. -/
theorem stackFiniteLocallyFree_pullbackEtaleDirectImage_eq {S : Scheme.{u}}
    (Y : StackOver S) (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackEtaleDirectImage Y F x =
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).obj
        ((SheafOfModules.restrictScalars
          (structureSheafComparison (schemeStack x.base)).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) F))) := by
  rw [stackFiniteLocallyFree_pullbackEtaleDirectImage_def,
    stackFiniteLocallyFree_pullbackEtale_def]

/-- Post-composing `stackProjectiveBundle_etalePullbackToLiftPullback` with
`stackFiniteLocallyFree_liftPullbackToEtaleDirectImage` yields the direct image of the
test-pullback identification followed by the ordinary étale pullback comparison. -/
theorem stackProjectiveBundle_etalePullbackToLiftPullback_comp_lift
    {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    stackProjectiveBundle_etalePullbackToLiftPullback Y hY F x ≫
        stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y F x =
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
          ((projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale F)
              (projectiveBundlePoint x)).hom ≫
            stackFiniteLocallyFree_etalePullbackComparison (projectiveBundlePoint x) hY
              (schemeStack_isDeligneMumford x.base) F) ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_eq Y F x).symm := by
  have := stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_isIso Y F x
  unfold stackProjectiveBundle_etalePullbackToLiftPullback
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rfl

/-- The sheafification-adjunction transpose of `stackFiniteLocallyFree_liftPullbackToEtaleDirectImage`
is `stackFiniteLocallyFree_liftPullbackToEtalePreMap`. -/
theorem stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_homEquiv
    {S : Scheme.{u}} (Y : StackOver S) (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf
        (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1).obj)).homEquiv
      ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj (F.pullback x).obj)
      (stackFiniteLocallyFree_pullbackEtaleDirectImage Y F x)
      (stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y F x) =
    stackFiniteLocallyFree_liftPullbackToEtalePreMap Y F x := by
  unfold stackFiniteLocallyFree_liftPullbackToEtaleDirectImage nativeZariskiModuleLiftDesc
  exact Equiv.apply_symm_apply _ _

/-- Definition equation for `stackFiniteLocallyFree_liftPullbackToEtaleAppFun`: the component
function sends `s` to the cast of the étale section built from `s` over the chart at `U`. -/
theorem stackFiniteLocallyFree_liftPullbackToEtaleAppFun_eq
    {S : Scheme.{u}} (Y : StackOver S) (F : StackFiniteLocallyFreeModule Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) (U : (AsSmall.{u + 1} x.base.Opens)ᵒᵖ)
    (s : ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).obj
      (F.pullback x).obj).obj U) :
    stackFiniteLocallyFree_liftPullbackToEtaleAppFun Y F x U s =
      let T := x.base
      let F_T := stackFiniteLocallyFree_pullback (projectiveBundlePoint x) F
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      let G := zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v
        chart.isEtale
      let V : T.Opens := AsSmall.equiv.inverse.obj U.unop
      cast (etaleZariskiDirectImage_obj_eq Y F x U).symm
        (stackFiniteLocallyFree_toEtaleSection F_T (op (G.obj V))
          (⟨fun j =>
            let h_j : j.1.unop ⟶ T :=
              pt (yoneda.obj T) (etaleElemToCoGroth (G.obj V) j).fiber
            let a_j : (Pseudofunctor.CoGrothendieck.map (projectiveBundlePoint x)).obj
                (etaleElemToCoGroth (G.obj V) j) ⟶ x :=
              Pseudofunctor.CoGrothendieck.cartesianLift x.fiber h_j
            let pbSec := h_j.pullbackSectionsLE (F.pullback x).obj V ⊤
              (zariskiRestriction_elem_preimage_top T V j) s.down
            (F.pullbackIso x).inv.app (op (Over.mk a_j)) pbSec,
            fun {_ _} a => stackFiniteLocallyFree_liftPullbackToEtaleSection_compat Y F x U s a⟩ :
            ModuleCat.sectionsSubmodule (etaleSectionsFunctor F_T.carrier (G.obj V)))) :=
  stackFiniteLocallyFree_liftPullbackToEtaleAppFun_def Y F x U s

end HodgeAtoms.Stack
