module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A basic pullback section equals the cast-evaluation of the adjunction unit
at the section pair. -/
theorem stackFiniteLocallyFree_etalePullbackBasicSection_eq_cast
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F V s W p =
      etaleDirectImageCastEval g hX hX' V
        ((((Sheaf.modulePullbackDirectImageAdjunction
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).unit.app
            ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
              (stackFiniteLocallyFree_toEtale F))).val.app (op V)
          (cast (restrictScalars_etale_obj_eq hX F (op V)).symm
            (stackFiniteLocallyFree_toEtaleSection F (op V) s)))) W p := by
  have apply10_eq :
      ∀ {fn1 fn2 : ∀ {X X' : StackInGroupoids.{u}}
          (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
          (F : StackFiniteLocallyFreeModule X)
          (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (_s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
          (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
          (_p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)),
          ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
              (stackFiniteLocallyFree_toEtale F))).val.obj (op W)},
        @fn1 = @fn2 →
        @fn1 X X' g hX hX' F V s W p = @fn2 X X' g hX hX' F V s W p := by
    intro fn1 fn2 h
    cases h
    rfl
  have apply8_eq :
      ∀ {fn1 fn2 : ∀ {X X' : StackInGroupoids.{u}}
          (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
          (F : StackFiniteLocallyFreeModule X)
          (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (_s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V)),
          ((sectionPairFunctor g hX hX').obj V ⟶
            (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
              ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
                ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
                  (stackFiniteLocallyFree_toEtale F))))},
        @fn1 = @fn2 →
        @fn1 X X' g hX hX' F V s = @fn2 X X' g hX hX' F V s := by
    intro fn1 fn2 h
    cases h
    rfl
  have eval_step :
      ∀ {A : SheafOfModules.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
        {t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj
          (op V)}
        {η : (sectionPairFunctor g hX hX').obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A},
        η = cast (inducedEtaleDirectImage_obj_eq g hX hX' A (op V)) t →
        (η.hom.app (op W) p : A.val.obj (op W)) =
        etaleDirectImageCastEval g hX hX' V t W p := by
    intro A t η hη
    cases hη
    exact (etaleDirectImageCastEval_eq_cast g hX hX' V t W p).symm
  have h1 := apply10_eq stackFiniteLocallyFree_etalePullbackBasicSection_def.{u}
  have h2 := apply8_eq stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans_def.{u}
  have h3 := eval_step h2
  exact h1.trans h3

end HodgeAtoms.Stack
