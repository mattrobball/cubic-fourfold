module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A basic pullback section is the evaluation of its adjunction-unit
evaluation morphism at the section pair. -/
theorem stackFiniteLocallyFree_etalePullbackBasicSection_eq_eval
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' F V s W p =
      (stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans g hX hX' F V s).hom.app
        (op W) p := by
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
  exact apply10_eq stackFiniteLocallyFree_etalePullbackBasicSection_def.{u}

end HodgeAtoms.Stack
