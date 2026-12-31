module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift3
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_cast

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pointwise naturality of the unit of the module pullback/direct image adjunction. -/
theorem sheafOfModules_unit_naturality_apply
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u + 1}}
    {D : Type (u + 2)} [Category.{u + 1} D]
    {F : SheafOfModules.{u + 1} R ⥤ D} {G : D ⥤ SheafOfModules.{u + 1} R}
    (adj : F ⊣ G) {A B : SheafOfModules.{u + 1} R} (c : A ⟶ B)
    (U : Cᵒᵖ)
    (t : ((SheafOfModules.toSheaf R ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})).obj A).obj.obj U) :
    ((G.map (F.map c)).val.app U).hom (((adj.unit.app A).val.app U) t) =
      ((adj.unit.app B).val.app U) ((c.val.app U).hom t) :=
  (congrArg (fun k : A ⟶ G.obj (F.obj B) => (k.val.app U) t) (adj.unit.naturality c)).symm

/-- Pointwise naturality of the unit of the module pullback/direct image adjunction,
in direct-image/pullback functor form. -/
theorem sheafOfModules_unit_naturality_apply_pullback
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))}
    (c : A ⟶ B) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (t : ((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A).obj.obj
      (op V)) :
    (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
        ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).map c)).val.app (op V)).hom
        ((((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).unit.app A).val.app (op V)).hom t) =
      ((((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).unit.app B).val.app (op V)).hom
        ((c.val.app (op V)).hom t)) :=
  sheafOfModules_unit_naturality_apply _ c (op V) t

/-- Compatibility of scalar-restricted étale morphisms with transported sections. -/
theorem etalePullbackBasicSection_map_sec
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M N : StackFiniteLocallyFreeModule X)
    (ψ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V))
    (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier V))
    (ht : (ψ.val.app (op V)).hom (stackFiniteLocallyFree_toEtaleSection M (op V) s) =
      stackFiniteLocallyFree_toEtaleSection N (op V) t) :
    (((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map ψ).val.app
        (op V)).hom
      (cast (restrictScalars_etale_obj_eq hX M (op V)).symm
        (stackFiniteLocallyFree_toEtaleSection M (op V) s)) =
      cast (restrictScalars_etale_obj_eq hX N (op V)).symm
        (stackFiniteLocallyFree_toEtaleSection N (op V) t) :=
    (sheafOfModules_restrictScalars_map_app_cast (structureSheafComparison X).hom ψ (op V)
      (restrictScalars_etale_obj_eq hX M (op V)) (restrictScalars_etale_obj_eq hX N (op V))
      (stackFiniteLocallyFree_toEtaleSection M (op V) s)).trans (congrArg _ ht)

/-- Pointwise compatibility of the adjunction unit with a morphism of étale modules,
after transporting sections to restricted scalars. -/
theorem etalePullbackBasicSection_map_unit
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M N : StackFiniteLocallyFreeModule X)
    (ψ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V))
    (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier V))
    (ht : (ψ.val.app (op V)).hom (stackFiniteLocallyFree_toEtaleSection M (op V) s) =
      stackFiniteLocallyFree_toEtaleSection N (op V) t) :
    (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
        ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).map
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map ψ))).val.app
        (op V)).hom
        ((((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale M))).val.app (op V)).hom
          (cast (restrictScalars_etale_obj_eq hX M (op V)).symm
            (stackFiniteLocallyFree_toEtaleSection M (op V) s))) =
      ((((Sheaf.modulePullbackDirectImageAdjunction
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hX')).unit.app
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale N))).val.app (op V)).hom
        (cast (restrictScalars_etale_obj_eq hX N (op V)).symm
          (stackFiniteLocallyFree_toEtaleSection N (op V) t))) := by
  exact (sheafOfModules_unit_naturality_apply_pullback g hX hX' _ V _).trans (congrArg _
    (etalePullbackBasicSection_map_sec g hX hX' M N ψ V s t ht))

/-- Naturality of basic pullback sections under any small étale morphism `ψ`. -/
theorem etalePullbackBasicSection_map
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M N : StackFiniteLocallyFreeModule X)
    (ψ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V))
    (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier V))
    (ht : (ψ.val.app (op V)).hom (stackFiniteLocallyFree_toEtaleSection M (op V) s) =
      stackFiniteLocallyFree_toEtaleSection N (op V) t)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    (((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hX')).map
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map ψ)).val.app
        (op W)).hom
        (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' M V s W p) =
      stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' N V t W p := by
  rw [stackFiniteLocallyFree_etalePullbackBasicSection_eq_cast g hX hX' M V s W p,
    stackFiniteLocallyFree_etalePullbackBasicSection_eq_cast g hX hX' N V t W p,
    etaleDirectImageCastEval_transpose_gen g hX hX'
      ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hX')).map
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map ψ)) V _ W p]
  exact congrArg (etaleDirectImageCastEval g hX hX' V · W p)
    (etalePullbackBasicSection_map_unit g hX hX' M N ψ V s t ht)

end HodgeAtoms.Stack
