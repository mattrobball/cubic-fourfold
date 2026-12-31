module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Cast-evaluation of a direct-image section at a section pair, for a
variable module sheaf: transport the section along the section-pair type
identification and evaluate at the pair. -/
def etaleDirectImageCastEval
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {A : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj
      (op V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    A.val.obj (op W) :=
  (cast (inducedEtaleDirectImage_obj_eq g hX hX' A (op V)) t).hom.app (op W) p

/-- Adjunction-unit evaluation of a section on the section-pair sheaf. -/
@[blueprint "etale_pullback_basic_section_eval"]
def stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V)) :
    ((sectionPairFunctor g hX hX').obj V ⟶
      (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale F)))) :=
  let M := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
    (stackFiniteLocallyFree_toEtale F)
  let adj := Sheaf.modulePullbackDirectImageAdjunction
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing X'.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hX hX')
  let sV : M.val.obj (op V) :=
    cast (restrictScalars_etale_obj_eq hX F (op V)).symm
      (stackFiniteLocallyFree_toEtaleSection F (op V) s)
  let t := (adj.unit.app M).val.app (op V) sV
  cast (inducedEtaleDirectImage_obj_eq g hX hX'
      ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj M)
      (op V)) t

/-- A basic pullback section evaluates the adjunction unit on a given section pair. -/
@[blueprint "etale_pullback_basic_section"]
def stackFiniteLocallyFree_etalePullbackBasicSection
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale F))).val.obj (op W) :=
  (stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans g hX hX' F V s).hom.app
    (op W) p

/-- Restricting a basic pullback section amounts to restricting its section pair. -/
@[blueprint "etale_pullback_basic_section_map"]
theorem stackFiniteLocallyFree_etalePullbackBasicSection_restrict
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    {W W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W' ⟶ W)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V)) :
    let M := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale F))
    let P := ((sectionPairFunctor g hX hX').obj V).obj
    let Q := ((SheafOfModules.toSheaf _ ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj M).obj
    let η := (stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans g hX hX' F V s).hom
    η.app (op W) ≫ Q.map f.op = P.map f.op ≫ η.app (op W') := by
  intro M P Q η
  exact (η.naturality f.op).symm

/-- Cast-evaluation commutes with direct image of a map, for a variable module. -/
theorem etaleDirectImageCastEval_transpose_gen
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') : ∀ {A B : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
      (c : A ⟶ B) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj
        (op V))
      (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)),
      c.val.app (op W) (etaleDirectImageCastEval g hX hX' V t W p) =
        etaleDirectImageCastEval g hX hX' V
          ((((Sheaf.moduleDirectImage
              (inducedEtaleRingedToposMorphism g hX hX')).map c).val.app (op V)).hom t) W p := by
  have hcast_apply : ∀ {α β γ : Type (u + 1)} (h : α = β) (f : β → γ) (g' : α → γ),
      HEq f g' → ∀ a : α, f (cast h a) = g' a := by
    intro α β γ h f g' hfg a
    cases h
    simp only [eq_of_heq hfg, cast_eq]
  have hmap_gen : ∀ {A B : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
      (c : A ⟶ B) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj
        (op V)),
      (show (sectionPairFunctor g hX hX').obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B from
        (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map c).val.app
          (op V)).hom t) =
      (show (sectionPairFunctor g hX hX').obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A from
        t) ≫ (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).map c := by
      intro A B c V t
      refine (Sheaf.moduleDirectImage_map_app
        (inducedEtaleRingedToposMorphism g hX hX') c (op V) t).trans ?_
      delta inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism f_u
      dsimp only
      exact rfl

  intro A B c V t W p
  delta etaleDirectImageCastEval
  have h1 := congrArg (fun η => η.hom.app (op W) p) (hmap_gen c V t)
  have h2 : ((show (sectionPairFunctor g hX hX').obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A from
          t) ≫
      (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).map c).hom.app
        (op W) p =
      c.val.app (op W)
        ((show (sectionPairFunctor g hX hX').obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A from
            t).hom.app (op W) p) := rfl
  have h3 : (cast (inducedEtaleDirectImage_obj_eq g hX hX' B (op V))
        ((((Sheaf.moduleDirectImage
            (inducedEtaleRingedToposMorphism g hX hX')).map c).val.app (op V)).hom
          t)).hom.app (op W) p =
      (show (sectionPairFunctor g hX hX').obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B from
        ((((Sheaf.moduleDirectImage
            (inducedEtaleRingedToposMorphism g hX hX')).map c).val.app (op V)).hom
          t)).hom.app (op W) p :=
    hcast_apply
      (inducedEtaleDirectImage_obj_eq g hX hX' B (op V) :
        ((((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj B).val.obj
          (op V) : Type (u + 1)) =
        ((sectionPairFunctor g hX hX').obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B)))
      (fun η => η.hom.app (op W) p)
      (fun a => (show (sectionPairFunctor g hX hX').obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B from
            a).hom.app (op W) p)
      HEq.rfl _
  have h4 : (cast (inducedEtaleDirectImage_obj_eq g hX hX' A (op V)) t).hom.app (op W) p =
      (show (sectionPairFunctor g hX hX').obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A from
          t).hom.app (op W) p :=
    hcast_apply
      (inducedEtaleDirectImage_obj_eq g hX hX' A (op V) :
        ((((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj
          (op V) : Type (u + 1)) =
        ((sectionPairFunctor g hX hX').obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A)))
      (fun η => η.hom.app (op W) p)
      (fun a => (show (sectionPairFunctor g hX hX').obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A from
            a).hom.app (op W) p)
      HEq.rfl t
  exact (congrArg (c.val.app (op W)) h4).trans (h2.symm.trans (h1.symm.trans h3.symm))


end HodgeAtoms.Stack
