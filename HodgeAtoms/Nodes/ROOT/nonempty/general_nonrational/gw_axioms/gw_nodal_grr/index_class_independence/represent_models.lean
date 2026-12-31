module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_to_stack_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])

/-- Zariski models and compatible transitions for a finite locally free module on the small
étale site of a Deligne–Mumford stack, together with the étale compatibility of the chosen
transition morphisms. -/
structure RepresentModels {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M0 : SheafOfModules.{u+1} (Oet[X])) (hM0 : SheafOfModules.isFiniteLocallyFree (Oet[X]) M0) where
  F0 : ∀ y : X.toSchPseudofunctor.CoGrothendieck, y.base.Modules
  hF0 : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
    Scheme.Modules.isFiniteLocallyFree y.base (F0 y)
  eta : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
    (SchemeEtaleZariski.nativeZariskiModuleLift y.base).obj (F0 y) ≅
      (Sheaf.moduleDirectImage (SchemeEtaleZariski.etaleZariskiRingedToposMorphism y.base)).obj
        ((dmModulePullback (projectiveBundlePoint y) hX
          (schemeStack_isDeligneMumford y.base)).obj M0)
  e : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
    (normalChartEtaleModule y.base).obj (F0 y) ≅
      (dmModulePullback (projectiveBundlePoint y) hX
        (schemeStack_isDeligneMumford y.base)).obj M0
  he : ∀ y : X.toSchPseudofunctor.CoGrothendieck, (e y).hom =
    (Sheaf.modulePullback _ _
      (SchemeEtaleZariski.etaleZariskiRingedToposMorphism y.base)).map (eta y).hom ≫
      (Sheaf.modulePullbackDirectImageAdjunction _ _
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism y.base)).counit.app
        ((dmModulePullback (projectiveBundlePoint y) hX
          (schemeStack_isDeligneMumford y.base)).obj M0)
  tr : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y),
    (FiniteLocallyFreeSheaf.pullback γ.base).obj ⟨F0 y, hF0 y⟩ ≅ ⟨F0 y', hF0 y'⟩
  hid : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
    tr (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app ⟨F0 y, hF0 y⟩
  hcomp : ∀ {y'' y' y : X.toSchPseudofunctor.CoGrothendieck}
      (a : y'' ⟶ y') (b : y' ⟶ y),
    tr (a ≫ b) =
      ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app ⟨F0 y, hF0 y⟩ ≪≫
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (tr b)) ≪≫ tr a
  phi : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y),
    (Scheme.Modules.pullback γ.base).obj (F0 y) ⟶ F0 y'
  htr : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y),
    (tr γ).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj γ.base ⟨F0 y, hF0 y⟩) ≫ phi γ
  hphi : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y),
    (normalChartEtaleModule y'.base).map (phi γ) =
      (normalChartEtaleModulePullbackComparison γ.base).hom.app (F0 y) ≫
        (Sheaf.modulePullback _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap γ.base)
            (schemeStack_isDeligneMumford y.base)
            (schemeStack_isDeligneMumford y'.base))).map (e y).hom ≫
        (dmPointPullbackIso hX γ M0).hom ≫ (e y').inv

/-- For a finite locally free module on the small étale site of a Deligne–Mumford stack there
are Zariski models on all test schemes, isomorphisms from their étale realizations to the test
pullbacks of the module, and a compatible system of transition morphisms whose étale
realizations satisfy the comparison formula. -/
theorem exists_representModels {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M0 : SheafOfModules.{u+1} (Oet[X])) (hM0 : SheafOfModules.isFiniteLocallyFree (Oet[X]) M0) :
    Nonempty (RepresentModels hX M0 hM0) := by
  classical
  have hqc : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      SheafOfModules.isQuasicoherent (Oet[schemeStack y.base])
        ((dmModulePullback (projectiveBundlePoint y) hX
          (schemeStack_isDeligneMumford y.base)).obj M0) := by
    intro y
    have hFT' : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack y.base])
        ((dmModulePullback (projectiveBundlePoint y) hX
          (schemeStack_isDeligneMumford y.base)).obj M0) := by
      rw [HodgeAtoms.dmModulePullback_def]
      exact etalePullback_isFiniteLocallyFree hX M0 hM0 y.base (projectiveBundlePoint y)
    haveI : ((dmModulePullback (projectiveBundlePoint y) hX
        (schemeStack_isDeligneMumford y.base)).obj M0).IsLocallyFree := hFT'.1
    haveI : ((dmModulePullback (projectiveBundlePoint y) hX
        (schemeStack_isDeligneMumford y.base)).obj M0).IsFinitePresentation := hFT'.2
    exact inferInstanceAs (((dmModulePullback (projectiveBundlePoint y) hX
        (schemeStack_isDeligneMumford y.base)).obj M0).IsQuasicoherent)
  have hdata : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      ∃ M_T : y.base.Modules,
        Scheme.Modules.isFiniteLocallyFree y.base M_T ∧
        Nonempty ((SchemeEtaleZariski.nativeZariskiModuleLift y.base).obj M_T ≅
          (Sheaf.moduleDirectImage
            (SchemeEtaleZariski.etaleZariskiRingedToposMorphism y.base)).obj
            ((dmModulePullback (projectiveBundlePoint y) hX
              (schemeStack_isDeligneMumford y.base)).obj M0)) := by
    intro y
    have hFT : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack y.base])
        ((dmModulePullback (projectiveBundlePoint y) hX
          (schemeStack_isDeligneMumford y.base)).obj M0) := by
      rw [HodgeAtoms.dmModulePullback_def]
      exact etalePullback_isFiniteLocallyFree hX M0 hM0 y.base (projectiveBundlePoint y)
    exact etaleFiniteLocallyFree_zariskiDirectImageIso y.base _ hFT
  choose F0 hF0spec using hdata
  have hF0 : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      Scheme.Modules.isFiniteLocallyFree y.base (F0 y) :=
    fun y => (hF0spec y).1
  let eta : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      (SchemeEtaleZariski.nativeZariskiModuleLift y.base).obj (F0 y) ≅
        (Sheaf.moduleDirectImage
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism y.base)).obj
          ((dmModulePullback (projectiveBundlePoint y) hX
            (schemeStack_isDeligneMumford y.base)).obj M0) :=
    fun y => Classical.choice (hF0spec y).2
  let e : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      (normalChartEtaleModule y.base).obj (F0 y) ≅
        (dmModulePullback (projectiveBundlePoint y) hX
          (schemeStack_isDeligneMumford y.base)).obj M0 := fun y =>
    letI : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism y.base)).counit.app
        ((dmModulePullback (projectiveBundlePoint y) hX
          (schemeStack_isDeligneMumford y.base)).obj M0)) :=
      SchemeEtaleZariski.etaleZariskiQcCounitIsIso y.base _ (hqc y)
    (Sheaf.modulePullback _ _
      (SchemeEtaleZariski.etaleZariskiRingedToposMorphism y.base)).mapIso (eta y) ≪≫
      asIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism y.base)).counit.app
        ((dmModulePullback (projectiveBundlePoint y) hX
          (schemeStack_isDeligneMumford y.base)).obj M0))
  have he : ∀ y : X.toSchPseudofunctor.CoGrothendieck, (e y).hom =
      (Sheaf.modulePullback _ _
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism y.base)).map (eta y).hom ≫
        (Sheaf.modulePullbackDirectImageAdjunction _ _
          (SchemeEtaleZariski.etaleZariskiRingedToposMorphism y.base)).counit.app
          ((dmModulePullback (projectiveBundlePoint y) hX
            (schemeStack_isDeligneMumford y.base)).obj M0) := by
    intro y
    rfl
  have hsrcFLF : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y),
      SheafOfModules.isFiniteLocallyFree y'.base.ringCatSheaf
        ((Scheme.Modules.pullback γ.base).obj (F0 y)) := by
    intro y' y γ
    have h := ((FiniteLocallyFreeSheaf.pullback γ.base).obj ⟨F0 y, hF0 y⟩).property
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
    exact h
  choose φ hφmap using exists_transition_φ hX M0 F0 e hF0 hsrcFLF
  choose ψ hψmap using exists_transition_ψ hX M0 F0 e hF0 hsrcFLF
  have hφψ : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y),
      φ y' y γ ≫ ψ y' y γ = 𝟙 _ :=
    fun γ => transition_inv_hom_apply hX M0 F0 e hF0 hsrcFLF
      (fun γ => φ _ _ γ) (fun γ => ψ _ _ γ)
      (fun γ => hφmap _ _ γ) (fun γ => hψmap _ _ γ) γ
  have hψφ : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y),
      ψ y' y γ ≫ φ y' y γ = 𝟙 _ :=
    fun γ => transition_inv_id_apply hX M0 F0 e hF0 hsrcFLF
      (fun γ => φ _ _ γ) (fun γ => ψ _ _ γ)
      (fun γ => hφmap _ _ γ) (fun γ => hψmap _ _ γ) γ
  let objFLF : ∀ y : X.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base :=
    fun y => ⟨F0 y, hF0 y⟩
  let transFn : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback γ.base).obj (objFLF y) ≅ objFLF y' :=
    fun {y' y} γ => ObjectProperty.isoMk _ (eqToIso
      (FiniteLocallyFreeSheaf.pullback_obj_obj γ.base (objFLF y)) ≪≫
      { hom := φ y' y γ, inv := ψ y' y γ,
        hom_inv_id := hφψ γ, inv_hom_id := hψφ γ })
  have htrans_homHom : ∀ {y' y : X.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y),
      (transFn γ).hom.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj γ.base (objFLF y)) ≫ φ y' y γ := by
    intro y' y γ
    rfl
  have hcomp : ∀ {y'' y' y : X.toSchPseudofunctor.CoGrothendieck}
      (a : y'' ⟶ y') (b : y' ⟶ y),
      transFn (a ≫ b) =
        ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app (objFLF y) ≪≫
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (transFn b)) ≪≫ transFn a := by
    intro y'' y' y a b
    apply Iso.ext
    apply ObjectProperty.hom_ext
    have hsymm : ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app
          (objFLF y)).hom =
        (FiniteLocallyFreeSheaf.pullbackComp a.base b.base).inv.app (objFLF y) := by
      simp only [Iso.app_hom, Iso.symm_hom]
    simp only [htrans_homHom, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
      Functor.mapIso_hom, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, hsymm,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Functor.map_comp, eqToHom_map,
      eqToHom_trans]
    rw [transition_comp_apply hX M0 F0 e hF0 hsrcFLF (fun γ => φ _ _ γ)
      (fun γ => hφmap _ _ γ) a b]
  have hid : ∀ y : X.toSchPseudofunctor.CoGrothendieck, transFn (𝟙 y) =
      (FiniteLocallyFreeSheaf.pullbackId y.base).app (objFLF y) := by
    intro y
    apply finiteLocallyFree_transition_id_of_comp (objFLF y) (transFn (𝟙 y))
    have h := congrArg Iso.hom (hcomp (𝟙 y) (𝟙 y))
    have hsymm : ((FiniteLocallyFreeSheaf.pullbackComp (𝟙 y.base) (𝟙 y.base)).symm.app
          (objFLF y)).hom =
        (FiniteLocallyFreeSheaf.pullbackComp (𝟙 y.base) (𝟙 y.base)).inv.app (objFLF y) := by
      simp only [Iso.app_hom, Iso.symm_hom]
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_id_base,
      Iso.trans_hom, NatTrans.comp_app, Functor.mapIso_hom, Iso.symm_hom,
      ObjectProperty.FullSubcategory.comp_hom, hsymm, Category.assoc] at h
    convert h using 1
    · exact (Category.comp_id (𝟙 y)).symm ▸ rfl
    · congr
      exact (Category.comp_id (𝟙 y)).symm
  exact ⟨{
    F0 := F0
    hF0 := hF0
    eta := eta
    e := e
    he := he
    tr := transFn
    hid := hid
    hcomp := hcomp
    phi := fun {y' y} γ => φ y' y γ
    htr := fun {y' y} γ => htrans_homHom γ
    hphi := fun {y' y} γ => hφmap y' y γ }⟩

end HodgeAtoms.Stack
