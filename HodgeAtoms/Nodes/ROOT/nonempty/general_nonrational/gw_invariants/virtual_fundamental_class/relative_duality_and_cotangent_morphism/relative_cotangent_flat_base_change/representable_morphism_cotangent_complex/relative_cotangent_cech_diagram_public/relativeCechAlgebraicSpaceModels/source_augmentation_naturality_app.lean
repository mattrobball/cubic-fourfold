module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_reindex

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels.api
import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_augmentation

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Bicategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- At a section `x` of the degree-`i` Čech space, the source augmentation naturality
isomorphism of a face map and its inverse are the first projections of the unit of the
chosen model of the degree-`j` level, at the reindexed family of `x`. -/
theorem relativeCechSourceAugmentationNaturality_app
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f) (a : SmoothAtlas S.toSchPseudofunctor)
    {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) (W : Scheme.{u}ᵒᵖ)
    (x : ((strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).obj i).obj.obj W) :
    let nat := relativeCechSourceAugmentationNaturality hS f hf a r
    let Am := (relativeCechAlgebraicSpaceModels hS f hf a j).1.2
    let An := (relativeCechAlgebraicSpaceModels hS f hf a i).1.2
    let rφ : Fin (j.unop.len + 1) → Fin (i.unop.len + 1) :=
      fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k
    let Re := relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u}) rφ f a.map
    let obj := (Re.app ⟨W⟩).toFunctor.obj ((An.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)
    ((nat.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      ((Am.unit.inv.as.app ⟨W⟩).toNatTrans.app obj).fst) ∧
    ((nat.inv.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      ((Am.unit.hom.as.app ⟨W⟩).toNatTrans.app obj).fst) := by
  intro nat Am An rφ Re obj
  have hcompapp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} {f₀ g₀ h₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (μ : g₀ ⟶ h₀) (y₀ : F₀.obj ⟨W⟩),
      ((η ≫ μ).as.app ⟨W⟩).toNatTrans.app y₀ =
        ((η.as.app ⟨W⟩).toNatTrans.app y₀) ≫ ((μ.as.app ⟨W⟩).toNatTrans.app y₀) :=
    fun _ _ _ => rfl
  have hWRm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : F₀ ⟶ G₀}
      (η : f₀ ⟶ g₀) (ψ : G₀ ⟶ Y₀) (y₀ : F₀.obj ⟨W⟩),
      (((η ▷ ψ).as.app ⟨W⟩).toNatTrans.app y₀) =
        ((ψ.app ⟨W⟩).toFunctor.map ((η.as.app ⟨W⟩).toNatTrans.app y₀)) :=
    fun _ _ _ => rfl
  have hWLm : ∀ {F₀ G₀ Y₀ : SchPseudofunctor.{u}} {f₀ g₀ : G₀ ⟶ Y₀}
      (ψ : F₀ ⟶ G₀) (η : f₀ ⟶ g₀) (y₀ : F₀.obj ⟨W⟩),
      (((ψ ◁ η).as.app ⟨W⟩).toNatTrans.app y₀) =
        ((η.as.app ⟨W⟩).toNatTrans.app ((ψ.app ⟨W⟩).toFunctor.obj y₀)) :=
    fun _ _ _ => rfl
  have hAssocComp : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}}
      (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀) (h₀ : H₀ ⟶ I₀) (y₀ : F₀.obj ⟨W⟩),
      ((((Bicategory.associator f₀ g₀ h₀).hom).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ _ _ => rfl
  have hAssocInvComp : ∀ {F₀ G₀ H₀ I₀ : SchPseudofunctor.{u}}
      (f₀ : F₀ ⟶ G₀) (g₀ : G₀ ⟶ H₀) (h₀ : H₀ ⟶ I₀) (y₀ : F₀.obj ⟨W⟩),
      ((((Bicategory.associator f₀ g₀ h₀).inv).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ _ _ => rfl
  have hLeftUnitorComp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (y₀ : F₀.obj ⟨W⟩),
      ((((Bicategory.leftUnitor f₀).hom).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ => rfl
  have hLeftUnitorInvComp : ∀ {F₀ G₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (y₀ : F₀.obj ⟨W⟩),
      ((((Bicategory.leftUnitor f₀).inv).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ => rfl
  have hMapNatComp : ∀ {A₀ B₀ : Scheme.{u}ᵒᵖ ⥤ Type u}
      (ψ : (Pseudofunctor.ofPresheaf.{u + 1} A₀) ⟶ (Pseudofunctor.ofPresheaf.{u + 1} B₀))
      (y₀ : (Pseudofunctor.ofPresheaf.{u + 1} A₀).obj ⟨W⟩),
      ((((mapNatTransHomOfStrongTransIso ψ).hom).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ => rfl
  have hMapNatInvComp : ∀ {A₀ B₀ : Scheme.{u}ᵒᵖ ⥤ Type u}
      (ψ : (Pseudofunctor.ofPresheaf.{u + 1} A₀) ⟶ (Pseudofunctor.ofPresheaf.{u + 1} B₀))
      (y₀ : (Pseudofunctor.ofPresheaf.{u + 1} A₀).obj ⟨W⟩),
      ((((mapNatTransHomOfStrongTransIso ψ).inv).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ :=
    fun _ _ => rfl
  have hProjReindexHom : ∀ {F₀ G₀ H₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (t₀ : H₀ ⟶ G₀)
      {I₀ J₀ : Type} (r₀ : J₀ → I₀)
      (y₀ : (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) I₀ f₀ t₀).obj ⟨W⟩),
      ((((relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
        r₀ f₀ t₀).hom).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ := by
    intro _ _ _ _ _ _ _ _ _
    simp only [relativeCechLevelProjectionReindex, Pseudofunctor.StrongTrans.isoMk_hom_as_app,
      Iso.refl_hom]
    rfl
  have hProjReindexInv : ∀ {F₀ G₀ H₀ : SchPseudofunctor.{u}} (f₀ : F₀ ⟶ G₀) (t₀ : H₀ ⟶ G₀)
      {I₀ J₀ : Type} (r₀ : J₀ → I₀)
      (y₀ : (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) I₀ f₀ t₀).obj ⟨W⟩),
      ((((relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
        r₀ f₀ t₀).inv).as.app ⟨W⟩).toNatTrans.app y₀) = 𝟙 _ := by
    intro _ _ _ _ _ _ _ _ _
    simp only [relativeCechLevelProjectionReindex, Pseudofunctor.StrongTrans.isoMk_inv_as_app,
      Iso.refl_inv]
    rfl
  constructor
  · simp only [nat, relativeCechSourceAugmentationNaturality_eq, Iso.trans_hom, Iso.symm_hom,
      hcompapp, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, hWRm, hWLm,
      hAssocComp, hAssocInvComp, hLeftUnitorComp, hMapNatComp, hProjReindexHom,
      Category.id_comp]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id]
    rfl
  · simp only [nat, relativeCechSourceAugmentationNaturality_eq, Iso.trans_inv, Iso.symm_inv,
      hcompapp, Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeftIso_inv, hWRm, hWLm,
      hAssocComp, hAssocInvComp, hLeftUnitorInvComp, hMapNatInvComp, hProjReindexInv,
      Category.id_comp, Category.comp_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Category.comp_id]
    rfl

end HodgeAtoms.Stack
