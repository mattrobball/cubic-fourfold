module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.restrict
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.api

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

local notation "Lift" => relativeCechEtaleLift hS f hf a
set_option quotPrecheck false in
local notation "restrictLift" =>
  (fun {U W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))} (r : U ⟶ W) {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (k : Lift W V) =>
    relativeCechEtaleLift.restrict hS f hf a r (V := V)
      (relativeCechEtaleAugmentationNaturality hS f hf a r) k)

/-- Restriction along the identity is the identity. -/
@[blueprint "relative_cotangent_etale_augmentation_restrictions_unit"]
theorem relativeCechEtaleLiftRestrict_id (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∀ (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))) (k : Lift U V), restrictLift (𝟙 U) k = k := by
  intro U k
  refine relativeCechEtaleLift.ext (Category.id_comp k.liftedMap) (heq_of_eq ?_)
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  rcases T with ⟨T⟩
  rcases T with ⟨T⟩
  let T' : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ := ⟨op T⟩
  change _ = _
  apply Cat.Hom₂.ext
  ext x
  cases x with | up x =>
  cases x with | mk x =>
  let idU : U ⟶ U := 𝟙 U
  have hres_gen : ∀ (e : relativeCechEtaleObjectAugmentation hS f hf a U ≅
      HodgeAtoms.Stack.ofPresheafHom (InducedCategory.Hom.hom idU).left.hom ≫
        relativeCechEtaleObjectAugmentation hS f hf a U),
      ((relativeCechEtaleLift.restrict hS f hf a idU (V := V) e k).comparison.hom.as.app T').toNatTrans.app ⟨⟨x⟩⟩ =
        (e.hom.as.app T').toNatTrans.app ⟨⟨x⟩⟩ ≫
          (k.comparison.hom.as.app T').toNatTrans.app ⟨⟨x⟩⟩ := by
    intro e
    dsimp only [relativeCechEtaleLift.restrict, relativeCechEtaleLiftRestrict, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
  rw [hres_gen (relativeCechEtaleAugmentationNaturality hS f hf a idU)]
  suffices haug :
      ((relativeCechEtaleAugmentationNaturality hS f hf a idU).hom.as.app T').toNatTrans.app ⟨⟨x⟩⟩ =
        𝟙 _ by
    rw [haug]
    exact Category.id_comp _
  let i := U.obj.right
  let e := (relativeCechAlgebraicSpaceModels hS f hf a i).1.2
  let p := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f ≫ relativeCechPowerDiagonal (Fin (i.unop.len + 1)) S.toSchPseudofunctor)
    (relativeCechPowerHom (Fin (i.unop.len + 1)) a.map)
  let y : (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
      (relativeCechAlgebraicSpaceModels hS f hf a i).1.1).obj (op T) :=
    U.obj.hom.hom.app (op T) x
  let z := (e.inv.app T').toFunctor.obj ⟨⟨y⟩⟩
  have hsrc :
      ((relativeCechSourceAugmentationNaturality hS f hf a (𝟙 i)).inv.as.app T').toNatTrans.app ⟨⟨y⟩⟩ =
        (p.app T').toFunctor.map ((e.unit.hom.as.app T').toNatTrans.app z) := by
    rw [relativeCechSourceAugmentationNaturality_eq hS f hf a (𝟙 i)]
    dsimp only [Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_inv]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerLeft_app, Cat.whiskerLeft_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app,
      Cat.leftUnitor_inv_app, Cat.associator_hom_app]
    simp only [eqToHom_refl, Iso.symm_inv]
    have hmap_id :
        ((mapNatTransHomOfStrongTransIso
          (e.inv ≫ relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map (𝟙 i).unop k)
            f a.map ≫ e.hom)).inv.as.app T').toNatTrans.app ⟨⟨y⟩⟩ = 𝟙 _ := rfl
    erw [hmap_id]
    have hfid :
        ((e.inv ≫ p).app T').toFunctor.map
          (𝟙 (((e.inv ≫ relativeCechReindex.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map (𝟙 i).unop k)
            f a.map ≫ e.hom).app T').toFunctor.obj ⟨⟨y⟩⟩)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    erw [hfid, Category.id_comp, Category.id_comp,
      Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id]
    rfl
  have htri :
      (e.unit.hom.as.app T').toNatTrans.app z ≫
        (e.inv.app T').toFunctor.map ((e.counit.hom.as.app T').toNatTrans.app ⟨⟨y⟩⟩) =
      𝟙 z := by
    let y' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
        (relativeCechAlgebraicSpaceModels hS f hf a i).1.1)).obj T' := ⟨⟨y⟩⟩
    have hzig :
        (e.inv ◁ e.unit.hom) ≫ (α_ e.inv e.hom e.inv).inv ≫ (e.counit.hom ▷ e.inv) =
          (ρ_ e.inv).hom ≫ (λ_ e.inv).inv := by
      rw [← e.right_triangle_hom]
      dsimp only [Bicategory.rightZigzag]
      bicategory
    have h := congrArg (fun α => (α.as.app T').toNatTrans.app y') hzig
    have hrhs :
        (((ρ_ e.inv).hom ≫ (λ_ e.inv).inv).as.app T').toNatTrans.app y' = 𝟙 z := by
      erw [Cat.Hom₂.comp_app, Cat.rightUnitor_hom_app]
      simp only [eqToHom_refl]
      exact Category.id_comp _
    rw [hrhs] at h
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_inv_app] at h
    simp only [eqToHom_refl] at h
    erw [Category.id_comp] at h
    exact h
  have hstep :
      ((relativeCechEtaleAugmentationNaturality hS f hf a idU).hom.as.app T').toNatTrans.app ⟨⟨x⟩⟩ =
        ((relativeCechSourceAugmentationNaturality hS f hf a (𝟙 i)).inv.as.app T').toNatTrans.app ⟨⟨y⟩⟩ ≫
          (p.app T').toFunctor.map ((e.inv.app T').toFunctor.map ((e.counit.hom.as.app T').toNatTrans.app ⟨⟨y⟩⟩)) := by
    have hgen : ∀ (e_nat : HodgeAtoms.Stack.ofPresheafHom
          (((strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1}
              (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map (InducedCategory.Hom.hom idU).right).hom) ≫
          relativeCechSourceAugmentation hS f hf a i ≅
          relativeCechSourceAugmentation hS f hf a i)
        (h_iso : HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom ≫
            HodgeAtoms.Stack.ofPresheafHom
              (((strictifyRepresentedDiagram
                (relativeCechDiagram.{u + 1, u, u, u + 1}
                  (C := AlgebraicGeometry.Scheme.{u}) f a.map)
                (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
                (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map (InducedCategory.Hom.hom idU).right).hom) ≅
            HodgeAtoms.Stack.ofPresheafHom (InducedCategory.Hom.hom idU).left.hom ≫
              HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom),
        ((Bicategory.whiskerLeftIso
              (HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom) e_nat.symm ≪≫
            (Bicategory.associator _ _ _).symm ≪≫
            Bicategory.whiskerRightIso h_iso (relativeCechSourceAugmentation hS f hf a i) ≪≫
            Bicategory.associator _ _ _).hom.as.app T').toNatTrans.app ⟨⟨x⟩⟩ =
          (e_nat.inv.as.app T').toNatTrans.app ⟨⟨y⟩⟩ ≫
            (p.app T').toFunctor.map
              ((e.inv.app T').toFunctor.map ((e.counit.hom.as.app T').toNatTrans.app ⟨⟨y⟩⟩)) := by
      intro e_nat h_iso
      dsimp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app, Cat.associator_hom_app]
      erw [Category.comp_id]
      simp only [eqToHom_refl]
      erw [Category.id_comp]
      congr 1
      change ((relativeCechSourceAugmentation hS f hf a i).app T').toFunctor.map _ =
        ((relativeCechSourceAugmentation hS f hf a i).app T').toFunctor.map _
      congr 1
      have heq_hom : ∀ (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
            (relativeCechAlgebraicSpaceModels hS f hf a i).1.1)).obj (.mk (op T)))
          (φ ψ : M ⟶ N), φ = ψ := fun _ _ _ _ => Subsingleton.elim _ _
      exact heq_hom _ _ _ _
    rw [relativeCechEtaleAugmentationNaturality_eq hS f hf a idU]
    exact hgen (relativeCechSourceAugmentationNaturality hS f hf a (𝟙 i)) _
  erw [hstep, hsrc, ← CategoryTheory.Functor.map_comp, htri]
  exact CategoryTheory.Functor.map_id (p.app T').toFunctor z

end HodgeAtoms.Stack
