module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

local notation "Map" => HodgeAtoms.Stack.ofPresheafHom

/-- Unfolding equation for `relativeCechEtaleAugmentationNaturality`. -/
theorem relativeCechEtaleAugmentationNaturality_eq {P : MorphismProperty AlgSpace.{u}}
    {U V : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)) P} (r : U ⟶ V) :
    relativeCechEtaleAugmentationNaturality hS f hf a r =
      whiskerLeftIso (Map U.obj.hom.hom)
          (relativeCechSourceAugmentationNaturality hS f hf a r.hom.right).symm ≪≫
        (associator (Map U.obj.hom.hom)
          (Map (((strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1}
              (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map r.hom.right).hom))
          (relativeCechSourceAugmentation hS f hf a V.obj.right)).symm ≪≫
        whiskerRightIso
          ((CategoryTheory.Pseudofunctor.ofPresheafMapComp U.obj.hom.hom
              (((strictifyRepresentedDiagram
                (relativeCechDiagram.{u + 1, u, u, u + 1}
                  (C := AlgebraicGeometry.Scheme.{u}) f a.map)
                (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
                (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map r.hom.right).hom)).symm ≪≫
            eqToIso (congrArg (fun x => Map x) (congrArg InducedCategory.Hom.hom r.hom.w).symm) ≪≫
            CategoryTheory.Pseudofunctor.ofPresheafMapComp r.hom.left.hom V.obj.hom.hom)
          (relativeCechSourceAugmentation hS f hf a V.obj.right) ≪≫
        associator (Map r.hom.left.hom) (Map V.obj.hom.hom)
          (relativeCechSourceAugmentation hS f hf a V.obj.right) := by
  rfl

/-- Unfolding equation for `relativeCechEtaleLiftRestrict`. -/
theorem relativeCechEtaleLiftRestrict_eq {U W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))} (r : U ⟶ W)
    {T : SchPseudofunctor.{u}} {V : AlgSpace.{u}}
    {α : (ofAlgSpace U.obj.left).toSchPseudofunctor ⟶ T}
    {β : (ofAlgSpace W.obj.left).toSchPseudofunctor ⟶ T}
    {v : (ofAlgSpace V).toSchPseudofunctor ⟶ T}
    (e : α ≅ Map r.hom.left.hom ≫ β)
    (k : Σ φ : W.obj.left ⟶ V, β ≅ Map φ.hom ≫ v) :
    relativeCechEtaleLiftRestrict hS f hf a r e k =
      ⟨r.hom.left ≫ k.1, e ≪≫ whiskerLeftIso (Map r.hom.left.hom) k.2 ≪≫
        (associator (Map r.hom.left.hom) (Map k.1.hom) v).symm ≪≫
        whiskerRightIso
          (show Map (r.hom.left.hom ≫ k.1.hom) ≅
                  Map r.hom.left.hom ≫ Map k.1.hom from
                CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} r.hom.left.hom k.1.hom).symm v⟩ := by
  rfl

end HodgeAtoms.Stack
