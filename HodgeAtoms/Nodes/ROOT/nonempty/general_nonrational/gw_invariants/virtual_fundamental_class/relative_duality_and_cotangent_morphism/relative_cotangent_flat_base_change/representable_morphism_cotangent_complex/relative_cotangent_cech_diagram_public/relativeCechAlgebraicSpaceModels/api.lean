module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- `relativeCechSourceAugmentationNaturality` is the composite of the whiskering of the
reindexing isomorphism with the associators, the unit and left-unitor adjustments, and the
level projection reindexing isomorphism, as in its definition. -/
theorem relativeCechSourceAugmentationNaturality_eq {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) :
    relativeCechSourceAugmentationNaturality hS f hf a r =
      whiskerRightIso (mapNatTransHomOfStrongTransIso
        ((relativeCechAlgebraicSpaceModels hS f hf a i).1.2.inv ≫
          relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k) f a.map ≫
          (relativeCechAlgebraicSpaceModels hS f hf a j).1.2.hom))
        ((relativeCechAlgebraicSpaceModels hS f hf a j).1.2.inv ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (f ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (j.unop.len + 1)) a.map)) ≪≫
      associator (relativeCechAlgebraicSpaceModels hS f hf a i).1.2.inv
        (relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k) f a.map ≫
          (relativeCechAlgebraicSpaceModels hS f hf a j).1.2.hom)
        ((relativeCechAlgebraicSpaceModels hS f hf a j).1.2.inv ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (f ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (j.unop.len + 1)) a.map)) ≪≫
      whiskerLeftIso (relativeCechAlgebraicSpaceModels hS f hf a i).1.2.inv
        (associator
          (relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k) f a.map)
          (relativeCechAlgebraicSpaceModels hS f hf a j).1.2.hom
          ((relativeCechAlgebraicSpaceModels hS f hf a j).1.2.inv ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              (f ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S.toSchPseudofunctor)
              (relativeCechPowerHom (Fin (j.unop.len + 1)) a.map))) ≪≫
      whiskerLeftIso (relativeCechAlgebraicSpaceModels hS f hf a i).1.2.inv
        (whiskerLeftIso
          (relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k) f a.map)
          ((associator (relativeCechAlgebraicSpaceModels hS f hf a j).1.2.hom
              (relativeCechAlgebraicSpaceModels hS f hf a j).1.2.inv
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                (f ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S.toSchPseudofunctor)
                (relativeCechPowerHom (Fin (j.unop.len + 1)) a.map))).symm ≪≫
            whiskerRightIso (relativeCechAlgebraicSpaceModels hS f hf a j).1.2.unit.symm
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                (f ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S.toSchPseudofunctor)
                (relativeCechPowerHom (Fin (j.unop.len + 1)) a.map)) ≪≫
            leftUnitor (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                (f ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S.toSchPseudofunctor)
                (relativeCechPowerHom (Fin (j.unop.len + 1)) a.map)))) ≪≫
      whiskerLeftIso (relativeCechAlgebraicSpaceModels hS f hf a i).1.2.inv
        (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k) f a.map) := by
  rfl

end HodgeAtoms.Stack
