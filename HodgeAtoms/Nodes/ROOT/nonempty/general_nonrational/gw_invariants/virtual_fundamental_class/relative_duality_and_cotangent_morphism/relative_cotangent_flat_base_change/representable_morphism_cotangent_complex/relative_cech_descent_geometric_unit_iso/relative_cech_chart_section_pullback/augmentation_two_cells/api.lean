module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.augmentation_two_cells
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.augmentation_two_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `rcspbAlphaId`. -/
theorem rcspbAlphaId_eq {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (C : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))) :
    rcspbAlphaId hS f hf a C =
      Bicategory.whiskerRightIso (eqToIso strongTrans_id_ofPresheafHom_algSpace.symm) _ ≪≫
        Bicategory.leftUnitor _ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `rcspbAlphaComp`. -/
theorem rcspbAlphaComp_eq {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {C C' C'' : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    (h : C'.obj.left ⟶ C.obj.left) (h' : C''.obj.left ⟶ C'.obj.left)
    (α : ofPresheafHom h.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
      relativeCechEtaleObjectAugmentation hS f hf a C')
    (α' : ofPresheafHom h'.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C' ≅
      relativeCechEtaleObjectAugmentation hS f hf a C'') :
    rcspbAlphaComp hS f hf a h h' α α' =
      Bicategory.whiskerRightIso (eqToIso (ofPresheafHom_comp_algSpace h'.hom h.hom)) _ ≪≫
        Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ α ≪≫ α' := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `rcspbAlphaSite`. -/
theorem rcspbAlphaSite_eq {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {C C' : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))} (d : C' ⟶ C) :
    rcspbAlphaSite hS f hf a d =
      (relativeCechEtaleAugmentationNaturality hS f hf a d).symm := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `rcspbBetaP`. -/
theorem rcspbBetaP_eq {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {C : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p : relativeCechEtaleLift hS f hf a C W) (σ : W.V ⟶ C.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) :
    rcspbBetaP hS f hf a p σ hσ =
      Bicategory.whiskerLeftIso _ p.comparison ≪≫ (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (eqToIso (ofPresheafHom_comp_algSpace σ.hom p.liftedMap.hom).symm) _ ≪≫
        eqToIso (congrArg (fun k : W.V ⟶ W.V => ofPresheafHom k.hom ≫ W.v) hσ) ≪≫
        Bicategory.whiskerRightIso (eqToIso strongTrans_id_ofPresheafHom_algSpace.symm) _ ≪≫
        Bicategory.leftUnitor _ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `rcspbAlphaFactor`. -/
theorem rcspbAlphaFactor_eq {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {C : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p : relativeCechEtaleLift hS f hf a C W) (σ : W.V ⟶ C.obj.left)
    (β : ofPresheafHom σ.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅ W.v) :
    rcspbAlphaFactor hS f hf a p σ β =
      Bicategory.whiskerRightIso (eqToIso (ofPresheafHom_comp_algSpace p.liftedMap.hom σ.hom)) _ ≪≫
        Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ β ≪≫ p.comparison.symm := by
  rfl

end HodgeAtoms.Stack
