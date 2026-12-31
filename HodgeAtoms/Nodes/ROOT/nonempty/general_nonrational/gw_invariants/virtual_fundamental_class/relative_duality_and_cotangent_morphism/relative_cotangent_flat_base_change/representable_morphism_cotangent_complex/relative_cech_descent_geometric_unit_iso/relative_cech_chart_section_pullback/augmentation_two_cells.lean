module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The canonical augmentation 2-cell for the identity chart morphism. -/
noncomputable def rcspbAlphaId {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (C : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))) :
    ofPresheafHom (𝟙 C.obj.left.obj) ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
      relativeCechEtaleObjectAugmentation hS f hf a C :=
  Bicategory.whiskerRightIso (eqToIso strongTrans_id_ofPresheafHom_algSpace.symm) _ ≪≫
    Bicategory.leftUnitor _

set_option backward.isDefEq.respectTransparency false in
/-- The composite augmentation 2-cell for composable chart morphisms. -/
noncomputable def rcspbAlphaComp {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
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
    ofPresheafHom (h' ≫ h).hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
      relativeCechEtaleObjectAugmentation hS f hf a C'' :=
  Bicategory.whiskerRightIso (eqToIso (ofPresheafHom_comp_algSpace h'.hom h.hom)) _ ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ α ≪≫ α'

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation 2-cell of a site arrow, from its naturality isomorphism. -/
noncomputable def rcspbAlphaSite {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {C C' : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))} (d : C' ⟶ C) :
    ofPresheafHom d.hom.left.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
      relativeCechEtaleObjectAugmentation hS f hf a C' :=
  (relativeCechEtaleAugmentationNaturality hS f hf a d).symm

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation comparison induced by a lift `p` and a section `σ` of its
underlying map. -/
noncomputable def rcspbBetaP {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {C : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p : relativeCechEtaleLift hS f hf a C W) (σ : W.V ⟶ C.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) :
    ofPresheafHom σ.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅ W.v :=
  Bicategory.whiskerLeftIso _ p.comparison ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (eqToIso (ofPresheafHom_comp_algSpace σ.hom p.liftedMap.hom).symm) _ ≪≫
    eqToIso (congrArg (fun k : W.V ⟶ W.V => ofPresheafHom k.hom ≫ W.v) hσ) ≪≫
    Bicategory.whiskerRightIso (eqToIso strongTrans_id_ofPresheafHom_algSpace.symm) _ ≪≫
    Bicategory.leftUnitor _

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation 2-cell for the composite of a lift's underlying map with
a map `σ`, built from `σ`'s comparison and the lift's comparison. -/
noncomputable def rcspbAlphaFactor {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {C : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p : relativeCechEtaleLift hS f hf a C W) (σ : W.V ⟶ C.obj.left)
    (β : ofPresheafHom σ.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅ W.v) :
    ofPresheafHom (p.liftedMap ≫ σ).hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
      relativeCechEtaleObjectAugmentation hS f hf a C :=
  Bicategory.whiskerRightIso (eqToIso (ofPresheafHom_comp_algSpace p.liftedMap.hom σ.hom)) _ ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ β ≪≫ p.comparison.symm


end HodgeAtoms.Stack
