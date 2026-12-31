module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_tower
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.cotangent_map_ring_square
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangle

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso

public section

open Stacks.Deformation (AlgebraExtension)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "Rep(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)


set_option backward.isDefEq.respectTransparency false in
theorem affineObstruction_tower_comparison
    (U Y : Scheme.{u}) (a : U ⟶ Y)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack Y)
      (schemeStackMap a)) :
  let G := inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id (Rep(U))) (D(U)) (D(U))
  let φ : (ringedInverseImage G.geometric).obj
      ((ringedInverseImage (Morph a).geometric).obj (Struct Y)) ⟶ Struct U :=
    (ringedInverseImage G.geometric).map (Morph a).structureMap ≫ G.structureMap
  ∃ c : A.cotangentObject (D(U)) (D(Y)).isAlgebraicStack ≅ (DerivedCategory.Q (C := SheafOfModules.{u+1} (O(U)))).obj (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} _ φ),
    ∀ {M : SheafOfModules.{u + 1} (O(U))} (E : AlgebraExtension.{u+1,u+1,u+1} (φ) M)
      (V : Scheme.{u}) (j : U ⟶ V)
      (b : V ⟶ Y) (γ : (show Rep(U) ⟶ Rep(Y) from schemeStackMap a) ≅ schemeStackMap j ≫ schemeStackMap b)
      (B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack V)
        (schemeStackMap j))
      (i : E.extension ≅ (ringedInverseImage (Morph j).geometric).obj (Struct V)),
      i.hom ≫ (Morph j).structureMap = E.reduction →
      E.algebraMap ≫ i.hom = (RingedToposMorphism.squareBaseRingMap (Morph a) (Morph j) (Morph b) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id (Rep(U))) (D(U)) (D(U)))
    ((ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap a) (𝟙 (Rep(U)))
      (D(Y)) (D(U)) (D(U)))).trans
      ((etaleRingedToposTwoCellIso (D(Y)) (D(U))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap a) ≪≫ γ)).trans
      (etaleRingedToposCompositionIso (schemeStackMap b) (schemeStackMap j)
        (D(Y)) (D(V)) (D(U)))))).1 →
      let t := Stacks.CategoryTheory.Sheaf.towerCotangentChangeOfBase.{u+1,u+1,u+1} _
        E.algebraMap E.reduction
      ∃ v : (dmEtaleCotangentComplex (schemeStackMap j) (D(U)) (D(V))) ≅ (DerivedCategory.Q (C := SheafOfModules.{u+1} (O(U)))).obj (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} _ E.reduction),
      (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
        (A.cotangentObject (D(U)) (D(Y)).isAlgebraicStack) ≫
        (RelativeDmCotangentDescent (D(U)) (D(U)) (D(Y)).isAlgebraicStack
          (D(V)).isAlgebraicStack (schemeStackMap a) (schemeStackMap j) (𝟙 (Rep(U)))
          (schemeStackMap b) (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
            (schemeStackMap a) ≪≫ γ) A B).val ≫
        (schemeCotangentPresentationIso j B).inv ≫
        v.hom = c.hom ≫
      (DerivedCategory.Q (C := SheafOfModules.{u+1} (O(U)))).map
        (eqToHom (congrArg (Stacks.CategoryTheory.Sheaf.cotangentComplex _) E.algebraMap_reduction.symm) ≫
          t) := by
  intro G φ
  let F := dmStackDerivedPullback (𝟙 (Rep(U))) (D(U)) (D(U))
  let u := (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).symm.app
    (A.cotangentObject (D(U)) (D(Y)).isAlgebraicStack)
  let l := F.mapIso (dmCotangentPresentationIso (D(U)) (D(Y)) (schemeStackMap a) A)
  obtain ⟨c, hc⟩ := affineObstruction_transfer_tower (Morph a).structureMap G
    (etaleRingedToposIdentityIso (schemeStack U) (D(U)))
  refine ⟨u ≪≫ l.symm ≪≫ c, ?_⟩
  intro M E V j b γ B i hi hg
  let δ := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap a) ≪≫ γ
  have hd := dmSquareZeroCotangentMap_eq_ringedToposCotangentBaseChange
    (D(U)) (D(Y)) j (schemeStackMap a) (𝟙 (Rep(U))) (schemeStackMap b) δ A B
  rw [dmSquareZeroCotangentMap_def, ringedToposCotangentBaseChange_def] at hd
  let β := RingedToposMorphism.squareBaseRingMap (Morph a) (Morph j) (Morph b) G
    ((ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap a) (𝟙 (Rep(U)))
      (D(Y)) (D(U)) (D(U)))).trans
      ((etaleRingedToposTwoCellIso (D(Y)) (D(U)) δ).trans
      (etaleRingedToposCompositionIso (schemeStackMap b) (schemeStackMap j)
        (D(Y)) (D(V)) (D(U)))))
  obtain ⟨v, hv⟩ := hc E.algebraMap E.reduction E.algebraMap_reduction i
    (Morph j).structureMap hi β.1 hg β.2
  refine ⟨v, ?_⟩
  have h := (congrArg (fun z => z ≫ v.hom) hd).trans hv
  simp only [Category.assoc] at h
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc]
  erw [← h, l.inv_hom_id_assoc]
  rfl
end HodgeAtoms.Stack
