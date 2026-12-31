module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_sheaf_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.cotangent_map_ring_square
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangle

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
theorem affineObstruction_extension_geometry
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) [IsAffine U]
    (J : ModuleCat.{u} R)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (Y : Scheme.{u}) (a : U ⟶ Y)
    :
  let M := (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom).obj
    ((etaleAssociatedModuleFunctor R U eU).obj J)
  let G := inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id (Rep(U))) (D(U)) (D(U))
  let φ : (ringedInverseImage G.geometric).obj
      ((ringedInverseImage (Morph a).geometric).obj (Struct Y)) ⟶ Struct U :=
    (ringedInverseImage G.geometric).map (Morph a).structureMap ≫ G.structureMap
  ∀ E : AlgebraExtension.{u+1,u+1,u+1} (φ) M,
    ∃ (V : Scheme.{u}) (_ : IsAffine V) (j : U ⟶ V) (hj : IsSquareZeroThickening j)
      (b : V ⟶ Y) (γ : (show Rep(U) ⟶ Rep(Y) from schemeStackMap a) ≅ schemeStackMap j ≫ schemeStackMap b)
      (i : E.extension ≅ (ringedInverseImage (Morph j).geometric).obj (Struct V)),
      i.hom ≫ (Morph j).structureMap = E.reduction ∧
      E.algebraMap ≫ i.hom = (RingedToposMorphism.squareBaseRingMap (Morph a) (Morph j) (Morph b) (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id (Rep(U))) (D(U)) (D(U)))
    ((ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap a) (𝟙 (Rep(U)))
      (D(Y)) (D(U)) (D(U)))).trans
      ((etaleRingedToposTwoCellIso (D(Y)) (D(U))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap a) ≪≫ γ)).trans
      (etaleRingedToposCompositionIso (schemeStackMap b) (schemeStackMap j)
        (D(Y)) (D(V)) (D(U)))))).1 := by
  intro M G φ E
  obtain ⟨V, hV, j, hj, d, hd⟩ := affineObstruction_extension_thickening R U eU J E
  have hM : M.IsQuasicoherent := (affineCoefficient_terminal_sections R U eU J).1
  obtain ⟨i, hi⟩ := affineObstruction_extension_sheaf_iso j hj hM E d hd
  have ht : (E.algebraMap ≫ i.hom) ≫ (Morph j).structureMap = φ := by
    rw [Category.assoc, hi]
    exact E.algebraMap_reduction
  obtain ⟨b, γ, hγ⟩ := affineObstruction_ring_lift_square a j hj (E.algebraMap ≫ i.hom) ht
  exact ⟨V, hV, j, hj, b, γ, i, hi, hγ⟩

end HodgeAtoms.Stack
