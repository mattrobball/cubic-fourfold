module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.smooth_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.atlas_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.unit_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.triangle_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

public section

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
theorem affineObstruction_smooth_factor
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) [IsAffine U]
    (J : ModuleCat.{u} R)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (S : StackInGroupoids.{u}) (q : Rep(U) ⟶ S.toSchPseudofunctor)
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    (y : SmoothAtlas S.toSchPseudofunctor) (a : U ⟶ y.U)
    (eqY : q ≅ (show Rep(U) ⟶ S.toSchPseudofunctor from schemeStackMap a ≫ y.map))
    (B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack y.U)
      (schemeStackMap a)) :
  let M := (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom).obj
    ((etaleAssociatedModuleFunctor R U eU).obj J)
  let d := (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
      (A.cotangentObject (D(U)) hS) ≫
    (RelativeDmCotangentDescent (D(U)) (D(U)) hS (D(y.U)).isAlgebraicStack q
      (schemeStackMap a) (𝟙 (Rep(U))) y.map
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ eqY) A B).val
  ∀ ξ : A.cotangentObject (D(U)) hS ⟶ ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧,
    ∃ η : B.cotangentObject (D(U)) (D(y.U)).isAlgebraicStack ⟶
        ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧, d ≫ η = ξ := by
  intro M d ξ
  let W := twoFibreProductStack q y.map
  let _ := smallEtaleHasDerivedCategory W
  let hW : IsDeligneMumford W := twoFibreProductStack_isDeligneMumford_smoothAtlas (D(U)) q y
  let θ := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ eqY
  let σ : StackInGroupoids.Hom (schemeStack U) W :=
    twoFibreProductLift.{u,u+1} q y.map (𝟙 (Rep(U))) (schemeStackMap a) θ
  let π : StackInGroupoids.Hom W (schemeStack U) :=
    TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q y.map
  have hπ : IsRepresentableWith (HoldsViaSome @Smooth) π :=
    twoFibreProductFst_isRepresentableWith (X' := schemeStack U) (S' := S)
      (F' := schemeStack y.U) q y.map y.isSmooth
  let hs := twoFibreProductLift_fstIso.{u,u+1} q y.map (𝟙 (Rep(U))) (schemeStackMap a) θ
  let epsCell := twoFibreProductLift_sndIso.{u,u+1} q y.map (𝟙 (Rep(U))) (schemeStackMap a) θ ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap a)).symm
  obtain ⟨C, i, hd⟩ := affineObstruction_atlas_paste U S q hS A y a eqY B
  obtain ⟨F, hF, m, c, ht⟩ := affineObstruction_smooth_section (U := U) (V := y.U)
    hW π hπ σ hs (f := baseChangeSnd (X := schemeStack U) (B := S) q y)
    (b := schemeStackMap a) epsCell C B i
  obtain ⟨n, s, r, hr⟩ := affineObstruction_atlas_split U F hF
  have hM := (affineCoefficient_terminal_sections R U eU J).1
  have hz := affineObstruction_unit_vanishing U _ hM
  obtain ⟨η, hη⟩ := affineObstruction_triangle_factor ht
    (fun _ : Fin n => (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(U))) 0).obj
      (SheafOfModules.unit (O(U)))) s r hr (fun _ => hz) ξ
  exact ⟨η, (congrArg (· ≫ η) hd).trans hη⟩

end HodgeAtoms.Stack
