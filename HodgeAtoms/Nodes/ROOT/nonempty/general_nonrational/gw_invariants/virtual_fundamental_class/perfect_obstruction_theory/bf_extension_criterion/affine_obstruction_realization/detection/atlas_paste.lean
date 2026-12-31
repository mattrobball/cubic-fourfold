module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
namespace HodgeAtoms.Stack

universe u
local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
open scoped Bicategory Pseudofunctor.StrongTrans

local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "Rep(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)

set_option backward.isDefEq.respectTransparency false in
theorem affineObstruction_atlas_paste (U : Scheme.{u})
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (S : StackInGroupoids.{u}) (q : Rep(U) ⟶ S.toSchPseudofunctor)
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    (y : SmoothAtlas S.toSchPseudofunctor) (a : U ⟶ y.U)
    (eqY : q ≅ (show Rep(U) ⟶ S.toSchPseudofunctor from schemeStackMap a ≫ y.map))
    (B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack y.U)
      (schemeStackMap a)) :
  let d := (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
      (A.cotangentObject (D(U)) hS) ≫
    (RelativeDmCotangentDescent (D(U)) (D(U)) hS (D(y.U)).isAlgebraicStack q
      (schemeStackMap a) (𝟙 (Rep(U))) y.map
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ eqY) A B).val
  let W := twoFibreProductStack q y.map
  letI := smallEtaleHasDerivedCategory W
  let hW : IsDeligneMumford W := twoFibreProductStack_isDeligneMumford_smoothAtlas (D(U)) q y
  let θ := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ eqY
  let σ : StackInGroupoids.Hom (schemeStack U) W := twoFibreProductLift.{u,u+1} q y.map (𝟙 (Rep(U))) (schemeStackMap a) θ
  let epsCell := twoFibreProductLift_sndIso.{u,u+1} q y.map (𝟙 (Rep(U))) (schemeStackMap a) θ ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap a)).symm
  ∃ (C : RelativeDmCotangentPresentation (baseChangeSnd (X := schemeStack U) (B := S) q y))
    (i : A.cotangentObject (D(U)) hS ≅ (dmStackDerivedPullback σ hW (D(U))).obj
      (C.cotangentObject hW (D(y.U)).isAlgebraicStack)),
    d = i.hom ≫ (RelativeDmCotangentDescent (X := W) (X' := schemeStack U) hW (D(U))
      (D(y.U)).isAlgebraicStack (D(y.U)).isAlgebraicStack (baseChangeSnd (X := schemeStack U) (B := S) q y)
      (schemeStackMap a) σ (𝟙 (Rep(y.U))) epsCell C B).val := by
  intro d W hW θ σ epsCell
  let _ := smallEtaleHasDerivedCategory W
  let π : StackInGroupoids.Hom W (schemeStack U) := TauCeti.Stack.twoFiberProduct.fst.{u + 1,u} q y.map
  let sqCell := twoFibreProductComm.{u,u+1} q y.map
  let fstCell := twoFibreProductLift_fstIso.{u,u+1} q y.map (𝟙 (Rep(U))) (schemeStackMap a) θ
  let baseCell := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) y.map
  let cell := (Bicategory.associator (B := SchPseudofunctor.{u}) σ π q).trans
    ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) σ sqCell).trans
    ((Bicategory.associator (B := SchPseudofunctor.{u}) σ (baseChangeSnd (X := schemeStack U) (B := S) q y) y.map).symm.trans
    ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) epsCell y.map).trans
    (Bicategory.associator (B := SchPseudofunctor.{u}) (schemeStackMap a) (𝟙 (Rep(y.U))) y.map))))
  have hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) fstCell q ≪≫ θ =
      cell ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap a) baseCell := by
    apply Iso.ext
    simp only [cell, epsCell, baseCell, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
    rw [Bicategory.triangle, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
      Bicategory.id_whiskerRight, Category.comp_id]
    exact twoFibreProductLift_comm.{u,u+1} q y.map (𝟙 (Rep(U))) (schemeStackMap a) θ
  obtain ⟨C, hC⟩ := relativeDmCotangentPresentation_baseChange (D(U)) q A y
  let hY := (D(y.U)).isAlgebraicStack
  let L := A.cotangentObject (D(U)) hS
  let u₁ := (RelativeDmCotangentDescent (D(U)) hW hS hY q (baseChangeSnd (X := schemeStack U) (B := S) q y)
    π y.map sqCell A C).val
  have hu : IsIso u₁ := hC
  let i := ((dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).app L).symm ≪≫
    ((dmEtaleDerivedTwoMorphism (D(U)) (D(U)) fstCell).app L).symm ≪≫
    (dmDerivedPullbackCompIso π σ (D(U)) hW (D(U))).app L ≪≫
    (dmStackDerivedPullback σ hW (D(U))).mapIso (asIso u₁)
  refine ⟨C, i, ?_⟩
  have ht := cotangentDescentTwoCellTransport (D(U)) (D(U)) hS hY fstCell baseCell cell θ hc A B
  have hp := (relativeDmCotangent_pasting (D(U)) hW (D(U)) hS hY hY
    π y.map σ (𝟙 (Rep(y.U))) sqCell epsCell A C B).2.1
  dsimp only [d, i, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, asIso_hom]
  simp only [Category.assoc]
  apply congrArg (_ ≫ ·)
  exact ht.trans (congrArg (_ ≫ ·) hp)

end HodgeAtoms.Stack
