module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api

/-!
# The cotangent comparison map of complexes: its derived image and its stalks
-/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

set_option backward.isDefEq.respectTransparency false in
/-- If the stalk at `p` of the let-bound cochain map `n` of
`arrowIso_stalk_ringedToposCotangent_fundamental` is isomorphic to a map `G` of complexes, so is
the stalk of `cotangentTransferComplexMap`. -/
theorem arrowIso_stalk_transferMap_of_let
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (p : K.Point.{w})
    (G : Arrow (CochainComplex
      (ModuleCat.{w} ((p.presheafFiber (A := CommRingCat.{w})).obj B'.obj)) ℤ))
    (h : let F := modulePullback B B' g
      let adj : F ⊣ moduleDirectImage g :=
        CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction B B' g
      let H := modulePullback_preserves_kflat_and_quasi_iso B B' g
      letI : F.Additive := H.choose
      let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
      let s := cotangentSimplicialModuleOfSheafMap.{w} φ
      let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
      let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
      let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
      let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
      let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
      let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
        (ComplexShape.embeddingDownNat.extendFunctor _).map m
      Nonempty (Arrow.mk (((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
        (ComplexShape.up ℤ)).map n) ≅ G)) :
    Nonempty (Arrow.mk (((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
      (ComplexShape.up ℤ)).map (cotangentTransferComplexMap φ φ' g a comm)) ≅ G) := by
  first
    | exact h
    | (unfold cotangentTransferComplexMap; exact h)

set_option backward.isDefEq.respectTransparency false in
/-- The derived cotangent map of a square of ringed topoi is the comparison of the derived with
the ordinary module pullback on the cotangent complex, followed by the image of
`cotangentTransferComplexMap` in the derived category. -/
theorem ringedToposCotangentMap_eq_transferMap
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))] :
    ringedToposCotangentMap φ φ' g a comm =
      (ringedToposPullbackCochainComparison B B' g).app
          (cotangentCochainComplexOfSheafMap.{w} φ) ≫
        DerivedCategory.Q.map (cotangentTransferComplexMap φ φ' g a comm) := by
  let F := modulePullback B B' g
  have : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
  let K₁ := cotangentCochainComplexOfSheafMap.{w} φ
  have hQh : DerivedCategory.Qh.map
        ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K₁) =
      𝟙 (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁))) :=
    (congrArg DerivedCategory.Qh.map
      (show (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K₁ = 𝟙 _ from rfl)).trans
      (DerivedCategory.Qh.map_id _)
  rw [ringedToposCotangentMap_def, ringedToposPullbackCochainComparison_app]
  dsimp only
  rw [hQh]
  erw [Category.id_comp]
  simp only [Category.assoc]
  repeat erw [Category.assoc]
  rfl

end HodgeAtoms.Stack
