module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.pastedSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
universe w
open TauCeti.SheafOfModules (ringCatSheaf)
set_option backward.isDefEq.respectTransparency false in
/-- The cotangent maps for a square of ringed topoi agree after the derived
pullback comparison when the maps on coefficient rings agree. -/
theorem ringedToposCotangentMap_pullbackSquare
    {C C' Cm Cn : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory Cn]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {Jn : GrothendieckTopology Cn}
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {Bn : Sheaf Jn CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bn))]
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {p₃ : RingedToposMorphism RA Bn} {p₄ : RingedToposMorphism Bn RB}
    (sq : RingedToposMorphism.Iso (p₁.comp p₂) (p₃.comp p₄))
    {T : Sheaf J CommRingCat.{w}} {T' : Sheaf J' CommRingCat.{w}}
    {U : Sheaf Jm CommRingCat.{w}} {V : Sheaf Jn CommRingCat.{w}}
    {α : T ⟶ RA} {β : U ⟶ Bm} {γ : V ⟶ Bn} {δ : T' ⟶ RB}
    {a : (ringedInverseImage p₁.geometric).obj T ⟶ U}
    {b : (ringedInverseImage p₂.geometric).obj U ⟶ T'}
    {c : (ringedInverseImage p₃.geometric).obj T ⟶ V}
    {d : (ringedInverseImage p₄.geometric).obj V ⟶ T'}
    (ha : (ringedInverseImage p₁.geometric).map α ≫ p₁.structureMap = a ≫ β)
    (hb : (ringedInverseImage p₂.geometric).map β ≫ p₂.structureMap = b ≫ δ)
    (hc : (ringedInverseImage p₃.geometric).map α ≫ p₃.structureMap = c ≫ γ)
    (hd : (ringedInverseImage p₄.geometric).map γ ≫ p₄.structureMap = d ≫ δ)
    (he : (ringedInverseImage p₂.geometric).map a ≫ b =
      (inverseImageCompositionComparison p₁.geometric p₂.geometric).inv.app T ≫
      (inverseImageTwoMorphismComparison sq.toGeometricIso).hom.app T ≫
      (inverseImageCompositionComparison p₃.geometric p₄.geometric).hom.app T ≫
      (ringedInverseImage p₄.geometric).map c ≫ d) :
    (ringedToposTotalLeftPullback Bm RB p₂).map (ringedToposCotangentMap α β p₁ a ha) ≫
      ringedToposCotangentMap β δ p₂ b hb =
    (ringedToposDerivedPullbackSquareIso p₁ p₄ p₃ p₂ sq).inv.app
        ((DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf RA))).obj (cotangentCochainComplexOfSheafMap.{w} α)) ≫
      (ringedToposTotalLeftPullback Bn RB p₄).map (ringedToposCotangentMap α γ p₃ c hc) ≫
      ringedToposCotangentMap γ δ p₄ d hd := by
  let σ := RingedToposMorphism.Iso.refl (p₁.comp p₂)
  let τ := inverseImageTwoMorphismComparison σ.toGeometricIso ≪≫
    inverseImageCompositionComparison p₁.geometric p₂.geometric
  let z := τ.hom.app T ≫ (ringedInverseImage p₂.geometric).map a ≫ b
  have hz : (ringedInverseImage (p₁.comp p₂).geometric).map α ≫ (p₁.comp p₂).structureMap =
      z ≫ δ := by
    have hn := τ.hom.naturality α
    simp only [Functor.comp_map] at hn
    have hh : (p₁.comp p₂).structureMap = τ.hom.app RA ≫
        (ringedInverseImage p₂.geometric).map p₁.structureMap ≫ p₂.structureMap := by
      dsimp only [τ, CategoryTheory.Iso.trans_hom, NatTrans.comp_app]
      rw [Category.assoc, ← σ.structureMap_compat]
      exact comp_structureMap _ _
    unfold z
    rw [hh, ← Category.assoc, hn, Category.assoc, ← Functor.map_comp_assoc, ha,
      Functor.map_comp, Category.assoc, hb, Category.assoc, Category.assoc]
  have hz' : z = (inverseImageTwoMorphismComparison (σ.trans sq).toGeometricIso).hom.app T ≫
      (inverseImageCompositionComparison p₃.geometric p₄.geometric).hom.app T ≫
      (ringedInverseImage p₄.geometric).map c ≫ d := by
    have hg : inverseImageTwoMorphismComparison (σ.trans sq).toGeometricIso =
        inverseImageTwoMorphismComparison σ.toGeometricIso ≪≫
          inverseImageTwoMorphismComparison sq.toGeometricIso :=
      twoMorphismComparisonFunctoriality.2 _ _ _ σ.toGeometricIso sq.toGeometricIso
    simp only [z, τ, hg, CategoryTheory.Iso.trans_hom, NatTrans.comp_app, he,
      Category.assoc, CategoryTheory.Iso.hom_inv_id_app_assoc]
  have H := (ringedToposCotangentMap_paste (σP := σ) (aComp := z)
    (by simp only [z, τ, CategoryTheory.Iso.trans_hom, NatTrans.comp_app, Category.assoc]) ha hb hz).symm.trans
    (ringedToposCotangentMap_paste (σP := σ.trans sq) hz' hc hd hz)
  rw [← pastedPullbackSquare σ sq, NatTrans.comp_app, Category.assoc] at H
  exact (cancel_epi _).mp H
end HodgeAtoms.Stack.CotangentLocal
