module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cech_square_augmentation_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cech_square_augmentation_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.cell_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_atlas_source_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_eq_transport_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Opposite SimplicialSpaceEtaleSite
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SM" => HodgeAtoms.Stack.ofPresheafHom
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem dmCotangentPresentationCubeCell_paste
    {S X Y : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (A₀ : SmoothAtlas S.toSchPseudofunctor)
    (A₁ : SmoothAtlas X.toSchPseudofunctor)
    (A₂ : SmoothAtlas Y.toSchPseudofunctor)
    {u₁ : A₁.U ⟶ A₀.U} {u₂ : A₂.U ⟶ A₁.U} {m : A₂.U ⟶ A₀.U}
    (c₁ : SM (yoneda.map u₁) ≫ A₀.map ≅ A₁.map ≫ f)
    (c₂ : SM (yoneda.map u₂) ≫ A₁.map ≅ A₂.map ≫ g)
    (c₁₂ : SM (yoneda.map m) ≫ A₀.map ≅ A₂.map ≫ g ≫ f)
    (s : SM (yoneda.map m) ≅ SM (yoneda.map u₂) ≫ SM (yoneda.map u₁))
    (hc : c₁₂ = ((((Bicategory.whiskerRightIso s A₀.map ≪≫ (α_ _ _ _)) ≪≫
        Bicategory.whiskerLeftIso (SM (yoneda.map u₂)) c₁) ≪≫
        (α_ _ _ _).symm) ≪≫ Bicategory.whiskerRightIso c₂ f) ≪≫ (α_ _ _ _))
    {q₁ q₂ : _}
    (v₁ : relativeCechSquareHasPoints hS.isAlgebraicStack hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
      A₀ A₁ u₁ c₁
      (relativeCechSquareSourceMap hS.isAlgebraicStack hX.isAlgebraicStack
        (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
        A₀ A₁ u₁ c₁) q₁)
    (v₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) g g
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
      A₁ A₂ u₂ c₂
      (relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) g g
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
        A₁ A₂ u₂ c₂) q₂)
    (δ₁ : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hS.isAlgebraicStack (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A₀ hS).comp
        (Ringed (relativeCechSquareSourceMap hS.isAlgebraicStack hX.isAlgebraicStack
          (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A₀ A₁ u₁ c₁)))
      ((inducedEtaleRingedToposMorphism f hS hX).comp
        (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A₁ hX)))
    (δ₂ : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A₁ hX).comp
        (Ringed (relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) g g
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
          A₁ A₂ u₂ c₂)))
      ((inducedEtaleRingedToposMorphism g hX hY).comp
        (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
          (stackIdentity_isRepresentable Y) A₂ hY)))
    (hrep₁ : relativeCechSquareAugmentationOnRepresentables hS hX
      hS.isAlgebraicStack hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
      A₀ A₁ u₁ c₁ v₁ δ₁)
    (hrep₂ : relativeCechSquareAugmentationOnRepresentables hX hY
      hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) g g
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
      A₁ A₂ u₂ c₂ v₂ δ₂) :
    let d₁ := relativeCechSquareSourceMap hS.isAlgebraicStack hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A₀ A₁ u₁ c₁
    let d₂ := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) g g
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm) A₁ A₂ u₂ c₂
    let cellGF : (g ≫ f) ≫ (𝟙 S.toSchPseudofunctor) ≅ (𝟙 Y.toSchPseudofunctor) ≫ (g ≫ f) :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ f)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ f)).symm
    let p₁₂ := relativeCechSquareSourceMap hS.isAlgebraicStack hY.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable Y)
      (g ≫ f) (g ≫ f) cellGF A₀ A₂ m c₁₂
    ∃ (hp : p₁₂ = d₂ ≫ d₁)
      (σ : RingedToposMorphism.Iso (Ringed p₁₂) ((Ringed d₁).comp (Ringed d₂)))
      (q₁₂ : _)
      (v₁₂ : relativeCechSquareHasPoints hS.isAlgebraicStack hY.isAlgebraicStack
        (𝟙 S.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable Y)
        (g ≫ f) (g ≫ f) cellGF A₀ A₂ m c₁₂ p₁₂ q₁₂)
      (cmp : RingedToposMorphism.Iso
        ((relativeCotangentAugmentation hS.isAlgebraicStack (𝟙 S.toSchPseudofunctor)
            (stackIdentity_isRepresentable S) A₀ hS).comp (Ringed p₁₂))
        ((inducedEtaleRingedToposMorphism (g ≫ f) hS hY).comp
          (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
            (stackIdentity_isRepresentable Y) A₂ hY))),
      σ.toGeometricIso.beta =
        eqToIso (congrArg (fun a => (Ringed a).geometric.R) hp) ≪≫
          (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
            (pullbackFunctorCompIso d₁ d₂) (Type (u + 1)) _
            (topology _) (topology _) (topology _)
            (pullbackFunctor_isSiteMorphism d₁).1
            (pullbackFunctor_isSiteMorphism d₂).1
            (pullbackFunctor_isSiteMorphism (d₂ ≫ d₁)).1).symm ∧
      RingedToposChartCellPastes cmp δ₁ δ₂ σ (etaleRingedToposCompositionIso f g hS hX hY) ∧
      relativeCechSquareAugmentationOnRepresentables hS hY
        hS.isAlgebraicStack hY.isAlgebraicStack
        (𝟙 S.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable Y)
        (g ≫ f) (g ≫ f) cellGF A₀ A₂ m c₁₂ v₁₂ cmp := by
  intro d₁ d₂ cellGF p₁₂
  have hp : p₁₂ = d₂ ≫ d₁ :=
    relativeCechAtlasSource_paste hS.isAlgebraicStack hX.isAlgebraicStack hY.isAlgebraicStack
      f g A₀ A₁ A₂ c₁ c₂ c₁₂ s hc
  obtain ⟨σ, hσ⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso d₁ d₂ p₁₂ hp
  obtain ⟨q₁₂, v₁₂⟩ := relativeCechSquareSourceMap_hasPoints hS.isAlgebraicStack hY.isAlgebraicStack
    (𝟙 S.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable Y)
    (g ≫ f) (g ≫ f) cellGF A₀ A₂ m c₁₂
  obtain ⟨cmp, hcmp_paste⟩ := ringedToposChartCellPastes_exists δ₁ δ₂ σ
    (etaleRingedToposCompositionIso f g hS hX hY)
  have hcmp_rep := relativeCechSquareAugmentation_paste hS hX hY f g A₀ A₁ A₂
    c₁ c₂ c₁₂ s hc hp σ hσ v₁ v₂ v₁₂ δ₁ δ₂ cmp hrep₁ hrep₂
    ((ringedToposChartCellPastes_iff _ _ _ _ _).mp hcmp_paste)
  exact ⟨hp, σ, q₁₂, v₁₂, cmp, hσ, hcmp_paste, hcmp_rep⟩

end HodgeAtoms.Stack
