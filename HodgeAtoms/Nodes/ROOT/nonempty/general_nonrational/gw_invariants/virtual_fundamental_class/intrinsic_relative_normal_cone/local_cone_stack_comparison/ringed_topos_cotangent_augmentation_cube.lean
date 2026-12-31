module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

private theorem totalPullbackTwoMorphismComparison_refl
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))] :
    (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.Iso.refl f)).hom = 𝟙 _ := by
  have hrr : (RingedToposMorphism.Iso.refl f).trans (RingedToposMorphism.Iso.refl f) =
      RingedToposMorphism.Iso.refl f := by
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    rw [RingedToposMorphism.Iso.trans_alpha]
    have hα : (RingedToposMorphism.Iso.refl f).toGeometricIso.alpha = Iso.refl _ :=
      (RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
    rw [hα]
    exact Iso.refl_trans _
  have ht := totalPullbackTwoMorphismComparison_trans.{w}
    (RingedToposMorphism.Iso.refl f) (RingedToposMorphism.Iso.refl f)
  rw [hrr] at ht
  have hhom : (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.Iso.refl f)).hom =
      (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.Iso.refl f)).hom ≫
        (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.Iso.refl f)).hom :=
    congrArg Iso.hom ht
  exact (cancel_epi
    (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.Iso.refl f)).hom).mp
    (hhom.symm.trans (Category.comp_id _).symm)

/-- The hom component of `totalPullbackTwoMorphismComparison` of the symmetric of a
ringed-topos isomorphism `e` is the inverse component for `e`. -/
theorem totalPullbackTwoMorphismComparison_symm
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f g : RingedToposMorphism R S} (e : RingedToposMorphism.Iso f g)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))]
    [(modulePullback R S g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))] :
    (totalPullbackTwoMorphismComparison.{w} (ringedToposIsoSymm e)).hom =
      (totalPullbackTwoMorphismComparison.{w} e).inv := by
  have he : e.trans (ringedToposIsoSymm e) = RingedToposMorphism.Iso.refl f := by
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    rw [RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha, Iso.self_symm_id]
    exact ((RingedToposMorphism.geometricIsoFromInverseImage_projections _).1).symm
  have ht := totalPullbackTwoMorphismComparison_trans.{w} e (ringedToposIsoSymm e)
  rw [he] at ht
  have hhom : (totalPullbackTwoMorphismComparison.{w} e).hom ≫
      (totalPullbackTwoMorphismComparison.{w} (ringedToposIsoSymm e)).hom = 𝟙 _ :=
    (congrArg Iso.hom ht).symm.trans (totalPullbackTwoMorphismComparison_refl f)
  exact ((Iso.eq_inv_comp _).mpr hhom).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `ringedToposCotangentAugmentationMate` with respect to
`ringedToposCotangentDescendedMap` on a commutative cube of ringed topoi whose two
diagonal pastings agree. -/
@[blueprint "ringed_topos_cotangent_augmentation_cube"]
theorem ringedToposCotangentAugmentationMate_natural
    {CR₁ CR₂ CS₁ CS₂ CT₁ CT₂ CB₁ CB₂ : Type w}
    [SmallCategory CR₁] [SmallCategory CR₂] [SmallCategory CS₁] [SmallCategory CS₂]
    [SmallCategory CT₁] [SmallCategory CT₂] [SmallCategory CB₁] [SmallCategory CB₂]
    {JR₁ : GrothendieckTopology CR₁} {JR₂ : GrothendieckTopology CR₂}
    {JS₁ : GrothendieckTopology CS₁} {JS₂ : GrothendieckTopology CS₂}
    {JT₁ : GrothendieckTopology CT₁} {JT₂ : GrothendieckTopology CT₂}
    {JB₁ : GrothendieckTopology CB₁} {JB₂ : GrothendieckTopology CB₂}
    [JR₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JR₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JT₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JT₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JB₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JB₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify JR₁ AddCommGrpCat.{w}] [JR₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JR₂ AddCommGrpCat.{w}] [JR₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS₁ AddCommGrpCat.{w}] [JS₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS₂ AddCommGrpCat.{w}] [JS₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JT₁ AddCommGrpCat.{w}] [JT₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JT₂ AddCommGrpCat.{w}] [JT₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JB₁ AddCommGrpCat.{w}] [JB₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JB₂ AddCommGrpCat.{w}] [JB₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf JR₁ CommRingCat.{w}} {R₂ : Sheaf JR₂ CommRingCat.{w}}
    {S₁ : Sheaf JS₁ CommRingCat.{w}} {S₂ : Sheaf JS₂ CommRingCat.{w}}
    {T₁ : Sheaf JT₁ CommRingCat.{w}} {T₂ : Sheaf JT₂ CommRingCat.{w}}
    {B₁ : Sheaf JB₁ CommRingCat.{w}} {B₂ : Sheaf JB₂ CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₂))]
    (g₁ : RingedToposMorphism R₁ S₁) (g₂ : RingedToposMorphism R₂ S₂)
    (ηS : RingedToposMorphism R₁ R₂) (ηX : RingedToposMorphism S₁ S₂)
    (δ_top : RingedToposMorphism.Iso (g₁.comp ηX) (ηS.comp g₂))
    (φ₁ : RingedToposMorphism T₁ B₁) (φ₂ : RingedToposMorphism T₂ B₂)
    (ε'₁ : RingedToposMorphism R₁ T₁) (ε₁ : RingedToposMorphism S₁ B₁)
    (δ₁ : RingedToposMorphism.Iso (g₁.comp ε₁) (ε'₁.comp φ₁))
    (ε'₂ : RingedToposMorphism R₂ T₂) (ε₂ : RingedToposMorphism S₂ B₂)
    (δ₂ : RingedToposMorphism.Iso (g₂.comp ε₂) (ε'₂.comp φ₂))
    (q : RingedToposMorphism T₁ T₂) (p : RingedToposMorphism B₁ B₂)
    (d_P : RingedToposMorphism.Iso (φ₁.comp p) (q.comp φ₂))
    (eX : RingedToposMorphism.Iso (ε₁.comp p) (ηX.comp ε₂))
    (eS : RingedToposMorphism.Iso (ε'₁.comp q) (ηS.comp ε'₂))
    (δ_cube : RingedToposMorphism.Iso (g₁.comp (ηX.comp ε₂)) ((ηS.comp ε'₂).comp φ₂))
    (hR : RingedToposChartCellPastes δ_cube δ_top δ₂
      (RingedToposMorphism.Iso.refl (ηX.comp ε₂))
      (RingedToposMorphism.Iso.refl (ηS.comp ε'₂)))
    (hL : RingedToposChartCellPastes δ_cube δ₁ d_P
      (ringedToposIsoSymm eX) (ringedToposIsoSymm eS)) :
    (ringedToposTotalLeftPullback S₁ S₂ ηX).map
        (ringedToposCotangentAugmentationMate.{w} g₁ φ₁ ε'₁ ε₁ δ₁) ≫
      ringedToposCotangentDescendedMap.{w} ε₁ ε₂ ηX p q φ₁ φ₂ eX d_P =
    ringedToposCotangentBaseChange.{w} g₁ g₂ ηS ηX δ_top ≫
      ringedToposCotangentAugmentationMate.{w} g₂ φ₂ ε'₂ ε₂ δ₂ := by
  let A₁ := (derivedPullbackDirectImageAdjunction.{w} S₁ B₁ ε₁).derivedAdj
  let A₂ := (derivedPullbackDirectImageAdjunction.{w} S₂ B₂ ε₂).derivedAdj
  let θ := ringedToposDerivedPullbackSquareIso.{w} ε₁ ε₂ ηX p eX
  let L₁ := ringedToposCotangentComplex.{w} g₁
  let K₁ := ringedToposCotangentComplex.{w} φ₁
  let K₂ := ringedToposCotangentComplex.{w} φ₂
  apply (A₂.homEquiv _ _).symm.injective
  rw [ringedToposCotangentAugmentationMate_def, ringedToposCotangentAugmentationMate_def]
  dsimp only [ringedToposCotangentDescendedMap]
  rw [A₂.homEquiv_naturality_left_symm, A₂.homEquiv_naturality_left_symm]
  change (ringedToposTotalLeftPullback S₂ B₂ ε₂).map
        ((ringedToposTotalLeftPullback S₁ S₂ ηX).map
          (A₁.homEquiv L₁ K₁ (ringedToposCotangentBaseChange.{w} g₁ φ₁ ε'₁ ε₁ δ₁))) ≫
      (A₂.homEquiv _ _).symm (A₂.homEquiv _ _ _) =
    (ringedToposTotalLeftPullback S₂ B₂ ε₂).map
        (ringedToposCotangentBaseChange.{w} g₁ g₂ ηS ηX δ_top) ≫
      (A₂.homEquiv _ _).symm (A₂.homEquiv _ _ _)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hθ_nat := θ.hom.naturality (A₁.homEquiv L₁ K₁ (ringedToposCotangentBaseChange.{w} g₁ φ₁ ε'₁ ε₁ δ₁))
  dsimp only [Functor.comp_obj, Functor.comp_map] at hθ_nat
  rw [← Category.assoc, ← Category.assoc, hθ_nat, Category.assoc, Category.assoc,
    ← Category.assoc ((ringedToposTotalLeftPullback B₁ B₂ p).map _),
    ← (ringedToposTotalLeftPullback B₁ B₂ p).map_comp]
  have hcounit : (ringedToposTotalLeftPullback S₁ B₁ ε₁).map
        (A₁.homEquiv L₁ K₁ (ringedToposCotangentBaseChange.{w} g₁ φ₁ ε'₁ ε₁ δ₁)) ≫
      A₁.counit.app K₁ = ringedToposCotangentBaseChange.{w} g₁ φ₁ ε'₁ ε₁ δ₁ :=
    (A₁.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  dsimp only [A₁, K₁] at hcounit ⊢
  rw [hcounit]
  -- Precompose both sides with (totalPullbackCompositionComparison ηX ε₂).hom.app L₁
  have hηX := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := S₁) (S := S₂) ηX
  have hε₂ := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := S₂) (S := B₂) ε₂
  have hε₁ := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := S₁) (S := B₁) ε₁
  have hp := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := B₁) (S := B₂) p
  have hηε₂ := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := S₁) (S := B₂) (ηX.comp ε₂)
  have hε₁p := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := S₁) (S := B₂) (ε₁.comp p)
  let : _ := hηX.choose; let : _ := hηX.choose_spec
  let : _ := hε₂.choose; let : _ := hε₂.choose_spec
  let : _ := hε₁.choose; let : _ := hε₁.choose_spec
  let : _ := hp.choose; let : _ := hp.choose_spec
  let : _ := hηε₂.choose; let : _ := hηε₂.choose_spec
  let : _ := hε₁p.choose; let : _ := hε₁p.choose_spec
  apply (cancel_epi ((totalPullbackCompositionComparison.{w} ηX ε₂).hom.app L₁)).mp
  -- Identify RHS with ringedToposCotangentBaseChange for δ_cube via hR
  have hRHS := ringedToposCotangentBaseChange_of_ring_paste
    (δ := δ_cube) (d₁ := δ_top) (d₂ := δ₂)
    (σP := RingedToposMorphism.Iso.refl (ηX.comp ε₂))
    (ringedToposChartCellPastes_baseRingMap hR)
  have hLHS := ringedToposCotangentBaseChange_of_ring_paste
    (δ := δ_cube) (d₁ := δ₁) (d₂ := d_P)
    (σP := ringedToposIsoSymm eX)
    (ringedToposChartCellPastes_baseRingMap hL)
  have hPR : (ringedToposPastedPullbackComp ηX ε₂ (ηX.comp ε₂)
      (RingedToposMorphism.Iso.refl (ηX.comp ε₂))).inv.app L₁ =
      (totalPullbackCompositionComparison.{w} ηX ε₂).hom.app L₁ := by
    have h1 := ringedToposPastedPullbackComp_inv ηX ε₂ (ηX.comp ε₂)
      (RingedToposMorphism.Iso.refl (ηX.comp ε₂))
    rw [h1, totalPullbackTwoMorphismComparison_refl, Category.id_comp]
  have hPL : (ringedToposPastedPullbackComp ε₁ p (ηX.comp ε₂)
      (ringedToposIsoSymm eX)).inv.app L₁ =
      (totalPullbackCompositionComparison.{w} ηX ε₂).hom.app L₁ ≫ θ.hom.app L₁ := by
    have h1 := ringedToposPastedPullbackComp_inv ε₁ p (ηX.comp ε₂) (ringedToposIsoSymm eX)
    have hθ_hom : θ.hom = (totalPullbackCompositionComparison.{w} ηX ε₂).inv ≫
        (totalPullbackTwoMorphismComparison.{w} eX).inv ≫
        (totalPullbackCompositionComparison.{w} ε₁ p).hom := by
      rfl
    rw [h1, totalPullbackTwoMorphismComparison_symm, NatTrans.comp_app, hθ_hom]
    simp only [NatTrans.comp_app, ← Category.assoc]
    rw [Iso.hom_inv_id_app, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, ← hPL, Category.assoc, ← hLHS, ← hPR, ← hRHS]

end HodgeAtoms.Stack
