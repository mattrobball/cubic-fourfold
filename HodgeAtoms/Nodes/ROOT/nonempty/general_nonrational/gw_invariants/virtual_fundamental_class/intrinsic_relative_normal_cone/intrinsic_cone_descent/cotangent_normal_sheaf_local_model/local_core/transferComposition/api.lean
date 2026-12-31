module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Two successive transfers of polynomial cotangent resolutions agree
with the outer transfer after comparison of the pullbacks. -/
theorem cotangentTransferComplexMap_comp
    {C C' Cm : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [Jm.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify Jm AddCommGrpCat.{w}] [Jm.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {TA : Sheaf J CommRingCat.{w}}
    {TB : Sheaf J' CommRingCat.{w}} {Tm : Sheaf Jm CommRingCat.{w}}
    {ψ : TA ⟶ RA} {ψ' : TB ⟶ RB}
    {ψm : Tm ⟶ Bm}
    {p : RingedToposMorphism RA RB}
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {σP : RingedToposMorphism.Iso p (p₁.comp p₂)}
    {a₁ : (ringedInverseImage p₁.geometric).obj TA ⟶
      Tm}
    {a₂ : (ringedInverseImage p₂.geometric).obj Tm ⟶
      TB}
    {aComp : (ringedInverseImage p.geometric).obj TA ⟶
      TB}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RA))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [(modulePullback RA Bm p₁).Additive] [(modulePullback Bm RB p₂).Additive] [(modulePullback RA RB p).Additive]
    [((modulePullback RA Bm p₁) ⋙ (modulePullback Bm RB p₂)).Additive]
    [(modulePullback RA RB (p₁.comp p₂)).Additive]
    (haComp : aComp =
      (RingedToposMorphism.inverseImageTwoMorphismComparison σP.toGeometricIso).hom.app
          TA ≫
        (RingedToposMorphism.inverseImageCompositionComparison p₁.geometric
          p₂.geometric).hom.app TA ≫
        (ringedInverseImage p₂.geometric).map a₁ ≫ a₂)
    (comm₁ : (ringedInverseImage p₁.geometric).map ψ ≫ p₁.structureMap =
      a₁ ≫ ψm)
    (comm₂ : (ringedInverseImage p₂.geometric).map ψm ≫ p₂.structureMap =
      a₂ ≫ ψ')
    (commOuter : (ringedInverseImage p.geometric).map ψ ≫ p.structureMap =
      aComp ≫ ψ') :
    let L := cotangentCochainComplexOfSheafMap ψ
    let i := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso σP).trans (modulePullbackCompIso p₁ p₂)).symm (ComplexShape.up ℤ)
    ((modulePullback Bm RB p₂).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (cotangentTransferComplexMap ψ ψm p₁ a₁ comm₁) ≫
        cotangentTransferComplexMap ψm ψ' p₂ a₂ comm₂ =
      i.hom.app L ≫ cotangentTransferComplexMap ψ ψ' p aComp commOuter := by
  intro L i
  apply (cancel_epi (i.inv.app L)).mp
  rw [Iso.inv_hom_id_app_assoc]
  exact (cotangentTransferComplexMap_paste haComp comm₁ comm₂ commOuter).symm
end HodgeAtoms.Stack
