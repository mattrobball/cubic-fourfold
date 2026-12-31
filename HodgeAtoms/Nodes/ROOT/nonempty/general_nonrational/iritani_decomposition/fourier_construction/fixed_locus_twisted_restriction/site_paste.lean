module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_left_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_right_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] _root_.Child1

universe w

/-- The derived pullback comparison for a pasted triangle is the composite
of the two individual comparisons, using the specified site compositor. -/
theorem bigJFixed_site_paste
    {C A B D : Type w} [SmallCategory C] [SmallCategory A] [SmallCategory B] [SmallCategory D]
    {I : GrothendieckTopology C} {J : GrothendieckTopology A}
    {K : GrothendieckTopology B} {H : GrothendieckTopology D}
    {R : Sheaf I CommRingCat.{w}} {S : Sheaf J CommRingCat.{w}}
    {T : Sheaf K CommRingCat.{w}} {U : Sheaf H CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]
    (F : RingedToposMorphism R S) (p : RingedToposMorphism S T) (q : RingedToposMorphism T U)
    (F' : RingedToposMorphism R T) (F'' : RingedToposMorphism R U) (n : RingedToposMorphism S U)
    (σ₁ : RingedToposMorphism.Iso F' (F.comp p))
    (σ₂ : RingedToposMorphism.Iso F'' (F'.comp q))
    (σ₃ : RingedToposMorphism.Iso F'' (F.comp n))
    (δ : RingedToposMorphism.Iso n (p.comp q))
    (h : σ₂.trans ((ringedToposCompWhiskerFirstIso σ₁ q).trans
      (RingedToposMorphism.associator F p q)) = σ₃.trans (ringedToposCompWhiskerSecondIso F δ))
    (L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) :
    (ringedToposPastedPullbackComp F n F'' σ₃).hom.app L =
      (ringedToposPastedPullbackComp p q n δ).inv.app ((ringedToposTotalLeftPullback R S F).obj L) ≫
        (ringedToposTotalLeftPullback T U q).map ((ringedToposPastedPullbackComp F p F' σ₁).hom.app L) ≫
        (ringedToposPastedPullbackComp F' q F'' σ₂).hom.app L := by
  have a0 := ringedToposTotalLeftPullback_coherence.{w}.2.1 F
  let := a0.choose
  let := a0.choose_spec
  have a1 := ringedToposTotalLeftPullback_coherence.{w}.2.1 p
  let := a1.choose
  let := a1.choose_spec
  have a2 := ringedToposTotalLeftPullback_coherence.{w}.2.1 q
  let := a2.choose
  let := a2.choose_spec
  have a3 := ringedToposTotalLeftPullback_coherence.{w}.2.1 F'
  let := a3.choose
  let := a3.choose_spec
  have a4 := ringedToposTotalLeftPullback_coherence.{w}.2.1 F''
  let := a4.choose
  let := a4.choose_spec
  have a5 := ringedToposTotalLeftPullback_coherence.{w}.2.1 n
  let := a5.choose
  let := a5.choose_spec
  have a6 := ringedToposTotalLeftPullback_coherence.{w}.2.1 (F.comp p)
  let := a6.choose
  let := a6.choose_spec
  have a7 := ringedToposTotalLeftPullback_coherence.{w}.2.1 (F'.comp q)
  let := a7.choose
  let := a7.choose_spec
  have a8 := ringedToposTotalLeftPullback_coherence.{w}.2.1 (F.comp n)
  let := a8.choose
  let := a8.choose_spec
  have a9 := ringedToposTotalLeftPullback_coherence.{w}.2.1 (p.comp q)
  let := a9.choose
  let := a9.choose_spec
  have a10 := ringedToposTotalLeftPullback_coherence.{w}.2.1 ((F.comp p).comp q)
  let := a10.choose
  let := a10.choose_spec
  have a11 := ringedToposTotalLeftPullback_coherence.{w}.2.1 (F.comp (p.comp q))
  let := a11.choose
  let := a11.choose_spec
  have hL := totalPullbackCompositionComparison_left_naturality q σ₁ _
    (ringedToposCompWhiskerFirstIso_alpha σ₁ q)
  have hR := totalPullbackCompositionComparison_right_naturality F δ _
    (ringedToposCompWhiskerSecondIso_alpha F δ)
  have hA : totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator F p q) ≪≫
      totalPullbackCompositionComparison.{w} F (p.comp q) ≪≫
      Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R S F) (totalPullbackCompositionComparison.{w} p q) =
      totalPullbackCompositionComparison.{w} (F.comp p) q ≪≫
      Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} F p) (ringedToposTotalLeftPullback T U q) ≪≫
      Functor.associator (ringedToposTotalLeftPullback R S F) (ringedToposTotalLeftPullback S T p) (ringedToposTotalLeftPullback T U q) := by
    rw [totalPullbackTwoMorphismComparison_eq_coherence (RingedToposMorphism.associator F p q)]
    exact (ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec.choose_spec.choose_spec.2.2.2.1 F p q
  have hT := congrArg (fun e => totalPullbackTwoMorphismComparison.{w} e) h
  simp only [totalPullbackTwoMorphismComparison_trans] at hT
  have key : (ringedToposPastedPullbackComp F' q F'' σ₂).inv ≫
        Functor.whiskerRight (ringedToposPastedPullbackComp F p F' σ₁).inv
          (ringedToposTotalLeftPullback T U q) ≫ (Functor.associator (ringedToposTotalLeftPullback R S F) (ringedToposTotalLeftPullback S T p) (ringedToposTotalLeftPullback T U q)).hom =
      (ringedToposPastedPullbackComp F n F'' σ₃).inv ≫
        Functor.whiskerLeft (ringedToposTotalLeftPullback R S F)
          (ringedToposPastedPullbackComp p q n δ).inv := by
    have hL' := congrArg Iso.hom hL
    have hR' := congrArg Iso.hom hR
    have hA' := congrArg Iso.hom hA
    have hT' := congrArg Iso.hom hT
    simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom] at hL' hR' hA' hT'
    simp only [ringedToposPastedPullbackComp_inv]
    erw [Functor.whiskerRight_comp, Functor.whiskerLeft_comp, Category.assoc,
      Category.assoc (Functor.whiskerRight _ _), Category.assoc (totalPullbackTwoMorphismComparison σ₃).hom]
    erw [← reassoc_of% hL', ← hA', reassoc_of% hT', reassoc_of% hR']
    rfl
  have hk := congrArg (fun t => t.app L) key
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id] at hk
  apply (cancel_epi ((ringedToposPastedPullbackComp F n F'' σ₃).inv.app L)).mp
  rw [Iso.inv_hom_id_app, ← Category.assoc, ← hk, Category.assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app]
end HodgeAtoms.Stack
