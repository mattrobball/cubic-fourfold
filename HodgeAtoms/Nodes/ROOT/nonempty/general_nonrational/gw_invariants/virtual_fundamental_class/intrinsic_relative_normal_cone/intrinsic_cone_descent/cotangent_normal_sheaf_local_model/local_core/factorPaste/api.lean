module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedToposFactorizationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_eq_transport_alpha
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

open CategoryTheory.Sheaf.RingedToposMorphism
set_option backward.isDefEq.respectTransparency false in
/-- A ringed square factors through the corresponding square on inverse image
rings and the square of changes of rings with its prescribed unitors. -/
theorem ringedToposFactorization_paste :
    let B := (ringedInverseImage f.geometric).obj R
    let B' := (ringedInverseImage f'.geometric).obj R'
    let a : RingedToposMorphism R B := ⟨f.geometric, 𝟙 B⟩
    let a' : RingedToposMorphism R' B' := ⟨f'.geometric, 𝟙 B'⟩
    let i := ringedToposMorphismOfRingMap f.structureMap
    let i' := ringedToposMorphismOfRingMap f'.structureMap
    let b := (squareBaseRingMap f f' h g e).1
    let v : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B S' := ⟨g.geometric, b ≫ f'.structureMap⟩
    ∀ (σ : RingedToposMorphism.Iso p (i.comp g)) (ρ : RingedToposMorphism.Iso p (v.comp i')),
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm →
    ρ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm →
    ∃ (s : RingedToposMorphism.Iso (a.comp v) (h.comp a'))
      (t : RingedToposMorphism.Iso (i.comp g) (v.comp i')),
      s.toGeometricIso = e.toGeometricIso ∧ σ.trans t = ρ ∧
      RingedToposChartCellPastes (ringedToposIsoSymm e) (ringedToposIsoSymm s)
        (ringedToposIsoSymm t) (ringedToposIsoSymm (ringedToposFactorizationIso f'))
          (ringedToposIsoSymm (ringedToposFactorizationIso f)) := by
  intro B B' a a' i i' b v p σ ρ hσ hρ
  have hs : ∃ s : RingedToposMorphism.Iso (a.comp v) (h.comp a'), s.toGeometricIso = e.toGeometricIso := by
    refine ⟨⟨e.toGeometricIso, ?_⟩, rfl⟩
    rw [comp_structureMap, comp_structureMap]
    dsimp only [a, v, a', b]
    erw [squareBaseRingMap_val, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      CategoryTheory.Iso.hom_inv_id_app_assoc]
  obtain ⟨s, hs⟩ := hs
  let t := (ringedToposIsoSymm σ).trans ρ
  refine ⟨s, t, hs, ?_, ?_⟩
  · apply RingedToposMorphism.Iso.eq_of_alpha_eq
    simp only [t, RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha,
      ← CategoryTheory.Iso.trans_assoc, CategoryTheory.Iso.self_symm_id, CategoryTheory.Iso.refl_trans]
  · apply (ringedToposChartCellPastes_iff _ _ _ _ _).mpr
    simp only [t, ringedToposIsoSymm_alpha, RingedToposMorphism.Iso.trans_alpha, hs, hσ, hρ]
    have h1 : (ringedToposFactorizationIso f).toGeometricIso.alpha =
        Functor.rightUnitor f.geometric.L := rfl
    have h2 : (ringedToposFactorizationIso f').toGeometricIso.alpha =
        Functor.rightUnitor f'.geometric.L := rfl
    rw [h1, h2]
    apply CategoryTheory.Iso.ext
    apply NatTrans.ext
    funext X
    simp [a, a', i, i', v, ringedToposMorphismOfRingMap]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
      Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
end HodgeAtoms.Stack.CotangentLocal
