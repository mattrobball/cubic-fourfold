module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_counit_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.paste_first
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- Removing the identity base cell from a pasted chart gives the site comparison law. -/
theorem bigJFixed_site_relation
    {C A B D : Type 1} [SmallCategory C] [SmallCategory A] [SmallCategory B] [SmallCategory D]
    {I : GrothendieckTopology C} {J : GrothendieckTopology A}
    {K : GrothendieckTopology B} {H : GrothendieckTopology D}
    {R : Sheaf I CommRingCat.{1}} {S : Sheaf J CommRingCat.{1}}
    {T : Sheaf K CommRingCat.{1}} {U : Sheaf H CommRingCat.{1}}
    {F : RingedToposMorphism R S} {p : RingedToposMorphism S T} {q : RingedToposMorphism T U}
    {F' : RingedToposMorphism R T} {F'' : RingedToposMorphism R U} {n : RingedToposMorphism S U}
    {δ : RingedToposMorphism.Iso n (p.comp q)} {t : RingedToposMorphism R R}
    {σQ : RingedToposMorphism.Iso t (t.comp t)}
    {d₁ : RingedToposMorphism.Iso (F.comp p) (t.comp F')}
    {d₂ : RingedToposMorphism.Iso (F'.comp q) (t.comp F'')}
    {d₃ : RingedToposMorphism.Iso (F.comp n) (t.comp F'')}
    (z : RingedToposMorphism.Iso t (RingedToposMorphism.id R))
    (hunit : (σQ.trans (ringedToposCompWhiskerFirstIso z t)).trans
      (RingedToposMorphism.leftUnitor t) = RingedToposMorphism.Iso.refl _)
    (hpaste : RingedToposChartCellPastes d₃ d₁ d₂ δ σQ) :
    let σ₁ := ringedToposIsoSymm (d₁.trans ((ringedToposCompWhiskerFirstIso z F').trans
      (RingedToposMorphism.leftUnitor F')))
    let σ₂ := ringedToposIsoSymm (d₂.trans ((ringedToposCompWhiskerFirstIso z F'').trans
      (RingedToposMorphism.leftUnitor F'')))
    let σ₃ := ringedToposIsoSymm (d₃.trans ((ringedToposCompWhiskerFirstIso z F'').trans
      (RingedToposMorphism.leftUnitor F'')))
    σ₂.trans ((ringedToposCompWhiskerFirstIso σ₁ q).trans
      (RingedToposMorphism.associator F p q)) = σ₃.trans (ringedToposCompWhiskerSecondIso F δ) := by
  dsimp only
  apply RingedToposMorphism.Iso.eq_of_alpha_eq
  rw [ringedToposChartCellPastes_iff] at hpaste
  have ha := congrArg (fun k => k.toGeometricIso.alpha) hunit
  simp only [RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.refl_alpha,
    ringedToposIsoSymm_alpha, ringedToposCompWhiskerFirstIso_alpha,
    ringedToposCompWhiskerSecondIso_alpha, ringedToposAssociator_alpha,
    bigJFixed_left_alpha] at ha ⊢
  have hb := congrArg (σQ.toGeometricIso.alpha.symm ≪≫ ·) ha
  simp only [← CategoryTheory.Iso.trans_assoc, CategoryTheory.Iso.symm_self_id,
    CategoryTheory.Iso.refl_trans, CategoryTheory.Iso.trans_refl] at hb
  rw [hpaste, ← hb]
  apply CategoryTheory.Iso.ext
  apply NatTrans.ext
  funext X
  simp
  repeat erw [Category.id_comp]
  erw [Category.comp_id]
  have hn := d₂.toGeometricIso.alpha.inv.naturality (z.toGeometricIso.alpha.inv.app X)
  erw [← Category.assoc (F''.geometric.L.map (t.geometric.L.map (z.toGeometricIso.alpha.inv.app X))),
    hn]
  simp only [Category.assoc]
  rfl
end HodgeAtoms.Stack
