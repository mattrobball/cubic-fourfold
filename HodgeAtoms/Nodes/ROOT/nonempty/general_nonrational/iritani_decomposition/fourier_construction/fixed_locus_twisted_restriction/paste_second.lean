module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.paste_first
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
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
namespace HodgeAtoms.Stack
variable {C₁ C₂ C₃ D E : Type 1} [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃]
  [SmallCategory D] [SmallCategory E]
  {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
  {J₃ : GrothendieckTopology C₃} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
  {R₁ : Sheaf J₁ CommRingCat.{1}} {R₂ : Sheaf J₂ CommRingCat.{1}}
  {R₃ : Sheaf J₃ CommRingCat.{1}} {A : Sheaf K CommRingCat.{1}} {B : Sheaf H CommRingCat.{1}}

variable {F : RingedToposMorphism A R₁} {f : RingedToposMorphism B R₃}
  {p₁ : RingedToposMorphism R₁ R₂} {p₂ : RingedToposMorphism R₂ R₃}
  {p : RingedToposMorphism R₁ R₃} {t : RingedToposMorphism A B}
  {σP : RingedToposMorphism.Iso p (p₁.comp p₂)}
  {r : RingedToposMorphism.Iso (F.comp p) (t.comp f)}
set_option backward.isDefEq.respectTransparency false in
/-- Insert identity base cells after pasting through the absolute chart. -/
theorem bigJFixed_paste_second {d : RingedToposMorphism A R₂} {q : RingedToposMorphism A A}
    {σQ : RingedToposMorphism.Iso t (q.comp t)}
    {u : RingedToposMorphism.Iso (F.comp p₁) (q.comp d)}
    {v : RingedToposMorphism.Iso (d.comp p₂) (t.comp f)}
    (z : RingedToposMorphism.Iso q (RingedToposMorphism.id A))
    (hunit : (σQ.trans (ringedToposCompWhiskerFirstIso z t)).trans
      (RingedToposMorphism.leftUnitor t) = RingedToposMorphism.Iso.refl _)
    (hpaste : RingedToposChartCellPastes r u v σP σQ) :
    RingedToposChartCellPastes
      (r.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor (t.comp f))))
      u (v.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor (t.comp f))))
      σP (ringedToposIsoSymm ((ringedToposCompWhiskerFirstIso z (RingedToposMorphism.id A)).trans
        (RingedToposMorphism.leftUnitor (RingedToposMorphism.id A)))) := by
  rw [ringedToposChartCellPastes_iff] at hpaste ⊢
  have ha := congrArg (fun k => k.toGeometricIso.alpha) hunit
  simp only [RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.refl_alpha,
    ringedToposIsoSymm_alpha, ringedToposCompWhiskerFirstIso_alpha,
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
  erw [f.geometric.L.map_id (t.geometric.L.obj X), (t.comp f).geometric.L.map_id X]
  rfl

end HodgeAtoms.Stack

