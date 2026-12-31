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
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
namespace HodgeAtoms.Stack
variable {C₁ C₂ C₃ D E : Type 1} [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃]
  [SmallCategory D] [SmallCategory E]
  {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
  {J₃ : GrothendieckTopology C₃} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
  {R₁ : Sheaf J₁ CommRingCat.{1}} {R₂ : Sheaf J₂ CommRingCat.{1}}
  {R₃ : Sheaf J₃ CommRingCat.{1}} {A : Sheaf K CommRingCat.{1}} {B : Sheaf H CommRingCat.{1}}

theorem bigJFixed_left_alpha (t : RingedToposMorphism A B) :
    (RingedToposMorphism.leftUnitor t).toGeometricIso.alpha = Functor.leftUnitor t.geometric.L :=
  (geometricIsoFromInverseImage_projections
    (f := GeometricMorphism.comp (GeometricMorphism.id K) t.geometric)
    (g := t.geometric) (Functor.leftUnitor t.geometric.L)).1

theorem bigJFixed_right_alpha (t : RingedToposMorphism A B) :
    (RingedToposMorphism.rightUnitor t).toGeometricIso.alpha = Functor.rightUnitor t.geometric.L :=
  (geometricIsoFromInverseImage_projections
    (f := GeometricMorphism.comp t.geometric (GeometricMorphism.id H))
    (g := t.geometric) (Functor.rightUnitor t.geometric.L)).1

variable {F : RingedToposMorphism A R₁} {f : RingedToposMorphism B R₃}
  {p₁ : RingedToposMorphism R₁ R₂} {p₂ : RingedToposMorphism R₂ R₃}
  {p : RingedToposMorphism R₁ R₃} {t : RingedToposMorphism A B}
  {σP : RingedToposMorphism.Iso p (p₁.comp p₂)}
  {r : RingedToposMorphism.Iso (F.comp p) (t.comp f)}
set_option backward.isDefEq.respectTransparency false in
/-- Insert identity base cells after pasting through the relative chart. -/
theorem bigJFixed_paste_first {d : RingedToposMorphism B R₂} {q : RingedToposMorphism B B}
    {σQ : RingedToposMorphism.Iso t (t.comp q)}
    {u : RingedToposMorphism.Iso (F.comp p₁) (t.comp d)}
    {v : RingedToposMorphism.Iso (d.comp p₂) (q.comp f)}
    (z : RingedToposMorphism.Iso q (RingedToposMorphism.id B))
    (hunit : (σQ.trans (ringedToposCompWhiskerSecondIso t z)).trans
      (RingedToposMorphism.rightUnitor t) = RingedToposMorphism.Iso.refl _)
    (hpaste : RingedToposChartCellPastes r u v σP σQ) :
    let e := ringedToposIsoSymm (v.trans ((ringedToposCompWhiskerFirstIso z f).trans
      (RingedToposMorphism.leftUnitor f)))
    let δ := (RingedToposMorphism.associator t d p₂).trans
      (ringedToposIsoSymm ((RingedToposMorphism.leftUnitor (t.comp f)).trans
        (ringedToposCompWhiskerSecondIso t e)))
    RingedToposChartCellPastes
      (r.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor (t.comp f))))
      (u.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor (t.comp d))))
      δ σP (ringedToposIsoSymm (RingedToposMorphism.leftUnitor (RingedToposMorphism.id A))) := by
  dsimp only
  rw [ringedToposChartCellPastes_iff] at hpaste ⊢
  have ha := congrArg (fun k => k.toGeometricIso.alpha) hunit
  simp only [RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.refl_alpha,
    ringedToposIsoSymm_alpha, ringedToposCompWhiskerFirstIso_alpha,
    ringedToposCompWhiskerSecondIso_alpha, ringedToposAssociator_alpha,
    bigJFixed_left_alpha, bigJFixed_right_alpha] at ha ⊢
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

