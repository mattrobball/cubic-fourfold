module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_eq_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_eq_transport_alpha

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false in
/-- The module-pullback two-cell comparison of the composite of the inverse of a
composition comparison with any invertible 2-morphism whose inverse-image part
is equality transport is the composition comparison followed by the inverse of
the composite comparison `K`. -/
theorem modulePullbackTwoIso_trans_symm_of_alpha_eq
    {C0 C1 C2 : Type (u + 1)} [Category.{u + 1} C0] [Category.{u + 1} C1]
    [Category.{u + 1} C2]
    {J2 : GrothendieckTopology C2} {J1 : GrothendieckTopology C1}
    {J0 : GrothendieckTopology C0}
    [J2.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J1.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J0.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J1 AddCommGrpCat.{u + 1}]
    [J1.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J0 AddCommGrpCat.{u + 1}]
    [J0.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R2 : Sheaf J2 CommRingCat.{u + 1}} {R1 : Sheaf J1 CommRingCat.{u + 1}}
    {R0 : Sheaf J0 CommRingCat.{u + 1}}
    (Ib : RingedToposMorphism R2 R1) (Ia : RingedToposMorphism R1 R0)
    (Iab : RingedToposMorphism R2 R0) (G0 : RingedToposMorphism R2 R0)
    (C_s : RingedToposMorphism.Iso G0 (Ib.comp Ia)) (hGS : G0 = Iab)
    (K : modulePullback _ _ Iab ≅ modulePullback _ _ Ib ⋙ modulePullback _ _ Ia)
    (hK : K = eqToIso (congrArg (modulePullback _ _) hGS.symm) ≪≫
      modulePullbackTwoIso.{u + 1} C_s ≪≫ modulePullbackCompIso.{u + 1} Ib Ia)
    (e : RingedToposMorphism.Iso G0 Iab)
    (heα : e.toGeometricIso.alpha =
      eqToIso (congrArg (fun k => k.geometric.L) hGS)) :
    modulePullbackTwoIso.{u + 1}
        ((HodgeAtoms.Stack.ringedToposIsoSymm C_s).trans e) =
      modulePullbackCompIso.{u + 1} Ib Ia ≪≫ K.symm := by
  have he : e = (hGS ▸ RingedToposMorphism.Iso.refl G0 :
      RingedToposMorphism.Iso G0 Iab) := by
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    rw [heα, RingedToposMorphism.Iso.eq_transport_alpha]
  rw [he]
  obtain ⟨-, hTtrans, -, -, -⟩ := modulePullback_coherence.{u + 1}
  rw [hTtrans, modulePullbackTwoIso_ringedToposIsoSymm C_s,
    modulePullbackTwoIso_eq_transport hGS, hK]
  simp [Iso.trans_symm, Iso.trans_assoc]
  rfl

end CategoryTheory.Sheaf
