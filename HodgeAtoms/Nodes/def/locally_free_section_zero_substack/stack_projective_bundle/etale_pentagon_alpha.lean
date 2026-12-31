module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image part of the pentagon identity for composition comparisons
of ringed-topos morphisms, given the whiskering equations for the two
naturality comparisons. -/
theorem etalePentagonAlpha
    {CY C0 C1 C2 : Type (u + 1)} [Category.{u + 1} CY] [Category.{u + 1} C0]
    [Category.{u + 1} C1] [Category.{u + 1} C2]
    {JY : GrothendieckTopology CY} {J0 : GrothendieckTopology C0}
    {J1 : GrothendieckTopology C1} {J2 : GrothendieckTopology C2}
    {RY : Sheaf JY CommRingCat.{u + 1}} {R0 : Sheaf J0 CommRingCat.{u + 1}}
    {R1 : Sheaf J1 CommRingCat.{u + 1}} {R2 : Sheaf J2 CommRingCat.{u + 1}}
    (A2 : Sheaf.RingedToposMorphism RY R2) (Ib : Sheaf.RingedToposMorphism R2 R1)
    (Ia : Sheaf.RingedToposMorphism R1 R0) (G0 : Sheaf.RingedToposMorphism R2 R0)
    (Mb : Sheaf.RingedToposMorphism RY R1) (Mc : Sheaf.RingedToposMorphism RY R0)
    (Md : Sheaf.RingedToposMorphism RY R0)
    (tAssoc : Sheaf.RingedToposMorphism.Iso Md Mc)
    (C1pent : Sheaf.RingedToposMorphism.Iso Mc (Mb.comp Ia))
    (C2pent : Sheaf.RingedToposMorphism.Iso Md (A2.comp G0))
    (C_b : Sheaf.RingedToposMorphism.Iso Mb (A2.comp Ib))
    (C_s : Sheaf.RingedToposMorphism.Iso G0 (Ib.comp Ia))
    (e1p : Sheaf.RingedToposMorphism.Iso (Mb.comp Ia) ((A2.comp Ib).comp Ia))
    (e2p : Sheaf.RingedToposMorphism.Iso (A2.comp G0) (A2.comp (Ib.comp Ia)))
    (hPentEq : tAssoc.trans (C1pent.trans
        (e1p.trans (Sheaf.RingedToposMorphism.associator A2 Ib Ia))) =
      C2pent.trans e2p)
    (he1α : e1p.toGeometricIso.alpha = Functor.isoWhiskerRight
      C_b.toGeometricIso.alpha Ia.geometric.L)
    (he2α : e2p.toGeometricIso.alpha = Functor.isoWhiskerLeft A2.geometric.L
      C_s.toGeometricIso.alpha) :
    tAssoc.toGeometricIso.alpha ≪≫ C1pent.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight C_b.toGeometricIso.alpha Ia.geometric.L ≪≫
        (Sheaf.RingedToposMorphism.associator A2 Ib Ia).toGeometricIso.alpha =
      C2pent.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft A2.geometric.L C_s.toGeometricIso.alpha := by
  have h := congrArg (fun e => e.toGeometricIso.alpha) hPentEq
  simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha, he1α, he2α, Iso.trans_assoc] at h
  exact h

end HodgeAtoms.Stack
