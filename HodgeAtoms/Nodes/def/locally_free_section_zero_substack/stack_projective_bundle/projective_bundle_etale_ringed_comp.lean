module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Generic ringed-topos composition identity: for arbitrary categories, sites,
sheaves of commutative rings and ringed-topos morphisms and isos as in the
statement, given the seven inverse-image (`alpha`) equations `hc1`, `hc2`,
`hbisoα`, `hPentα` (pentagon), `hWα` (whiskering compatibility), `hPasteα`
(pasting) and `hEqα` — with `eqIso` and `TwoEq` arbitrary isos subject only
to those equations, not coming from equality transport — the composite
comparison `(e_a.trans C_a).trans (c1.trans ((associator A2 Ib Ia).trans c2))`
equals `e_ab.trans C_ab`. -/
@[blueprint "projective_bundle_etale_ringed_comp"]
theorem projectiveBundleEtaleRingedComp
    {CY C0 C1 C2 : Type (u + 1)} [Category.{u + 1} CY] [Category.{u + 1} C0]
    [Category.{u + 1} C1] [Category.{u + 1} C2]
    {JY : GrothendieckTopology CY} {J0 : GrothendieckTopology C0}
    {J1 : GrothendieckTopology C1} {J2 : GrothendieckTopology C2}
    {RY : Sheaf JY CommRingCat.{u + 1}} {R0 : Sheaf J0 CommRingCat.{u + 1}}
    {R1 : Sheaf J1 CommRingCat.{u + 1}} {R2 : Sheaf J2 CommRingCat.{u + 1}}
    (A0 : Sheaf.RingedToposMorphism RY R0) (A1 : Sheaf.RingedToposMorphism RY R1)
    (A2 : Sheaf.RingedToposMorphism RY R2)
    (Ia : Sheaf.RingedToposMorphism R1 R0) (Ib : Sheaf.RingedToposMorphism R2 R1)
    (Iab : Sheaf.RingedToposMorphism R2 R0) (G0 : Sheaf.RingedToposMorphism R2 R0)
    (Ma : Sheaf.RingedToposMorphism RY R0) (Mb : Sheaf.RingedToposMorphism RY R1)
    (Mab : Sheaf.RingedToposMorphism RY R0) (Mc : Sheaf.RingedToposMorphism RY R0)
    (Md : Sheaf.RingedToposMorphism RY R0)
    (e_a : Sheaf.RingedToposMorphism.Iso A0 Ma)
    (C_a : Sheaf.RingedToposMorphism.Iso Ma (A1.comp Ia))
    (e_b : Sheaf.RingedToposMorphism.Iso A1 Mb)
    (C_b : Sheaf.RingedToposMorphism.Iso Mb (A2.comp Ib))
    (e_ab : Sheaf.RingedToposMorphism.Iso A0 Mab)
    (C_ab : Sheaf.RingedToposMorphism.Iso Mab (A2.comp Iab))
    (C1pent : Sheaf.RingedToposMorphism.Iso Mc (Mb.comp Ia))
    (C2pent : Sheaf.RingedToposMorphism.Iso Md (A2.comp G0))
    (tAssoc : Sheaf.RingedToposMorphism.Iso Md Mc)
    (TwB : Sheaf.RingedToposMorphism.Iso Ma Mc)
    (TwoEq : Sheaf.RingedToposMorphism.Iso Md Mab)
    (C_s : Sheaf.RingedToposMorphism.Iso G0 (Ib.comp Ia))
    (eqIso : Sheaf.RingedToposMorphism.Iso G0 Iab)
    (c1 : Sheaf.RingedToposMorphism.Iso (A1.comp Ia) ((A2.comp Ib).comp Ia))
    (c2 : Sheaf.RingedToposMorphism.Iso (A2.comp (Ib.comp Ia)) (A2.comp Iab))
    (b_iso : Sheaf.RingedToposMorphism.Iso (Ib.comp Ia) Iab)
    (hc1 : c1.toGeometricIso.alpha = Functor.isoWhiskerRight
      (e_b.trans C_b).toGeometricIso.alpha Ia.geometric.L)
    (hc2 : c2.toGeometricIso.alpha = Functor.isoWhiskerLeft A2.geometric.L
      b_iso.toGeometricIso.alpha)
    (hbisoα : b_iso.toGeometricIso.alpha =
      (C_s.toGeometricIso.alpha).symm ≪≫ eqIso.toGeometricIso.alpha)
    (hPentα : tAssoc.toGeometricIso.alpha ≪≫ C1pent.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight C_b.toGeometricIso.alpha Ia.geometric.L ≪≫
        (Sheaf.RingedToposMorphism.associator A2 Ib Ia).toGeometricIso.alpha =
      C2pent.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft A2.geometric.L C_s.toGeometricIso.alpha)
    (hWα : C_a.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight e_b.toGeometricIso.alpha Ia.geometric.L =
      TwB.toGeometricIso.alpha ≪≫ C1pent.toGeometricIso.alpha)
    (hPasteα : e_ab.toGeometricIso.alpha =
      e_a.toGeometricIso.alpha ≪≫ TwB.toGeometricIso.alpha ≪≫
        (tAssoc.toGeometricIso.alpha).symm ≪≫ TwoEq.toGeometricIso.alpha)
    (hEqα : C2pent.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft A2.geometric.L eqIso.toGeometricIso.alpha =
      TwoEq.toGeometricIso.alpha ≪≫ C_ab.toGeometricIso.alpha) :
    (e_a.trans C_a).trans
        (c1.trans ((Sheaf.RingedToposMorphism.associator A2 Ib Ia).trans c2)) =
      e_ab.trans C_ab := by
  set assoc_r := Sheaf.RingedToposMorphism.associator A2 Ib Ia with hassoc_r
  set W_a := e_a.trans C_a with hW_a
  set W_b := e_b.trans C_b with hW_b
  set W_ab := e_ab.trans C_ab with hW_ab
  have hPent2 : C1pent.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight C_b.toGeometricIso.alpha Ia.geometric.L ≪≫
        assoc_r.toGeometricIso.alpha =
      (tAssoc.toGeometricIso.alpha).symm ≪≫ C2pent.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft A2.geometric.L C_s.toGeometricIso.alpha := by
    have h := congrArg (fun t => (tAssoc.toGeometricIso.alpha).symm ≪≫ t) hPentα
    rw [← Iso.trans_assoc,
      show (tAssoc.toGeometricIso.alpha).symm ≪≫ tAssoc.toGeometricIso.alpha =
          Iso.refl _ from by
        simpa using Iso.self_symm_id (tAssoc.toGeometricIso.alpha).symm,
      Iso.refl_trans] at h
    exact h
  have hW : W_a.trans (c1.trans (assoc_r.trans c2)) = W_ab := by
    apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
    trans e_a.toGeometricIso.alpha ≪≫ C_a.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight
          (e_b.toGeometricIso.alpha ≪≫ C_b.toGeometricIso.alpha) Ia.geometric.L ≪≫
        assoc_r.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft A2.geometric.L b_iso.toGeometricIso.alpha
    · simp only [hW_a, hW_b, Sheaf.RingedToposMorphism.Iso.trans_alpha, hc1, hc2,
        Iso.trans_assoc]
    trans e_a.toGeometricIso.alpha ≪≫
        (C_a.toGeometricIso.alpha ≪≫
          Functor.isoWhiskerRight e_b.toGeometricIso.alpha Ia.geometric.L) ≪≫
        Functor.isoWhiskerRight C_b.toGeometricIso.alpha Ia.geometric.L ≪≫
        assoc_r.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft A2.geometric.L
          ((C_s.toGeometricIso.alpha).symm ≪≫ eqIso.toGeometricIso.alpha)
    · rw [hbisoα]
      simp only [Functor.isoWhiskerRight_trans, Functor.isoWhiskerLeft_trans]
      simp only [Iso.trans_assoc]
    trans e_a.toGeometricIso.alpha ≪≫
        (TwB.toGeometricIso.alpha ≪≫ C1pent.toGeometricIso.alpha) ≪≫
        Functor.isoWhiskerRight C_b.toGeometricIso.alpha Ia.geometric.L ≪≫
        assoc_r.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft A2.geometric.L
          ((C_s.toGeometricIso.alpha).symm ≪≫ eqIso.toGeometricIso.alpha)
    · exact congrArg (fun t => e_a.toGeometricIso.alpha ≪≫ t ≪≫
        Functor.isoWhiskerRight C_b.toGeometricIso.alpha Ia.geometric.L ≪≫
        assoc_r.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft A2.geometric.L
          ((C_s.toGeometricIso.alpha).symm ≪≫ eqIso.toGeometricIso.alpha)) hWα
    trans e_a.toGeometricIso.alpha ≪≫ TwB.toGeometricIso.alpha ≪≫
        (C1pent.toGeometricIso.alpha ≪≫
          Functor.isoWhiskerRight C_b.toGeometricIso.alpha Ia.geometric.L ≪≫
          assoc_r.toGeometricIso.alpha) ≪≫
        Functor.isoWhiskerLeft A2.geometric.L
          ((C_s.toGeometricIso.alpha).symm ≪≫ eqIso.toGeometricIso.alpha)
    · simp only [Iso.trans_assoc]
    trans e_a.toGeometricIso.alpha ≪≫ TwB.toGeometricIso.alpha ≪≫
        ((tAssoc.toGeometricIso.alpha).symm ≪≫ C2pent.toGeometricIso.alpha ≪≫
          Functor.isoWhiskerLeft A2.geometric.L C_s.toGeometricIso.alpha) ≪≫
        Functor.isoWhiskerLeft A2.geometric.L
          ((C_s.toGeometricIso.alpha).symm ≪≫ eqIso.toGeometricIso.alpha)
    · rw [hPent2]
    trans e_a.toGeometricIso.alpha ≪≫ TwB.toGeometricIso.alpha ≪≫
        (tAssoc.toGeometricIso.alpha).symm ≪≫
        (C2pent.toGeometricIso.alpha ≪≫
          Functor.isoWhiskerLeft A2.geometric.L eqIso.toGeometricIso.alpha)
    · have hcancel : Functor.isoWhiskerLeft A2.geometric.L C_s.toGeometricIso.alpha ≪≫
          Functor.isoWhiskerLeft A2.geometric.L
            ((C_s.toGeometricIso.alpha).symm ≪≫ eqIso.toGeometricIso.alpha) =
        Functor.isoWhiskerLeft A2.geometric.L eqIso.toGeometricIso.alpha := by
        rw [← Functor.isoWhiskerLeft_trans,
          ← Iso.trans_assoc C_s.toGeometricIso.alpha (C_s.toGeometricIso.alpha).symm
            eqIso.toGeometricIso.alpha,
          Iso.self_symm_id, Iso.refl_trans]
      simp only [Iso.trans_assoc]
      rw [hcancel]
    trans e_a.toGeometricIso.alpha ≪≫ TwB.toGeometricIso.alpha ≪≫
        (tAssoc.toGeometricIso.alpha).symm ≪≫
        (TwoEq.toGeometricIso.alpha ≪≫ C_ab.toGeometricIso.alpha)
    · exact congrArg (fun t => e_a.toGeometricIso.alpha ≪≫
        TwB.toGeometricIso.alpha ≪≫ (tAssoc.toGeometricIso.alpha).symm ≪≫ t) hEqα
    · rw [hW_ab]
      simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha, hPasteα, Iso.trans_assoc]
  exact hW

end HodgeAtoms.Stack
