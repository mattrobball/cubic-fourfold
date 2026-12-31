module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false in
/-- The functor-level composition identity for module pullbacks from the ringed-topos
identity: if the composite comparison is the composite of the factor comparisons
through the naturality comparisons and the ringed associator, then the corresponding
module-pullback composition comparison is the composite of the factor comparisons
with whiskering and the functor associator. -/
theorem modulePullbackFunctorIdentity
    {CY C0 C1 C2 : Type (u + 1)} [Category.{u + 1} CY] [Category.{u + 1} C0]
    [Category.{u + 1} C1] [Category.{u + 1} C2]
    {JY : GrothendieckTopology CY} {J0 : GrothendieckTopology C0}
    {J1 : GrothendieckTopology C1} {J2 : GrothendieckTopology C2}
    [JY.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J0.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J1.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J2.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify JY AddCommGrpCat.{u + 1}] [JY.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J0 AddCommGrpCat.{u + 1}] [J0.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J1 AddCommGrpCat.{u + 1}] [J1.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J2 AddCommGrpCat.{u + 1}] [J2.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {RY : Sheaf JY CommRingCat.{u + 1}} {R0 : Sheaf J0 CommRingCat.{u + 1}}
    {R1 : Sheaf J1 CommRingCat.{u + 1}} {R2 : Sheaf J2 CommRingCat.{u + 1}}
    (A0 : RingedToposMorphism RY R0) (A1 : RingedToposMorphism RY R1)
    (A2 : RingedToposMorphism RY R2)
    (Ia : RingedToposMorphism R1 R0) (Ib : RingedToposMorphism R2 R1)
    (Iab : RingedToposMorphism R2 R0)
    (W_a : RingedToposMorphism.Iso A0 (A1.comp Ia))
    (W_b : RingedToposMorphism.Iso A1 (A2.comp Ib))
    (W_ab : RingedToposMorphism.Iso A0 (A2.comp Iab))
    (c1 : RingedToposMorphism.Iso (A1.comp Ia) ((A2.comp Ib).comp Ia))
    (c2 : RingedToposMorphism.Iso (A2.comp (Ib.comp Ia)) (A2.comp Iab))
    (b_iso : RingedToposMorphism.Iso (Ib.comp Ia) Iab)
    (hW : W_a.trans (c1.trans ((RingedToposMorphism.associator A2 Ib Ia).trans c2)) = W_ab)
    (hc1eq : modulePullbackTwoIso.{u + 1} c1 ≪≫
        modulePullbackCompIso.{u + 1} (A2.comp Ib) Ia =
      modulePullbackCompIso.{u + 1} A1 Ia ≪≫
        Functor.isoWhiskerRight (modulePullbackTwoIso.{u + 1} W_b)
          (modulePullback _ _ Ia))
    (hc2eq : modulePullbackTwoIso.{u + 1} c2 ≪≫
        modulePullbackCompIso.{u + 1} A2 Iab =
      modulePullbackCompIso.{u + 1} A2 (Ib.comp Ia) ≪≫
        Functor.isoWhiskerLeft (modulePullback _ _ A2)
          (modulePullbackTwoIso.{u + 1} b_iso)) :
    modulePullbackTwoIso.{u + 1} W_ab ≪≫ modulePullbackCompIso.{u + 1} A2 Iab =
      (modulePullbackTwoIso.{u + 1} W_a ≪≫ modulePullbackCompIso.{u + 1} A1 Ia) ≪≫
        Functor.isoWhiskerRight
          (modulePullbackTwoIso.{u + 1} W_b ≪≫ modulePullbackCompIso.{u + 1} A2 Ib)
          (modulePullback _ _ Ia) ≪≫
        Functor.associator (modulePullback _ _ A2) (modulePullback _ _ Ib)
          (modulePullback _ _ Ia) ≪≫
        Functor.isoWhiskerLeft (modulePullback _ _ A2)
          ((modulePullbackCompIso.{u + 1} Ib Ia).symm ≪≫
            modulePullbackTwoIso.{u + 1} b_iso) := by
  obtain ⟨-, hTtrans, hAssocC, -, -⟩ := modulePullback_coherence.{u + 1}
  have hassoc'' : modulePullbackTwoIso.{u + 1}
        (RingedToposMorphism.associator A2 Ib Ia) ≪≫
        modulePullbackCompIso.{u + 1} A2 (Ib.comp Ia) ≪≫
        Functor.isoWhiskerLeft (modulePullback _ _ A2)
          (modulePullbackCompIso.{u + 1} Ib Ia) =
      modulePullbackCompIso.{u + 1} (A2.comp Ib) Ia ≪≫
        Functor.isoWhiskerRight (modulePullbackCompIso.{u + 1} A2 Ib)
          (modulePullback _ _ Ia) ≪≫
        Functor.associator (modulePullback _ _ A2) (modulePullback _ _ Ib)
          (modulePullback _ _ Ia) := by
    simpa [Iso.trans_assoc] using hAssocC A2 Ib Ia
  have hK : Functor.isoWhiskerLeft (modulePullback _ _ A2)
        (modulePullbackTwoIso.{u + 1} b_iso) =
      Functor.isoWhiskerLeft (modulePullback _ _ A2)
          (modulePullbackCompIso.{u + 1} Ib Ia) ≪≫
        Functor.isoWhiskerLeft (modulePullback _ _ A2)
          ((modulePullbackCompIso.{u + 1} Ib Ia).symm ≪≫
            modulePullbackTwoIso.{u + 1} b_iso) := by
    rw [← Functor.isoWhiskerLeft_trans,
      ← Iso.trans_assoc (modulePullbackCompIso.{u + 1} Ib Ia)
        (modulePullbackCompIso.{u + 1} Ib Ia).symm
        (modulePullbackTwoIso.{u + 1} b_iso),
      Iso.self_symm_id, Iso.refl_trans]
  trans modulePullbackTwoIso.{u + 1} W_a ≪≫ modulePullbackTwoIso.{u + 1} c1 ≪≫
      modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator A2 Ib Ia) ≪≫
      modulePullbackTwoIso.{u + 1} c2 ≪≫ modulePullbackCompIso.{u + 1} A2 Iab
  · rw [← hW]
    simp only [hTtrans, Iso.trans_assoc]
  trans modulePullbackTwoIso.{u + 1} W_a ≪≫ modulePullbackTwoIso.{u + 1} c1 ≪≫
      modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator A2 Ib Ia) ≪≫
      modulePullbackCompIso.{u + 1} A2 (Ib.comp Ia) ≪≫
      Functor.isoWhiskerLeft (modulePullback _ _ A2)
        (modulePullbackTwoIso.{u + 1} b_iso)
  · rw [hc2eq]
  trans modulePullbackTwoIso.{u + 1} W_a ≪≫ modulePullbackTwoIso.{u + 1} c1 ≪≫
      (modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator A2 Ib Ia) ≪≫
      modulePullbackCompIso.{u + 1} A2 (Ib.comp Ia) ≪≫
      Functor.isoWhiskerLeft (modulePullback _ _ A2)
          (modulePullbackCompIso.{u + 1} Ib Ia)) ≪≫
        Functor.isoWhiskerLeft (modulePullback _ _ A2)
          ((modulePullbackCompIso.{u + 1} Ib Ia).symm ≪≫
            modulePullbackTwoIso.{u + 1} b_iso)
  · rw [hK]
    simp only [Iso.trans_assoc]
  trans modulePullbackTwoIso.{u + 1} W_a ≪≫
      (modulePullbackTwoIso.{u + 1} c1 ≪≫
        modulePullbackCompIso.{u + 1} (A2.comp Ib) Ia) ≪≫
      Functor.isoWhiskerRight (modulePullbackCompIso.{u + 1} A2 Ib)
        (modulePullback _ _ Ia) ≪≫
      Functor.associator (modulePullback _ _ A2) (modulePullback _ _ Ib)
        (modulePullback _ _ Ia) ≪≫
      Functor.isoWhiskerLeft (modulePullback _ _ A2)
        ((modulePullbackCompIso.{u + 1} Ib Ia).symm ≪≫
          modulePullbackTwoIso.{u + 1} b_iso)
  · rw [hassoc'']
    simp only [Iso.trans_assoc]
  · rw [hc1eq]
    simp only [Functor.isoWhiskerRight_trans, Iso.trans_assoc]

end CategoryTheory.Sheaf
