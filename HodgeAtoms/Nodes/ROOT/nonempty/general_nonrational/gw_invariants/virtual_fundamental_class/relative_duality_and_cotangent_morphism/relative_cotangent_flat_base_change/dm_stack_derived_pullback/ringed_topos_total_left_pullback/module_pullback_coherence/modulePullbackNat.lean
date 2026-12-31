module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace CategoryTheory.Sheaf

variable {CY C0 C1 C2 : Type (u + 1)} [Category.{u + 1} CY] [Category.{u + 1} C0]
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

/-- Naturality of the module-pullback composition comparison in an invertible
2-morphism of the first factor, with its inverse-image whiskering equation. -/
theorem modulePullbackNat1 (A1 : RingedToposMorphism RY R1)
    (A2 : RingedToposMorphism RY R2) (Ia : RingedToposMorphism R1 R0)
    (Ib : RingedToposMorphism R2 R1)
    (W_b : RingedToposMorphism.Iso A1 (A2.comp Ib)) :
    ∃ c1 : RingedToposMorphism.Iso (A1.comp Ia) ((A2.comp Ib).comp Ia),
      c1.toGeometricIso.alpha = Functor.isoWhiskerRight W_b.toGeometricIso.alpha
          Ia.geometric.L ∧
      modulePullbackTwoIso.{u + 1} c1 ≪≫
          modulePullbackCompIso.{u + 1} (A2.comp Ib) Ia =
        modulePullbackCompIso.{u + 1} A1 Ia ≪≫
          Functor.isoWhiskerRight (modulePullbackTwoIso.{u + 1} W_b)
            (modulePullback _ _ Ia) := by
  obtain ⟨-, -, -, -, hNatC⟩ := modulePullback_coherence.{u + 1}
  exact (hNatC A1 (A2.comp Ib) Ia Ia).1 W_b

/-- Naturality of the module-pullback composition comparison in an invertible
2-morphism of the second factor, with its inverse-image whiskering equation. -/
theorem modulePullbackNat2 (A2 : RingedToposMorphism RY R2)
    (Ib : RingedToposMorphism R2 R1) (Ia : RingedToposMorphism R1 R0)
    (Iab : RingedToposMorphism R2 R0)
    (b_iso : RingedToposMorphism.Iso (Ib.comp Ia) Iab) :
    ∃ c2 : RingedToposMorphism.Iso (A2.comp (Ib.comp Ia)) (A2.comp Iab),
      c2.toGeometricIso.alpha = Functor.isoWhiskerLeft A2.geometric.L
          b_iso.toGeometricIso.alpha ∧
      modulePullbackTwoIso.{u + 1} c2 ≪≫
          modulePullbackCompIso.{u + 1} A2 Iab =
        modulePullbackCompIso.{u + 1} A2 (Ib.comp Ia) ≪≫
          Functor.isoWhiskerLeft (modulePullback _ _ A2)
            (modulePullbackTwoIso.{u + 1} b_iso) := by
  obtain ⟨-, -, -, -, hNatC⟩ := modulePullback_coherence.{u + 1}
  exact (hNatC A2 A2 (Ib.comp Ia) Iab).2 b_iso

end CategoryTheory.Sheaf
