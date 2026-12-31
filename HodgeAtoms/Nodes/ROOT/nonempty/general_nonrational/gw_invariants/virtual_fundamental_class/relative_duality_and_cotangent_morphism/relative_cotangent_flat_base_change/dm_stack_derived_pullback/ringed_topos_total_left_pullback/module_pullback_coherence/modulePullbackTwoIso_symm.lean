module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {f g : RingedToposMorphism R S}

/-- The module-pullback two-cell comparison sends the inverse of an invertible
ringed-topos 2-morphism to the inverse of the comparison. -/
theorem modulePullbackTwoIso_ringedToposIsoSymm (e : RingedToposMorphism.Iso f g) :
    modulePullbackTwoIso (HodgeAtoms.Stack.ringedToposIsoSymm e) =
      (modulePullbackTwoIso e).symm := by
  obtain ⟨hTtrefl, hTtrans, -, -, -⟩ := modulePullback_coherence.{w}
  have heq : e.trans (HodgeAtoms.Stack.ringedToposIsoSymm e) =
      RingedToposMorphism.Iso.refl f := by
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    calc (e.trans (HodgeAtoms.Stack.ringedToposIsoSymm e)).toGeometricIso.alpha
        = e.toGeometricIso.alpha ≪≫ e.toGeometricIso.alpha.symm := by
          simp only [RingedToposMorphism.Iso.trans_alpha,
            HodgeAtoms.Stack.ringedToposIsoSymm_alpha]
      _ = Iso.refl _ := by apply Iso.ext; simp
      _ = (RingedToposMorphism.Iso.refl f).toGeometricIso.alpha :=
          ((RingedToposMorphism.twoMorphismIdentity_projections f).1).symm
  have h1 : modulePullbackTwoIso e ≪≫
      modulePullbackTwoIso (HodgeAtoms.Stack.ringedToposIsoSymm e) = Iso.refl _ := by
    rw [← hTtrans, heq, hTtrefl]
  have h1hom : (modulePullbackTwoIso e).hom ≫
      (modulePullbackTwoIso (HodgeAtoms.Stack.ringedToposIsoSymm e)).hom = 𝟙 _ := by
    simpa using congrArg Iso.hom h1
  apply Iso.ext
  simp only [Iso.symm_hom]
  simpa using IsIso.eq_inv_of_hom_inv_id h1hom

end CategoryTheory.Sheaf
