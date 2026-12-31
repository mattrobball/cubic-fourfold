module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_symm
public section
open CategoryTheory CategoryTheory.Sheaf
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Inserting the identity on either side of a ringed inverse image inserts
the inverse unit comparison on the corresponding side of module pullback. -/
theorem coneSpecialization_pullbackUnit
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (g : RingedToposMorphism R S)
    (σ : RingedToposMorphism.Iso g ((RingedToposMorphism.id R).comp g))
    (τ : RingedToposMorphism.Iso g (g.comp (RingedToposMorphism.id S)))
    (hσ : σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm)
    (hτ : τ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm) :
    (∀ M, ((modulePullbackTwoIso σ).trans
      (modulePullbackCompIso (RingedToposMorphism.id R) g)).hom.app M =
      (modulePullback R S g).map ((modulePullbackIdIso R).inv.app M)) ∧
    (∀ M, ((modulePullbackTwoIso τ).trans
      (modulePullbackCompIso g (RingedToposMorphism.id S))).hom.app M =
      (modulePullbackIdIso S).inv.app ((modulePullback R S g).obj M)) := by
  obtain ⟨hl, hr⟩ := modulePullback_coherence.2.2.2.1 g
  have hs : σ = ringedToposIsoSymm (RingedToposMorphism.leftUnitor g) :=
    RingedToposMorphism.Iso.eq_of_alpha_eq _ _ (by rw [ringedToposIsoSymm_alpha]; exact hσ)
  have ht : τ = ringedToposIsoSymm (RingedToposMorphism.rightUnitor g) :=
    RingedToposMorphism.Iso.eq_of_alpha_eq _ _ (by rw [ringedToposIsoSymm_alpha]; exact hτ)
  rw [hs, ht, modulePullbackTwoIso_ringedToposIsoSymm, modulePullbackTwoIso_ringedToposIsoSymm,
    ← hl, ← hr]
  constructor <;> intro M <;> simp

end HodgeAtoms.Stack
