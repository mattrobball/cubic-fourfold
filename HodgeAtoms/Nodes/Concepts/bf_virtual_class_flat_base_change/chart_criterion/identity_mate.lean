module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms.Stack

/-- Transporting a map from the pullback by an endomorphism isomorphic to the
identity gives the same module map as transporting its adjoint. -/
theorem modulePullback_identity_mate
    {C : Type (u+1)} [Category.{u+1} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R : Sheaf J CommRingCat.{u+1}} {f : RingedToposMorphism R R}
    (e : RingedToposMorphism.Iso f (RingedToposMorphism.id R))
    {M N : SheafOfModules.{u+1} (ringCatSheaf R)} (c : (modulePullback R R f).obj M ⟶ N) :
    (modulePullbackTwoIso.{u+1} e ≪≫ modulePullbackIdIso R).inv.app M ≫ c =
      (modulePullbackDirectImageAdjunction R R f).homEquiv M N c ≫
        (moduleDirectImageTwoIso e).inv.app N ≫ (moduleDirectImageIdIso R).hom.app N := by
  let F := moduleDirectImage f
  let i := modulePullbackTwoIso.{u+1} e ≪≫ modulePullbackIdIso R
  let j := (moduleDirectImageTwoIso e).symm ≪≫ moduleDirectImageIdIso R
  let u := (modulePullbackDirectImageAdjunction R R f).unit.app M
  have h : u ≫ F.map (i.hom.app M) ≫ j.hom.app M = 𝟙 M := by
    have hn := (moduleDirectImageTwoIso e).inv.naturality ((modulePullbackIdIso R).hom.app M)
    dsimp only [i, j, F, u, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
    rw [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% hn]
    have hid := modulePullbackIdIso_unit_pub R M
    rw [← modulePullbackTwoIso_unit_pub e M] at hid
    simpa only [Category.assoc] using hid
  let b := i.inv.app M ≫ c
  have hb : i.hom.app M ≫ b = c := by
    dsimp only [b]
    rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have hn : F.map b ≫ j.hom.app N = j.hom.app M ≫ b := j.hom.naturality b
  rw [Adjunction.homEquiv_apply, Category.assoc]
  change b = u ≫ F.map c ≫ j.hom.app N
  rw [← hb, CategoryTheory.Functor.map_comp, Category.assoc, hn, ← Category.assoc, ← Category.assoc]
  rw [← Category.assoc] at h
  rw [h]
  exact (Category.id_comp b).symm

end HodgeAtoms.Stack
