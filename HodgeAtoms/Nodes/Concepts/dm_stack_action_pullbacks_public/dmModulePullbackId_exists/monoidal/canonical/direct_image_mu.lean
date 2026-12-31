module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child2.tensor_law

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false in
/-- Module direct image along a ringed-topos morphism f, identified with the identity functor
through an invertible 2-morphism from f to the identity, is compatible with the lax tensor
comparison maps. -/
@[blueprint "module_direct_image_two_iso_id_iso_mu"]
theorem moduleDirectImageTwoIsoIdIso_μ
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {f : RingedToposMorphism R R}
    (t : RingedToposMorphism.Iso f (RingedToposMorphism.id R))
    (M N : SheafOfModules.{w} (ringCatSheaf R)) :
    (moduleDirectImageLaxMonoidal R R f).μ M N ≫
        ((moduleDirectImageTwoIso t).symm ≪≫ moduleDirectImageIdIso R).hom.app (M ⊗ N) =
      ((moduleDirectImageTwoIso t).symm ≪≫ moduleDirectImageIdIso R).hom.app M ⊗ₘ
        ((moduleDirectImageTwoIso t).symm ≪≫ moduleDirectImageIdIso R).hom.app N := by
  have hμ : (moduleDirectImageLaxMonoidal R R f).μ M N ≫
        (moduleDirectImageTwoIso t).inv.app (M ⊗ N) =
      ((moduleDirectImageTwoIso t).inv.app M ⊗ₘ (moduleDirectImageTwoIso t).inv.app N) ≫
        (moduleDirectImageLaxMonoidal R R (RingedToposMorphism.id R)).μ M N := by
    apply (cancel_mono ((moduleDirectImageTwoIso t).hom.app (M ⊗ N))).1
    simp only [Category.assoc, Iso.inv_hom_id_app, moduleDirectImageTwoIso_μ,
      Category.comp_id]
    simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_app,
      MonoidalCategory.tensorHom_id, id_whiskerRight, Category.id_comp]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  rw [← Category.assoc, hμ, Category.assoc, directImageIdIso_μ R M N,
    tensorHom_comp_tensorHom]

end CategoryTheory.Sheaf

end
