module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- Module direct image along a ringed-topos morphism f' is compatible with the lax unit
maps under the direct-image comparison along an invertible 2-morphism `f ≅ f'`. -/
@[blueprint "module_direct_image_two_iso_eps"]
theorem moduleDirectImageTwoIso_ε
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (a : RingedToposMorphism.Iso f f') :
    (moduleDirectImageLaxMonoidal R S f').ε ≫
        (moduleDirectImageTwoIso a).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) =
      (moduleDirectImageLaxMonoidal R S f).ε := by
  have hAdj := ringedDirectImage_adjMap_laws.2.2 a
  have hAdjInv :
      (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
            f'.structureMap) ≫
        a.toGeometricIso.beta.inv.app ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
            f.structureMap) := by
    rw [← hAdj]
    erw [Category.assoc, a.toGeometricIso.beta.hom_inv_id_app, Category.comp_id]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (a.toGeometricIso.beta.inv.app ((sheafCompose K (forget CommRingCat.{w})).obj S)).hom.app V
      ((moduleDirectImageRingMap f').hom.app V r) =
    (moduleDirectImageRingMap f).hom.app V r
  rw [moduleDirectImageRingMap_def, moduleDirectImageRingMap_def]
  exact ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hAdjInv) V) r


end CategoryTheory.Sheaf

end
