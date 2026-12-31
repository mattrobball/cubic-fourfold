module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

private lemma directImageTwoIso_ε_aux
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {f f' : RingedToposMorphism R R}
    (a : RingedToposMorphism.Iso f f') :
    (moduleDirectImageLaxMonoidal R R f').ε ≫
      (moduleDirectImageTwoIso a).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
    (moduleDirectImageLaxMonoidal R R f).ε := by
  have hAdj := ringedDirectImage_adjMap_laws.2.2 a
  have hAdjInv :
      (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R R
            f'.structureMap) ≫
        a.toGeometricIso.beta.inv.app ((sheafCompose J (forget CommRingCat.{w})).obj R) =
      (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R R
            f.structureMap) := by
    rw [← hAdj]
    erw [Category.assoc, a.toGeometricIso.beta.hom_inv_id_app, Category.comp_id]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (a.toGeometricIso.beta.inv.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V
      ((moduleDirectImageRingMap f').hom.app V r) =
    (moduleDirectImageRingMap f).hom.app V r
  rw [moduleDirectImageRingMap_def, moduleDirectImageRingMap_def]
  exact ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hAdjInv) V) r

private lemma directImageIdIso_ε_aux
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) :
    (moduleDirectImageLaxMonoidal R R (RingedToposMorphism.id R)).ε ≫
      (moduleDirectImageIdIso R).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
    𝟙 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) := by
  have hAdj := ringedDirectImage_adjMap_laws.1 R
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ((moduleDirectImageRingMap (RingedToposMorphism.id R)).hom.app V) r = r
  rw [moduleDirectImageRingMap_def, sheafCompose_map_hom, Functor.whiskerRight_app]
  have hV := congrArg (fun h => h.hom.app V r) hAdj
  simp only [sheafCompose_map_hom, Functor.whiskerRight_app,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app] at hV
  exact hV

/-- Module direct image along a ringed-topos morphism f, identified with the identity functor
through an invertible 2-morphism from f to the identity, is compatible with the lax unit maps. -/
@[blueprint "module_direct_image_two_iso_id_iso_eps"]
theorem moduleDirectImageTwoIsoIdIso_ε
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {f : RingedToposMorphism R R}
    (t : RingedToposMorphism.Iso f (RingedToposMorphism.id R)) :
    (moduleDirectImageLaxMonoidal R R f).ε ≫
        ((moduleDirectImageTwoIso t).symm ≪≫ moduleDirectImageIdIso R).hom.app
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
      𝟙 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) := by
  have h1 := directImageTwoIso_ε_aux t
  have h2 : (moduleDirectImageLaxMonoidal R R f).ε ≫
      (moduleDirectImageTwoIso t).inv.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
      (moduleDirectImageLaxMonoidal R R (RingedToposMorphism.id R)).ε := by
    rw [← h1, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, ← Category.assoc, h2]
  exact directImageIdIso_ε_aux R

end CategoryTheory.Sheaf

end
