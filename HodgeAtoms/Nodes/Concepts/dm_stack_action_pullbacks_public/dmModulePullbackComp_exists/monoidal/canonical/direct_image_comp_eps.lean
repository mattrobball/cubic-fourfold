module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- Module direct image along a composite of ringed-topos morphisms is compatible with the
lax unit maps under the direct-image composition comparison. -/
@[blueprint "module_direct_image_comp_iso_eps"]
theorem moduleDirectImageCompIso_ε
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) :
    (moduleDirectImageLaxMonoidal R S f).ε ≫
        (moduleDirectImage f).map (moduleDirectImageLaxMonoidal S T g).ε ≫
          (moduleDirectImageCompIso f g).hom.app
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf T))) =
      (moduleDirectImageLaxMonoidal R T (f.comp g)).ε := by
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
  let V := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  let I := 𝟙_ (SheafOfModules.{w} (ringCatSheaf T))
  have hg : V.map (moduleDirectImageLaxMonoidal S T g).ε =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv S T
          g.structureMap) := by
    ext X x
    exact moduleDirectImageLaxMonoidalEpsilon_forget_app g X x
  have hmap : U.map ((moduleDirectImage f).map (moduleDirectImageLaxMonoidal S T g).ε) =
      f.geometric.R.map (V.map (moduleDirectImageLaxMonoidal S T g).ε) := by
    ext X x
    exact moduleDirectImage_map_app f _ X x
  apply (cancel_mono ((moduleDirectImageCompIso f g).inv.app I)).mp
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]
  have hu := moduleDirectImageCompIso_inv_app_underlying f g I
  apply U.map_injective
  rw [U.map_comp, U.map_comp]
  erw [hu, Category.comp_id, hmap, hg]
  have hε : U.map (moduleDirectImageLaxMonoidal R S f).ε =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap) := by
    ext X x
    exact moduleDirectImageLaxMonoidalEpsilon_forget_app f X x
  erw [hε, ← ringedDirectImage_adjMap_laws.2.1 f g]
  symm
  ext X x
  exact moduleDirectImageLaxMonoidalEpsilon_forget_app (f.comp g) X x

end CategoryTheory.Sheaf

end
