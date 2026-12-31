module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageMapOfEta
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageMapOfEta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- On underlying sheaves of sets, the map of module direct images induced by a
ring-compatible map `η` of inverse images is the conjugate of `η`. -/
theorem moduleDirectImageMapOfEta_app_underlying
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (η : f.geometric.L ⟶ f'.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
          f'.structureMap) ≫
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap))
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).map
        ((moduleDirectImageMapOfEta η hη).app M) =
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj M) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The conjugate of `modulePullbackMapOfEta η` through the
pullback-direct-image adjunctions is `moduleDirectImageMapOfEta η`. -/
theorem modulePullbackMapOfEta_conjugateEquiv_apply
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (η : f.geometric.L ⟶ f'.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
          f'.structureMap) ≫
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap)) :
    (conjugateEquiv (modulePullbackDirectImageAdjunction R S f')
      (modulePullbackDirectImageAdjunction R S f)) (modulePullbackMapOfEta η hη) =
      moduleDirectImageMapOfEta η hη := by
  exact Equiv.apply_symm_apply
    (conjugateEquiv (modulePullbackDirectImageAdjunction R S f')
      (modulePullbackDirectImageAdjunction R S f)) (moduleDirectImageMapOfEta η hη)

end CategoryTheory.Sheaf
