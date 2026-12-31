module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionTransportIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison.api
public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
universe u
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
local instance (priority := high) instBraidedSheafTypeCounit
    {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C} :
    BraidedCategory (Sheaf J (Type (u + 1))) :=
  BraidedCategory.ofCartesianMonoidalCategory

/-- Forgetting the transported counit gives an identity. -/
theorem ringTransport_counit_forget_id
    {D E : Type (u + 1)} [SmallCategory D] [SmallCategory E]
    {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    (G : Sheaf K (Type (u + 1)) ⥤ Sheaf L (Type (u + 1)))
    [PreservesFiniteProducts G] (R : CommRingObjCat (Sheaf K (Type (u + 1)))) :
    letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
    let EK := Sheaf.sheafCommRingEquivCommRingObj K
    let EL := Sheaf.sheafCommRingEquivCommRingObj L
    let T := finiteProductCommRingObjectTransport.1
    let e := EL.inverse.mapIso ((T _ _ G).1.mapIso (EK.counitIso.app R))
    (sheafCompose L (forget CommRingCat.{u + 1})).map e.hom = 𝟙 (G.obj R.X) := by
  letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
  let EK := Sheaf.sheafCommRingEquivCommRingObj K
  have hc : (EK.counitIso.hom.app R).hom = 𝟙 _ :=
    Sheaf.sheafCommRingEquivCommRingObj_counit_hom_underlying K R
  change G.map (EK.counitIso.hom.app R).hom = _
  rw [hc]
  exact G.map_id _

/-- Forgetting the inverse transported counit gives an identity. -/
theorem ringTransport_counit_inv_forget_id
    {D E : Type (u + 1)} [SmallCategory D] [SmallCategory E]
    {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    (G : Sheaf K (Type (u + 1)) ⥤ Sheaf L (Type (u + 1)))
    [PreservesFiniteProducts G] (R : CommRingObjCat (Sheaf K (Type (u + 1)))) :
    letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
    let EK := Sheaf.sheafCommRingEquivCommRingObj K
    let EL := Sheaf.sheafCommRingEquivCommRingObj L
    let T := finiteProductCommRingObjectTransport.1
    let e := EL.inverse.mapIso ((T _ _ G).1.mapIso (EK.counitIso.symm.app R))
    (sheafCompose L (forget CommRingCat.{u + 1})).map e.hom = 𝟙 (G.obj R.X) := by
  letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
  let EK := Sheaf.sheafCommRingEquivCommRingObj K
  have hc : (EK.counitIso.inv.app R).hom = 𝟙 _ :=
    Sheaf.sheafCommRingEquivCommRingObj_counit_inv_underlying K R
  change G.map (EK.counitIso.inv.app R).hom = _
  rw [hc]
  exact G.map_id _

/-- Ringed inverse image commutes with forgetting to sheaves of types on maps. -/
theorem ringed_inverse_map_forget
    {D E : Type (u + 1)} [SmallCategory D] [SmallCategory E]
    {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    (g : GeometricMorphism K L) (A B : Sheaf K CommRingCat.{u + 1}) (f : A ⟶ B) :
    (sheafCompose L (forget CommRingCat.{u + 1})).map ((ringedInverseImage g).map f) =
      g.L.map ((sheafCompose K (forget CommRingCat.{u + 1})).map f) := by
  rfl

end HodgeAtoms.Stack
