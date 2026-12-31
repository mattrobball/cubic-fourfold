module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- For a change of rings on the same site, the derived comparison is
the canonical comparison followed by the localized composition chain map. -/
theorem chartFactor_cochain {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B S : Sheaf K CommRingCat.{w}} (α : A ⟶ B) (β : B ⟶ S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let g := ringedToposMorphismOfRingMap β
    let a := (RingedToposMorphism.inverseImageIdentityComparison K).hom.app A
    ∃ h : (ringedInverseImage g.geometric).map α ≫ g.structureMap = a ≫ (α ≫ β),
      ringedToposCotangentMap α (α ≫ β) g a h =
        (ringedToposPullbackCochainComparison B S g).app (cotangentCochainComplexOfSheafMap α) ≫
          DerivedCategory.Q.map (ringedCotangentCompositionChainMap α β) := by
  intro g a
  let invId := RingedToposMorphism.inverseImageIdentityComparison K
  have comm : (ringedInverseImage g.geometric).map α ≫ g.structureMap = a ≫ (α ≫ β) := by
    dsimp only [g, ringedToposMorphismOfRingMap, a]
    rw [← Category.assoc, invId.hom.naturality α, Category.assoc]
    rfl
  refine ⟨comm, ?_⟩
  rw [ringedToposCotangentMap_eq_transferMap α (α ≫ β) g a comm]
  have hmap : cotangentTransferComplexMap α (α ≫ β) g a comm =
      ringedCotangentCompositionChainMap α β := rfl
  rw [hmap]

end HodgeAtoms.Stack
