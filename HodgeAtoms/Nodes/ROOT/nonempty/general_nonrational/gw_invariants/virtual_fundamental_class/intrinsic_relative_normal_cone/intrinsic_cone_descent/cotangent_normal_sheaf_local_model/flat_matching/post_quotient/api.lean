module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_squares.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_quotient.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentBaseRingMap
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

open PresheafCotangent
/-- Over the fixed site, two successive base-ring changes on the middle
of the tower give its quotient map. -/
theorem chartQuotient_post {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B S A' : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (α : A ⟶ B) (β : B ⟶ S) (s : A' ⟶ S)
    (a : A ⟶ A') (ha : α ≫ β = a ≫ s) (z : A' ⟶ B) (hz : z ≫ β = s)
    (he : a ≫ z = α)
    (r : (cotangentTowerRow α β).X₃ ⟶ cotangentCochainComplexOfSheafMap β)
    (j : towerStages α.hom β.hom ⋙ towerRightAug α.hom β.hom ⟶
      presheafCotangentAugmentedStages (α.hom ≫ β.hom))
    (hr : IsCotangentTowerComparison α β r) :
    DerivedCategory.Q.map (towerMiddleCochainMap α β j) ≫
      ringedCotangentBaseRingMap (α ≫ β) s a ha ≫ cotangentIdentityChange s β z hz =
    DerivedCategory.Q.map (cotangentTowerRow α β).g ≫ DerivedCategory.Q.map r := by
  have hbase : ringedCotangentBaseRingMap (α ≫ β) s a ha =
      cotangentIdentityChange (α ≫ β) s a ha.symm := rfl
  obtain ⟨u₀, v, hv, hv2⟩ := towerRelativeIdentityLift α β
  rw [hbase, cotangentIdentityChange_comp _ _ _ _ _ α ha.symm hz rfl he, hv2]
  exact towerMiddleQuotient α β j r hr u₀ v hv

end HodgeAtoms.Stack
