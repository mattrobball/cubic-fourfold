module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_squares.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentBaseRingMap
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

/-- Postcompose the ambient map with change of the base ring on the same site. -/
theorem chartFactor_post
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (p : RingedToposMorphism R S) (φ : A ⟶ R)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let α := (ringedInverseImage p.geometric).map φ
    ∀ {A' : Sheaf K CommRingCat.{w}} (s : A' ⟶ S)
      (a : (ringedInverseImage p.geometric).obj A ⟶ A')
      (ha : α ≫ p.structureMap = a ≫ s)
      (h : α ≫ p.structureMap = 𝟙 _ ≫ (α ≫ p.structureMap)),
      ringedToposCotangentMap φ (α ≫ p.structureMap) p (𝟙 _) h ≫
        ringedCotangentBaseRingMap (α ≫ p.structureMap) s a ha =
      ringedToposCotangentMap φ s p a ha := by
  intro α A' s a ha h
  exact ringedToposCotangentMap_postcomp φ (α ≫ p.structureMap) s p (𝟙 _) a a h ha.symm ha
    (Category.id_comp _)

end HodgeAtoms.Stack
