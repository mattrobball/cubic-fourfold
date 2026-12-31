module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.single_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

set_option backward.isDefEq.respectTransparency false in
/-- A square of derived projection maps to a module in one degree transports
along a square of ringed topoi and compatible source comparisons. -/
theorem ringedSquare_projection_transition (n : ℤ)
    {M : SheafOfModules.{w} (ringCatSheaf R)} {M' : SheafOfModules.{w} (ringCatSheaf R')}
    (k : (modulePullback R R' h).obj M ⟶ M')
    (z : (modulePullback S S' g).obj ((modulePullback R S f).obj M) ⟶
      (modulePullback R' S' f').obj M')
    (hz : ((modulePullbackCompIso f g).inv.app M ≫ (modulePullbackTwoIso e).hom.app M ≫
        (modulePullbackCompIso h f').hom.app M) ≫ (modulePullback R' S' f').map k = z)
    {X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {X' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R'))}
    {Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
    {Y' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S'))}
    (c : X ⟶ (DerivedCategory.singleFunctor _ n).obj M)
    (c' : X' ⟶ (DerivedCategory.singleFunctor _ n).obj M')
    (p : Y ⟶ (DerivedCategory.singleFunctor _ n).obj ((modulePullback R S f).obj M))
    (p' : Y' ⟶ (DerivedCategory.singleFunctor _ n).obj ((modulePullback R' S' f').obj M'))
    (x : (ringedToposTotalLeftPullback R S f).obj X ⟶ Y) [IsIso x]
    (x' : (ringedToposTotalLeftPullback R' S' f').obj X' ⟶ Y')
    (i : (ringedToposTotalLeftPullback R R' h).obj X ⟶ X')
    (y : (ringedToposTotalLeftPullback S S' g).obj Y ⟶ Y')
    (hp : x ≫ p = (ringedToposTotalLeftPullback R S f).map c ≫ ringedToposSinglePullbackComparison f n M)
    (hp' : x' ≫ p' = (ringedToposTotalLeftPullback R' S' f').map c' ≫ ringedToposSinglePullbackComparison f' n M')
    (hi : (ringedToposTotalLeftPullback R R' h).map c ≫ ringedToposSinglePullbackComparison h n M ≫
      (DerivedCategory.singleFunctor _ n).map k = i ≫ c')
    (hy : (ringedToposTotalLeftPullback S S' g).map x ≫ y =
      (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app X ≫
      (ringedToposTotalLeftPullback R' S' f').map i ≫ x') :
    (ringedToposTotalLeftPullback S S' g).map p ≫
      ringedToposSinglePullbackComparison g n ((modulePullback R S f).obj M) ≫
      (DerivedCategory.singleFunctor _ n).map z = y ≫ p' := by
  have h₀ := chartSingle_square f f' h g e n M z
  have h₁ : (modulePullbackCompIso h f').inv.app M ≫ (modulePullbackTwoIso e).inv.app M ≫
      (modulePullbackCompIso f g).hom.app M ≫ z = (modulePullback R' S' f').map k := by
    rw [← hz]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]
  rw [h₁, ← ringedToposSinglePullbackComparison_naturality] at h₀
  let θ := ringedToposDerivedPullbackSquareIso f f' h g e
  apply (cancel_epi ((ringedToposTotalLeftPullback S S' g).map x)).mp
  rw [← Category.assoc, ← Functor.map_comp, hp, Functor.map_comp, Category.assoc,
    ← Category.assoc _ y, hy, Category.assoc, Category.assoc, hp',
    ← Functor.map_comp_assoc _ i c', ← hi, Functor.map_comp, Functor.map_comp]
  have hn := θ.inv.naturality c
  simp only [Functor.comp_map] at hn
  simp only [Category.assoc]
  rw [← Category.assoc (θ.inv.app X), ← hn]
  simp only [Category.assoc]
  rw [← h₀]
  simp only [θ, Iso.inv_hom_id_app_assoc]
end HodgeAtoms.Stack.CotangentLocal
