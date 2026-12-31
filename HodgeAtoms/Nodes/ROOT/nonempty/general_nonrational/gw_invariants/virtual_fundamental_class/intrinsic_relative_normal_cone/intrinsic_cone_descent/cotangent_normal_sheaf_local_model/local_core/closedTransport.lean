module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.projectionTransition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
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
/-- Transport the closed projection across a compatible square of cotangent complexes. -/
theorem ringedSquare_closed_transition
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
    (c : X ⟶ (DerivedCategory.singleFunctor _ (-1)).obj M)
    (c' : X' ⟶ (DerivedCategory.singleFunctor _ (-1)).obj M')
    {N : SheafOfModules.{w} (ringCatSheaf S)}
    (j : N ≅ (modulePullback R S f).obj M)
    (q : (DerivedCategory.TStructure.t.truncGE (-1)).obj Y ≅
      ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)
    {N' : SheafOfModules.{w} (ringCatSheaf S')}
    (j' : N' ≅ (modulePullback R' S' f').obj M')
    (q' : (DerivedCategory.TStructure.t.truncGE (-1)).obj Y' ≅
      ((DerivedCategory.singleFunctor _ 0).obj N')⟦(1 : ℤ)⟧)
    (x : (ringedToposTotalLeftPullback R S f).obj X ⟶ Y) [IsIso x]
    (x' : (ringedToposTotalLeftPullback R' S' f').obj X' ⟶ Y')
    (i : (ringedToposTotalLeftPullback R R' h).obj X ⟶ X')
    (y : (ringedToposTotalLeftPullback S S' g).obj Y ⟶ Y')
    (hp : x ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app Y ≫ q.hom ≫
      ((DerivedCategory.singleFunctor _ 0).map j.hom)⟦(1 : ℤ)⟧' ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app _ =
      (ringedToposTotalLeftPullback R S f).map c ≫ ringedToposSinglePullbackComparison f (-1) M)
    (hp' : x' ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app Y' ≫ q'.hom ≫
      ((DerivedCategory.singleFunctor _ 0).map j'.hom)⟦(1 : ℤ)⟧' ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app _ =
      (ringedToposTotalLeftPullback R' S' f').map c' ≫ ringedToposSinglePullbackComparison f' (-1) M')
    (hi : (ringedToposTotalLeftPullback R R' h).map c ≫ ringedToposSinglePullbackComparison h (-1) M ≫
      (DerivedCategory.singleFunctor _ (-1)).map k = i ≫ c')
    (hy : (ringedToposTotalLeftPullback S S' g).map x ≫ y =
      (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app X ≫
      (ringedToposTotalLeftPullback R' S' f').map i ≫ x') :
    y ≫ conormalTruncationMap q' ≫ (DerivedCategory.singleFunctor _ (-1)).map j'.hom =
      (ringedToposTotalLeftPullback S S' g).map (conormalTruncationMap q) ≫
        ringedToposSinglePullbackComparison g (-1) N ≫
        (DerivedCategory.singleFunctor _ (-1)).map ((modulePullback S S' g).map j.hom ≫ z) := by
  have H := ringedSquare_projection_transition f f' h g e (-1) k z hz c c'
    (conormalTruncationMap q ≫ (DerivedCategory.singleFunctor _ (-1)).map j.hom)
    (conormalTruncationMap q' ≫ (DerivedCategory.singleFunctor _ (-1)).map j'.hom)
    x x' i y
    (by
      rw [conormalTruncationMap_def]
      simp only [Category.assoc]
      erw [← ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.naturality j.hom]
      exact hp)
    (by
      rw [conormalTruncationMap_def]
      simp only [Category.assoc]
      erw [← ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.naturality j'.hom]
      exact hp') hi hy
  rw [Functor.map_comp, Category.assoc, reassoc_of% (ringedToposSinglePullbackComparison_naturality g (-1) j.hom),
    ← Functor.map_comp] at H
  exact H.symm

end HodgeAtoms.Stack.CotangentLocal
