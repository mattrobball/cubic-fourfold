module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.single_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_smooth.api
public section

namespace HodgeAtoms.Stack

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
/-- Precompose the smooth square with the absolute map and recover
the ordinary differential comparison on both sides. -/
theorem chartProjection_ordinary
    {X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    (a : X ⟶ (DerivedCategory.singleFunctor _ 0).obj M)
    (hx : DerivedCategory.IsLE X 0) (ha : IsIso ((DerivedCategory.homologyFunctor _ 0).map a))
    {V : SheafOfModules.{w} (ringCatSheaf S)} {W : SheafOfModules.{w} (ringCatSheaf R')}
    (b : (modulePullback R S f).obj M ⟶ V)
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    (m : X ⟶ L)
    (μ : (modulePullback R R' h).obj ((DerivedCategory.homologyFunctor _ 0).obj L) ⟶ W)
    (ψ : (modulePullback S S' g).obj V ⟶ (modulePullback R' S' f').obj W) :
    let Df := ringedToposTotalLeftPullback R S f
    let Dh := ringedToposTotalLeftPullback R R' h
    let Dg := ringedToposTotalLeftPullback S S' g
    let Du := ringedToposTotalLeftPullback R' S' f'
    let s := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S')) 0
    let χ := ringedToposDerivedPullbackSquareIso f f' h g e
    ∀ (v : Df.obj L ⟶ (DerivedCategory.singleFunctor _ 0).obj V)
      (smooth : Dh.obj L ≅ (DerivedCategory.singleFunctor _ 0).obj W),
      isChartSmoothEnd h L W μ smooth →
      Df.map a ≫ ringedToposSinglePullbackComparison f 0 M ≫
        (DerivedCategory.singleFunctor _ 0).map b = Df.map m ≫ v →
      χ.hom.app L ≫ Dg.map v ≫ ringedToposSinglePullbackComparison g 0 V ≫ s.map ψ =
        Du.map smooth.hom ≫ ringedToposSinglePullbackComparison f' 0 W →
    ∃ z : M ⟶ (DerivedCategory.homologyFunctor _ 0).obj L,
      ((DerivedCategory.homologyFunctor _ 0).map a ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app M) ≫ z =
          (DerivedCategory.homologyFunctor _ 0).map m ∧
      (modulePullbackCompIso h f').inv.app M ≫ (modulePullbackTwoIso e).inv.app M ≫
        (modulePullbackCompIso f g).hom.app M ≫ (modulePullback S S' g).map b ≫ ψ =
          (modulePullback R' S' f').map ((modulePullback R R' h).map z ≫ μ) := by
  intro Df Dh Dg Du s χ v smooth hs hb he
  obtain ⟨z, hz, hc⟩ := chartAbsolute_smooth h L W X M a m μ smooth hs ha
  refine ⟨z, hz, chartSingle_transport f f' h g e a hx ha b _ ψ ?_⟩
  have hn : χ.hom.app X ≫ Dg.map (Df.map m) =
      Du.map (Dh.map m) ≫ χ.hom.app L := (χ.hom.naturality m).symm
  rw [hb, ← hc, Dg.map_comp, Du.map_comp, Category.assoc, ← Category.assoc, hn,
    Category.assoc, he, Category.assoc]
end HodgeAtoms.Stack
