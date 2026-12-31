module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.single_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.single_detect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.cycle_value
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
/-- A derived comparison on an augmented nonpositive complex determines
the corresponding square of ordinary module maps. -/
theorem chartSingle_transport
    {X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    (a : X ⟶ (DerivedCategory.singleFunctor _ 0).obj M)
    (hx : DerivedCategory.IsLE X 0) (ha : IsIso ((DerivedCategory.homologyFunctor _ 0).map a))
    {V : SheafOfModules.{w} (ringCatSheaf S)} {W : SheafOfModules.{w} (ringCatSheaf R')}
    (b : (modulePullback R S f).obj M ⟶ V)
    (c : (modulePullback R R' h).obj M ⟶ W)
    (ψ : (modulePullback S S' g).obj V ⟶ (modulePullback R' S' f').obj W) :
    let Df := ringedToposTotalLeftPullback R S f
    let Dh := ringedToposTotalLeftPullback R R' h
    let Dg := ringedToposTotalLeftPullback S S' g
    let Du := ringedToposTotalLeftPullback R' S' f'
    let s := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S')) 0
    let χ := ringedToposDerivedPullbackSquareIso f f' h g e
    χ.hom.app X ≫
        Dg.map (Df.map a ≫ ringedToposSinglePullbackComparison f 0 M ≫
          (DerivedCategory.singleFunctor _ 0).map b) ≫
        ringedToposSinglePullbackComparison g 0 V ≫ s.map ψ =
      Du.map (Dh.map a ≫ ringedToposSinglePullbackComparison h 0 M ≫
        (DerivedCategory.singleFunctor _ 0).map c) ≫
        ringedToposSinglePullbackComparison f' 0 W →
    (modulePullbackCompIso h f').inv.app M ≫ (modulePullbackTwoIso e).inv.app M ≫
      (modulePullbackCompIso f g).hom.app M ≫ (modulePullback S S' g).map b ≫ ψ =
        (modulePullback R' S' f').map c := by
  intro Df Dh Dg Du s χ eq
  have hn : χ.hom.app X ≫ Dg.map (Df.map a) =
      Du.map (Dh.map a) ≫ χ.hom.app _ := (χ.hom.naturality a).symm
  simp only [Functor.map_comp, Category.assoc] at eq
  rw [← Category.assoc, hn, Category.assoc,
    ← Category.assoc (Dg.map ((DerivedCategory.singleFunctor _ 0).map b)),
    ringedToposSinglePullbackComparison_naturality, Category.assoc, ← s.map_comp,
    chartSingle_square, ringedToposSinglePullbackComparison_naturality] at eq
  let v := Dh.map a ≫ ringedToposSinglePullbackComparison h 0 M
  let w := Du.map v ≫ ringedToposSinglePullbackComparison f' 0 ((modulePullback R R' h).obj M)
  have hl : DerivedCategory.IsLE (Dh.obj X) 0 :=
    (ringedToposTotalLeftPullback_structures R R' h).2.1 0 X hx
  have hi := chartSingle_detect f' 0 v hl (chartSingle_detect h 0 a hx ha)
  apply s.map_injective
  apply singleFunctor_hom_ext_homology 0
  apply (cancel_epi ((DerivedCategory.homologyFunctor _ 0).map w)).mp
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg
  simp only [w, v, Du.map_comp, Category.assoc]
  exact eq
end HodgeAtoms.Stack
