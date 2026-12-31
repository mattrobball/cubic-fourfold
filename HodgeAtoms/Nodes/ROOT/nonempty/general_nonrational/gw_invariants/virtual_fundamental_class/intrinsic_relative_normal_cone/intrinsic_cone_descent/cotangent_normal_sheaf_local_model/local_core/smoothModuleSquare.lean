module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.single_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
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
/-- The derived square for smooth projections follows from compatibility on
degree zero and the ordinary square for the module maps. -/
theorem smoothProjection_of_moduleSquare
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {L' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R'))}
    {M : SheafOfModules.{w} (ringCatSheaf R)} {M' : SheafOfModules.{w} (ringCatSheaf R')}
    {G : SheafOfModules.{w} (ringCatSheaf S)} {G' : SheafOfModules.{w} (ringCatSheaf S')}
    (d : L ⟶ (DerivedCategory.singleFunctor _ 0).obj M)
    (d' : L' ⟶ (DerivedCategory.singleFunctor _ 0).obj M')
    (δ : (ringedToposTotalLeftPullback R R' h).obj L ⟶ L')
    (p : (modulePullback R S f).obj M ⟶ G) (p' : (modulePullback R' S' f').obj M' ⟶ G')
    (b : (modulePullback R R' h).obj M ⟶ M') (k : (modulePullback S S' g).obj G ⟶ G')
    (hd : (ringedToposTotalLeftPullback R R' h).map d ≫ ringedToposSinglePullbackComparison h 0 M ≫
        (DerivedCategory.singleFunctor _ 0).map b = δ ≫ d')
    (hm : (modulePullbackCompIso h f').inv.app M ≫ (modulePullbackTwoIso e).inv.app M ≫
        (modulePullbackCompIso f g).hom.app M ≫ (modulePullback S S' g).map p ≫ k =
      (modulePullback R' S' f').map b ≫ p') :
    (ringedToposTotalLeftPullback S S' g).map
        ((ringedToposTotalLeftPullback R S f).map d ≫ ringedToposSinglePullbackComparison f 0 M ≫
          (DerivedCategory.singleFunctor _ 0).map p) ≫
        ringedToposSinglePullbackComparison g 0 G ≫ (DerivedCategory.singleFunctor _ 0).map k =
      (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app L ≫
        (ringedToposTotalLeftPullback R' S' f').map δ ≫
        (ringedToposTotalLeftPullback R' S' f').map d' ≫ ringedToposSinglePullbackComparison f' 0 M' ≫
          (DerivedCategory.singleFunctor _ 0).map p' := by
  let θ := ringedToposDerivedPullbackSquareIso f f' h g e
  let V := ringedToposTotalLeftPullback R' S' f'
  let W := ringedToposTotalLeftPullback S S' g
  have hn := θ.hom.naturality d
  simp only [CategoryTheory.Functor.comp_map] at hn
  have hs := chartSingle_square f f' h g e 0 M ((modulePullback S S' g).map p ≫ k)
  rw [hm] at hs
  apply (cancel_epi (θ.hom.app L)).mp
  rw [Iso.hom_inv_id_app_assoc, W.map_comp, W.map_comp, Category.assoc, Category.assoc,
    reassoc_of% (singleComparison_naturality g 0 p), ← CategoryTheory.Functor.map_comp,
    ← reassoc_of% hn, hs, ← V.map_comp_assoc δ d', ← hd, V.map_comp, V.map_comp,
    Category.assoc, Category.assoc, reassoc_of% (singleComparison_naturality f' 0 b),
    CategoryTheory.Functor.map_comp]

end HodgeAtoms.Stack.CotangentLocal
