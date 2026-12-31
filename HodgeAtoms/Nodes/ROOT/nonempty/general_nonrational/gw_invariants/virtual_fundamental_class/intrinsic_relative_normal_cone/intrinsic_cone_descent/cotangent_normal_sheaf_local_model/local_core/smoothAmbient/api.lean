module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothModuleSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
public section
namespace HodgeAtoms.Stack.CotangentLocal
universe u
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

section
universe w
variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {J₀ : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J₀.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf J₀ CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (j : RingedToposMorphism R' S')
  (η : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (sq : RingedToposMorphism.Iso (f.comp g) (η.comp j))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

/-- Transfer compatibility of a specified class of ambient maps to the smooth projections. -/
theorem smoothProjection_of_mates
    {K : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R'))}
    (μ : (ringedToposTotalLeftPullback _ _ η).obj K ⟶ L)
    (G : SheafOfModules.{w} (ringCatSheaf S)) (G' : SheafOfModules.{w} (ringCatSheaf S'))
    (p : (modulePullback _ _ f).obj ((H₀).obj K) ⟶ G)
    (p' : (modulePullback _ _ j).obj ((H₀).obj L) ⟶ G')
    (k : (modulePullback _ _ g).obj G ⟶ G')
    (s : (ringedToposTotalLeftPullback _ _ f).obj K ≅ (DerivedCategory.singleFunctor _ 0).obj G)
    (s' : (ringedToposTotalLeftPullback _ _ j).obj L ≅ (DerivedCategory.singleFunctor _ 0).obj G')
    (hs : isChartSmoothEnd f K G p s) (hs' : isChartSmoothEnd j L G' p' s')
    (Q : ((modulePullback _ _ η).obj ((H₀).obj K) ⟶ (H₀).obj L) → Prop)
    (hQ : ∀ (d : K ≅ (DerivedCategory.singleFunctor _ 0).obj ((H₀).obj K))
      (d' : L ≅ (DerivedCategory.singleFunctor _ 0).obj ((H₀).obj L)),
      (H₀).map d.hom ≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ = 𝟙 _ →
      (H₀).map d'.hom ≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ = 𝟙 _ →
      ∃ z : (modulePullback _ _ η).obj ((H₀).obj K) ⟶ (H₀).obj L,
        (ringedToposTotalLeftPullback _ _ η).map d.hom ≫ ringedToposSinglePullbackComparison η 0 _ ≫
          (DerivedCategory.singleFunctor _ 0).map z = μ ≫ d'.hom ∧ Q z) :
      (∀ z, Q z →
        (modulePullbackCompIso η j).inv.app ((H₀).obj K) ≫
          (modulePullbackTwoIso sq).inv.app ((H₀).obj K) ≫
          (modulePullbackCompIso f g).hom.app ((H₀).obj K) ≫
          (modulePullback _ _ g).map p ≫ k = (modulePullback _ _ j).map z ≫ p') →
      (ringedToposTotalLeftPullback _ _ g).map s.hom ≫
        ringedToposSinglePullbackComparison g 0 G ≫ (DerivedCategory.singleFunctor _ 0).map k =
      (ringedToposDerivedPullbackSquareIso f j η g sq).inv.app K ≫
        (ringedToposTotalLeftPullback _ _ j).map μ ≫ s'.hom := by
  intro hm
  unfold isChartSmoothEnd at hs hs'
  obtain ⟨d, hd, h⟩ := hs
  obtain ⟨d', hd', h'⟩ := hs'
  refine (hQ d d' hd hd').elim fun z hz => ?_
  rw [h, h']
  exact smoothProjection_of_moduleSquare f j η g sq d.hom d'.hom μ p p' z k hz.1 (hm z hz.2)

end

end HodgeAtoms.Stack.CotangentLocal
