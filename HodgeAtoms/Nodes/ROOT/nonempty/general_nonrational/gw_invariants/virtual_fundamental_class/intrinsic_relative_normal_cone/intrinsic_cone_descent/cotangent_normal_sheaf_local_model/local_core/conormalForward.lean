module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.signedForward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalPullbackPaste
public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w
variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

variable
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

/-- The conormal comparison on the étale site gives the square on the
flat site after applying the signed counits. -/
theorem ringedSquare_conormal_forward
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (sE : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [sE.Additive] [PreservesFiniteLimits sE] [PreservesFiniteColimits sE]
    (bE : modulePullback R S f ≅ sE)
    {sF : SheafOfModules.{w} (ringCatSheaf R') ⥤ SheafOfModules.{w} (ringCatSheaf S')}
    (bF : modulePullback R' S' f' ≅ sF)
    (H : sF ⋙ moduleDirectImage g ≅ moduleDirectImage h ⋙ sE)
    (hH : ∀ M : SheafOfModules.{w} (ringCatSheaf R'),
      (modulePullback S S' g).map (H.inv.app M) ≫
          (modulePullbackDirectImageCounit S S' g).app (sF.obj M) =
        (modulePullback S S' g).map (bE.inv.app ((moduleDirectImage h).obj M)) ≫
          ((modulePullbackCompIso f g).inv.app ((moduleDirectImage h).obj M) ≫
            (modulePullbackTwoIso e).hom.app ((moduleDirectImage h).obj M) ≫
              (modulePullbackCompIso h f').hom.app ((moduleDirectImage h).obj M)) ≫
            bF.hom.app ((modulePullback R R' h).obj ((moduleDirectImage h).obj M)) ≫
              sF.map ((modulePullbackDirectImageCounit R R' h).app M))
    {M N : SheafOfModules.{w} (ringCatSheaf R')} {M' N' : SheafOfModules.{w} (ringCatSheaf S')}
    (d : M ⟶ N) (d' : M' ⟶ N')
    (m : TwoTermDualData R R' h d) (m' : TwoTermDualData S S' g d')
    (s : sF.mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    (β : sE.mapArrow.obj (Arrow.mk ((moduleDirectImage h).map d)) ⟶
      Arrow.mk ((moduleDirectImage g).map d'))
    (βF : (modulePullback R' S' f').mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    (hl : β.left = H.inv.app M ≫ (moduleDirectImage g).map s.left)
    (hr : β.right = H.inv.app N ≫ (moduleDirectImage g).map s.right)
    (hl' : βF.left = bF.hom.app M ≫ s.left)
    (hr' : βF.right = bF.hom.app N ≫ s.right) :
    let a := Arrow.mk ((moduleDirectImage h).map d)
    let a' := Arrow.mk ((moduleDirectImage g).map d')
    let b := Arrow.mk d
    let n : ℤ := -1
    let D := cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n ⋙ DerivedCategory.Q
    let X := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj a
    let Y := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R')) n).obj b
    let X' := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).obj a'
    let y := (ringedToposPullbackCochainComparison R R' h).app X ≫
      DerivedCategory.Q.map m.counitChain
    let y' := (ringedToposPullbackCochainComparison S S' g).app X' ≫
      DerivedCategory.Q.map m'.counitChain
    let z := (derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).inv ≫ D.map β
    let E := totalLeftPullback_exactIso R S f sE bE
    let T := ringedToposTotalLeftPullback R R' h
    let L := ringedToposTotalLeftPullback R' S' f'
    let W := ringedToposTotalLeftPullback S S' g
    ∀ {U : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
      {U' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
      (c : U ⟶ DerivedCategory.Q.obj X) (c' : U' ⟶ DerivedCategory.Q.obj X')
      (δ : sE.mapDerivedCategory.obj U ≅ U'),
    sE.mapDerivedCategory.map c ≫ z = δ.hom ≫ c' →
    L.map (T.map c ≫ y) ≫
      (ringedToposPullbackCochainComparison R' S' f').app Y ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
        (cochainDoubleFunctor _ n).map βF) =
    ((ringedToposDerivedPullbackSquareIso f f' h g e).hom.app U ≫
      W.map (E.hom.app U ≫ δ.hom)) ≫ (W.map c' ≫ y') := by
  intro a a' b n D X Y X' y y' z E T L W U U' c c' δ hc
  have hp := ringedSquare_signed_forward f f' h g e sE bE bF H hH d d' m m' s β βF hl hr hl' hr'
  exact CotangentLocal.conormalPullback_paste _ _ T L W E
    (ringedToposDerivedPullbackSquareIso f f' h g e) c c' δ z y y' _ hc hp

end HodgeAtoms.Stack
