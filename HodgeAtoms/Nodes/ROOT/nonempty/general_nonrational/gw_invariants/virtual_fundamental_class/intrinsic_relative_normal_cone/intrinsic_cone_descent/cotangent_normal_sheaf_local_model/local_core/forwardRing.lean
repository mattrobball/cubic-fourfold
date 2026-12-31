module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.twoterm_derived_pullback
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

/-- Forward form of the derived pullback of a two-term complex around a square of ringed
topoi: the map `β` between the arrows need not be an isomorphism. -/
theorem ringedSquare_twoTerm_forward
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (sE : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [sE.Additive] [PreservesFiniteLimits sE] [PreservesFiniteColimits sE]
    (bE : modulePullback R S f ≅ sE) (n : ℤ) {a : Arrow (SheafOfModules.{w} (ringCatSheaf R))}
    {a' : Arrow (SheafOfModules.{w} (ringCatSheaf S))}
    {b : Arrow (SheafOfModules.{w} (ringCatSheaf R'))}
    {b' : Arrow (SheafOfModules.{w} (ringCatSheaf S'))} (β : sE.mapArrow.obj a ⟶ a')
    (c : (modulePullback R R' h).mapArrow.obj a ⟶ b)
    (c' : (modulePullback S S' g).mapArrow.obj a' ⟶ b')
    (βF : (modulePullback R' S' f').mapArrow.obj b ⟶ b')
    (hl : ((modulePullback S S' g).map (bE.inv.app a.left) ≫
          (modulePullbackCompIso f g).inv.app a.left ≫ (modulePullbackTwoIso e).hom.app a.left ≫
            (modulePullbackCompIso h f').hom.app a.left) ≫
        (modulePullback R' S' f').map c.left ≫ βF.left =
        (modulePullback S S' g).map β.left ≫ c'.left)
    (hr : ((modulePullback S S' g).map (bE.inv.app a.right) ≫
          (modulePullbackCompIso f g).inv.app a.right ≫ (modulePullbackTwoIso e).hom.app a.right ≫
            (modulePullbackCompIso h f').hom.app a.right) ≫
        (modulePullback R' S' f').map c.right ≫ βF.right =
        (modulePullback S S' g).map β.right ≫ c'.right) :
    let D := cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n ⋙ DerivedCategory.Q
    let X := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj a
    let Y := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R')) n).obj b
    let X' := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n).obj a'
    let y := (ringedToposPullbackCochainComparison R R' h).app X ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R R' h) n).inv.app a ≫
        (cochainDoubleFunctor _ n).map c)
    let y' := (ringedToposPullbackCochainComparison S S' g).app X' ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
        (cochainDoubleFunctor _ n).map c')
    (ringedToposTotalLeftPullback R' S' f').map y ≫
      (ringedToposPullbackCochainComparison R' S' f').app Y ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
        (cochainDoubleFunctor _ n).map βF) =
    (ringedToposDerivedPullbackSquareIso f f' h g e).hom.app (DerivedCategory.Q.obj X) ≫
      (ringedToposTotalLeftPullback S S' g).map
        ((totalLeftPullback_exactIso R S f sE bE).hom.app (DerivedCategory.Q.obj X) ≫
          (derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).inv ≫ D.map β) ≫ y' := by
  let τ : sE ⋙ modulePullback S S' g ⟶ modulePullback R R' h ⋙ modulePullback R' S' f' :=
    Functor.whiskerRight bE.inv _ ≫ (modulePullbackCompIso f g).inv ≫
      (modulePullbackTwoIso e).hom ≫ (modulePullbackCompIso h f').hom
  let z : (modulePullback S S' g).mapArrow.obj (sE.mapArrow.obj a) ⟶
      (modulePullback R' S' f').mapArrow.obj b :=
    { left := τ.app a.left ≫ (modulePullback R' S' f').map c.left
      right := τ.app a.right ≫ (modulePullback R' S' f').map c.right
      w := by
        have hτ := τ.naturality a.hom
        have hc := congrArg (modulePullback R' S' f').map c.w
        simp only [Functor.comp_map] at hτ
        simp only [Functor.map_comp] at hc
        have key : (τ.app a.left ≫ (modulePullback R' S' f').map c.left) ≫
              (modulePullback R' S' f').map b.hom =
            (modulePullback S S' g).map (sE.map a.hom) ≫
              (τ.app a.right ≫ (modulePullback R' S' f').map c.right) := by
          simp only [Category.assoc]
          rw [hc]
          exact (reassoc_of% hτ.symm) _
        exact key }
  have hzleft : z.left = τ.app a.left ≫ (modulePullback R' S' f').map c.left := rfl
  have hzright : z.right = τ.app a.right ≫ (modulePullback R' S' f').map c.right := rfl
  have hτleft : τ.app a.left = (modulePullback S S' g).map (bE.inv.app a.left) ≫
      (modulePullbackCompIso f g).inv.app a.left ≫ (modulePullbackTwoIso e).hom.app a.left ≫
        (modulePullbackCompIso h f').hom.app a.left := rfl
  have hτright : τ.app a.right = (modulePullback S S' g).map (bE.inv.app a.right) ≫
      (modulePullbackCompIso f g).inv.app a.right ≫ (modulePullbackTwoIso e).hom.app a.right ≫
        (modulePullbackCompIso h f').hom.app a.right := rfl
  have hzβ : z ≫ βF = (modulePullback S S' g).mapArrow.map β ≫ c' := by
    refine Arrow.hom_ext _ _ ?_ ?_
    · simp only [Arrow.comp_left]
      exact hl
    · simp only [Arrow.comp_right]
      exact hr
  have H := ringedSquare_twoTerm_derivedPullback f f' h g e sE bE n (Iso.refl _) c z (𝟙 _) (by
    simp only [Category.assoc, hzleft, hτleft, Iso.refl_hom, Arrow.id_left, (modulePullback S S' g).map_id,
      Category.id_comp, Category.comp_id]) (by
    simp only [Category.assoc, hzright, hτright, Iso.refl_hom, Arrow.id_right, (modulePullback S S' g).map_id,
      Category.id_comp, Category.comp_id])
  have Hk := congrArg (fun q => q ≫ DerivedCategory.Q.map
    ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
      (cochainDoubleFunctor _ n).map βF)) H
  have hnat := (cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.naturality β
  simp only [Functor.comp_map] at hnat
  have step13 : (((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app
        (sE.mapArrow.obj a) ≫ (cochainDoubleFunctor _ n).map z) ≫
      (cochainDoubleFunctor _ n).map (𝟙 _) ≫
        (cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).hom.app b) ≫
      ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
        (cochainDoubleFunctor _ n).map βF) =
      ((modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((cochainDoubleFunctor _ n).map β) ≫
        (cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
          (cochainDoubleFunctor _ n).map c' := by
    calc (((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app
          (sE.mapArrow.obj a) ≫ (cochainDoubleFunctor _ n).map z) ≫
        (cochainDoubleFunctor _ n).map (𝟙 _) ≫
          (cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).hom.app b) ≫
        ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
          (cochainDoubleFunctor _ n).map βF) =
        (cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app
            (sE.mapArrow.obj a) ≫ (cochainDoubleFunctor _ n).map z ≫
          (cochainDoubleFunctor _ n).map βF := by
          simp only [Category.assoc, (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S')) n).map_id, Category.id_comp,
            Iso.hom_inv_id_app_assoc]
      _ = (cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app
            (sE.mapArrow.obj a) ≫ (cochainDoubleFunctor _ n).map (z ≫ βF) := by
          rw [← Functor.map_comp]
      _ = (cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app
            (sE.mapArrow.obj a) ≫
          (cochainDoubleFunctor _ n).map ((modulePullback S S' g).mapArrow.map β ≫ c') := by
          rw [hzβ]
      _ = (cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app
            (sE.mapArrow.obj a) ≫
          (cochainDoubleFunctor _ n).map ((modulePullback S S' g).mapArrow.map β) ≫
            (cochainDoubleFunctor _ n).map c' := by
          rw [Functor.map_comp]
      _ = ((modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)).map
              ((cochainDoubleFunctor _ n).map β) ≫
            (cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
              (cochainDoubleFunctor _ n).map c' :=
          (reassoc_of% hnat.symm) _
  have hR : ((ringedToposPullbackCochainComparison S S' g).app
        ((cochainDoubleFunctor _ n).obj (sE.mapArrow.obj a)) ≫
        DerivedCategory.Q.map (((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app
            (sE.mapArrow.obj a) ≫ (cochainDoubleFunctor _ n).map z) ≫
          (cochainDoubleFunctor _ n).map (𝟙 _) ≫
            (cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).hom.app b)) ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
        (cochainDoubleFunctor _ n).map βF) =
      (ringedToposTotalLeftPullback S S' g).map
          (DerivedCategory.Q.map ((cochainDoubleFunctor _ n).map β)) ≫
        ((ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
          DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
            (cochainDoubleFunctor _ n).map c')) := by
    have hnat2 := (ringedToposPullbackCochainComparison S S' g).naturality
      ((cochainDoubleFunctor _ n).map β)
    simp only [Functor.comp_map] at hnat2
    calc ((ringedToposPullbackCochainComparison S S' g).app
          ((cochainDoubleFunctor _ n).obj (sE.mapArrow.obj a)) ≫
          DerivedCategory.Q.map (((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app
              (sE.mapArrow.obj a) ≫ (cochainDoubleFunctor _ n).map z) ≫
            (cochainDoubleFunctor _ n).map (𝟙 _) ≫
              (cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).hom.app b)) ≫
        DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
          (cochainDoubleFunctor _ n).map βF) =
        (ringedToposPullbackCochainComparison S S' g).app
            ((cochainDoubleFunctor _ n).obj (sE.mapArrow.obj a)) ≫
          (DerivedCategory.Q.map (((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app
              (sE.mapArrow.obj a) ≫ (cochainDoubleFunctor _ n).map z) ≫
            (cochainDoubleFunctor _ n).map (𝟙 _) ≫
              (cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).hom.app b) ≫
            DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
              (cochainDoubleFunctor _ n).map βF)) := by
          simp only [Category.assoc]
      _ = (ringedToposPullbackCochainComparison S S' g).app
            ((cochainDoubleFunctor _ n).obj (sE.mapArrow.obj a)) ≫
          DerivedCategory.Q.map ((((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app
              (sE.mapArrow.obj a) ≫ (cochainDoubleFunctor _ n).map z) ≫
            (cochainDoubleFunctor _ n).map (𝟙 _) ≫
              (cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).hom.app b) ≫
            ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
              (cochainDoubleFunctor _ n).map βF)) := by
          rw [← (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S'))).map_comp]
      _ = (ringedToposPullbackCochainComparison S S' g).app
            ((cochainDoubleFunctor _ n).obj (sE.mapArrow.obj a)) ≫
          DerivedCategory.Q.map (((modulePullback S S' g).mapHomologicalComplex
              (ComplexShape.up ℤ)).map ((cochainDoubleFunctor _ n).map β) ≫
            (cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
              (cochainDoubleFunctor _ n).map c') := by
          rw [step13]
      _ = (ringedToposPullbackCochainComparison S S' g).app
            ((cochainDoubleFunctor _ n).obj (sE.mapArrow.obj a)) ≫
          (DerivedCategory.Q.map (((modulePullback S S' g).mapHomologicalComplex
              (ComplexShape.up ℤ)).map ((cochainDoubleFunctor _ n).map β)) ≫
            DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
              (cochainDoubleFunctor _ n).map c')) := by
          rw [(DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S'))).map_comp]
      _ = (ringedToposTotalLeftPullback S S' g).map
              (DerivedCategory.Q.map ((cochainDoubleFunctor _ n).map β)) ≫
            (ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
              DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
                (cochainDoubleFunctor _ n).map c') :=
          (reassoc_of% hnat2.symm) _
  have hL : ((ringedToposTotalLeftPullback S S' g).map
        ((derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).hom ≫
          (totalLeftPullback_exactIso R S f sE bE).inv.app
            (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
        (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
          (ringedToposTotalLeftPullback R' S' f').map
            ((ringedToposPullbackCochainComparison R R' h).app ((cochainDoubleFunctor _ n).obj a) ≫
              DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R R' h) n).inv.app a ≫
                (cochainDoubleFunctor _ n).map c)) ≫
            (ringedToposPullbackCochainComparison R' S' f').app ((cochainDoubleFunctor _ n).obj b)) ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
        (cochainDoubleFunctor _ n).map βF) =
      ((ringedToposTotalLeftPullback S S' g).map
          ((derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).hom ≫
            (totalLeftPullback_exactIso R S f sE bE).inv.app
              (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
        (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
        ((ringedToposTotalLeftPullback R' S' f').map
            ((ringedToposPullbackCochainComparison R R' h).app ((cochainDoubleFunctor _ n).obj a) ≫
              DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R R' h) n).inv.app a ≫
                (cochainDoubleFunctor _ n).map c)) ≫
          (ringedToposPullbackCochainComparison R' S' f').app ((cochainDoubleFunctor _ n).obj b) ≫
          DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
            (cochainDoubleFunctor _ n).map βF)) := by
    simp only [Category.assoc]
  have hbig : ((derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).hom ≫
        (totalLeftPullback_exactIso R S f sE bE).inv.app
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
      ((totalLeftPullback_exactIso R S f sE bE).hom.app
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
        (derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).inv ≫
          DerivedCategory.Q.map ((cochainDoubleFunctor _ n).map β)) =
      DerivedCategory.Q.map ((cochainDoubleFunctor _ n).map β) := by
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_assoc]
  have hP : ((ringedToposTotalLeftPullback S S' g).map
        ((derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).hom ≫
          (totalLeftPullback_exactIso R S f sE bE).inv.app
            (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
        (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
      ((ringedToposDerivedPullbackSquareIso f f' h g e).hom.app
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
        (ringedToposTotalLeftPullback S S' g).map
          ((totalLeftPullback_exactIso R S f sE bE).hom.app
              (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
            (derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).inv ≫
            ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n ⋙
              DerivedCategory.Q).map β)) ≫
        ((ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
          DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
            (cochainDoubleFunctor _ n).map c'))) =
      (ringedToposTotalLeftPullback S S' g).map
          (DerivedCategory.Q.map ((cochainDoubleFunctor _ n).map β)) ≫
        ((ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
          DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
            (cochainDoubleFunctor _ n).map c')) := by
    calc ((ringedToposTotalLeftPullback S S' g).map
          ((derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).hom ≫
            (totalLeftPullback_exactIso R S f sE bE).inv.app
              (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
          (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app
            (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
        ((ringedToposDerivedPullbackSquareIso f f' h g e).hom.app
            (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
          (ringedToposTotalLeftPullback S S' g).map
            ((totalLeftPullback_exactIso R S f sE bE).hom.app
                (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
              (derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).inv ≫
              ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n ⋙
                DerivedCategory.Q).map β)) ≫
          ((ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
            DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
              (cochainDoubleFunctor _ n).map c'))) =
        (ringedToposTotalLeftPullback S S' g).map
            ((derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).hom ≫
              (totalLeftPullback_exactIso R S f sE bE).inv.app
                (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
          (ringedToposTotalLeftPullback S S' g).map
            ((totalLeftPullback_exactIso R S f sE bE).hom.app
                (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
              (derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).inv ≫
                DerivedCategory.Q.map ((cochainDoubleFunctor _ n).map β)) ≫
          ((ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
            DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
              (cochainDoubleFunctor _ n).map c')) := by
          simp only [Category.assoc, Functor.comp_map, Iso.inv_hom_id_app_assoc]
      _ = (ringedToposTotalLeftPullback S S' g).map
            (((derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).hom ≫
              (totalLeftPullback_exactIso R S f sE bE).inv.app
                (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
              ((totalLeftPullback_exactIso R S f sE bE).hom.app
                  (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
                (derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).inv ≫
                  DerivedCategory.Q.map ((cochainDoubleFunctor _ n).map β))) ≫
          ((ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
            DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
              (cochainDoubleFunctor _ n).map c')) := by
          rw [← Functor.map_comp_assoc]
      _ = (ringedToposTotalLeftPullback S S' g).map
              (DerivedCategory.Q.map ((cochainDoubleFunctor _ n).map β)) ≫
            ((ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
              DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
                (cochainDoubleFunctor _ n).map c')) := by
          rw [hbig]
  have hPM : ((ringedToposTotalLeftPullback S S' g).map
        ((derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).hom ≫
          (totalLeftPullback_exactIso R S f sE bE).inv.app
            (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
        (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
      ((ringedToposTotalLeftPullback R' S' f').map
          ((ringedToposPullbackCochainComparison R R' h).app ((cochainDoubleFunctor _ n).obj a) ≫
            DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R R' h) n).inv.app a ≫
              (cochainDoubleFunctor _ n).map c)) ≫
        (ringedToposPullbackCochainComparison R' S' f').app ((cochainDoubleFunctor _ n).obj b) ≫
        DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
          (cochainDoubleFunctor _ n).map βF)) =
      ((ringedToposTotalLeftPullback S S' g).map
        ((derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).hom ≫
          (totalLeftPullback_exactIso R S f sE bE).inv.app
            (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
        (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a))) ≫
      ((ringedToposDerivedPullbackSquareIso f f' h g e).hom.app
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
        (ringedToposTotalLeftPullback S S' g).map
          ((totalLeftPullback_exactIso R S f sE bE).hom.app
              (DerivedCategory.Q.obj ((cochainDoubleFunctor _ n).obj a)) ≫
            (derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).inv ≫
            ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n ⋙
              DerivedCategory.Q).map β)) ≫
        ((ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
          DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
            (cochainDoubleFunctor _ n).map c'))) :=
    (hL.symm.trans (Hk.trans hR)).trans hP.symm
  exact (cancel_epi _).mp hPM

end HodgeAtoms.Stack
