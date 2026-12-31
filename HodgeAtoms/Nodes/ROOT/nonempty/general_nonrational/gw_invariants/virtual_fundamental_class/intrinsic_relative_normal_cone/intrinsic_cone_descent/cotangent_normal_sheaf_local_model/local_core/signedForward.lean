module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.twoterm_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.counitChain
public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w
/-- The forward mate equation for an arbitrary morphism out of the restricted module. -/
theorem counit_arrow_forward {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* B'] {v : A ⥤ B} {v_ : B ⥤ A} {v' : A' ⥤ B'} {v'_ : B' ⥤ A'} {sE : A ⥤ A'}
    {gF sF : B ⥤ B'} (bF : gF ≅ sF) (ε : v_ ⋙ v ⟶ 𝟭 B) (ε' : v'_ ⋙ v' ⟶ 𝟭 B')
    (τ : sE ⋙ v' ⟶ v ⋙ gF) (H : sF ⋙ v'_ ≅ v_ ⋙ sE) {M : B} {q : B'} (β : sF.obj M ⟶ q)
    (hH : v'.map (H.inv.app M) ≫ ε'.app (sF.obj M) =
      τ.app (v_.obj M) ≫ bF.hom.app (v.obj (v_.obj M)) ≫ sF.map (ε.app M))
    {c : v.obj (v_.obj M) ⟶ M} (hc : c = ε.app M)
    {k : v'.obj (v'_.obj q) ⟶ q} (hk : k = ε'.app q) :
    τ.app (v_.obj M) ≫ gF.map c ≫ bF.hom.app M ≫ β =
      v'.map (H.inv.app M ≫ v'_.map β) ≫ k := by
  subst c k
  rw [v'.map_comp, Category.assoc, bF.hom.naturality_assoc]
  have eq := ε'.naturality β
  simp only [Functor.comp_map, Functor.id_map] at eq
  rw [eq, ← Category.assoc (v'.map _), hH]
  simp only [Category.assoc]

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

/-- The comparison on the direct image induced by a flat arrow and the
base change mate commutes with the derived two-term counit maps. -/
theorem ringedSquare_signed_forward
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
    (ringedToposTotalLeftPullback R' S' f').map y ≫
      (ringedToposPullbackCochainComparison R' S' f').app Y ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b ≫
        (cochainDoubleFunctor _ n).map βF) =
    (ringedToposDerivedPullbackSquareIso f f' h g e).hom.app (DerivedCategory.Q.obj X) ≫
      (ringedToposTotalLeftPullback S S' g).map
        ((totalLeftPullback_exactIso R S f sE bE).hom.app (DerivedCategory.Q.obj X) ≫
          (derivedTwoTermRestrictionIso sE n (a := a) (Iso.refl _)).inv ≫ D.map β) ≫ y' := by

  intro a a' b n D X Y X' y y'
  let c : (modulePullback R R' h).mapArrow.obj a ⟶ b :=
    Arrow.homMk ((modulePullbackDirectImageCounit R R' h).app M)
      ((modulePullbackDirectImageCounit R R' h).app N)
      ((modulePullbackDirectImageCounit R R' h).naturality d).symm
  let c' : (modulePullback S S' g).mapArrow.obj a' ⟶ Arrow.mk d' :=
    Arrow.homMk ((modulePullbackDirectImageCounit S S' g).app M')
      ((modulePullbackDirectImageCounit S S' g).app N')
      ((modulePullbackDirectImageCounit S S' g).naturality d').symm
  dsimp only [y, y']
  rw [m.counitChain_eq R R' h d c rfl rfl, m'.counitChain_eq S S' g d' c' rfl rfl]
  refine ringedSquare_twoTerm_forward f f' h g e sE bE n β c c' βF ?_ ?_
  · rw [hl, hl']
    exact counit_arrow_forward bF (modulePullbackDirectImageCounit R R' h)
      (modulePullbackDirectImageCounit S S' g)
      (Functor.whiskerRight bE.inv (modulePullback S S' g) ≫ (modulePullbackCompIso f g).inv ≫
        (modulePullbackTwoIso e).hom ≫ (modulePullbackCompIso h f').hom) H
      s.left ((hH M).trans (Category.assoc _ _ _).symm) rfl rfl
  · rw [hr, hr']
    exact counit_arrow_forward bF (modulePullbackDirectImageCounit R R' h)
      (modulePullbackDirectImageCounit S S' g)
      (Functor.whiskerRight bE.inv (modulePullback S S' g) ≫ (modulePullbackCompIso f g).inv ≫
        (modulePullbackTwoIso e).hom ≫ (modulePullbackCompIso h f').hom) H
      s.right ((hH N).trans (Category.assoc _ _ _).symm) rfl rfl

end HodgeAtoms.Stack
