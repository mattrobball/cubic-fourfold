module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.mate_paste.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projected_class.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.intrinsic_counit.api
public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace HodgeAtoms.Stack

universe u

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

variable
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R'))]
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))]
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S'))]

open HomologicalComplex CategoryTheory.Limits
/-- The signed cycles over two given projected arrows correspond under
transport of their sources and their conormal modules. -/
def MarkedSignedCycles
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback S S' g).Additive]
    {N : SheafOfModules.{u+1} (ringCatSheaf S)} {N' : SheafOfModules.{u+1} (ringCatSheaf S')}
    (t : (modulePullback S S' g).obj N ≅ N')
    {Y : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))}
    {Y' : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S'))}
    (b : (ringedToposTotalLeftPullback S S' g).obj Y ⟶ Y')
    (z : Y ⟶ (DerivedCategory.singleFunctor _ (-1)).obj N)
    (z' : Y' ⟶ (DerivedCategory.singleFunctor _ (-1)).obj N') : Prop :=
    let G := modulePullback S S' g
    let V := ringedToposTotalLeftPullback S S' g
      ∀ {P : SheafOfModules.{u+1} (ringCatSheaf S)} {P' : SheafOfModules.{u+1} (ringCatSheaf S')}
        {d : N ⟶ P} {d' : N' ⟶ P'}
        (Ξ : TwoTermDualData R S f d) (Ξ' : TwoTermDualData R' S' f' d')
        (hp : IsZero P) (hp' : IsZero P')
        (D₀ : SheafOfModules.{u+1} (ringCatSheaf S) ⥤ SheafOfModules.{u+1} (ringCatSheaf S'))
        [D₀.Additive] [PreservesFiniteLimits D₀] [PreservesFiniteColimits D₀]
        (i : G ≅ D₀),
      letI : G.Monoidal := modulePullbackMonoidal S S' g
      let E := SheafOfModules.{u+1} (ringCatSheaf S)
      let E' := SheafOfModules.{u+1} (ringCatSheaf S')
      let Z := (cochainDoubleFunctor E (-1)).obj (Arrow.mk d)
      let Z' := (cochainDoubleFunctor E' (-1)).obj (Arrow.mk d')
      let l := Arrow.mk ((internalHom.flip.obj (𝟙_ E)).map d.op)
      let l' := Arrow.mk ((internalHom.flip.obj (𝟙_ E')).map d'.op)
      let Z₀ := (cochainDoubleFunctor E 0).obj l
      let Z₀' := (cochainDoubleFunctor E' 0).obj l'
      let ξ : SheafOfModules.dual N ⟶ Z₀.X 1 := doubleInclusion l
      let ξ' : SheafOfModules.dual N' ⟶ Z₀'.X 1 := doubleInclusion l'
      let hξ : ξ ≫ Z₀.d 1 2 = 0 := doubleInclusion_d l
      let hξ' : ξ' ≫ Z₀'.d 1 2 = 0 := doubleInclusion_d l'
      let c := ringedToposPullbackCochainComparison S S' g
      ∀ (y : Y ⟶ DerivedCategory.Q.obj Z) (y' : Y' ⟶ DerivedCategory.Q.obj Z'),
        y ≫ DerivedCategory.Q.map (markedDoubleProjection d hp).choose.hom =
          z →
        y' ≫ DerivedCategory.Q.map (markedDoubleProjection d' hp').choose.hom =
          z' →
        ∀ (a : V ≅ D₀.mapDerivedCategory),
        a.hom.app (DerivedCategory.Q.obj Z₀) = c.app Z₀ ≫ DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex i.hom (ComplexShape.up ℤ)).app Z₀) ≫
            D₀.mapDerivedCategoryFactors.inv.app Z₀ →
        let m := monoidalInternalDualComparison G N ≫ (pre t.inv).app (𝟙_ E')
        MarkedCycleTransport S S' g D₀ i m Z₀ Z₀' Z Z' Ξ.dualIso.symm Ξ'.dualIso.symm
          ξ ξ' hξ hξ'
          b a y y'

/-- Transport of the projected arrows suffices for all their signed presentations. -/
theorem markedSignedCyclesOfSquare
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback S S' g).Additive]
    {N : SheafOfModules.{u+1} (ringCatSheaf S)} {N' : SheafOfModules.{u+1} (ringCatSheaf S')}
    (t : (modulePullback S S' g).obj N ≅ N')
    {Y : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))}
    {Y' : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S'))}
    (b : (ringedToposTotalLeftPullback S S' g).obj Y ⟶ Y')
    (z : Y ⟶ (DerivedCategory.singleFunctor _ (-1)).obj N)
    (z' : Y' ⟶ (DerivedCategory.singleFunctor _ (-1)).obj N') :
    (ringedToposTotalLeftPullback S S' g).map z ≫
      derivedSingleCochainComparison (modulePullback S S' g) (ringedToposTotalLeftPullback S S' g)
        (ringedToposPullbackCochainComparison S S' g) (-1) N ≫
        (DerivedCategory.singleFunctor _ (-1)).map t.hom = b ≫ z' →
      MarkedSignedCycles f f' g t b z z' := by
  intro hb
  unfold MarkedSignedCycles
  intro G V P P' d d' Ξ Ξ' hp hp' D₀ add lim colim i E E' Z Z' l l' Z₀ Z₀' ξ ξ' hξ hξ' c
    y y' hy hy' a ha m
  rw [← hy, ← hy'] at hb
  with_reducible_and_instances exact markedProjectedClass S S' g Ξ Ξ' hp hp' D₀ i t y y' b hb a ha

/-- A single isomorphism of direct images transports the signed classes
whenever it transports the two intrinsic conormal endpoints. -/
theorem markedMateClass
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    [(modulePullback R R' h).IsEquivalence] [(modulePullback S S' g).IsEquivalence]
    (N : SheafOfModules.{u+1} (ringCatSheaf S)) (N' : SheafOfModules.{u+1} (ringCatSheaf S'))
    (t : (modulePullback S S' g).obj N ≅ N') :
    let n : ℤ := -1
    let M := (moduleDirectImage f).obj N
    let M' := (moduleDirectImage f').obj N'
    let ε := (modulePullbackDirectImageAdjunction R S f).counit.app N
    let ε' := (modulePullbackDirectImageAdjunction R' S' f').counit.app N'
    let u := (modulePullbackDirectImageCounit R S f).app N
    let v := (modulePullbackDirectImageCounit R' S' f').app N'
    let σ := (modulePullbackCompIso h f').symm ≪≫
      (modulePullbackTwoIso.{u+1} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
        modulePullbackCompIso f g
    let θ := ringedToposDerivedPullbackSquareIso f f' h g e
    let F := modulePullback R S f
    let G := modulePullback S S' g
    let H := modulePullback R R' h
    let I := modulePullback R' S' f'
    let L := ringedToposTotalLeftPullback R S f
    let V := ringedToposTotalLeftPullback S S' g
    let U := ringedToposTotalLeftPullback R R' h
    let W := ringedToposTotalLeftPullback R' S' f'
    let sF := derivedSingleCochainComparison F L (ringedToposPullbackCochainComparison R S f) n
    let sG := derivedSingleCochainComparison G V (ringedToposPullbackCochainComparison S S' g) n
    let sH := derivedSingleCochainComparison H U (ringedToposPullbackCochainComparison R R' h) n
    let sI := derivedSingleCochainComparison I W (ringedToposPullbackCochainComparison R' S' f') n
    let A := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf R)) n
    let B := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf S)) n
    let A' := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf R')) n
    let B' := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf S')) n
    ∃ r : H.obj M ≅ M',
      σ.inv.app M ≫ I.map r.hom ≫ ε' = G.map ε ≫ t.hom ∧
    ∀ {X : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))}
      {X' : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R'))}
      (x : X ⟶ A.obj M) (x' : X' ⟶ A'.obj M') (p : U.obj X ⟶ X'),
      U.map x ≫ sH M ≫ A'.map r.hom = p ≫ x' →
      MarkedSignedCycles f f' g t (θ.inv.app X ≫ W.map p)
        (L.map x ≫ sF M ≫ B.map u) (W.map x' ≫ sI M' ≫ B'.map v) := by
  intro n M M' ε ε' u v σ θ F G H I L V U W sF sG sH sI A B A' B'
  refine (markedMatePasting f f' h g e n N N' t).elim fun r hr => ⟨r, hr.1, ?_⟩
  intro X X' x x' p hx
  have hclass := markedSignedCyclesOfSquare f f' g t (θ.inv.app X ≫ W.map p)
    (L.map x ≫ sF M ≫ B.map u) (W.map x' ≫ sI M' ≫ B'.map v)
  with_reducible_and_instances exact hclass (hr.2 x x' p hx)

end HodgeAtoms.Stack
