module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.ring_single.api
public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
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

open HomologicalComplex
/-- The projected cotangent square and the ordinary counit square give
the square of the projected arrows after derived pullback. -/
theorem markedSinglePasting
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (n : ℤ) (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let σ := (modulePullbackCompIso h f').symm ≪≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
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
    let A := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n
    let B := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) n
    let A' := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R')) n
    let B' := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S')) n
    ∀ {M' : SheafOfModules.{w} (ringCatSheaf R')} {N : SheafOfModules.{w} (ringCatSheaf S)}
      {N' : SheafOfModules.{w} (ringCatSheaf S')}
      {X : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
      {X' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))}
      (x : X ⟶ A.obj M) (x' : X' ⟶ A'.obj M') (p : U.obj X ⟶ X')
      (r : H.obj M ⟶ M') (t : G.obj N ⟶ N') (u : F.obj M ⟶ N) (v : I.obj M' ⟶ N'),
      U.map x ≫ sH M ≫ A'.map r = p ≫ x' →
      σ.hom.app M ≫ G.map u ≫ t = I.map r ≫ v →
      V.map (L.map x ≫ sF M ≫ B.map u) ≫ sG N ≫ B'.map t =
        (θ.inv.app X ≫ W.map p) ≫ W.map x' ≫ sI M' ≫ B'.map v := by
  intro σ θ F G H I L V U W sF sG sH sI A B A' B' M' N N' X X' x x' p r t u v hx hm
  have hu : V.map (B.map u) ≫ sG N = sG (F.obj M) ≫ B'.map (G.map u) :=
    derivedSingleCochainComparison_naturality_public G V (ringedToposPullbackCochainComparison S S' g) n u
  have hr : W.map (A'.map r) ≫ sI M' = sI (H.obj M) ≫ B'.map (I.map r) :=
    derivedSingleCochainComparison_naturality_public I W (ringedToposPullbackCochainComparison R' S' f') n r
  have hs : θ.hom.app (A.obj M) ≫ V.map (sF M) ≫ sG (F.obj M) =
      W.map (sH M) ≫ sI (H.obj M) ≫ B'.map (σ.hom.app M) :=
    markedSingleSquare f f' h g e n M
  have hn : θ.hom.app X ≫ V.map (L.map x) = W.map (U.map x) ≫ θ.hom.app (A.obj M) :=
    (θ.hom.naturality x).symm
  apply (cancel_epi (θ.hom.app X)).mp
  rw [Category.assoc (θ.inv.app X), θ.hom_inv_id_app_assoc, V.map_comp, V.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hn, reassoc_of% hu, reassoc_of% hs,
    ← B'.map_comp (G.map u), ← B'.map_comp (σ.hom.app M), hm, B'.map_comp,
    ← reassoc_of% hr, ← W.map_comp_assoc (sH M), ← W.map_comp_assoc (U.map x), hx, W.map_comp,
    Category.assoc]

end HodgeAtoms.Stack
