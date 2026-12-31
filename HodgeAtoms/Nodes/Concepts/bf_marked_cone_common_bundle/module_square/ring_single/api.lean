module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.single_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.realization_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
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
/-- The square of derived pullbacks is the ordinary module square on a
single term after applying the four comparisons to underived pullback. -/
theorem markedSingleSquare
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
    θ.hom.app ((DerivedCategory.singleFunctor _ n).obj M) ≫
      V.map (derivedSingleCochainComparison F L (ringedToposPullbackCochainComparison R S f) n M) ≫
        derivedSingleCochainComparison G V (ringedToposPullbackCochainComparison S S' g) n (F.obj M) =
    W.map (derivedSingleCochainComparison H U (ringedToposPullbackCochainComparison R R' h) n M) ≫
      derivedSingleCochainComparison I W (ringedToposPullbackCochainComparison R' S' f') n (H.obj M) ≫
        (DerivedCategory.singleFunctor _ n).map (σ.hom.app M) := by
  intro σ θ F G H I L V U W
  let c := ComplexShape.up ℤ
  let X := (single _ c n).obj M
  let r := (singleMapHomologicalComplex F c n).app M
  let s := (singleMapHomologicalComplex G c n).hom.app (F.obj M)
  let u := (singleMapHomologicalComplex H c n).hom.app M
  let t := (singleMapHomologicalComplex I c n).hom.app (H.obj M)
  let α := ringedToposPullbackCochainComparison R R' h
  let β := ringedToposPullbackCochainComparison R' S' f'
  let γ := ringedToposPullbackCochainComparison R S f
  let δ := ringedToposPullbackCochainComparison S S' g
  have hc := ringedToposDerivedPullbackSquareIso_cochain_iso f f' h g e X _ r
  have hu : W.map (DerivedCategory.Q.map u) ≫ β.app _ =
      β.app ((H.mapHomologicalComplex c).obj X) ≫
        DerivedCategory.Q.map ((I.mapHomologicalComplex c).map u) := β.naturality u
  have hs := markedCochainSingleSquare σ.hom n M
  rw [derivedSingleCochainComparison_eq_public, derivedSingleCochainComparison_eq_public,
    derivedSingleCochainComparison_eq_public, derivedSingleCochainComparison_eq_public]
  change θ.hom.app (DerivedCategory.Q.obj X) ≫
    V.map (γ.app X ≫ DerivedCategory.Q.map r.hom) ≫ δ.app _ ≫ DerivedCategory.Q.map s =
    W.map (α.app X ≫ DerivedCategory.Q.map u) ≫
      (β.app _ ≫ DerivedCategory.Q.map t) ≫ DerivedCategory.Q.map ((single _ c n).map (σ.hom.app M))
  rw [← Category.assoc, ← Category.assoc, ← hc, W.map_comp]
  simp only [Category.assoc]
  erw [reassoc_of% hu, ← DerivedCategory.Q.map_comp, Category.assoc ((mapCochainSquare σ.hom).app X), hs]
  simp only [DerivedCategory.Q.map_comp]
  rfl

end HodgeAtoms.Stack
