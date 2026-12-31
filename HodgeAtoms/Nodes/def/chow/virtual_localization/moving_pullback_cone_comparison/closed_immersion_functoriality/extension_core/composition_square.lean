module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.extendedSquare
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.composition_pasted
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_source
public section

namespace HodgeAtoms.Stack
open CotangentLocal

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

  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f.geometric).obj R)))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f'.geometric).obj R')))]
open CategoryTheory.Sheaf.RingedToposMorphism
attribute [local irreducible] ringedInverseImage
attribute [local implicit_reducible] ringedToposMorphismOfRingMap RingedToposMorphism.id
theorem coneSpecialization_compositionSquare
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf J' CommRingCat.{w}}
    (φ : A ⟶ R) (φ' : A' ⟶ R') (c : (ringedInverseImage h.geometric).obj A ⟶ A')
    (hc : (ringedInverseImage h.geometric).map φ ≫ h.structureMap = c ≫ φ') :
    let B := (ringedInverseImage f.geometric).obj R
    let B' := (ringedInverseImage f'.geometric).obj R'
    let i := ringedToposMorphismOfRingMap f.structureMap
    let i' := ringedToposMorphismOfRingMap f'.structureMap
    let b := (RingedToposMorphism.squareBaseRingMap f f' h g e).1
    let v : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B S' := ⟨g.geometric, b ≫ f'.structureMap⟩
    let α := (ringedInverseImage f.geometric).map φ
    let α' := (ringedInverseImage f'.geometric).map φ'
    let d := (inverseImageCompositionComparison f.geometric g.geometric).inv.app A ≫
      (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison h.geometric f'.geometric).hom.app A ≫
      (ringedInverseImage f'.geometric).map c
    ∀ (hd : (ringedInverseImage v.geometric).map α ≫ v.structureMap = d ≫ α')
      (σ : RingedToposMorphism.Iso p (i.comp g)) (ρ : RingedToposMorphism.Iso p (v.comp i')),
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm →
    ρ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm →
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ i).choose
    let := (modulePullback_preserves_kflat_and_quasi_iso _ _ i').choose
    let X := cotangentCochainComplexOfSheafMap.{w} α
    let X' := cotangentCochainComplexOfSheafMap.{w} α'
    letI := isIso_pullbackCochainComparison_cotangent α i
    (ringedToposTotalLeftPullback S S' g).map (coneSpecialization_compositionIso f φ).choose.hom ≫
      (ringedToposTotalLeftPullback S S' g).map
        (inv ((ringedToposPullbackCochainComparison B S i).app X)) ≫
      (ringedToposDerivedPullbackSquareIso i i' v g ((ringedToposIsoSymm σ).trans ρ)).inv.app (DerivedCategory.Q.obj X) ≫
      (ringedToposTotalLeftPullback B' S' i').map (ringedToposCotangentMap α α' v d hd) ≫
      (ringedToposPullbackCochainComparison B' S' i').app X' =
      (ringedToposDerivedPullbackSquareIso f f' h g e).inv.app
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≫
      (ringedToposTotalLeftPullback R' S' f').map (ringedToposCotangentMap φ φ' h c hc) ≫
      (coneSpecialization_compositionIso f' φ').choose.hom := by
  intro B B' i i' b v p α α' d hd σ ρ hσ hρ
  have hz := coneSpecialization_transferSource α f.structureMap α' f'.structureMap g d b hd σ ρ
  have he := extendedCotangent_square f f' h g e φ φ' c hc hd σ ρ hσ hρ
  have h₁ := coneSpecialization_compositionPasted f φ
  have h₂ := coneSpecialization_compositionPasted f' φ'
  refine Eq.trans (congrArg (fun w => (ringedToposTotalLeftPullback S S' g).map (coneSpecialization_compositionIso f φ).choose.hom ≫ w) hz.symm) ?_
  rw [h₁, h₂]
  exact he
end HodgeAtoms.Stack
