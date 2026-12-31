module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public noncomputable section

open CategoryTheory
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]

/-- Compute the first tower comparison from the adjoint simplicial map. -/
theorem cotangentTowerPullbackDerivedMap_eq (t : A ⟶ B) (g : RingedToposMorphism B R)
    (κ : CotangentTowerPullbackMap t g) :
    cotangentTowerPullbackDerivedMap t g κ =
    let F := modulePullback B R g
    let adj : F ⊣ moduleDirectImage g := modulePullbackDirectImageAdjunction B R g
    let H := modulePullback_preserves_kflat_and_quasi_iso B R g
    let _ : F.Additive := H.choose
    let s := cotangentSimplicialModuleOfSheafMap t
    let l : s ⋙ F ⟶ towerFirstSimplicial t g :=
      (adj.whiskerRight _).homEquiv s (towerFirstSimplicial t g) |>.symm κ
    let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
    let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
    let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
    let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor _).map m
    (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison B R g).app
        (cotangentCochainComplexOfSheafMap.{w} t) ≫ DerivedCategory.Q.map n
    := by
  unfold cotangentTowerPullbackDerivedMap
  rfl

end HodgeAtoms.Stack
