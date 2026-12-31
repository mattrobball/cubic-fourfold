module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tower_third
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.variables.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tower_middle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_compare
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.kappa.api
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import all HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {X B S : StackInGroupoids.{u}}
  {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
  (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
  (pG : RelativeDmCotangentPresentation g)
  (pF : RelativeDmCotangentPresentation (g.vcomp h))
  (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := B)
    pF pG (𝟙 X.toSchPseudofunctor) h
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp h)))



/-- Isomorphisms of complexes on the total site descend to isomorphisms to
the presentation cotangent object. -/
theorem descendToPresentationCotangent_isIso
    {Y : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX.isAlgebraicStack pG.source))))}
    (r : Y ⟶ ringedToposCotangentComplex.{u+1} (Ringed (presentationCechMap hX hB pG)))
    (hr : IsIso r) : IsIso (descendToPresentationCotangent hX hB pG r) := by
  unfold descendToPresentationCotangent
  exact Functor.map_isIso _ _

/-- Descending a factorization of the total square gives the prescribed
change of base on the two presentations. -/
theorem stackCotangentTower_right :
    let t := smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm
    let d := presentationCechMap hX hB pG
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X)
      (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (𝟙 X.toSchPseudofunctor)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (𝟙 X.toSchPseudofunctor)).symm)
      pF.source pG.source P.sourceMap P.sourceComm
    let W := unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)
    let H := P.totalSquares hX hX hS hB
    ∀ {Y : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf
        (SimplicialSpaceEtaleSite.structureSheaf
          (representedSmoothCech X hX.isAlgebraicStack pG.source))))}
      (v : ringedToposCotangentComplex.{u+1} ((Ringed t).comp (Ringed d)) ⟶ Y)
      (r : Y ⟶ ringedToposCotangentComplex.{u+1} (Ringed d)),
      ringedToposCotangentBaseChange.{u+1} (Ringed (presentationCechMap hX hS pF))
        ((Ringed t).comp (Ringed d)) (RingedToposMorphism.id _) (Ringed p)
        (H.1.choose_spec.choose.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) ≫
          v ≫ r =
        ringedToposCotangentBaseChange.{u+1} (Ringed (presentationCechMap hX hS pF))
          (Ringed d) (Ringed t) (Ringed p) H.1.choose_spec.choose →
      dmCotangentToCechComposite hX hB hS pG pF P ≫ W.map v ≫
        descendToPresentationCotangent hX hB pG r =
        relativeDmCotangentChangeBaseMap h _ P hX hB hS := by
  intro t d p W H Y v r hv
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pF.source hX
  let ε' := relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX
  have hb := cotangentTowerDescended_comp.{u+1} ε ε'
    (inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX)
    (Ringed p) (Ringed t) (Ringed (presentationCechMap hX hS pF)) (Ringed d)
    H.2.choose_spec.choose_spec.choose H.1.choose_spec.choose (v ≫ r) hv
  unfold dmCotangentToCechComposite relativeDmCotangentChangeBaseMap
    descendToPresentationCotangent RelativeDmCotangentPresentationMap.cotangentMap
  dsimp only
  rw [Category.assoc, ← W.map_comp]
  congr 1

/-- A factorization on the total site descends to the corresponding square
with the pullback of the smooth cotangent complex. -/
theorem descendFromCechPullback_comp
    {A : CochainComplex (SheafOfModules.{u+1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB pG.base)))) ℤ}
    {D E F : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX.isAlgebraicStack pG.source))))}
    (ζ : (ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hB pG))).obj
      (DerivedCategory.Q.obj A) ⟶ D) (f : D ⟶ E) (l : E ⟶ F)
    (a : (ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hB pG))).obj
      (DerivedCategory.Q.obj A) ⟶ F)
    (ha : ζ ≫ f ≫ l = a) :
    let W := unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)
    descendFromCechPullback hX hB pG ζ ≫ W.map f ≫ W.map l =
      descendFromCechPullback hX hB pG a := by
  intro W
  unfold descendFromCechPullback
  rw [← W.map_comp, ← W.map_comp, ha]

set_option backward.isDefEq.respectTransparency true in
/-- An invertible middle comparison on the total site suffices when its
right square holds after direct image and its left square holds before it. -/
theorem stackCotangentTransitivity_of_directImage
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    let t := smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm
    let d := presentationCechMap hX hB pG
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    ∀ (r : (cotangentTowerRow.{u+1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u+1} b)
      (ζ : (ringedToposTotalLeftPullback _ _ (Ringed d)).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{u+1} (Ringed t).structureMap)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{u+1} a b).X₁),
      IsCotangentTowerComparison.{u+1} a b r →
      IsCotangentTowerPullbackDerivedMap.{u+1} (Ringed t).structureMap (Ringed d) ζ →
      IsIso ζ →
      let row := cotangentTowerRow.{u+1} a b
      let W := unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)
      ∀ (l : DerivedCategory.Q.obj row.X₂ ≅ ringedToposCotangentComplex.{u+1}
        ((Ringed t).comp (Ringed d))),
        ζ ≫ DerivedCategory.Q.map row.f ≫ l.hom = cechCompositeCotangentMap t d →
        dmCotangentToCechComposite hX hB hS pG pF P ≫ W.map (l.inv ≫ DerivedCategory.Q.map row.g) ≫
          descendToPresentationCotangent hX hB pG (DerivedCategory.Q.map r) =
            relativeDmCotangentChangeBaseMap h _ P hX hB hS →
        Nonempty (StackCotangentTransitivityForComposite g h hX hB hS pG pF) := by
  intro t d a b r ζ hr hζ hz row W l ha he
  let m := dmCotangentToCechComposite hX hB hS pG pF P
  have hm : IsIso m := dmCotangentToCechComposite_isIso hX hB hS pG pF P hlift
  have hρ := smoothPullbackToCotangentPullback_isIso hX hB hS pG pF P hlift
  have hi : IsIso (descendFromCechPullback hX hB pG ζ) := by
    unfold descendFromCechPullback
    exact Functor.map_isIso _ _
  have hk := descendToPresentationCotangent_isIso hX hB pG (DerivedCategory.Q.map r)
    (cotangentTowerComparison_isIso t d r hr)
  let k := descendToPresentationCotangent hX hB pG (DerivedCategory.Q.map r)
  have hleft := descendFromCechPullback_comp hX hB pG ζ (DerivedCategory.Q.map row.f) l.hom
    (cechCompositeCotangentMap t d) ha
  have finish := stackCotangentTransitivity_of_comparison hX hB hS pG pF P hlift r ζ hr hζ
  with_reducible
    refine cotangentTowerComparison_push
      (goal := Nonempty (StackCotangentTransitivityForComposite g h hX hB hS pG pF))
      W (smoothPullbackToCotangentPullback hX hB hS pG pF P hlift) m
      (relativeDmCotangentChangeBaseMap h _ P hX hB hS)
      (descendFromCechPullback hX hB pG ζ)
      (DerivedCategory.Q.map row.f) (DerivedCategory.Q.map row.g) k l
      (descendFromCechPullback hX hB pG (cechCompositeCotangentMap t d))
      hρ hm hi hk hleft he
      ?_
  with_reducible exact finish

set_option backward.isDefEq.respectTransparency true in
/-- Apply the polynomial comparisons and the smooth atlas comparison to a lifted presentation. -/
theorem stackCotangentTransitivity_of_lift
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    Nonempty (StackCotangentTransitivityForComposite g h hX hB hS pG pF) := by
  let t := smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm
  let d := presentationCechMap hX hB pG
  let H := P.totalSquares hX hX hS hB
  let r₀ := exists_cotangentTowerComparison.{u+1}
    ((ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap) (Ringed d).structureMap
  let ζ₀ := exists_cotangentTowerPullbackDerivedIso.{u+1} (Ringed t).structureMap (Ringed d)
  let r := r₀.choose
  let ζ := ζ₀.choose
  have hr := r₀.choose_spec
  have hζ := ζ₀.choose_spec.1
  let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X)
    (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (𝟙 X.toSchPseudofunctor)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (𝟙 X.toSchPseudofunctor)).symm)
    pF.source pG.source P.sourceMap P.sourceComm
  have mid := cotangentTowerMiddleComparison t d (presentationCechMap hX hS pF) p
    H.1.choose_spec.choose r ζ hr hζ
  let l := mid.choose
  have ha := mid.choose_spec.1
  have hb := mid.choose_spec.2
  let W := unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)
  let row := cotangentTowerRow.{u+1}
    ((ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap) (Ringed d).structureMap
  have he := stackCotangentTower_right hX hB hS pG pF P
    (l.inv ≫ DerivedCategory.Q.map row.g) (DerivedCategory.Q.map r)
    ((congrArg (_ ≫ ·) (Category.assoc l.inv (DerivedCategory.Q.map row.g)
      (DerivedCategory.Q.map r))).trans hb)
  with_reducible
    exact stackCotangentTransitivity_of_directImage hX hB hS pG pF P hlift r ζ hr hζ ζ₀.choose_spec.2 l ha he

end HodgeAtoms.Stack
