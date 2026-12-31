module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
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

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.lift.api

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms
open HodgeAtoms.Stack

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



/-- Canonical comparison equations and distinguishedness after two rotations
give a transitivity witness using the specified presentation map. -/
theorem bigJFixed_prescribed_transport
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    let t := smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm
    let d := presentationCechMap hX hB pG
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    let ρ := smoothPullbackToCotangentPullback hX hB hS pG pF P hlift
    ∀ (r : (cotangentTowerRow.{u+1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u+1} b)
      (ζ : (ringedToposTotalLeftPullback _ _ (Ringed d)).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{u+1} (Ringed t).structureMap)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{u+1} a b).X₁),
      IsCotangentTowerComparison.{u+1} a b r →
      IsCotangentTowerPullbackDerivedMap.{u+1} (Ringed t).structureMap (Ringed d) ζ →
      ∀ (α : smoothRelativeCotangentPullbackToDm g h hX hB hS pG pF.base P.baseMap P.baseComm hlift ⟶
          pF.cotangentObject hX hS)
        (δ : pG.cotangentObject hX hB ⟶
          (smoothRelativeCotangentPullbackToDm g h hX hB hS pG pF.base P.baseMap P.baseComm hlift)⟦(1 : ℤ)⟧),
      α ≫ dmCotangentToCechComposite hX hB hS pG pF P =
        ρ ≫ descendFromCechPullback hX hB pG (cechCompositeCotangentMap t d) →
      (descendToPresentationCotangent hX hB pG (DerivedCategory.Q.map r) ≫ δ) ≫
          (ρ ≫ descendFromCechPullback hX hB pG ζ)⟦(1 : ℤ)⟧' =
        cechTowerConnecting hX hB pG t →
      Triangle.mk δ (-(α⟦(1 : ℤ)⟧'))
        (-((relativeDmCotangentChangeBaseMap h _ P hX hB hS)⟦(1 : ℤ)⟧')) ∈ distTriang _ →
      ∃ T : StackCotangentTransitivityForComposite g h hX hB hS pG pF, T.chartComparison = P := by
  intro t d a b ρ r ζ hr hζ α δ hα hδ hdist
  refine ⟨⟨P, hlift, _, rfl, α, δ, _, rfl, _, rfl, ?_, hdist⟩, rfl⟩
  rw [eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  exact canonicalCotangentTransitivity_of_transport hX hB hS pG pF P hlift r ζ hr hζ α δ hα hδ

/-- Three comparisons with the descended polynomial tower suffice for stack transitivity.
The first square is tested after projection to the cotangent complex of the composite. -/
theorem bigJFixed_prescribed_comparison
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    let t := smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm
    let d := presentationCechMap hX hB pG
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    let ρ := smoothPullbackToCotangentPullback hX hB hS pG pF P hlift
    ∀ (r : (cotangentTowerRow.{u+1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u+1} b)
      (ζ : (ringedToposTotalLeftPullback _ _ (Ringed d)).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{u+1} (Ringed t).structureMap)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{u+1} a b).X₁),
      IsCotangentTowerComparison.{u+1} a b r →
      IsCotangentTowerPullbackDerivedMap.{u+1} (Ringed t).structureMap (Ringed d) ζ →
      let row := cotangentTowerRow.{u+1} a b
      let W := unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)
      let i := ρ ≫ descendFromCechPullback hX hB pG ζ
      let k := descendToPresentationCotangent hX hB pG (DerivedCategory.Q.map r)
      ∀ (j : pF.cotangentObject hX hS ⟶ W.obj (DerivedCategory.Q.obj row.X₂))
        (v : W.obj (DerivedCategory.Q.obj row.X₂) ⟶ W.obj
          (ringedToposCotangentComplex.{u+1} ((Ringed t).comp (Ringed d)))),
        IsIso i → IsIso j → IsIso k →
        j ≫ v = dmCotangentToCechComposite hX hB hS pG pF P →
        i ≫ W.map (DerivedCategory.Q.map row.f) ≫ v =
          ρ ≫ descendFromCechPullback hX hB pG (cechCompositeCotangentMap t d) →
        j ≫ W.map (DerivedCategory.Q.map row.g) ≫ k =
          relativeDmCotangentChangeBaseMap h _ P hX hB hS →
        ∃ T : StackCotangentTransitivityForComposite g h hX hB hS pG pF, T.chartComparison = P := by
  refine fun r ζ hr hζ => ?_
  let k := descendToPresentationCotangent hX hB pG (DerivedCategory.Q.map r)
  with_reducible
    exact cotangentTowerTransport_exists
      (goal := ∃ T : StackCotangentTransitivityForComposite g h hX hB hS pG pF, T.chartComparison = P)
      (cechTowerDistinguished hX hB pG
        (smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm))
      (smoothPullbackToCotangentPullback hX hB hS pG pF P hlift ≫
        descendFromCechPullback hX hB pG ζ)
      k
      (relativeDmCotangentChangeBaseMap h _ P hX hB hS)
      (dmCotangentToCechComposite hX hB hS pG pF P)
      (smoothPullbackToCotangentPullback hX hB hS pG pF P hlift ≫
        descendFromCechPullback hX hB pG (cechCompositeCotangentMap
          (smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm)
          (presentationCechMap hX hB pG)))
      (bigJFixed_prescribed_transport hX hB hS pG pF P hlift r ζ hr hζ)

set_option backward.isDefEq.respectTransparency true in
/-- An invertible middle comparison on the total site suffices when its
right square holds after direct image and its left square holds before it. -/
theorem bigJFixed_prescribed_image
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
        ∃ T : StackCotangentTransitivityForComposite g h hX hB hS pG pF, T.chartComparison = P := by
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
  have finish := bigJFixed_prescribed_comparison hX hB hS pG pF P hlift r ζ hr hζ
  with_reducible
    refine cotangentTowerComparison_push
      (goal := ∃ T : StackCotangentTransitivityForComposite g h hX hB hS pG pF, T.chartComparison = P)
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
theorem bigJFixed_prescribed_transitivity
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    ∃ T : StackCotangentTransitivityForComposite g h hX hB hS pG pF, T.chartComparison = P := by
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
    exact bigJFixed_prescribed_image hX hB hS pG pF P hlift r ζ hr hζ ζ₀.choose_spec.2 l ha he

end HodgeAtoms
