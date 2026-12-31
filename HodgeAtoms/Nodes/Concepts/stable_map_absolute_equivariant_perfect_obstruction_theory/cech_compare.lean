module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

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

/-- Canonical comparison equations and distinguishedness after two rotations
give a transitivity witness using the specified presentation map. -/
theorem stackCotangentTransitivity_of_transport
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
      Nonempty (StackCotangentTransitivityForComposite g h hX hB hS pG pF) := by
  intro t d a b ρ r ζ hr hζ α δ hα hδ hdist
  exact stackCotangentTransitivity_mk hX hB hS pG pF P hlift α δ
    (canonicalCotangentTransitivity_of_transport hX hB hS pG pF P hlift r ζ hr hζ α δ hα hδ) hdist

/-- Three comparisons with the descended polynomial tower suffice for stack transitivity.
The first square is tested after projection to the cotangent complex of the composite. -/
theorem stackCotangentTransitivity_of_comparison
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
        Nonempty (StackCotangentTransitivityForComposite g h hX hB hS pG pF) := by
  refine fun r ζ hr hζ => ?_
  let k := descendToPresentationCotangent hX hB pG (DerivedCategory.Q.map r)
  with_reducible
    exact cotangentTowerTransport_exists
      (goal := Nonempty (StackCotangentTransitivityForComposite g h hX hB hS pG pF))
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
      (stackCotangentTransitivity_of_transport hX hB hS pG pF P hlift r ζ hr hζ)

end HodgeAtoms.Stack
