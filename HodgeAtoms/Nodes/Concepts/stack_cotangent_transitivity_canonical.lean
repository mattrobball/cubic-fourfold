module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row_short_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Coalgebra.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u w

/-- The shift structure of the unbounded derived direct image, induced from its
universal property as a right derived functor. -/
@[instance_reducible]
def unboundedTotalDirectImageCommShift {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [(moduleDirectImage φ).Additive] :
    (unboundedTotalDirectImage φ).CommShift ℤ :=
  HodgeAtoms.SchemeEtaleZariski.curveIndexDirectImageCommShift φ

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

attribute [local instance] cechSiteHasDerivedCategory

section

variable {X B S : StackInGroupoids.{u}}
  {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
  (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
  (pG : RelativeDmCotangentPresentation g)
  (pF : RelativeDmCotangentPresentation (g.vcomp h))
  (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := B)
    pF pG (𝟙 X.toSchPseudofunctor) h
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp h)))

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false in
/-- The natural map from `L_{M/S}` to the descended cotangent complex of the composite of
the Čech maps for `g` and `h`, formed from `dmDerivedPullbackIdentityIso` and the descended
cotangent base-change map for the source Čech map induced by `P` over the identity of the
Čech nerve of `S`. -/
@[no_expose] def dmCotangentToCechComposite :
    pF.cotangentObject hX hS ⟶
      (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)).obj
        (ringedToposCotangentComplex.{u + 1}
          ((Ringed (smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm)).comp
            (Ringed (presentationCechMap hX hB pG)))) :=
  let H := P.totalSquares hX hX hS hB
  (dmDerivedPullbackIdentityIso X hX).inv.app (pF.cotangentObject hX hS) ≫
    ringedToposCotangentDescendedMap _ _ (inducedEtaleRingedToposMorphism _ hX hX) _
      (RingedToposMorphism.id _) _ _ H.2.choose_spec.choose_spec.choose
      (H.1.choose_spec.choose.trans
        (HodgeAtoms.Stack.ringedToposIsoSymm (RingedToposMorphism.leftUnitor _)))

set_option backward.isDefEq.respectTransparency false in
/-- For the total small étale ringed topoi of `T`, `U`, and `V`, apply the cotangent
base-change map along the morphism induced by `d`, using the inverse-image composition
comparison for the morphisms induced by `t` and `d`. -/
@[no_expose] def cechCompositeCotangentMap {U V T : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (t : U ⟶ V) (d : T ⟶ U) :
    (ringedToposTotalLeftPullback _ _ (Ringed d)).obj
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} (Ringed t).structureMap)) ⟶
      ringedToposCotangentComplex.{u + 1} ((Ringed t).comp (Ringed d)) :=
  let c := RingedToposMorphism.inverseImageCompositionComparison
    (Ringed t).geometric (Ringed d).geometric
  ringedToposCotangentMap (Ringed t).structureMap ((Ringed t).comp (Ringed d)).structureMap
    (Ringed d) (c.inv.app _) (by
      change _ = c.inv.app _ ≫ c.hom.app _ ≫ _ ≫ _
      simp)

set_option backward.isDefEq.respectTransparency false in
/-- Project the corrected model of `Lg^*L_{B/S}` to the descended pullback of the cotangent
complex of the map of Čech nerves. -/
@[no_expose] def smoothPullbackToCotangentPullback
    (_hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    smoothRelativeCotangentPullbackToDm g h hX hB hS pG pF.base P.baseMap P.baseComm _hlift ⟶
      (cechDerivedPullbackToDm hX hB pG).obj (DerivedCategory.Q.obj
        (cotangentCochainComplexOfSheafMap.{u + 1}
          (Ringed (smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm)).structureMap)) :=
  (cechDerivedPullbackToDm hX hB pG).map (DerivedCategory.Q.map
    (smoothRelativeCotangentOnCech.toCotangent h hB hS pF.base pG.base P.baseMap P.baseComm))

/-- The direct image to `M` of a map out of the derived pullback along the Čech map of `g`. -/
@[no_expose] def descendFromCechPullback {Y : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB pG.base)))) ℤ}
    {Z : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX.isAlgebraicStack pG.source))))}
    (m : (ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hB pG))).obj
      (DerivedCategory.Q.obj Y) ⟶ Z) :
    (cechDerivedPullbackToDm hX hB pG).obj (DerivedCategory.Q.obj Y) ⟶
      (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)).obj Z :=
  (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)).map m

/-- The connecting morphism of the tower row for the Čech maps of `h` and `g`, pushed to `M`,
with the shift moved outside the direct image. -/
@[no_expose] def cechTowerConnecting {U : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (t : representedSmoothCech B hB pG.base ⟶ U) :
    let d := presentationCechMap hX hB pG
    let row := cotangentTowerRow.{u + 1}
      ((ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap)
      (Ringed d).structureMap
    let W := unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)
    W.obj (DerivedCategory.Q.obj row.X₃) ⟶ (W.obj (DerivedCategory.Q.obj row.X₁))⟦(1 : ℤ)⟧ :=
  let d := presentationCechMap hX hB pG
  let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
  let b := (Ringed d).structureMap
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX
  letI : (unboundedTotalDirectImage ε).CommShift ℤ := unboundedTotalDirectImageCommShift ε
  (((unboundedTotalDirectImage ε).mapTriangle.obj
    (DerivedCategory.triangleOfSES (cotangentTowerRow_shortExact a b))).mor₃)

set_option backward.isDefEq.respectTransparency false in
/-- Descend a map into the cotangent complex of the Čech map of `g` to a map into `L_{M/B}`. -/
@[no_expose] def descendToPresentationCotangent {Y : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX.isAlgebraicStack pG.source))))}
    (m : Y ⟶ ringedToposCotangentComplex.{u + 1} (Ringed (presentationCechMap hX hB pG))) :
    (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)).obj Y ⟶
      pG.cotangentObject hX hB :=
  (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX)).map m

set_option backward.isDefEq.respectTransparency false in
/-- The three arrows of the transitivity triangle are the canonical ones, under the
smooth atlas lift hypothesis `hlift` on the target-atlas comparison induced by `P`
(an arbitrary comparison need not model `L_{B/S}`). Work on the total
étale site of the Čech nerve of the source atlas of `g`. The arrow `first` agrees, after the
natural map from `L_{M/S}` to the cotangent complex of the composite of Čech nerves, with the
functorial map out of the pulled-back cotangent complex of the map of Čech nerves. The arrow
`conn` is the connecting morphism of the tower row, read through the comparison of its third
term with `L_{M/B}` and the comparison of the pulled-back complex with its first term. -/
@[blueprint "stack_cotangent_transitivity_canonical", no_expose]
def IsCanonicalCotangentTransitivity
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm)
    (first : smoothRelativeCotangentPullbackToDm g h hX hB hS pG pF.base P.baseMap P.baseComm hlift ⟶
      pF.cotangentObject hX hS)
    (conn : pG.cotangentObject hX hB ⟶
      (smoothRelativeCotangentPullbackToDm g h hX hB hS pG pF.base P.baseMap
        P.baseComm hlift)⟦(1 : ℤ)⟧) : Prop :=
  let t := smoothAtlasCechMap h hB hS pF.base pG.base P.baseMap P.baseComm
  let d := presentationCechMap hX hB pG
  let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
  let b := (Ringed d).structureMap
  let ρ := smoothPullbackToCotangentPullback hX hB hS pG pF P hlift
  (first ≫ dmCotangentToCechComposite hX hB hS pG pF P =
      ρ ≫ descendFromCechPullback hX hB pG (cechCompositeCotangentMap t d)) ∧
    ∃ (r : (cotangentTowerRow.{u + 1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u + 1} b)
      (ζ : (ringedToposTotalLeftPullback _ _ (Ringed d)).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{u + 1} (Ringed t).structureMap)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{u + 1} a b).X₁),
      IsCotangentTowerComparison a b r ∧
      IsCotangentTowerPullbackDerivedMap (Ringed t).structureMap (Ringed d) ζ ∧
      (descendToPresentationCotangent hX hB pG (DerivedCategory.Q.map r) ≫ conn) ≫
          (ρ ≫ descendFromCechPullback hX hB pG ζ)⟦(1 : ℤ)⟧' =
        cechTowerConnecting hX hB pG t

end

end HodgeAtoms.Stack
