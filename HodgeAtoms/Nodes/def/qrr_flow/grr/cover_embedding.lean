module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover

import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_base
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_curve
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

set_option quotPrecheck false in
local notation "h(" U ")" => schemeOverStack U

open Stacks.AlgebraicGeometry (projectiveSpaceOver)
open HilbertGraph

/-- A stable family on a nonempty base has constant nonnegative hyperplane degree in the range of the polarization theorem. -/
theorem qrrDegreeRange {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (P : Over B₀) [Nonempty P.left] :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op P⟩,
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let π := η.obj.of.obj.curve.toBase
    let f := η.obj.of.obj.map ≫ pullback.fst Y.structureMap P.hom
    ∃ r : ℕ, 3 ≤ 3*r+n ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ P.left),
      fiberEulerDegree π f H K s = (r : ℤ) := by
  intro η H π f
  let := ComplexPoint.secondCountableTopology Y.over
  let X := TopCat.of (ComplexPoint Y.over)
  let d : ℤ := ((X.singularKronecker ℤ 2
    ((cochainModelComparison ℤ X 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
    (HodgeAtoms.IntegralKronecker.homologyComparison X 2 β))
  have hη : (markedStableMapDegreeObjectProperty Y.structureMap n β).prop ⟨op P⟩ η.obj :=
    markedStableMapDegreeObjectProperty_prop_iff.mpr
      ⟨degreeStableMapProperty_degree η.property, degreeStableMapProperty_stable η.property⟩
  have h : ¬ (d < 0 ∨ d = 0 ∧ n ≤ 2) := by
    intro bad
    exact ((homologicalDegreeComponent_emptyCase.{0} Y n β
      (homologicalDegreeComponent_isGroupoid.{0} Y n β)
      (homologicalDegreeComponent_isStack.{0} Y n β) N j bad).1 P inferInstance).false ⟨η.obj,hη⟩
  have num : ∀ z : ℤ, ¬ (z < 0 ∨ z = 0 ∧ n ≤ 2) → 3 ≤ 3*z.toNat+n ∧ (z.toNat : ℤ) = z := by
    intro z hz
    omega
  refine ⟨d.toNat, (num d h).1, ?_⟩
  rw [(num d h).2]
  exact homologicalDegreeComponent_numerical.{0} Y n β N j P ⟨η.obj,hη⟩

/-- Global generators of the pushforward of the stable-map polarization yield the required relative projective embedding of the domain curve. -/
theorem qrrCoverEmbedding {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left] (P : Over B₀) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op P⟩,
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let π := η.obj.of.obj.curve.toBase
    let f := η.obj.of.obj.map ≫ pullback.fst Y.structureMap P.hom
    let L := stableMapPolarization η.obj.of.obj.curve f H
    let E := (Scheme.Modules.pushforward π).obj L.obj
    ∀ {I : Type} [Finite I] (φ : SheafOfModules.free I ⟶ E) [Epi φ],
      ∃ (m : ℕ) (e : η.obj.of.obj.curve.total ⟶ projectiveSpaceOver (m+1) P.left),
        IsClosedImmersion e ∧ e ≫ (projectiveSpaceOver (m+1) P.left ↘ P.left) = π := by
  intro η H π f L E I _ φ _
  rcases isEmpty_or_nonempty P.left with h|h
  · have : IsEmpty η.obj.of.obj.curve.total := Function.isEmpty π
    exact ⟨0, (isInitialOfIsEmpty (X := η.obj.of.obj.curve.total)).to _, by infer_instance,
      (isInitialOfIsEmpty (X := η.obj.of.obj.curve.total)).hom_ext _ _⟩
  obtain ⟨r,hr,hd⟩ := qrrDegreeRange N j P η
  obtain ⟨hev,hL,hj,hclosed⟩ := stableMapPolarization_evaluationEmbedding Y P N j n r hr
    ⟨η.obj,stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable η.property)⟩ hd
  refine @qrrGraphProjective _ _ _ P.hom E _ I _ φ _ Y.structureMap
    ((isProjective_iff_isProjectiveMorphism _).mp Y.projective) π _ hclosed ?_
  rw [← Category.assoc, pullback.lift_fst]
  exact hj

end HodgeAtoms
