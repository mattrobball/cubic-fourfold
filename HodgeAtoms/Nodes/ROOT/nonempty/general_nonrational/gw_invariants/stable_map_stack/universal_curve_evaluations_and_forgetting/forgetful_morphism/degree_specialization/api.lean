module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

section

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
  {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
  {ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj T}

/-- A degree-β stable family belongs to the fixed-degree locus. -/
theorem degreeStableMapProperty_intro
    (hDegree : (markedMapDegreeObjectProperty Y.structureMap n β).prop T ξ)
    (hStable : (stableMapObjectProperty Y.structureMap n).prop T ξ) :
    (degreeStableMapProperty Y n β).prop T ξ :=
  markedStableMapDegreeObjectProperty_prop_iff.mpr ⟨hDegree, hStable⟩

/-- Membership in the fixed-degree stable-map locus gives the homological degree. -/
theorem degreeStableMapProperty_degree (h : (degreeStableMapProperty Y n β).prop T ξ) :
    (markedMapDegreeObjectProperty Y.structureMap n β).prop T ξ :=
  (markedStableMapDegreeObjectProperty_prop_iff.mp h).1

/-- Membership in the fixed-degree stable-map locus gives stability. -/
theorem degreeStableMapProperty_stable (h : (degreeStableMapProperty Y n β).prop T ξ) :
    (stableMapObjectProperty Y.structureMap n).prop T ξ :=
  (markedStableMapDegreeObjectProperty_prop_iff.mp h).2

end

/-- The named full subcategory agrees with the one defined using the pointwise meet. -/
theorem degreeStableMapProperty_fullsubcategory_eq
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let P : (markedMapSlicePseudofunctor Y.structureMap n).ObjectProperty :=
      ⟨fun T => (markedMapDegreeObjectProperty Y.structureMap n β).prop T ⊓
        (stableMapObjectProperty Y.structureMap n).prop T⟩
    letI : P.IsClosedUnderMapObj :=
      Eq.mp (congrArg (fun Q => Q.IsClosedUnderMapObj)
        (markedStableMapDegreeObjectProperty_eq Y.structureMap n β))
        (degreeStableMapProperty_isClosed Y n β)
    (degreeStableMapProperty Y n β).fullsubcategory = P.fullsubcategory := by
  intro P
  let e : degreeStableMapProperty Y n β = P :=
    markedStableMapDegreeObjectProperty_eq Y.structureMap n β
  let hP : P.IsClosedUnderMapObj :=
    Eq.mp (congrArg (fun Q => Q.IsClosedUnderMapObj) e) (degreeStableMapProperty_isClosed Y n β)
  let full (Q : {Q : (markedMapSlicePseudofunctor Y.structureMap n).ObjectProperty //
      Q.IsClosedUnderMapObj}) := by
    letI := Q.property
    exact Q.val.fullsubcategory
  have hPair :
      (⟨degreeStableMapProperty Y n β, degreeStableMapProperty_isClosed Y n β⟩ :
        {Q : (markedMapSlicePseudofunctor Y.structureMap n).ObjectProperty //
          Q.IsClosedUnderMapObj}) = ⟨P, hP⟩ := Subtype.ext e
  exact congrArg full hPair

end HodgeAtoms.Stack
