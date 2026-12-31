module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- The fibres of the stable maps of a fixed homology class are groupoids. Stated on its own,
with a short statement, so that users take it (with `homologicalDegreeComponent_isStack`) in
place of `(homologicalDegreeComponent Y n β).choose`, whose type carries the whole statement of
`homologicalDegreeComponent` and is re-checked by the kernel in every declaration naming it. -/
theorem homologicalDegreeComponent_isGroupoid (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    let stable := stableMapObjectProperty Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
    ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩) := by
  intro F degree stable both K U
  have hFull := CategoryTheory.ObjectProperty.fullyFaithfulι (both.prop ⟨U⟩)
  refine @isGroupoid_of_reflects_iso _ _ _ _ (both.prop ⟨U⟩).ι hFull.reflectsIsomorphisms ?_
  change IsGroupoid (MarkedMapObject Y.structureMap U.unop.hom n)
  infer_instance


end HodgeAtoms.HilbertGraph
