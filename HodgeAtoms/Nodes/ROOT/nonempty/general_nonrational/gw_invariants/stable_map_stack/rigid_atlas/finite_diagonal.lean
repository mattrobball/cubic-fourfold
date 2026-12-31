module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal.stable_map_slice_finite_isom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal.slice_finite_isom_diagonal

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- Over `ℂ`, each pair of families of genus-zero stable maps of class `β` admits an algebraic-space
representation of its full 2-fibre product, whose relative isomorphism presheaf has finite morphism
property after every scheme base change. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal"]
theorem stableMapComponent_finiteDiagonal (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    let stable := stableMapObjectProperty Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
    ∀ (hG : ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
      (hs : K.IsStack (Scheme.fppfTopology.over Base)),
      let X := StackOver.ofSlice K hG hs
      ∀ (T : Scheme.{0})
        (a b : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor),
        ∃ (R : SpaceRep a b), MorphismProperty.presheaf @IsFinite R.isomToBase := by
  intro F degree stable both K hG hs
  exact sliceFiniteIsomDiagonal K hG hs (stableMapSliceFiniteIsom.{0} Y n β hG hs)

end HodgeAtoms.Stack
