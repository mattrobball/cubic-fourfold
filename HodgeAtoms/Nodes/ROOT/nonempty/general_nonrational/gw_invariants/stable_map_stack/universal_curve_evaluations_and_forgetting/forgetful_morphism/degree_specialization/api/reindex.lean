module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.degree_invariant
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Permuting the markings preserves membership in the fixed-degree stable-map locus. -/
theorem degreeStableMapProperty_reindex
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj T)
    (σ : Equiv.Perm (Fin n))
    (hξ : (degreeStableMapProperty Y n β).prop T ξ) :
    (degreeStableMapProperty Y n β).prop T
      ⟨⟨ξ.of.obj.reindex σ.toEmbedding, ξ.of.property⟩⟩ :=
  degreeStableMapProperty_intro (Y := Y) (n := n) (β := β) (T := T)
    (markedMapDescendedDegreeOpen_reindex_perm_eq_top Y.structureMap n T.as.unop ξ σ β
      (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) (T := T) hξ))
    (isStableMap_reindex_perm ξ.of.obj σ
      (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) (T := T) hξ))

end HodgeAtoms.Stack
