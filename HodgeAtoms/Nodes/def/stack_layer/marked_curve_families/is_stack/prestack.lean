module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.prestack_glue
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.prestack_separated
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamilies

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Isomorphisms of genus-zero marked prestable families satisfy fppf descent. -/
@[blueprint "marked_curve_families_prestack"]
theorem markedCurveFamilies_isPrestack (n : ℕ) :
    (markedCurveFamilies.{u} n).IsPrestack Scheme.fppfTopology := by
  constructor
  intro T F G
  rw [isSheaf_iff_isSheaf_of_type]
  intro T R hR x hx
  obtain ⟨t, ht⟩ := markedCurveFamilies_prestack_glue n R hR x hx
  refine ⟨t, ht, ?_⟩
  intro y hy
  exact markedCurveFamilies_prestack_separated n R hR x hy ht

end HodgeAtoms.Stack
