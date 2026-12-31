module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.cover_density
public import Mathlib.AlgebraicGeometry.Sites.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_dense_subsite
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

/-!
# The small étale site of a scheme is a dense subsite of the scheme-object étale site of `h_S`

New-layer restatement (over all schemes of a universe `u`, no base) of the old file
`…scheme_etale_comparison/comparison_dense_subsite.lean` and its nodes `local_full_faithfulness`,
`preserves_covering`, `reflects_covering`, `reflects_covering.covering_family` (stated there for
`ℂ`-schemes at universe 0; nothing in them uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u





/-- For every scheme `S`, the comparison functor exhibits the small étale site of `S` as a dense
subsite of the scheme-object étale site of `h_S`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.comparison_dense_subsite"]
theorem schemeEtaleComparison_denseSubsite (S : Scheme.{u}) :
    (schemeEtaleComparisonFunctor S).IsDenseSubsite
      S.smallEtaleTopology (schemeObjectSite (schemeStack S).toSchPseudofunctor) where
  isCoverDense' := schemeEtaleComparison_coverDensity S
  isLocallyFull' := (schemeEtaleComparison_localFullFaithfulness S).1
  isLocallyFaithful' := (schemeEtaleComparison_localFullFaithfulness S).2
  functorPushforward_mem_iff :=
    ⟨schemeEtaleComparison_reflectsCovering S _ _,
      schemeEtaleComparison_preservesCovering S _ _⟩

end HodgeAtoms.Stack
