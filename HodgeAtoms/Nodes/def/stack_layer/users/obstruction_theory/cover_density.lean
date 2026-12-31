module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_category_equivalence
public import Mathlib.CategoryTheory.Sites.Equivalence
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

/-!
# The comparison functor is cover-dense

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…scheme_etale_comparison.comparison_dense_subsite.cover_density` (stated there for `ℂ`-schemes;
nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For every scheme `S`, the comparison functor from the small étale category of `S` to the
scheme-object étale site of the stack `h_S` is cover-dense. -/
@[blueprint "def.stack_layer.users.obstruction_theory.cover_density"]
theorem schemeEtaleComparison_coverDensity (S : Scheme.{u}) :
    (schemeEtaleComparisonFunctor S).IsCoverDense
      (schemeObjectSite (schemeStack S).toSchPseudofunctor) :=
  CategoryTheory.Functor.isCoverDense_of_generate_singleton_functor_π_mem _ _ fun B =>
    ⟨_, ((schemeEtaleComparison_categoryEquivalence S).essSurj.mem_essImage B).getIso.hom, by
      rw [Sieve.generate_of_singleton_isSplitEpi]
      exact GrothendieckTopology.top_mem _ _⟩

end HodgeAtoms.Stack
