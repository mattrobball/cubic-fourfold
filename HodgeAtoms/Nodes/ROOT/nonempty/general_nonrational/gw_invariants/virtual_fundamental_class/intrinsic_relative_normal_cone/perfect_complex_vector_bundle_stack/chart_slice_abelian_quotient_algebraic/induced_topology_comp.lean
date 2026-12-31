module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The induced topology of a composite of equivalences is the induced topology of the outer
functor applied to the induced topology of the inner functor. -/
@[blueprint "csa_induced_topology_comp"]
theorem inducedTopology_comp_of_isEquivalence {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} [F.IsEquivalence] {G : D ⥤ E} [G.IsEquivalence] (J : GrothendieckTopology E) :
    (F ⋙ G).inducedTopology J = F.inducedTopology (G.inducedTopology J) := by
  haveI : (F ⋙ G).IsCoverDense J := inferInstance
  haveI : G.IsCoverDense J := inferInstance
  ext Y T
  simp only [Functor.mem_inducedTopology_iff_of_isCoverDense, Sieve.functorPushforward_comp]
  exact Iff.rfl

end HodgeAtoms.Stack
