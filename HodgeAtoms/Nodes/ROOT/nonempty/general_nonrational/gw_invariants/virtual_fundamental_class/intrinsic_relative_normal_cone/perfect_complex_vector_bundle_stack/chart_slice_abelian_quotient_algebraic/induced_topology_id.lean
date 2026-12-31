module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The induced topology of the identity functor is the topology itself. -/
@[blueprint "csa_induced_topology_id"]
theorem inducedTopology_id {C : Type*} [Category C] (J : GrothendieckTopology C) :
    (𝟭 C).inducedTopology J = J := by
  haveI : (𝟭 C).IsCoverDense J := inferInstance
  ext Y T
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, Sieve.functorPushforward_id]
  exact Iff.rfl

end HodgeAtoms.Stack
