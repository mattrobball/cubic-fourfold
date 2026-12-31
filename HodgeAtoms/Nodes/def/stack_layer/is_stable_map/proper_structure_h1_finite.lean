module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

/-!
# The first cohomology of the structure sheaf of a proper scheme over a field

`H¹(X, 𝒪_X)` is finite-dimensional for `X` proper over a field `K`: the finiteness that Tau Ceti's
`Scheme.genus` takes as an instance argument.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For a scheme `X` proper over a field `K`, the first cohomology `H¹(X, 𝒪_X)` of the structure
sheaf is a finite-dimensional `K`-vector space (so the genus `dim_K H¹(X, 𝒪_X)` is defined). -/
@[blueprint "def.stack_layer.is_stable_map.proper_structure_h1_finite"]
theorem finiteDimensional_cohomology_one_structureSheaf_of_isProper (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] :
    FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) :=
  have : (InvertibleSheaf.trivial X).obj.IsFiniteType := by
    rw [InvertibleSheaf.trivial_obj]; infer_instance
  finiteDimensional_cohomology_of_isProper K X _ 1

end HodgeAtoms
