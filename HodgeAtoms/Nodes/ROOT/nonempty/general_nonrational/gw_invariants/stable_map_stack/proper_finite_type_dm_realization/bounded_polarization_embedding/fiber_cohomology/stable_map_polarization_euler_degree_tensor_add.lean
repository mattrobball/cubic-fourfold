module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_euler_degree_tensor_add.euler_char_tensor_add

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Euler degree is additive under tensor product on a pointed prestable curve. -/
@[blueprint "stable_map_polarization_euler_degree_tensor_add"]
theorem stableMapPolarization_eulerDegree_tensorAdd
    (K : Type u) [Field K] (n : ℕ)
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (L M : InvertibleSheaf P.total) :
    InvertibleSheaf.eulerDegree K (InvertibleSheaf.tensorProduct L M) =
      InvertibleSheaf.eulerDegree K L + InvertibleSheaf.eulerDegree K M := by
  have h := prestableTotal_eulerCharBelow_tensor_add K n P L M
  rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def,
    InvertibleSheaf.eulerDegree_def]
  linarith

end HodgeAtoms
