module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory
open scoped MonObj

@[expose] public section

namespace HodgeAtoms

/-- The domain of a chosen closed immersion over `S` representing the fixed-point
subfunctor of the action of `G` on `X`. The hypothesis `h` supplies existence of
such an immersion. For the rank-one torus acting on a separated finite-type
complex scheme, use `fixedPointFunctor_representable`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus"]
noncomputable def schemeFixedLocus {S : Scheme} (G : Over S) [MonObj G]
    (X : Over S) [ModObj G X]
    (h : ∃ (F : Over S) (i : F ⟶ X), IsClosedImmersion i.left ∧
      ∀ (T : Over S) (f : T ⟶ X), f ∈ (fixedPointFunctor G X).obj (Opposite.op T) ↔
        ∃ g : T ⟶ F, g ≫ i = f) : Over S :=
  h.choose

end HodgeAtoms
