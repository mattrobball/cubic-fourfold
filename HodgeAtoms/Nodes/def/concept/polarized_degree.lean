module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- `e` is the degree in dimension `d` of the projective `K`-scheme `X` with respect to the
invertible sheaf `L`: the Hilbert polynomial `P` of `O_X` for the twists by `L` (and the trivial
sheaf in the second variable) has degree at most `d` in the `L` variable, and `e` is `d!` times
its coefficient of `u^d v^0`. For a closed immersion `i : X ⟶ P^N` with `L = i^* O(1)` and
`d = dim X`, this is the classical degree of the image of `X`. -/
@[blueprint "def.concept.polarized_degree"]
def IsPolarizedDegree (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [AlgebraicGeometry.IsGrothendieckProjective (X ↘ Spec (.of K))]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (d : ℕ) (e : ℤ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℚ,
    HasBihomogeneousHilbertPolynomial K X (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj
      L (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X) P ∧
    (∀ m ∈ P.support, m 0 ≤ d) ∧
    (e : ℚ) = (d.factorial : ℚ) * P.coeff (Finsupp.single 0 d)

end HodgeAtoms
