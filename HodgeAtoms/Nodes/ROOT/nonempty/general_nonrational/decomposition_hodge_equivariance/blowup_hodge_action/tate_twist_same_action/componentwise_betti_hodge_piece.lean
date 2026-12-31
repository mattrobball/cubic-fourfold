module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- The classes whose restriction to every integral, smooth projective open and closed
subscheme has the given Hodge bidegree. On a smooth projective scheme these subschemes
are exactly the connected components, up to isomorphism over the scheme. -/
@[blueprint "componentwise_betti_hodge_piece"]
def componentwiseBettiHodgePiece (X : Over (Spec (CommRingCat.of ℂ))) (pq : ℤ × ℤ) :
    Submodule ℂ (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))) :=
  ⨅ (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
      (_ : IsOpenImmersion i.left) (_ : IsClosedImmersion i.left)
      (hI : AlgebraicGeometry.IsIntegral Y.left) (hS : Smooth Y.hom) (hP : IsProjective Y.hom),
    letI := hI
    letI := hS
    letI := hP
    ((canonicalRationalHodgeStructure Y).piece pq).comap
      ((DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ)

end HodgeAtoms.TwistInvariance
