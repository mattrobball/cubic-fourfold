module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual

@[expose] public section

open AlgebraicTopology.Singular

namespace HodgeAtoms


/-- Let M be a compact Hausdorff topological n-manifold with a homological
orientation o (Tau Ceti `HomologicalOrientation`), let R be a commutative ring, let k ≤ n, and
let x ∈ H_k(M; R). The Poincaré dual of x is the unique class in H^{n-k}(M; R) whose
cap product with `coefficientFundamentalClass R n M o`, the R-coefficient image of the
integral fundamental class determined by o, equals x; existence and uniqueness of this
class are `poincareDualExistsUnique`. -/
@[blueprint "def.concept.poincare_dual"]
noncomputable def poincareDual
    (R : Type) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (k : ℕ) (hk : k ≤ n)
    (x : Homology R (TopCat.of M) k) : Cohomology R (TopCat.of M) (n - k) :=
  Classical.choose (poincareDualExistsUnique R n M o k hk x)

end HodgeAtoms
