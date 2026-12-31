module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual
import all HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual

public section

open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Capping the Poincaré dual of a homology class with the oriented fundamental class
over the same coefficient ring recovers the homology class. -/
@[blueprint "HodgeAtoms.poincareDual_spec"]
theorem poincareDual_spec
    (R : Type) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (k : ℕ) (hk : k ≤ n)
    (x : Homology R (TopCat.of M) k) :
    standardCapCohomologyLinear R (TopCat.of M) (n - k) k (poincareDual R n M o k hk x)
      (Eq.mp (congrArg (fun V : ModuleCat R => (V : Type))
          (congrArg (fun j => Homology R (TopCat.of M) j)
            (Nat.sub_add_cancel hk).symm))
        (coefficientFundamentalClass R n M o)) = x :=
  (Classical.choose_spec (poincareDualExistsUnique R n M o k hk x)).1

end HodgeAtoms
