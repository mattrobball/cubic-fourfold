module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».concept.poincare_dual.cap_bijective
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.RingTheory.PicardGroup
public import Other.AlgebraicTopology.Singular.Cap.Naturality

@[expose] public section

open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- For a compact Hausdorff topological n-manifold M with a homological orientation o
(Tau Ceti `HomologicalOrientation`), a commutative ring R, a degree k with k ≤ n, and a
singular homology class x in H_k(M; R), there exists a unique singular cohomology class
α in H^{n-k}(M; R) such that the cap product of α with the R-coefficient fundamental
class `coefficientFundamentalClass R n M o` (the coefficient image of the unique
integral fundamental class determined by o) equals x. -/
@[blueprint "def.concept.poincare_dual.exists_unique"]
theorem poincareDualExistsUnique
    (R : Type) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (k : ℕ) (hk : k ≤ n)
    (x : Homology R (TopCat.of M) k) :
    ∃! α : Cohomology R (TopCat.of M) (n - k),
      standardCapCohomologyLinear R (TopCat.of M) (n - k) k α
        (Eq.mp (congrArg (fun V : ModuleCat R => (V : Type))
            (congrArg (fun j => Homology R (TopCat.of M) j)
              (Nat.sub_add_cancel hk).symm))
          (coefficientFundamentalClass R n M o)) = x := by
  have aux : ∀ (p : ℕ) (hp : p + k = n) (y : Homology R (TopCat.of M) k),
      ∃! α : Cohomology R (TopCat.of M) p,
        standardCapCohomologyLinear R (TopCat.of M) p k α
          (Eq.mp (congrArg (fun V : ModuleCat R => (V : Type))
              (congrArg (fun j => Homology R (TopCat.of M) j) hp.symm))
            (coefficientFundamentalClass R n M o)) = y := by
    intro p hp y
    subst hp
    exact (standardCap_coefficientFundamentalClass_bijective R p k M o).existsUnique y
  exact aux (n - k) (Nat.sub_add_cancel hk) x


end HodgeAtoms
