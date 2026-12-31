module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The integral Chern class of a monomial in `c_1, …, c_r` is homogeneous of the weighted
degree of the monomial. -/
theorem isHomogeneous_chernPolynomialClass_monomial_mapDomain
    (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    {r : ℕ} (m : Fin r →₀ ℕ) :
    (chernPolynomialClass C sX E
      (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)).IsHomogeneous
        (Finsupp.weight AlgebraicGeometry.chernPolynomialWeight
          (m.mapDomain fun i => some (Nat.succPNat i.val))) := by
  apply chernPolynomialClass_isHomogeneous
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl

end HodgeAtoms.SchemeGRR
