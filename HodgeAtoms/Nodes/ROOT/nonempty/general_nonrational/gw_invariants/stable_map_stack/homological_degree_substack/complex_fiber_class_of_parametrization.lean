module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

/-- The fiber class does not depend on the choice of parametrizations: it is the component
sum of the fiber family of any explicit projective-line parametrizations. -/
@[blueprint "complex_fiber_class_of_parametrization"]
theorem complexFiberClass_eq_of_parametrization
    (Y S : Over B) (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S)
    (p : ComplexFiberParametrization Y n ξ s) :
    complexFiberClass Y S n ξ s =
      stableMapHomologyClass Y (complexFiberComponents Y n ξ s)
        (fun v => Point.continuousMap (complexFiberFamilyOf Y n ξ s p v)) := by
  rw [complexFiberClass_def]
  exact (complexFiberClass_existsUnique Y S n ξ s).choose_spec.1 p

end HodgeAtoms
