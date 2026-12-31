module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module

public section

namespace HodgeAtoms.Stack

universe u

/-- The first canonical map sends a linear map `a` on `I` to the class of `(a, 0)`. -/
theorem expansionModuleE1_apply (R : Type u) [CommRing R] (I J : Ideal R)
    (a : I →ₗ[R] R) :
    expansionModuleE1 R I J a =
      Submodule.Quotient.mk (a, (0 : J →ₗ[R] R)) := by
  rfl

/-- The second canonical map sends a linear map `b` on `J` to the class of `(0, b)`. -/
theorem expansionModuleE2_apply (R : Type u) [CommRing R] (I J : Ideal R)
    (b : J →ₗ[R] R) :
    expansionModuleE2 R I J b =
      Submodule.Quotient.mk ((0 : I →ₗ[R] R), b) := by
  rfl

/-- The linear equivalence `expansionModule_top_equiv` sends the class of `(α, 0)` to
`α`, i.e. it is a left inverse of `e1`. -/
theorem expansionModule_top_equiv_e1_apply (R : Type u) [CommRing R] (I : Ideal R)
    (α : I →ₗ[R] R) :
    expansionModule_top_equiv R I (expansionModuleE1 R I ⊤ α) = α :=
  LinearEquiv.apply_symm_apply (expansionModule_top_equiv R I) α

end HodgeAtoms.Stack
