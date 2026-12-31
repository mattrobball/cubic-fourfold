module
public import Mathlib.RingTheory.ReesAlgebra
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal


/-- The ideal of the Rees algebra `⊕ Jⁿ tⁿ` consisting of the polynomials whose degree `n`
coefficient lies in `J ^ (n + 1)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.rees_shift_ideal"]
noncomputable def reesShiftIdeal {B : Type u} [CommRing B] (J : Ideal B) :
    Ideal (reesAlgebra J) := J.map (algebraMap B (reesAlgebra J))


end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
