module
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.rees_shift_ideal
public meta import HodgeAtoms.Blueprint.Attr

public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

open Polynomial

variable {B : Type u} [CommRing B] (J : Ideal B)

/-- Bridge to the old Rees-quotient form of `gr_J(B)`: the associated graded ring is isomorphic to
the quotient `R(J)/A(J)` of the Rees algebra `R(J) = ⊕ Jⁿ tⁿ` by `A(J) = ⊕ Jⁿ⁺¹ tⁿ`, by a ring
isomorphism sending the class of `x ∈ Jⁿ` in degree `n` to the class of `x tⁿ`. -/
@[blueprint "associated_graded_rees_bridge"]
theorem associatedGraded_reesQuotient_bridge :
    ∃ e : J.AssociatedGraded ≃+* (reesAlgebra J ⧸ reesShiftIdeal J),
      ∀ (n : ℕ) (x : ↥(J ^ n)) (p : reesAlgebra J), (p : B[X]) = monomial n (x : B) →
        e (Ideal.AssociatedGraded.mk J n x) = Ideal.Quotient.mk _ p := by
  refine ⟨(Ideal.ReesQuotient.equivAssociatedGraded J).symm.toRingEquiv, ?_⟩
  intro n x p hp
  change (Ideal.ReesQuotient.equivAssociatedGraded J).symm (Ideal.AssociatedGraded.mk J n x) = _
  rw [Ideal.ReesQuotient.equivAssociatedGraded_symm_mk, Ideal.ReesQuotient.mk_apply]
  exact congrArg _ (Subtype.ext hp.symm)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
