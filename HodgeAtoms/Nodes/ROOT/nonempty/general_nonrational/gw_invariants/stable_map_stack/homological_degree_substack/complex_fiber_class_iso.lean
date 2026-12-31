module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_reparametrization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_of_parametrization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_reparam_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

/-- Isomorphic marked-map fibers have equal integral classes. -/
@[blueprint "complex_fiber_class_iso"]
theorem complexFiberClass_eq_of_fiber_iso
    (Y : Over B) {S T : Over B} (n : ℕ)
    {ξ : Stack.MarkedMapObject Y.hom S.hom n} {ζ : Stack.MarkedMapObject Y.hom T.hom n}
    (s : ComplexPoint S) (t : ComplexPoint T)
    (e : (Stack.markedMapPull Y.hom n s).obj ξ ≅ (Stack.markedMapPull Y.hom n t).obj ζ) :
    complexFiberClass Y S n ξ s = complexFiberClass Y T n ζ t := by
  obtain ⟨p⟩ := complexFiberParametrization_nonempty Y n ξ s
  obtain ⟨q⟩ := complexFiberParametrization_nonempty Y n ζ t
  rw [complexFiberClass_eq_of_parametrization Y S n ξ s p,
    complexFiberClass_eq_of_parametrization Y T n ζ t q]
  obtain ⟨e', a, h⟩ := complexFiberFamily_reparam Y S T n ξ ζ s t p q e
  exact stableMapHomologyClass_reparametrization Y _ _ e' a h

/-- The fiber class at a complex point is invariant under isomorphism of marked maps. -/
theorem complexFiberClass_iso
    (Y S : Over B) (n : ℕ) {ξ ξ' : Stack.MarkedMapObject Y.hom S.hom n}
    (e : ξ ≅ ξ') (s : ComplexPoint S) :
    complexFiberClass Y S n ξ s = complexFiberClass Y S n ξ' s :=
  complexFiberClass_eq_of_fiber_iso Y n s s ((Stack.markedMapPull Y.hom n s).mapIso e)

end HodgeAtoms
