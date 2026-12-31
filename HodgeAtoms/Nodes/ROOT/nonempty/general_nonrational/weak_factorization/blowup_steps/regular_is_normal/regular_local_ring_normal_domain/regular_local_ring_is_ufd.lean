module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.Local.Regular
public import Mathlib.RingTheory.Ideal.UFD
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd.height_one_principal

/-!
# Regular local rings are unique factorization domains

Hironaka supplies the regular-local-ring domain instance. The height-one-prime
principality step of Stacks 0AG0 remains a separate project theorem.
Mathlib supplies the Noetherian-domain UFD criterion (Stacks 0AFT).
-/

@[expose] public section

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd"]
theorem regularLocalRing_isUFD (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R ∧ UniqueFactorizationMonoid R := by
  let : IsDomain R := IsLocalRing.isDomain_of_isRegularLocalRing R
  exact ⟨inferInstance, UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
    (fun p _ hp => regularLocalRing_heightOne_isPrincipal R p hp)⟩

end HodgeAtoms
