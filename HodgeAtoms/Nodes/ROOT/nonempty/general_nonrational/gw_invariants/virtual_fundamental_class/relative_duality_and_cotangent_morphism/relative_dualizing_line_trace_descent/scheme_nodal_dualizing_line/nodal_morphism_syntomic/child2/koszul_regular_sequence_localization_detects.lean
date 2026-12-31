module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence.api
import StacksFrontier.RingTheory.Koszul.Localization

@[expose] public section

namespace HodgeAtoms

/-- Koszul-regularity is detected by localizations at prime ideals: a finite sequence is
Koszul-regular in A once its image is Koszul-regular in A_q for every prime q. Exactness
of the Koszul complex is checked on localizations, which are flat and detect zero
modules. -/
@[blueprint "koszul_regular_sequence_localization_detects"]
theorem koszul_regular_sequence_localization_detects {A : Type*} [CommRing A] {m : ℕ}
    (f : Fin m → A)
    (h : ∀ (q : Ideal A) [q.IsPrime],
      isKoszulRegularSequence (Localization.AtPrime q) m
        (fun j ↦ algebraMap A (Localization.AtPrime q) (f j))) :
    isKoszulRegularSequence A m f := by
  rw [isKoszulRegularSequence_iff_isKoszulRegular]
  exact Stacks.Koszul.isKoszulRegular_of_forall_localization_prime f fun q _ =>
    (isKoszulRegularSequence_iff_isKoszulRegular _).1 (h q)

end HodgeAtoms
