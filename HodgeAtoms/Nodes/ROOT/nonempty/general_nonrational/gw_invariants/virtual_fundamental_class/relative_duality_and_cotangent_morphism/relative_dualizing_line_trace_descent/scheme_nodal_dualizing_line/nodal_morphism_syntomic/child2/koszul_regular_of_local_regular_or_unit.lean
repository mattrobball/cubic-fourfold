module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Regular.RegularSequence

import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence.api
import StacksFrontier.RingTheory.Koszul.Localization
import StacksFrontier.RingTheory.Koszul.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.koszul_regular_sequence_of_unit

public section

namespace HodgeAtoms

/-- Koszul regularity follows by checking regularity locally on the zero locus and finding a unit
among the sequence entries off that locus. -/
@[blueprint "koszul_regular_of_local_regular_or_unit"]
theorem koszul_regular_of_local_regular_or_unit
    {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R)
    (hlocal : ∀ (M : Ideal R) [M.IsMaximal],
      (Ideal.span (Set.range f) ≤ M →
        RingTheory.Sequence.IsRegular (Localization.AtPrime M)
          (List.map (algebraMap R (Localization.AtPrime M)) (List.ofFn f))) ∧
      (¬ Ideal.span (Set.range f) ≤ M →
        ∃ i, IsUnit (algebraMap R (Localization.AtPrime M) (f i)))) :
    isKoszulRegularSequence R n f := by
  rw [isKoszulRegularSequence_iff_isKoszulRegular]
  refine Stacks.Koszul.isKoszulRegular_of_forall_localization_maximal f fun M _ => ?_
  by_cases hle : Ideal.span (Set.range f) ≤ M
  · have hreg := (hlocal M).1 hle
    rw [List.map_ofFn] at hreg
    exact (Stacks.Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular
      (M := Localization.AtPrime M)).2.2 hreg
  · obtain ⟨i, hi⟩ := (hlocal M).2 hle
    exact (isKoszulRegularSequence_iff_isKoszulRegular _).1
      (koszul_regular_sequence_of_unit _ ⟨i, hi⟩)

end HodgeAtoms
