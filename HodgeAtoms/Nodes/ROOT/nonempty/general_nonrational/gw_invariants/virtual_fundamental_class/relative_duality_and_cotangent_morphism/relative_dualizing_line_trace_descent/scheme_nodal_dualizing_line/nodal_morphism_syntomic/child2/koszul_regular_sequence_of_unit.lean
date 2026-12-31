module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence

import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence.api
import StacksFrontier.RingTheory.Koszul.Homotopy

@[expose] public section

namespace HodgeAtoms

/-- A finite sequence with a unit entry is Koszul-regular: the Koszul complex of the
associated linear form is contractible, since multiplication by the unit value on the
corresponding basis vector gives a contracting homotopy up to a unit
(`TauCeti.koszulComplex.smulHomotopy`). -/
@[blueprint "koszul_regular_sequence_of_unit"]
theorem koszul_regular_sequence_of_unit {A : Type*} [CommRing A] {m : ℕ}
    (f : Fin m → A) (hunit : ∃ j, IsUnit (f j)) :
    isKoszulRegularSequence A m f := by
  obtain ⟨j, hj⟩ := hunit
  have hspan : Ideal.span (Set.range f) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, rfl⟩) hj
  rw [isKoszulRegularSequence_iff_isKoszulRegular]
  intro i _
  refine ModuleCat.isZero_iff_subsingleton.mpr ?_
  refine (Module.annihilator_eq_top_iff (R := A)).mp ?_
  have h := (Stacks.Koszul.koszulSeq_smul_nullHomotopic_and_span_le_annihilator f).2 i
  rw [hspan] at h
  exact top_unique h

end HodgeAtoms
