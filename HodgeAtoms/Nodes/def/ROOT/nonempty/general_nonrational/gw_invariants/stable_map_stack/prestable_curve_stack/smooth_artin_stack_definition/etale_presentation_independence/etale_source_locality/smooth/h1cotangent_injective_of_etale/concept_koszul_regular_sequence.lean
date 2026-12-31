module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.KoszulComplex.Regular

@[expose] public section

universe u

namespace HodgeAtoms

/-- A finite sequence `f` is Koszul-regular when the Koszul complex of the associated
linear form `A^n → A` has zero homology in every positive degree.

The linear form `v ↦ ∑ i, f i * v i` of the sequence is `Fintype.linearCombination A f`, and
the Koszul complex of a linear form is `TauCeti.koszulComplex`; `ExactAt i` says that this
complex is exact in degree `i`, which for the Koszul complex is the vanishing of the
homology in that degree (`TauCeti.koszulComplex.exactAt_succ_iff`). -/
@[blueprint "def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence"]
def isKoszulRegularSequence (A : Type u) [CommRing A] (n : ℕ) (f : Fin n → A) : Prop :=
  ∀ i : ℕ, 0 < i → (TauCeti.koszulComplex (Fintype.linearCombination A f)).ExactAt i


end HodgeAtoms
