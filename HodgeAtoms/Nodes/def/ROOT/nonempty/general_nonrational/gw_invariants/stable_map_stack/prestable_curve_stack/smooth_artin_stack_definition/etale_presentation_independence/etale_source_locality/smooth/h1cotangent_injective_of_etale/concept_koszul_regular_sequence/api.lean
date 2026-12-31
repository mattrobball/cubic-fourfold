module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.KoszulComplex.Regular
public import StacksFrontier.RingTheory.Koszul.Defs
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence

@[expose] public section

universe u

namespace HodgeAtoms


/-- A weakly regular sequence is Koszul-regular: the Koszul complex of a weakly regular
sequence is acyclic in positive degrees (Tau Ceti's `koszulComplex.exactAt_of_isWeaklyRegular`).
This is one implication only: Koszul-regularity is the weaker homological condition and is
not the successive-nonzerodivisor condition `RingTheory.Sequence.IsWeaklyRegular`. -/
theorem isKoszulRegularSequence_of_isWeaklyRegular {A : Type u} [CommRing A] {n : ℕ}
    (f : Fin n → A) (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    isKoszulRegularSequence A n f := by
  intro i hi
  cases i with
  | zero => exact absurd hi (Nat.not_lt_zero 0)
  | succ k => exact TauCeti.koszulComplex.exactAt_of_isWeaklyRegular f hf k

/-- Bridge to the Stacks library's notion: `isKoszulRegularSequence A n f` holds exactly when
`f` is Koszul-regular in the sense of `Koszul.IsKoszulRegular` (Stacks 062E (3)). The two
Koszul complexes, Tau Ceti's `koszulComplex` of `Fintype.linearCombination A f` and the Stacks
library's `Koszul.seqComplex f`, have the same terms and the same contraction differentials. -/
theorem isKoszulRegularSequence_iff_isKoszulRegular {A : Type u} [CommRing A] {n : ℕ}
    (f : Fin n → A) : isKoszulRegularSequence A n f ↔ Stacks.Koszul.IsKoszulRegular f := by
  let e : TauCeti.koszulComplex (Fintype.linearCombination A f) ≅ Stacks.Koszul.seqComplex f :=
    HomologicalComplex.Hom.isoOfComponents (fun _ => CategoryTheory.Iso.refl _) (by
      rintro i j (rfl : j + 1 = i)
      rw [TauCeti.koszulComplex_d, Stacks.Koszul.seqComplex_d]
      ext x
      apply Subtype.ext
      erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      erw [ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, Stacks.Koszul.d_apply_coe,
        TauCeti.coe_koszulDifferential_apply]
      rfl)
  constructor
  · intro h i hi
    exact ((HomologicalComplex.exactAt_iff_isZero_homology _ i).1
      (h i (Nat.pos_of_ne_zero hi))).of_iso (HomologicalComplex.homologyMapIso e i).symm
  · intro h i hi
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ i).2
      ((h i hi.ne').of_iso (HomologicalComplex.homologyMapIso e i))

end HodgeAtoms
