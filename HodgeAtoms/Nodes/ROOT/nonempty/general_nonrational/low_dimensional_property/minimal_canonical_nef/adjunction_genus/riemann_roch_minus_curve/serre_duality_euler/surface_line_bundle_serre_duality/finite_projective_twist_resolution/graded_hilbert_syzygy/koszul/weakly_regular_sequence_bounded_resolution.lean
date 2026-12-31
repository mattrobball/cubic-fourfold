module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.Fintype.Order
import Mathlib.RingTheory.Valuation.ValuationRing
import StacksFrontier.RingTheory.Koszul.Regular
import StacksFrontier.RingTheory.Koszul.TorComparison.QuotientTor
import StacksFrontier.RingTheory.Koszul.BlowupRelations
import TauCeti.RingTheory.Regular.RegularSequence

public section

universe u

namespace HodgeAtoms

/-- The quotient by a finite weakly regular sequence has a projective resolution supported
through the length of the sequence. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.finite_projective_twist_resolution.graded_hilbert_syzygy.koszul.weakly_regular_sequence_bounded_resolution"]
theorem weaklyRegularSequenceQuotientHasBoundedProjectiveResolution
    {R : Type u} [CommRing R] {c : ℕ} (f : Fin c → R)
    (hf : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn f)) :
    ∃ Q : CategoryTheory.ProjectiveResolution
        (ModuleCat.of R (R ⧸ Ideal.ofList (List.ofFn f))),
      ∀ j : ℕ, c < j → CategoryTheory.Limits.IsZero (Q.complex.X j) := by
  have hk : Stacks.Koszul.IsKoszulRegular f :=
    (Stacks.Koszul.isKoszulRegularOn_self_iff f).mp
      (Stacks.Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1 hf)
  rw [Ideal.ofList_ofFn]
  refine ⟨Stacks.Koszul.seqProjectiveResolution f hk, fun j hj => ?_⟩
  rw [Stacks.Koszul.seqProjectiveResolution_complex]
  exact Stacks.Koszul.isZero_seqComplex_X_of_rank_lt f hj

end HodgeAtoms
