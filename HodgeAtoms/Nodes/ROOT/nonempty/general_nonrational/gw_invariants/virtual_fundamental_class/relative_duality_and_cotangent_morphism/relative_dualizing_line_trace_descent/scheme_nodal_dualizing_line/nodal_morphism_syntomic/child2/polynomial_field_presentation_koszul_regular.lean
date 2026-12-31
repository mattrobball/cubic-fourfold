module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.polynomial_field_presentation_local_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.koszul_regular_of_local_regular_or_unit

@[expose] public section

namespace HodgeAtoms

/-- Let K be a field and B a commutative K-algebra. Fix natural numbers n and m and a
presentation of B by polynomial variables indexed by a finite type of cardinality n + m
and by m relations. If the Krull dimension of B is at most n, then the displayed
relations form a Koszul-regular sequence in the polynomial ring. -/
@[blueprint "polynomial_field_presentation_koszul_regular"]
theorem polynomial_field_presentation_koszul_regular
    {K B ι : Type*} [Field K] [CommRing B] [Algebra K B] [Finite ι]
    {n m : ℕ} (Q : Algebra.Presentation K B ι (Fin m))
    (hcard : Nat.card ι = n + m) (hdim : ringKrullDim B ≤ n) :
    isKoszulRegularSequence (MvPolynomial ι K) m Q.relation := by
  classical
  apply HodgeAtoms.koszul_regular_of_local_regular_or_unit Q.relation
  intro M hM
  constructor
  · intro hrel
    exact HodgeAtoms.polynomial_field_presentation_local_regular Q hcard hdim M hrel
  · intro hnot
    have hnotall : ¬ ∀ i, Q.relation i ∈ M := by
      intro hall
      apply hnot
      refine Ideal.span_le.2 ?_
      rintro x ⟨i, rfl⟩
      exact hall i
    obtain ⟨i, hi⟩ := not_forall.mp hnotall
    exact ⟨i, IsLocalization.map_units (S := Localization.AtPrime M)
      (⟨Q.relation i, hi⟩ : M.primeCompl)⟩

end HodgeAtoms
