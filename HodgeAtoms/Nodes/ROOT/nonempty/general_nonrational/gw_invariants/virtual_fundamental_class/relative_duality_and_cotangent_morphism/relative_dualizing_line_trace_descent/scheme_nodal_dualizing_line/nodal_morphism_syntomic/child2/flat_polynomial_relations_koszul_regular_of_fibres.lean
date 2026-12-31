module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.koszul_regular_sequence_of_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.koszul_regular_sequence_localization_detects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_morphism_syntomic.child2.koszul_regular_sequence_local_step

@[expose] public section

namespace HodgeAtoms

/-- Let `R` and `A` be commutative rings, with `A` a flat, finitely presented `R`-algebra.
If a finite sequence in `A` is Koszul-regular after passage to every residue-field fibre of `A`,
then it is Koszul-regular in `A`. -/
@[blueprint "flat_polynomial_relations_koszul_regular_of_fibres"]
theorem flat_polynomial_relations_koszul_regular_of_fibres
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    [Algebra.FinitePresentation R A] {m : ℕ} (f : Fin m → A)
    (hfib : ∀ (p : Ideal R) [p.IsPrime],
      isKoszulRegularSequence (TensorProduct R A p.ResidueField) m
        (fun j ↦ @Algebra.TensorProduct.includeLeft R R A p.ResidueField
          _ _ _ _ _ _ _ _ (f j))) :
    isKoszulRegularSequence A m f := by
  -- Reduction to localizations at primes of A (koszul_regular_sequence_localization_detects).
  refine koszul_regular_sequence_localization_detects f ?_
  intro q hq
  by_cases hunit : ∃ j, f j ∉ q
  · -- Some entry survives at q, hence becomes a unit in A_q: the Koszul complex is
    -- contractible there (koszul_regular_sequence_of_unit).
    obtain ⟨j, hj⟩ := hunit
    have hu : IsUnit (algebraMap A (Localization.AtPrime q) (f j)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q (f j)).mpr hj
    exact koszul_regular_sequence_of_unit (fun j ↦ algebraMap A (Localization.AtPrime q) (f j))
      ⟨j, hu⟩
  · -- Every entry lies in q: lift the fibre regularity across the flat local map
    -- R_p -> A_q (koszul_regular_sequence_local_step).
    have hinq : ∀ j, f j ∈ q := by
      intro j
      by_contra hcontr
      exact hunit ⟨j, hcontr⟩
    refine koszul_regular_sequence_local_step f (Ideal.comap (algebraMap R A) q) q rfl ?_
    exact hfib (Ideal.comap (algebraMap R A) q)

end HodgeAtoms
