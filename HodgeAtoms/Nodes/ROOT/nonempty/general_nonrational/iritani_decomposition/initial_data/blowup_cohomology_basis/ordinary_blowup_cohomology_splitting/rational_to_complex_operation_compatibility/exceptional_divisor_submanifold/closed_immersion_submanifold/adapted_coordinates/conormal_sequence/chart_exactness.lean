module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness_exact_surjective
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

public section

namespace HodgeAtoms

/-- On each preimage chart `i⁻¹(U)` with `U` affine open in `Y`, the sections of the canonical
conormal sequence are exact. This is the affine input to the gluing for the global sequence. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness"]
theorem conormal_sequence_chart_exactness
    (W Y : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of ℂ))
    (pW : W ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y)
    (hcomp : i ≫ pY = pW)
    [Smooth pY] [Smooth pW]
    [QuasiCompact pY] [LocallyOfFiniteType pY]
    [QuasiCompact pW] [LocallyOfFiniteType pW]
    [IsClosedImmersion i] :
    let f := conormalToPullbackDifferentialsMap W Y pY i
    let g := (letI : W.Over (Spec (CommRingCat.of ℂ)) := ⟨pW⟩;
      letI : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨pY⟩;
      letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩;
      TauCeti.AlgebraicGeometry.cotangentMap ℂ i)
    ∀ (j : Y.affineOpens),
      Function.Injective (f.app (i ⁻¹ᵁ (j : Y.Opens))) ∧
      Function.Exact (f.app (i ⁻¹ᵁ (j : Y.Opens))) (g.app (i ⁻¹ᵁ (j : Y.Opens))) ∧
      Function.Surjective (g.app (i ⁻¹ᵁ (j : Y.Opens))) := by
  intro f g j
  exact ⟨conormal_sequence_chart_exactness_injective W Y pY pW i hcomp j,
    conormal_sequence_chart_exactness_exact_surjective W Y pY pW i hcomp j⟩

end HodgeAtoms
