module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.coefficients
import all HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.coefficients
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_coefficient.represent
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_support
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.cleared.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_separating
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.homogeneous_family
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_empty.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_ample_energy.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "BulkIndex[" d "]" => (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
  Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

universe u

variable {X : SmoothProjectiveComplexVariety} {I : X.scheme.IdealSheafData}
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] {r : ℕ} {hr : 2 ≤ r}
  {hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)}
  {g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩}

/-- The defining equation of the signed convolution summand. -/
theorem masterSeidelCorrespondenceTerm_def
    {β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over}
    {E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I)}
    {ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme}
    {d : {a : ℕ // 0 < a} → ℕ}
    {e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ}
    {he : ∀ a q, q ≠ d a → (e a) q = 0}
    {hfin : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ sec : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over,
        {ε : effectiveNumericalCurveClasses E.variety.structureMap |
          E.IsSectionClass ε sec}.Finite}
    {Δ : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)}
    {x : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      gradedNovikovBulkCompletion ℂ
      (SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over))
      (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
      ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
      (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d}
    {q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)}
    {mb : BulkIndex[d]}
    {t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) ×
      BulkIndex[d] × BulkIndex[d]} :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t =
      if bulkIndexExponent t.2.1 + bulkIndexExponent t.2.2 = bulkIndexExponent mb then
        ((bulkKoszulSign (fun a => (d a : ℤ))
          ((bulkIndexExponent t.2.1).toMultiset.sort ++
            (bulkIndexExponent t.2.2).toMultiset.sort).get : ℤ) : ℂ) •
          masterSeidelSectionKernel X I r hr hcodim g β E d e he hfin
            (-β + masterOrdinaryCurveClass X I g q -
              masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t.1)
            (bulkIndexExponent t.2.2)
            (gradedNovikovBulkCoeff ℂ
              (SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over))
              (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
              ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
              (homologicalNovikovDegree (masterEquivariantTarget X I))
              (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d
              t.1 t.2.1 x)
      else 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  unfold masterSeidelCorrespondenceTerm
  by_cases hsp : bulkIndexExponent (d := d) t.2.1 + bulkIndexExponent (d := d) t.2.2 =
      bulkIndexExponent (d := d) mb
  · rw [if_pos hsp]
  · rw [if_neg hsp]

/-- The defining equation of the completed numerator coefficient family. -/
theorem masterSeidelCorrespondenceU_def
    {β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over}
    {E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I)}
    {ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme}
    {d : {a : ℕ // 0 < a} → ℕ}
    {e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ}
    {he : ∀ a q, q ≠ d a → (e a) q = 0}
    {hfin : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ sec : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over,
        {ε : effectiveNumericalCurveClasses E.variety.structureMap |
          E.IsSectionClass ε sec}.Finite}
    {Δ : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)}
    {x : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      gradedNovikovBulkCompletion ℂ
      (SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over))
      (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
      ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
      (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d}
    {q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)}
    {mb : BulkIndex[d]} :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ x q mb =
      ∑ᶠ t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) ×
          BulkIndex[d] × BulkIndex[d],
        masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  unfold masterSeidelCorrespondenceU
  rfl

end HodgeAtoms
