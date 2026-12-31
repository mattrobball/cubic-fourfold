module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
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

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_kernel
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.coefficients
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.additivity.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.homogeneity.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "BulkIndex[" d "]" => (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
  Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

universe u

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- For each homogeneous input piece, the homogeneous completed target element with convolution
coefficient family. -/
noncomputable def masterSeidelCorrespondenceZHom
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I))
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (d : {a : ℕ // 0 < a} → ℕ)
    (e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0)
    (hfin : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ sec : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over,
        {ε : effectiveNumericalCurveClasses E.variety.structureMap |
          E.IsSectionClass ε sec}.Finite)
    (Δ : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
    (c₀ : ℤ)
    (hdeg : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ (q t : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over))
        (ε : effectiveNumericalCurveClasses E.variety.structureMap),
        E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
          masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t) →
          novikovCurveDegree E.variety ε =
            c₀ + homologicalNovikovDegree (masterEquivariantTarget X I) q -
              homologicalNovikovDegree (masterEquivariantTarget X I) t)
    (hfinT : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ q δ : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over),
        {t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) |
          ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
            E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
              masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t)}.Finite)
    (w : ℤ)
    (a : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      gradedNovikovBulkPiece ℂ
        (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d w) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    gradedNovikovBulkCompletion ℂ
      (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over))
      (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over))
      ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
      (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  let F := ComplexPoint W.over
  let M := ↥(projectiveEffectiveCurveHomology W.over)
  let k := masterSeidelCocharacter X I r hr hcodim g β
  let degM := homologicalNovikovDegree W
  let wt := homologicalAmpleEnergy W ω
  let H0 := SeidelFibreCohomology 0 F
  let Hk := SeidelFibreCohomology k F
  let GH0 := seidelFibreGrading 0 F
  let GHk := seidelFibreGrading k F
  exact (gradedNovikovBulkCompletion_exists_of_homogeneous ℂ GHk degM wt d
    (homologicalAmpleEnergy_finite_sublevel W ω) (w + 4 - c₀)
    (fun q mb => masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ a.1 q mb) (fun q mb => by
      have h := masterSeidelCorrespondenceU_homogeneous X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w a.1 a.2 q mb
      have hidx : (w + 4 - c₀) - degM q -
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
          w + 4 - c₀ - degM q -
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 := by ring
      rwa [hidx])).choose

/-- The coefficient of the homogeneous completed numerator at `(q, mb)` is the convolution
coefficient family. -/
theorem masterSeidelCorrespondenceZHom_coeff
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I))
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (d : {a : ℕ // 0 < a} → ℕ)
    (e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0)
    (hfin : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ sec : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over,
        {ε : effectiveNumericalCurveClasses E.variety.structureMap |
          E.IsSectionClass ε sec}.Finite)
    (Δ : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
    (c₀ : ℤ)
    (hdeg : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ (q t : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over))
        (ε : effectiveNumericalCurveClasses E.variety.structureMap),
        E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
          masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t) →
          novikovCurveDegree E.variety ε =
            c₀ + homologicalNovikovDegree (masterEquivariantTarget X I) q -
              homologicalNovikovDegree (masterEquivariantTarget X I) t)
    (hfinT : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ q δ : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over),
        {t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) |
          ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
            E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
              masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t)}.Finite)
    (w : ℤ)
    (a : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      gradedNovikovBulkPiece ℂ
        (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d w)
    (q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
    (mb : BulkIndex[d]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    gradedNovikovBulkCoeff ℂ
      (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over))
      (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over))
      ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
      (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d q mb
      (masterSeidelCorrespondenceZHom X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w a) =
    masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ a.1 q mb := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  let F := ComplexPoint W.over
  let M := ↥(projectiveEffectiveCurveHomology W.over)
  let k := masterSeidelCocharacter X I r hr hcodim g β
  let degM := homologicalNovikovDegree W
  let wt := homologicalAmpleEnergy W ω
  let H0 := SeidelFibreCohomology 0 F
  let Hk := SeidelFibreCohomology k F
  let GH0 := seidelFibreGrading 0 F
  let GHk := seidelFibreGrading k F
  exact (gradedNovikovBulkCompletion_exists_of_homogeneous ℂ GHk degM wt d
    (homologicalAmpleEnergy_finite_sublevel W ω) (w + 4 - c₀)
    (fun q mb => masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ a.1 q mb) (fun q mb => by
      have h := masterSeidelCorrespondenceU_homogeneous X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w a.1 a.2 q mb
      have hidx : (w + 4 - c₀) - degM q -
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
          w + 4 - c₀ - degM q -
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 := by ring
      rwa [hidx])).choose_spec q mb

/-- The homogeneous completed numerator is additive in the input piece. -/
theorem masterSeidelCorrespondenceZHom_add
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I))
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (d : {a : ℕ // 0 < a} → ℕ)
    (e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0)
    (hfin : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ sec : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over,
        {ε : effectiveNumericalCurveClasses E.variety.structureMap |
          E.IsSectionClass ε sec}.Finite)
    (Δ : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
    (c₀ : ℤ)
    (hdeg : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ (q t : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over))
        (ε : effectiveNumericalCurveClasses E.variety.structureMap),
        E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
          masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t) →
          novikovCurveDegree E.variety ε =
            c₀ + homologicalNovikovDegree (masterEquivariantTarget X I) q -
              homologicalNovikovDegree (masterEquivariantTarget X I) t)
    (hfinT : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ q δ : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over),
        {t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) |
          ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
            E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
              masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t)}.Finite)
    (w : ℤ)
    (a : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      gradedNovikovBulkPiece ℂ
        (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d w)
    (b : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      gradedNovikovBulkPiece ℂ
        (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d w) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    masterSeidelCorrespondenceZHom X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w (a + b) = masterSeidelCorrespondenceZHom X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w a + masterSeidelCorrespondenceZHom X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w b := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  apply gradedNovikovBulkCoeff_ext ℂ
    (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
      (ComplexPoint (masterEquivariantTarget X I).over))
    (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
      (ComplexPoint (masterEquivariantTarget X I).over))
    ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
    (homologicalNovikovDegree (masterEquivariantTarget X I))
    (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d
  intro q mb
  rw [map_add (gradedNovikovBulkCoeff ℂ
      (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over))
      (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over))
      ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
      (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d q mb),
    masterSeidelCorrespondenceZHom_coeff X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w (a + b) q mb,
    masterSeidelCorrespondenceZHom_coeff X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w a q mb,
    masterSeidelCorrespondenceZHom_coeff X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w b q mb]
  change masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ (a.1 + b.1) q mb =
    masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ a.1 q mb + masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ b.1 q mb
  exact (masterSeidelCorrespondenceU_add_zero X I r hr hcodim g β E ω d e he hfin Δ hfinT).1 a.1 b.1 q mb


end HodgeAtoms
