module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_kernel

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

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- One summand of the signed convolution defining the completed numerator. -/
noncomputable def masterSeidelCorrespondenceTerm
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
    (x : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      gradedNovikovBulkCompletion ℂ
      (SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over))
      (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
      ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
      (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d)
    (q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
    (mb : BulkIndex[d])
    (t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) ×
      BulkIndex[d] × BulkIndex[d]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
      (ComplexPoint (masterEquivariantTarget X I).over) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  exact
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
    else 0

/-- The coefficient family of the completed numerator: the finsum of the signed summands. -/
noncomputable def masterSeidelCorrespondenceU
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
    (x : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      gradedNovikovBulkCompletion ℂ
      (SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over))
      (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
      ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
      (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d)
    (q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
    (mb : BulkIndex[d]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
      (ComplexPoint (masterEquivariantTarget X I).over) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  exact ∑ᶠ t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) ×
      BulkIndex[d] × BulkIndex[d],
    masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t

end HodgeAtoms
