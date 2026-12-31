module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.coefficients
import all HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.coefficients
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_split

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

/-- The summands of the convolution have finite support. -/
theorem masterSeidelCorrespondenceTerm_support_finite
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
    (hfinT : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ q δ : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over),
        {t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) |
          ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
            E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
              masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t)}.Finite)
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
    Function.HasFiniteSupport
      (fun t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) ×
          BulkIndex[d] × BulkIndex[d] =>
        masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  let M := ↥(projectiveEffectiveCurveHomology W.over)
  let ord := masterOrdinaryCurveClass X I g
  let k := masterSeidelCocharacter X I r hr hcodim g β
  have hT : Set.Finite {t₁ : M |
      ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
        E.IsSectionClass ε (-β + ord q - ord Δ - ord t₁)} := hfinT q Δ
  have hB : Set.Finite {p : BulkIndex[d] × BulkIndex[d] |
      bulkIndexExponent (d := d) p.1 + bulkIndexExponent (d := d) p.2 =
        bulkIndexExponent (d := d) mb} := seidelBulkSplit_finite d mb
  have hprod : Set.Finite {t : M × (BulkIndex[d] × BulkIndex[d]) |
      t.1 ∈ {t₁ : M | ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
        E.IsSectionClass ε (-β + ord q - ord Δ - ord t₁)} ∧
      t.2 ∈ {p : BulkIndex[d] × BulkIndex[d] |
        bulkIndexExponent (d := d) p.1 + bulkIndexExponent (d := d) p.2 =
          bulkIndexExponent (d := d) mb}} := hT.prod hB
  refine Set.Finite.subset hprod ?_
  intro t ht
  change masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t ≠ 0 at ht
  constructor
  · by_contra hnot
    have hn : ¬ ∃ ε, E.IsSectionClass ε (-β + ord q - ord Δ - ord t.1) := by
      intro hex
      exact hnot hex
    have hsplit : bulkIndexExponent (d := d) t.2.1 + bulkIndexExponent (d := d) t.2.2 =
        bulkIndexExponent (d := d) mb := by
      by_contra hsp
      apply ht
      unfold masterSeidelCorrespondenceTerm
      rw [if_neg hsp]
    have hzero := (masterSeidelSectionKernel_properties X I r hr hcodim g β E d e he hfin
      (-β + ord q - ord Δ - ord t.1) (bulkIndexExponent t.2.2)).2.2
      (gradedNovikovBulkCoeff ℂ
        (SeidelFibreCohomology 0 (ComplexPoint W.over))
        (seidelFibreGrading 0 (ComplexPoint W.over)) M
        (homologicalNovikovDegree W) (homologicalAmpleEnergy W ω) d t.1 t.2.1 x) hn
    apply ht
    unfold masterSeidelCorrespondenceTerm
    rw [if_pos hsplit, hzero, smul_zero]
  · by_contra hnot
    have hsp : bulkIndexExponent (d := d) t.2.1 + bulkIndexExponent (d := d) t.2.2 ≠
        bulkIndexExponent (d := d) mb := fun h => hnot h
    apply ht
    unfold masterSeidelCorrespondenceTerm
    rw [if_neg hsp]

/-- The convolution coefficient family is additive in the input and vanishes at zero. -/
theorem masterSeidelCorrespondenceU_add_zero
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
    (hfinT : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ q δ : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over),
        {t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) |
          ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
            E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
              masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t)}.Finite) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    (∀ (x y : gradedNovikovBulkCompletion ℂ
        (SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over))
        (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
        ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d)
      (q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
      (mb : BulkIndex[d]),
        masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ (x + y) q mb =
          masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ x q mb +
            masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ y q mb) ∧
      (∀ (q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
        (mb : BulkIndex[d]),
        masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ 0 q mb = 0) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  let M := ↥(projectiveEffectiveCurveHomology W.over)
  let term := fun (x : gradedNovikovBulkCompletion ℂ
      (SeidelFibreCohomology 0 (ComplexPoint W.over))
      (seidelFibreGrading 0 (ComplexPoint W.over)) M
      (homologicalNovikovDegree W) (homologicalAmpleEnergy W ω) d)
      (q : M) (mb : BulkIndex[d]) (t : M × BulkIndex[d] × BulkIndex[d]) =>
    masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t
  have hadd : ∀ (x y : gradedNovikovBulkCompletion ℂ
      (SeidelFibreCohomology 0 (ComplexPoint W.over))
      (seidelFibreGrading 0 (ComplexPoint W.over)) M
      (homologicalNovikovDegree W) (homologicalAmpleEnergy W ω) d)
      (q : M) (mb : BulkIndex[d]),
      masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ (x + y) q mb =
        masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ x q mb +
          masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ y q mb := by
    intro x y q mb
    have hpt : ∀ t : M × BulkIndex[d] × BulkIndex[d],
        term (x + y) q mb t = term x q mb t + term y q mb t := by
      intro t
      dsimp only [term]
      unfold masterSeidelCorrespondenceTerm
      split_ifs with hsp
      · rw [map_add (gradedNovikovBulkCoeff ℂ
            (SeidelFibreCohomology 0 (ComplexPoint W.over))
            (seidelFibreGrading 0 (ComplexPoint W.over)) M
            (homologicalNovikovDegree W) (homologicalAmpleEnergy W ω) d t.1 t.2.1),
          map_add (masterSeidelSectionKernel X I r hr hcodim g β E d e he hfin
            (-β + masterOrdinaryCurveClass X I g q -
              masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t.1)
            (bulkIndexExponent t.2.2)), smul_add]
      · rw [add_zero]
    have hfx := masterSeidelCorrespondenceTerm_support_finite X I r hr hcodim g
      β E ω d e he hfin Δ hfinT x q mb
    have hfy := masterSeidelCorrespondenceTerm_support_finite X I r hr hcodim g
      β E ω d e he hfin Δ hfinT y q mb
    change (∑ᶠ t : M × BulkIndex[d] × BulkIndex[d], term (x + y) q mb t) = _
    calc
      (∑ᶠ t : M × BulkIndex[d] × BulkIndex[d], term (x + y) q mb t)
        = ∑ᶠ t : M × BulkIndex[d] × BulkIndex[d],
            (term x q mb t + term y q mb t) := by
          exact finsum_congr fun t => hpt t
      _ = (∑ᶠ t : M × BulkIndex[d] × BulkIndex[d], term x q mb t) +
            (∑ᶠ t : M × BulkIndex[d] × BulkIndex[d], term y q mb t) :=
          finsum_add_distrib hfx hfy
      _ = masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ x q mb +
            masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ y q mb := rfl
  refine ⟨hadd, ?_⟩
  intro q mb
  change (∑ᶠ t : M × BulkIndex[d] × BulkIndex[d], term 0 q mb t) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro t
  dsimp only [term]
  unfold masterSeidelCorrespondenceTerm
  split_ifs with hsp
  · rw [map_zero (gradedNovikovBulkCoeff ℂ
        (SeidelFibreCohomology 0 (ComplexPoint W.over))
        (seidelFibreGrading 0 (ComplexPoint W.over)) M
        (homologicalNovikovDegree W) (homologicalAmpleEnergy W ω) d t.1 t.2.1),
      map_zero (masterSeidelSectionKernel X I r hr hcodim g β E d e he hfin
        (-β + masterOrdinaryCurveClass X I g q -
          masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t.1)
        (bulkIndexExponent t.2.2)), smul_zero]
  · rfl

end HodgeAtoms
