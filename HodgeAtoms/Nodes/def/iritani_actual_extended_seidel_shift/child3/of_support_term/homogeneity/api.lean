module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.coefficients
import all HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.coefficients
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_split
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api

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

/-- For a homogeneous input the convolution coefficient is homogeneous with the shifted bulk
degree. -/
theorem masterSeidelCorrespondenceU_homogeneous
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
              masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t)}.Finite) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (w : ℤ) (x : gradedNovikovBulkCompletion ℂ
        (SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over))
        (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
        ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d),
      x ∈ gradedNovikovBulkPiece ℂ
          (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over))
          (homologicalNovikovDegree (masterEquivariantTarget X I))
          (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d w →
      ∀ (q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
        (mb : BulkIndex[d]),
        masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ x q mb ∈
          (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over)).piece
            (w + 4 - c₀ - homologicalNovikovDegree (masterEquivariantTarget X I) q -
              (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  let M := ↥(projectiveEffectiveCurveHomology W.over)
  let k := masterSeidelCocharacter X I r hr hcodim g β
  let ord := masterOrdinaryCurveClass X I g
  let degM := homologicalNovikovDegree W
  intro w x hx q mb
  let S : Set (M × BulkIndex[d] × BulkIndex[d]) :=
    {t : M × BulkIndex[d] × BulkIndex[d] |
      t.1 ∈ {t₁ : M | ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
        E.IsSectionClass ε (-β + ord q - ord Δ - ord t₁)} ∧
      bulkIndexExponent (d := d) t.2.1 + bulkIndexExponent (d := d) t.2.2 =
        bulkIndexExponent (d := d) mb}
  have hT : Set.Finite {t₁ : M | ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
      E.IsSectionClass ε (-β + ord q - ord Δ - ord t₁)} := hfinT q Δ
  have hB : Set.Finite {p : BulkIndex[d] × BulkIndex[d] |
      bulkIndexExponent (d := d) p.1 + bulkIndexExponent (d := d) p.2 =
        bulkIndexExponent (d := d) mb} := seidelBulkSplit_finite d mb
  have hS : Set.Finite S := by
    refine (hT.prod hB).subset ?_
    intro t ht
    exact ⟨ht.1, ht.2⟩
  have hsub : Function.support (fun t : M × BulkIndex[d] × BulkIndex[d] =>
      masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t) ⊆ S := by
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
          (seidelFibreGrading 0 (ComplexPoint W.over)) M degM
          (homologicalAmpleEnergy W ω) d t.1 t.2.1 x) hn
      apply ht
      unfold masterSeidelCorrespondenceTerm
      rw [if_pos hsplit, hzero, smul_zero]
    · by_contra hsp
      apply ht
      unfold masterSeidelCorrespondenceTerm
      rw [if_neg hsp]
  change (∑ᶠ t : M × BulkIndex[d] × BulkIndex[d],
      masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t) ∈ _
  rw [finsum_eq_sum_of_support_subset
    (fun t : M × BulkIndex[d] × BulkIndex[d] =>
      masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t)
    (s := hS.toFinset)
    (by intro t ht; exact hS.mem_toFinset.mpr (hsub ht))]
  refine Submodule.sum_mem _ fun t ht => ?_
  have htS := hS.mem_toFinset.mp ht
  have hsplit := htS.2
  unfold masterSeidelCorrespondenceTerm
  rw [if_pos hsplit]
  have hcoeff_mem := gradedNovikovBulkCoeff_mem_piece ℂ
    (seidelFibreGrading 0 (ComplexPoint W.over)) degM
    (homologicalAmpleEnergy W ω) d hx t.1 t.2.1
  have hb : ∀ ε, E.IsSectionClass ε
      (-β + ord q - ord Δ - ord t.1) →
      novikovCurveDegree E.variety ε = c₀ + degM q - degM t.1 := by
    intro ε hε
    exact hdeg q t.1 ε hε
  have hker_mem := (masterSeidelSectionKernel_properties X I r hr hcodim g β E d e he hfin
    (-β + ord q - ord Δ - ord t.1) (bulkIndexExponent t.2.2)).2.1
    (c₀ + degM q - degM t.1) hb
    (w - degM t.1 -
      (CountableSuperPolynomialAlgebra.monomialBidegree d t.2.1).1)
    _ hcoeff_mem
  rw [bulkIndexExponent_sum_degree (d := d) t.2.2] at hker_mem
  have hbulk_split :
      (CountableSuperPolynomialAlgebra.monomialBidegree d t.2.1).1 +
        (CountableSuperPolynomialAlgebra.monomialBidegree d t.2.2).1 =
      (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 := by
    rw [← bulkIndexExponent_sum_degree (d := d) t.2.1,
      ← bulkIndexExponent_sum_degree (d := d) t.2.2,
      ← bulkIndexExponent_sum_degree (d := d) mb]
    rw [← hsplit]
    exact (Finsupp.sum_add_index (fun a _ => by simp)
      (fun a _ b₁ b₂ => by push_cast; ring)).symm
  have hidx : (w - degM t.1 -
        (CountableSuperPolynomialAlgebra.monomialBidegree d t.2.1).1) -
        (CountableSuperPolynomialAlgebra.monomialBidegree d t.2.2).1 + 4 -
        (c₀ + degM q - degM t.1) =
      w + 4 - c₀ - degM q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 := by
    omega
  rw [hidx] at hker_mem
  exact Submodule.smul_mem _ _ hker_mem


end HodgeAtoms
